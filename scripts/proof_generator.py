"""Generate one Lean proof term using a command, Antigravity, or a model server."""

import argparse
import http.client
import json
import math
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit


def run_command(args, prompt, timeout, *, new_session=True, **options):
    if not args or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("expected a command and a finite positive timeout")
    try:
        with subprocess.Popen(
            args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, encoding="utf-8", start_new_session=new_session, **options
        ) as process:
            try:
                output, _ = process.communicate(prompt, timeout=timeout)
            except subprocess.TimeoutExpired:
                try:
                    if new_session:
                        os.killpg(process.pid, signal.SIGKILL)
                    else:
                        process.kill()
                except ProcessLookupError:
                    pass
                process.communicate()
                raise ValueError(f"{Path(args[0]).name} timed out after {timeout:g}s") from None
            if process.returncode:
                raise ValueError(f"{Path(args[0]).name} exited with status {process.returncode}")
            return output
    except (OSError, UnicodeError) as exc:
        raise ValueError(f"generator invocation failed: {exc}") from exc


def proof_text(value):
    if not isinstance(value, str) or not value.strip():
        raise ValueError("generator returned an empty proof")
    term = value.strip()
    if term.startswith("```"):
        match = re.fullmatch(r"```(?:lean4?)?\n([^\x00]+?)\n```", term)
        if not match or "```" in match[1]:
            raise ValueError("expected exactly one fenced Lean proof term")
        term = match[1].strip()
    if term.startswith("<ANALYSIS>"):
        _, end, term = term.partition("</ANALYSIS>")
        term = term.strip()
        if not end or not term.startswith("<IMPROVED>"):
            raise ValueError("expected a tagged declaration after the analysis")
    if "<IMPROVED>" in term or "</IMPROVED>" in term:
        if (not term.startswith("<IMPROVED>") or not term.endswith("</IMPROVED>") or
                term.count("<IMPROVED>") != 1 or term.count("</IMPROVED>") != 1):
            raise ValueError("expected one complete tagged declaration")
    if not term or "```" in term or "\x00" in term:
        raise ValueError("expected one nonempty Lean proof term or tagged declaration")
    return term


def generate(command: str, prompt: str, timeout: float) -> str:
    """Run the configured command without a shell; its stdout is the proposed proof term."""
    return proof_text(run_command(shlex.split(command), prompt, timeout))


def agy(prompt, options):
    schema = {"type": "object", "properties": {"proof": {"type": "string"}},
              "required": ["proof"], "additionalProperties": False}
    args = [options.executable, "--sandbox", "--disable-slash-commands", "--output-format", "json",
            "--json-schema", json.dumps(schema), "--print-timeout", f"{math.ceil(options.timeout)}s"]
    if options.model:
        args.extend(["--model", options.model])
    args.extend(["--print", prompt])
    allowed = {"PATH", "HOME", "USER", "LOGNAME", "LANG", "LC_ALL", "TMPDIR",
               "XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_CACHE_HOME", "XDG_RUNTIME_DIR",
               "DBUS_SESSION_BUS_ADDRESS", "SSL_CERT_FILE", "SSL_CERT_DIR",
               "HTTPS_PROXY", "HTTP_PROXY", "NO_PROXY"}
    env = {key: value for key, value in os.environ.items() if key in allowed}
    with tempfile.TemporaryDirectory(prefix="lean-proof-") as directory:
        output = run_command(args, "", options.timeout, new_session=False, cwd=directory, env=env)
    result = json.loads(output)
    if not isinstance(result, dict) or result.get("status") != "SUCCESS":
        raise ValueError("Antigravity returned an unsuccessful result")
    structured = result.get("structured_output")
    if not isinstance(structured, dict) or set(structured) != {"proof"}:
        raise ValueError("Antigravity returned an invalid structured proof")
    return proof_text(structured["proof"])


def model_server(prompt, options):
    url = urlsplit(options.url)
    if url.scheme not in {"http", "https"} or not url.hostname or url.username or url.password:
        raise ValueError("expected an HTTP(S) chat-completions URL without user credentials")
    cls = http.client.HTTPSConnection if url.scheme == "https" else http.client.HTTPConnection
    conn = cls(url.hostname, url.port, timeout=options.timeout)
    headers = {"Content-Type": "application/json"}
    if key := os.environ.get("IMPROVER_API_KEY"):
        headers["Authorization"] = f"Bearer {key}"
    body = {"model": options.model, "messages": [{"role": "user", "content": prompt}],
            "temperature": options.temperature, "max_tokens": options.max_tokens}
    path = url.path or "/"
    if url.query:
        path += "?" + url.query
    try:
        conn.request("POST", path, body=json.dumps(body).encode("utf-8"), headers=headers)
        response = conn.getresponse()
        if response.status != 200:
            raise ValueError(f"model server returned HTTP {response.status}")
        raw = response.read(2**20 + 1)
        if len(raw) > 2**20:
            raise ValueError("model server response exceeded one megabyte")
        result = json.loads(raw)
        choices = result["choices"]
        if len(choices) != 1 or choices[0].get("finish_reason") != "stop":
            raise ValueError("expected one complete model response")
        return proof_text(choices[0]["message"]["content"])
    finally:
        conn.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="backend", required=True)
    external = sub.add_parser("agy", help="use the installed and authenticated Antigravity CLI")
    external.add_argument("--executable", default="agy")
    external.add_argument("--model")
    server = sub.add_parser("serve", help="use an existing OpenAI-compatible chat-completions server")
    server.add_argument("--url", default="http://127.0.0.1:8000/v1/chat/completions")
    server.add_argument("--model", default="riyazahuja/wSFT_length_iter_2")
    server.add_argument("--max-tokens", type=int, default=2048)
    server.add_argument("--temperature", type=float, default=0.0)
    for mode in (external, server):
        mode.add_argument("--timeout", type=float, default=120)
    options = parser.parse_args()
    if options.timeout <= 0 or not math.isfinite(options.timeout):
        parser.error("--timeout must be finite and positive")
    prompt = sys.stdin.read()
    if not prompt.strip():
        parser.error("expected the generation prompt on stdin")
    try:
        print(agy(prompt, options) if options.backend == "agy" else model_server(prompt, options))
    except (OSError, ValueError, KeyError, IndexError, TypeError, http.client.HTTPException) as exc:
        parser.exit(1, f"generation failed: {exc}\n")


if __name__ == "__main__":
    main()
