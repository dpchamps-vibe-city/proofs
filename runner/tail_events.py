#!/usr/bin/env python3
"""Render the visible parts of a Pi JSONL event stream on stdout."""

from contextlib import contextmanager
import json
import re
import sys
from threading import Event, Thread

# Untrusted replies and tool output must not send control sequences to the terminal.
CONTROL = re.compile(r"[\x00-\x08\x0b-\x1f\x7f-\x9f]")
MAX_TOOL_TEXT = 2000


def excerpt(text):
    return text[:MAX_TOOL_TEXT] + ("…" if len(text) > MAX_TOOL_TEXT else "")


class Display:
    def __init__(self, output):
        self.output = output
        self.at_line_start = True

    def write(self, text):
        text = CONTROL.sub("", text)
        if text:
            self.output.write(text)
            self.output.flush()
            self.at_line_start = text.endswith("\n")

    def finish(self):
        if not self.at_line_start:
            self.write("\n")

    def notice(self, text):
        self.finish()
        self.write(text + "\n")

    def event(self, line):
        try:
            event = json.loads(line)
        except (ValueError, UnicodeError):
            return  # a killed session can leave a partial line
        if not isinstance(event, dict):
            return
        kind = event.get("type")
        if kind == "message_update":
            update = event.get("assistantMessageEvent", {})
            if update.get("type") == "text_delta":
                self.write(update.get("delta", ""))
            elif update.get("type") == "thinking_start":
                self.notice("[Thinking…]")
        elif kind == "tool_execution_start":
            name = event.get("toolName", "tool")
            args = event.get("args", {})
            command = args.get("command") if isinstance(args, dict) else None
            detail = command if isinstance(command, str) else json.dumps(args, ensure_ascii=False)
            self.notice(f"[{name}] {excerpt(detail)}")
        elif kind == "tool_execution_end":
            name = event.get("toolName", "tool")
            status = "error" if event.get("isError") else "done"
            self.notice(f"[{name}: {status}]")
            blocks = (event.get("result") or {}).get("content", [])
            text = "\n".join(b["text"] for b in blocks if b.get("type") == "text")
            if text:
                self.notice(excerpt(text))
        elif kind == "agent_settled":
            self.notice("[Agent stopped]" if event.get("aborted") else "[Agent finished]")


def follow(path, stop, display):
    with path.open("rb") as events:
        partial = b""
        while True:
            stopped = stop.is_set()
            line = events.readline()
            if line:
                partial += line
                if line.endswith(b"\n"):
                    display.event(partial)
                    partial = b""
            elif stopped:
                break
            else:
                stop.wait(0.1)
    if partial:
        display.event(partial)
    display.finish()


@contextmanager
def live_tail(path, enabled):
    if not enabled:
        yield
        return
    stop = Event()
    worker = Thread(target=follow, args=(path, stop, Display(sys.stdout)), daemon=True)
    worker.start()
    try:
        yield
    finally:
        stop.set()
        worker.join()


if __name__ == "__main__":
    display = Display(sys.stdout)
    try:
        for line in sys.stdin.buffer:
            display.event(line)
        display.finish()
    except KeyboardInterrupt:
        display.finish()
