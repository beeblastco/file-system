"""Makes damaged copies of recorded traces, one damage per copy, for the replay controls.

Each damage changes one answer the real server gave: a status, a file's content, a version, a
created inode number, where a run began, an errno, or what a bucket or an import holds. The replay must disagree with every copy.
"""

import json
import sys
from pathlib import Path


def bump(version):
    """A version `<inode>-<ctime>` with its ctime one later."""
    ino, ns = version.rsplit("-", 1)
    return f"{ino}-{int(ns) + 1}"


def damages(lines):
    """Yields (name, damaged lines) for each kind of damage this trace can take."""
    def first(pred):
        for index, line in enumerate(lines):
            if pred(line):
                return index
        return None

    def changed(index, change):
        copy = [json.loads(json.dumps(line)) for line in lines]
        change(copy[index]["answer"])
        return copy

    checks = [
        ("status", lambda l: isinstance(l["answer"], dict) and isinstance(l["answer"].get("status"), int)
            and l["do"]["op"] not in ("bucket_keys",),
         lambda a: a.__setitem__("status", 599)),
        ("content", lambda l: l["do"]["op"] in ("read_file", "import_read") and l["answer"].get("status") == 200,
         lambda a: a.__setitem__("text", a["text"] + "!")),
        # The versions of an import's files, and of those on the disk with fences, are not modelled.
        ("version", lambda l: isinstance(l["answer"], dict) and isinstance(l["answer"].get("version"), str)
            and not l["do"]["op"].startswith(("import_", "fence_")),
         lambda a: a.__setitem__("version", bump(a["version"]))),
        ("created", lambda l: isinstance(l["answer"], dict) and l["answer"].get("created"),
         lambda a: a["created"].__setitem__(0, a["created"][0] + 1)),
        ("inos", lambda l: isinstance(l["answer"], dict) and l["answer"].get("inos"),
         lambda a: a["inos"].__setitem__(1, a["inos"][1] + 1)),
        ("began", lambda l: isinstance(l["answer"], dict) and l["answer"].get("began"),
         lambda a: a.__setitem__("began", a["began"] - 1)),
        ("errno", lambda l: isinstance(l["answer"], dict) and isinstance(l["answer"].get("error"), int),
         lambda a: a.__setitem__("error", a["error"] + 1)),
        ("held", lambda l: l["do"]["op"] == "pull" and l["answer"]["held"],
         lambda a: a["held"].clear()),
        ("bucket", lambda l: l["do"]["op"] == "bucket_keys",
         lambda a: a["keys"].append("agent/evil")),
        ("objects", lambda l: l["do"]["op"] == "bucket_objects",
         lambda a: a["objects"].pop()),
        ("paths", lambda l: l["do"]["op"] == "import_tree" and l["answer"]["paths"],
         lambda a: a["paths"].pop()),
        ("left-out", lambda l: l["do"]["op"] == "import_status" and l["answer"]["json"]["import"]["left_out"],
         lambda a: a["json"]["import"]["left_out"].pop()),
        ("mismatched", lambda l: l["do"]["op"] == "import_verify" and l["answer"]["json"].get("mismatched"),
         lambda a: a["json"]["mismatched"].pop()),
        ("done", lambda l: l["do"]["op"] == "at_a_key",
         lambda a: a.__setitem__("done", not a["done"])),
        ("object", lambda l: l["do"]["op"] == "at_a_key" and l["answer"]["object"],
         lambda a: a.__setitem__("object", None)),
        ("in", lambda l: l["do"]["op"] == "fence_open",
         lambda a: a.__setitem__("in", not a["in"])),
        ("tokens-from", lambda l: l["do"]["op"] == "fence_create",
         lambda a: a["json"].__setitem__("tokens_from", 1)),
        ("fence", lambda l: l["do"]["op"] == "fence_ask" and l["answer"]["status"] == 409,
         lambda a: a["json"].__setitem__("fence", a["json"]["fence"] + 1)),
        ("lost", lambda l: l["do"]["op"] == "switch_lose",
         lambda a: a.__setitem__("head", a["head"] - 1)),
        ("kind", lambda l: l["do"]["op"] == "empty_object" and l["answer"]["kind"],
         lambda a: a.__setitem__("kind", "symlink")),
    ]
    for name, pred, change in checks:
        index = first(pred)
        if index is not None:
            yield name, changed(index, change)


def main(source, target):
    target = Path(target)
    target.mkdir(parents=True, exist_ok=True)
    for trace in sorted(Path(source).glob("*.jsonl")):
        lines = [json.loads(line) for line in trace.read_text().splitlines() if line.strip()]
        for name, damaged in damages(lines):
            out = target / f"{trace.stem}--{name}.jsonl"
            out.write_text("\n".join(json.dumps(line) for line in damaged) + "\n")
            print(out)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
