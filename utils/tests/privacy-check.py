#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Exercise the scanner with generated disclosure fixtures and a scratch tree."""

import importlib.util
import subprocess
import sys
import tempfile
from pathlib import Path

spec = importlib.util.spec_from_file_location("privacy_check", sys.argv[1])
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

# Construct fixture data so the publication scan does not flag this test itself.
person = "Example Person"
local = "/" + "home" + "/developer/project"
examples = [
    local,
    "/" + "ag" + "/project",
    "/" + "tmp" + "/scratch",
    "journal" + "/entry.md",
    "note" + "book",
    "review " + "31",
    "R" + "23",
    "round " + "3",
    "2026" + "-11-02",
    "plan " + "B.1",
    "plan " + "B2",
    "plan " + "2.3",
    "plan " + "step",
    "phase " + "4",
    "Phase " + "2",
    "in phase " + "3 we",
]
for value in examples:
    assert list(module.findings("docs/example.md", value)), value
# A dotted or longer identifier ending in phase is a name, not a label.
for value in ["vc.phase " + "1", "--log=vc.phase " + "2>&1", "subphase " + "2"]:
    assert not list(module.findings("docs/example.md", value)), value

terms = [module.re.compile("Example Person"), module.re.compile("examplehost")]
vocabulary = "# BEGIN DETECTION VOCABULARY\nexamplehost\n# END DETECTION VOCABULARY"
assert list(module.findings("utils/privacy-check.py", vocabulary, terms))
assert not list(module.findings("code.cpp", "private: // libraries; hasTrait; r23"))
assert list(module.findings("docs/x.md", "date: " + "2026" + "-10-30"))
assert not list(module.findings("test.test", "%t/home/results; CLAUDE.md"))
# Lean: a review label in a comment or docstring line is found; a Lean name
# (qualified, or in a code span) that looks like one is not.
label = "R" + "12"
for value in ["-- fixed in " + label, "/-! " + label + " found it", "* " + label + " found it"]:
    assert list(module.findings("SeaBed/X.lean", value)), value
for value in [
    "* `<ns>.A : Prog`, the program, with body `<ns>." + label + "`;",
    "/-- `" + label + "`, the body. -/",
    "/-- A proof of `WF hi " + label + " lo`. -/",
    "-- see Foo." + label + " below",
]:
    assert not list(module.findings("SeaBed/X.lean", value)), value
# Outside Lean files the rule is unchanged.
assert list(module.findings("docs/x.md", "`<ns>." + label + "`"))

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    subprocess.run(["git", "init", "-q", directory], check=True)
    (root / "tracked.md").write_text("safe\n")
    (root / ".gitignore").write_text("generated/\n.privacy-terms\n")
    subprocess.run(["git", "-C", directory, "add", "."], check=True)
    (root / "generated").mkdir()
    (root / "generated" / "log").write_text(local)

    def run(*extra):
        return subprocess.run(
            [sys.executable, sys.argv[1], "--root", directory, *extra],
            text=True,
            capture_output=True,
        )

    assert run().returncode == 0  # Git metadata and ignored output are excluded.
    (root / "untracked.md").write_text(local)
    assert run().returncode == 0  # Untracked scratch files are not published.
    subprocess.run(["git", "-C", directory, "add", "untracked.md"], check=True)
    bad = run()
    assert bad.returncode == 1 and "untracked.md:1: local-path" in bad.stdout
    (root / "untracked.md").unlink()
    # The generic scanner works without local configuration.
    (root / "tracked.md").write_text("examplehost")
    assert run().returncode == 0
    terms_file = root / ".privacy-terms"
    terms_file.write_text("# synthetic local terms\n\nexamplehost\nexample-notes\n")
    assert len(module.load_terms(terms_file)) == 2
    assert run().returncode == 1
    (root / "tracked.md").write_text("example-notes")
    assert run().returncode == 1  # Working-tree contents, not the index snapshot.
    (root / "tracked.md").unlink()
    assert run().returncode == 0  # Staged-for-removal files need not exist.
    # Explicit files override the default; missing or invalid files fail closed.
    alternate = root / "generated" / "terms"
    alternate.write_text("other-example\n")
    (root / "tracked.md").write_text("other-example")
    assert run().returncode == 0
    assert run("--terms", str(alternate)).returncode == 1
    assert run("--terms", str(root / "missing")).returncode == 2
    alternate.write_text("[\n")
    assert run("--terms", str(alternate)).returncode == 2
    (root / "tracked.md").unlink()
    (root / "link").symlink_to(local)
    subprocess.run(["git", "-C", directory, "add", "link"], check=True)
    assert run().returncode == 1  # Check even a tracked dangling link's target.

# Source archives still receive a scan without requiring Git metadata.
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    (root / "source.md").write_text(local)
    result = subprocess.run(
        [sys.executable, sys.argv[1], "--root", directory],
        text=True,
        capture_output=True,
    )
    assert result.returncode == 1 and "source.md:1: local-path" in result.stdout
