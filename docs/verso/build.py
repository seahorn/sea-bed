#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Build the sea-bed manual: check the pins, build, render, bundle the sources.

Usage (from any directory): python3 docs/verso/build.py

Steps:
  1. the toolchain of this package is the toolchain of sea-bed, and the
     manifest pins the reviewed Verso revision;
  2. `lake build manual`: elaborates every chapter (the examples, the
     expected outputs and the declarations rendered from the library); any
     warning other than a missing docstring of a rendered declaration fails
     the build;
  3. `lake exe manual --output _out`: the site, `_out/html-single`;
  4. a line-numbered page for each source file under `_out/html-single/source`,
     so that the manual's source links work without network access.
"""
import html
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

doc = Path(__file__).resolve().parent
root = doc.parents[1]
VERSO_REV = '304b8561790c50222551c937ce02928df0d5b445'  # tag v4.35.0

# A declaration rendered with `{docstring ...}` whose constructors or fields
# have no docstring in the library gives this warning; it is the only one
# allowed.
ALLOWED = re.compile(r"^warning: .*: '[^']+' is not documented\.")


def fail(msg):
    raise SystemExit(f'build.py: {msg}')


def check_pins():
    if (doc / 'lean-toolchain').read_text() != (root / 'lean-toolchain').read_text():
        fail('docs/verso/lean-toolchain differs from the toolchain of sea-bed')
    manifest = json.loads((doc / 'lake-manifest.json').read_text())
    verso = [p for p in manifest['packages'] if p['name'] == 'verso']
    if len(verso) != 1 or verso[0].get('rev') != VERSO_REV:
        fail('lake-manifest.json does not pin the reviewed Verso revision')


def build():
    result = subprocess.run(['lake', 'build', 'manual'], cwd=doc, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = result.stdout.splitlines()
    if result.returncode != 0:
        print(result.stdout)
        fail('lake build manual failed')
    warnings = [l for l in lines if l.startswith('warning:')]
    other = [l for l in warnings if not ALLOWED.match(l)]
    if other:
        print('\n'.join(other))
        fail(f'{len(other)} unexpected warning(s)')
    print(f'build: ok ({len(warnings)} undocumented constructors or fields rendered)')


def render():
    out = doc / '_out'
    if out.exists():
        shutil.rmtree(out)
    result = subprocess.run(['lake', 'exe', 'manual', '--output', '_out'], cwd=doc,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 0:
        print(result.stdout)
        fail('rendering failed')


def bundle_sources():
    site = doc / '_out/html-single'
    sources = sorted(root.glob('SeaBed/**/*.lean')) + sorted(root.glob('SeaBed*.lean'))
    sources += sorted(root.glob('bench/**/*.py')) + sorted(root.glob('bench/**/*.sh'))
    for source in sources:
        rel = source.relative_to(root)
        dest = site / 'source' / (str(rel) + '.html')
        dest.parent.mkdir(parents=True, exist_ok=True)
        body = '\n'.join(
            f'<span id="L{i}"><a href="#L{i}">{i:5}</a>  {html.escape(line)}</span>'
            for i, line in enumerate(source.read_text().splitlines(), 1))
        dest.write_text(
            '<!doctype html><meta charset="utf-8"><title>' + html.escape(str(rel))
            + '</title><style>span:target {background: #fff1a8} a {color: #777; '
            + 'text-decoration: none} pre {line-height: 1.5}</style><pre>' + body + '</pre>\n')
    print(f'sources: {len(sources)} pages')


if __name__ == '__main__':
    check_pins()
    build()
    render()
    bundle_sources()
    print('manual: docs/verso/_out/html-single/index.html')
