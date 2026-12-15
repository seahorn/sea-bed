#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Check the rendered manual. Run after build.py.

  1. every local link of the site has a target: fragments of the page, and
     the bundled source pages; every image of the page is in the site;
  2. the declarations the manual is built around are rendered from the
     library (their names occur as bindings in the page), and the anchors
     that other sites link to exist;
  3. the expected outputs are live: a document whose expected output differs
     from what Lean prints fails to elaborate;
  4. theme.css is linked from the page, and every --verso-* property it sets
     occurs in Verso's own CSS of the site, so that a Verso upgrade that
     renames one fails here instead of silently dropping the styling.
"""
import re
import subprocess
import tempfile
from html.parser import HTMLParser
from pathlib import Path

doc = Path(__file__).resolve().parent
site = doc / '_out/html-single'

# Rendered with `{docstring ...}`; a renamed or removed declaration already
# fails the build, so this list guards against a chapter losing its anchor.
RENDERED = [
    'SeaBed.Outcome', 'SeaBed.Oracle', 'SeaBed.Ptr', 'SeaBed.Mem', 'SeaBed.Sea.load',
    'SeaBed.Sea.Safe', 'SeaBed.Sea.benign_of_safe', 'SeaBed.Sea.SafeFrom',
    'SeaBed.Deep.Prog', 'SeaBed.Deep.PureOp', 'SeaBed.Deep.EffOp', 'SeaBed.Deep.Val',
    'SeaBed.Deep.Prog.denote', 'SeaBed.Deep.Prog.run_eq_denote',
    'SeaBed.Deep.PBlock', 'SeaBed.Deep.passivize', 'SeaBed.Deep.passivize_sound',
    'SeaBed.Deep.Cert.Sat', 'SeaBed.Deep.Cert.body_run', 'SeaBed.Deep.Cert.S.load',
    'SeaBed.Deep.Cert.single_halt', 'SeaBed.Deep.Cert.RunsFrom',
    'SeaBed.Deep.Cert.block_run', 'SeaBed.Deep.Cert.cert_of_entry',
    'SeaBed.Deep.Cert.Check.checkBuilt',
    'SeaBed.Sea.summaryPost', 'SeaBed.Sea.summaryExit', 'SeaBed.Sea.summaryPost_refines',
    'SeaBed.Sea.Holds', 'SeaBed.Sea.Holds.loopFrom', 'SeaBed.Sea.Reach',
    'SeaBed.Sea.assume', 'SeaBed.Sea.ptrCmp', 'SeaBed.Sea.ptrDeref', 'SeaBed.Deep.BoolK',
    'SeaBed.Sym.SafeOutcome', 'SeaBed.Sym.safe_of_cert', 'SeaBed.Sym.Deep.SafePost',
    'SeaBed.Sym.Deep.SafeAt', 'SeaBed.Sym.Exact.block_coverage',
    'SeaBed.Sym.Exact.block_exact', 'SeaBed.Sym.Exact.safe_iff_vc',
]

# Section tags that are stable link targets for outside links, such as the
# sea-mlir documentation (https://seahorn.github.io/sea-bed/#<tag>); renaming
# one breaks those links.
ANCHORS = [
    'sea-dialect', 'sea-dialect-scope', 'sea-dialect-reading', 'sea-dialect-map',
    'sea-dialect-ub', 'sea-dialect-contrast', 'sea-dialect-conformance',
]

MISMATCH = '''import VersoManual
import SeaBed.Deep.PassiveSound
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
#doc (Manual) "Intentional mismatch" =>
```lean (name := sound)
#print axioms SeaBed.Deep.passivize_sound
```
```leanOutput sound
'SeaBed.Deep.passivize_sound' depends on axioms: [propext]
```
'''


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []
        self.images = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.add(attrs['id'])
        if tag == 'a' and attrs.get('href'):
            self.links.append(attrs['href'])
        if tag == 'img' and attrs.get('src'):
            self.images.append(attrs['src'])


def fail(msg):
    raise SystemExit(f'check.py: {msg}')


def parse(path):
    page = Page()
    page.feed(path.read_text())
    return page


def check_theme(text):
    """theme.css is linked; Verso's CSS uses every property it sets."""
    if '<link rel="stylesheet" href="theme.css"' not in text:
        fail('theme.css is not linked from index.html')
    if not (site / 'theme.css').exists():
        fail('theme.css is not in the site')
    ours = set(re.findall(r'(--verso-[\w-]+)\s*:', (doc / 'theme.css').read_text()))
    if not ours:
        fail('theme.css sets no --verso-* property')
    # Verso's CSS: its stylesheets in the site and the <style> elements of
    # the page.
    verso = [p.read_text() for p in site.rglob('*.css') if p.name != 'theme.css']
    verso += re.findall(r'<style>(.*?)</style>', text, re.S)
    known = set(re.findall(r'--verso-[\w-]+', '\n'.join(verso)))
    unknown = sorted(ours - known)
    if unknown:
        fail('theme.css sets properties that Verso does not use: ' + ', '.join(unknown))
    # The literal rules of theme.css name Verso's token classes.
    for cls in ('literal number token', 'literal string token'):
        if f'class="{cls}"' not in text:
            fail(f'no code token with class "{cls}"; update the literal rules of theme.css')
    return len(ours)


def main():
    index = site / 'index.html'
    if not index.exists():
        fail('no rendered site; run build.py first')
    text = index.read_text()
    page = parse(index)
    sources = 0
    for href in page.links:
        if href.startswith(('http://', 'https://')):
            continue
        if href.startswith('#'):
            if href[1:] and href[1:] not in page.ids:
                fail(f'missing fragment: {href}')
        elif href.startswith('source/'):
            file, _, fragment = href.partition('#')
            target = site / file
            if not target.exists():
                fail(f'missing source page: {href}')
            if fragment and fragment not in parse(target).ids:
                fail(f'missing source line: {href}')
            sources += 1
    if sources == 0:
        fail('the manual has no source links')
    for src in page.images:
        if not src.startswith(('http://', 'https://', 'data:')) and not (site / src).is_file():
            fail(f'missing image: {src}')
    for name in RENDERED:
        if f'const-{name}"' not in text:
            fail(f'not rendered from the library: {name}')
    for anchor in ANCHORS:
        if anchor not in page.ids:
            fail(f'missing anchor: #{anchor}')
    themed = check_theme(text)
    with tempfile.TemporaryDirectory(prefix='sea-bed-manual-') as tmp:
        bad = Path(tmp) / 'Mismatch.lean'
        bad.write_text(MISMATCH)
        result = subprocess.run(['lake', 'env', 'lean', str(bad)], cwd=doc,
                                capture_output=True, text=True)
        if result.returncode == 0 or "Didn't match" not in result.stdout:
            fail('a wrong expected output was accepted:\n' + result.stdout + result.stderr)
    print(f'check: {sources} source links, {len(RENDERED)} rendered declarations, '
          f'{len(ANCHORS)} anchors, {len(page.images)} images, wrong expected output rejected, '
          f'{themed} theme properties known to Verso')


if __name__ == '__main__':
    main()
