#!/usr/bin/env python3
"""Shared, conservative utilities for the Pisot79 verification snapshot.

Copyright (c) 2026 Chunqing Liu, Chuyu Liu. Apache-2.0.
No function in this file edits a source or invokes Lean compilation.
"""
from pathlib import Path
import hashlib
import json
import re

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def sha256(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def canonical_json(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_json(value))


def mask_lean(text):
    """Erase nested comments and strings, preserving line positions.

    Unclosed lexical forms are rejected.  This is deliberately not a Lean
    parser: unsupported import syntax is rejected by imports(), never ignored.
    """
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; out.extend("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.extend("  "); i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0: j = len(text)
            out.extend(" " * (j-i)); i = j
        elif text[i] == "r" and (raw := re.match(r'r(#+)"', text[i:])):
            marker = '"' + raw.group(1)
            j = text.find(marker, i + len(raw.group(0)))
            if j < 0: raise ValueError("unclosed Lean raw string")
            j += len(marker)
            out.extend("\n" if c == "\n" else " " for c in text[i:j]); i = j
        elif text[i] == "'" and (char := re.match(r"'(?:\\(?:u[0-9a-fA-F]{4}|.)|[^\\'\n])'", text[i:])):
            out.extend(" " * len(char.group(0))); i += len(char.group(0))
        elif text[i] == '"':
            out.append(" "); i += 1
            while i < len(text):
                c = text[i]; out.append("\n" if c == "\n" else " "); i += 1
                if c == "\\" and i < len(text):
                    out.append("\n" if text[i] == "\n" else " "); i += 1
                elif c == '"': break
            else: raise ValueError("unclosed Lean string")
        else:
            out.append(text[i]); i += 1
    if depth: raise ValueError("unclosed Lean block comment")
    return "".join(out)


def imports(text):
    """Return explicit header imports and whether the file uses prelude.

    All current sources use one-line import commands.  Multiline imports
    and quotation-based names fail closed.  Parsing ends at the first body
    command: a later syntax quotation may legitimately contain `import`.
    """
    result, prelude, header = [], False, True
    for number, line in enumerate(mask_lean(text).splitlines(), 1):
        line = line.strip()
        if not line: continue
        if header and line in {"module", "prelude"}:
            prelude |= line == "prelude"; continue
        m = re.fullmatch(r"(?:(?:public|meta)\s+){0,2}import\s+(?:all\s+)?(.+)", line)
        if m:
            if not header: raise ValueError(f"import outside supported header at line {number}")
            names = m.group(1).split()
            if not names or any(not NAME.fullmatch(n) for n in names):
                raise ValueError(f"unsupported import syntax at line {number}: {line}")
            result.extend(names); continue
        if re.match(r"(?:(?:public|meta)\s+)*import\b", line):
            raise ValueError(f"unsupported multiline import at line {number}")
        break
    return sorted(set(result)), prelude


def project_source_check(text, name):
    clean = mask_lean(text)
    bad = FORBIDDEN.search(clean)
    if bad: raise ValueError(f"forbidden project construct {bad.group()} in {name}")
    if re.search(r"set_option\s+(?:debug\.skipKernelTC|debug\.skipProofs)\s+true", clean):
        raise ValueError(f"kernel-check bypass in {name}")


def parse_axiom_output(text):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        body = re.sub(r"\.\{[^{}]*\}", "", body)
        axioms = {s.strip() for s in body.split(",") if s.strip()}
        if any(not NAME.fullmatch(a) for a in axioms):
            raise ValueError(f"malformed axiom output for {name}")
        if not axioms <= ALLOWED_AXIOMS:
            raise ValueError(f"forbidden transitive axioms for {name}: {sorted(axioms)}")
        found[name] = sorted(axioms)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        found[name] = []
    return found


def topological_order(graph):
    """Return a deterministic order; reject cycles and missing nodes."""
    missing = sorted({d for deps in graph.values() for d in deps if d not in graph})
    if missing: raise ValueError("unresolved graph nodes: " + repr(missing))
    order, temporary, permanent = [], set(), set()
    def visit(n, stack):
        if n in permanent: return
        if n in temporary: raise ValueError("dependency cycle: " + " -> ".join(stack+[n]))
        temporary.add(n)
        for d in sorted(graph[n]): visit(d, stack+[n])
        temporary.remove(n); permanent.add(n); order.append(n)
    for n in sorted(graph): visit(n, [])
    return order


def selftest():
    sample = '/- import Wrong /- nested -/ -/\nmodule\npublic import Foo.Bar\nmeta import Baz\ndef s := "import Fake"\n'
    assert imports(sample) == (["Baz", "Foo.Bar"], False)
    assert imports('prelude\nimport Init.Prelude\n') == (["Init.Prelude"], True)
    assert imports('public import all Lean.Parser\n') == (["Lean.Parser"], False)
    assert imports('import Foo\ndef q := r#"\\"#\ndef c := \'"\'\n') == (["Foo"], False)
    assert imports('import Foo\ndef quotation := `(\nimport NotADependency\n)') == (["Foo"], False)
    for sample in ['import\nFoo', '/- unfinished']:
        try: imports(sample)
        except ValueError: pass
        else: raise AssertionError("unsupported header accepted")
    assert topological_order({'A':['B'],'B':[]}) == ['B','A']
    for graph in [{'A':['B']}, {'A':['B'],'B':['A']}]:
        try: topological_order(graph)
        except ValueError: pass
        else: raise AssertionError("bad dependency graph accepted")
    assert parse_axiom_output("'X' depends on axioms: [propext,\n Quot.sound]") == {'X':['Quot.sound','propext']}
    for ax in ['sorryAx','Lean.ofReduceBool','HiddenBridge']:
        try: parse_axiom_output(f"'X' depends on axioms: [{ax}]")
        except ValueError: pass
        else: raise AssertionError("forbidden axiom accepted")
    project_source_check('/- sorry -/\ndef x := "axiom"\n', 'fixture')
    try: project_source_check('theorem x : True := by sorry', 'fixture')
    except ValueError: pass
    else: raise AssertionError("sorry accepted")
    return {"status":"SELFTEST_PASS", "scope":"parser, DAG, source gate, transitive axiom rejection"}


if __name__ == '__main__':
    print(json.dumps(selftest()))
