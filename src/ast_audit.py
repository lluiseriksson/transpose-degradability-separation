#!/usr/bin/env python3
"""Strict Zero-Float AST Auditor (Blueprint v5 Layer 1).

Verifies AST=(0,0,0):
  1. Zero float/complex literals (ast.Constant with isinstance(val, (float, complex))).
  2. Zero calls to float() / complex().
  3. Zero imports of floating-point numerical modules (math, cmath, numpy, scipy, mpmath, decimal).
"""
import ast
import sys

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "torch", "jax"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: str) -> tuple[int, int, int]:
    with open(path, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=path)

    float_literals = 0
    forbidden_calls = 0
    forbidden_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                forbidden_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden_imports += 1

    return float_literals, forbidden_calls, forbidden_imports


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: ast_audit.py <file.py> [<file2.py> ...]", file=sys.stderr)
        return 2
    ok = True
    for path in sys.argv[1:]:
        counts = audit_file(path)
        print(f"AST_AUDIT {path}: AST={counts}")
        if counts != (0, 0, 0):
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
