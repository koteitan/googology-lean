"""Adapter for the executable maps in koteitan/trio, pinned by tss/lakefile.toml."""

import os
import sys
from functools import lru_cache
from pathlib import Path

from .errors import DomainError

ROOT = Path(os.environ.get('TRIO_ROOT', Path(__file__).resolve().parents[3] /
                           'tss/.lake/packages/ebp2bms'))


@lru_cache(maxsize=1)
def _backend():
    if not (ROOT / 'ebp2bms/python/inverse.py').is_file():
        raise DomainError('TSS requires koteitan/trio. Run (cd tss && lake env true) '
                          'or set TRIO_ROOT to its checkout.')
    # The upstream package imports tools.trio and sets its own recursion limit.
    limit = sys.getrecursionlimit()
    sys.path.insert(0, str(ROOT))
    try:
        import ebp2bms
        return ebp2bms
    finally:
        sys.path.pop(0)
        sys.setrecursionlimit(limit)


def _read(term):
    """A tuple of summands becomes a chain of (index, argument, tail)."""
    tail = ()
    for index, arg in reversed(term):
        tail = (_read(index), _read(arg), tail)
    return tail


def _write(term):
    result = []
    while term:
        index, arg, term = term
        result.append((_write(index), _write(arg)))
    return tuple(result)


def to_trio(term):
    backend = _backend()
    try:
        return backend.from_term(_read(term))
    except (ValueError, ArithmeticError, RecursionError) as exc:
        raise DomainError('toTrio: %s' % exc) from exc


def to_psi(matrix):
    backend = _backend()
    try:
        return _write(backend.to_term(matrix))
    except (ValueError, ArithmeticError, RecursionError) as exc:
        raise DomainError('toPsi: %s' % exc) from exc
