"""Round trips through the same checkout as tss/GoogologyTSS.lean."""

import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

TRANS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TRANS))

import maps  # noqa: E402
from maps import tss, DomainError  # noqa: E402
from notation import exb, matrix  # noqa: E402


class TestAdapter(unittest.TestCase):
    def test_syntax(self):
        for text in ['0', 'w+2', 'p0(W_(W_2))', 'p0(W_w)+e0+w+1']:
            term = exb.parse(text)
            self.assertEqual(tss._write(tss._read(term)), term)

    def test_missing_backend(self):
        with patch.object(tss, 'ROOT', TRANS):
            with self.assertRaisesRegex(DomainError, 'TRIO_ROOT'):
                tss._backend.__wrapped__()


@unittest.skipUnless((tss.ROOT / 'ebp2bms/python/inverse.py').is_file(),
                     'run (cd tss && lake env true) to fetch koteitan/trio')
class TestTSS(unittest.TestCase):
    def test_correspondence(self):
        for text, columns in [
            ('0', '()'), ('1', '(0)'), ('3', '(0)(0)(0)'), ('w', '(0)(1)'),
            ('w+2', '(0)(1)(0)(0)'), ('e0', '(0)(1,1)'),
            ('p0(W_w)', '(0)(1,1,1)'),
            ('p0(W_(W_2))', '(0)(1,1,1)(2,1,1)(3,1)(1,1)(2,2,1)(3,2,1)(4,2)'),
        ]:
            with self.subTest(text=text):
                term, m = exb.parse(text), matrix.parse(columns, 3)
                self.assertEqual(maps.convert('exb', 'tss', term)[0], m)
                self.assertEqual(maps.convert('tss', 'exb', m)[0], term)

    def test_domain(self):
        for text in ['W', '1+w']:
            with self.assertRaises(DomainError):
                maps.convert('exb', 'tss', exb.parse(text))
        for text in ['(1)', '(0)(2)', '(0)(1,1,1)(2,1,1)(3,1)(2)']:
            with self.assertRaises(DomainError):
                maps.convert('tss', 'exb', matrix.parse(text, 3))

    def test_cli(self):
        for src, dst, term, want in [
            ('exb', 'tss', 'w', '(0,0,0)(1,0,0)'),
            ('tss', 'exb', '(0)(1,1,1)', 'p0(W_w)'),
            ('pss', 'tss', '(0,0)(1,1)', '(0,0,0)(1,1,0)'),
        ]:
            result = subprocess.run([sys.executable, TRANS / 'trans', '--from', src,
                                     '--to', dst, term], text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), want)
