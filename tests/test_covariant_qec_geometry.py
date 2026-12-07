"""Pytest wrapper for the exact zero-float symbolic verification suite."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))

import verify_covariant_qec_geometry as v


def test_zero_float_ast_clean() -> None:
    v.audit_zero_float_ast()


def test_theorem_2_1_eastin_knill_and_catalan_orbits() -> None:
    v.verify_theorem_2_1()


def test_theorem_3_1_finite_k_barnum_knill() -> None:
    v.verify_theorem_3_1()


def test_theorem_4_1_lncy_seven_fifths_separation() -> None:
    v.verify_theorem_4_1()


def test_theorem_5_1_minkowski_l2_fidelity_law() -> None:
    v.verify_theorem_5_1()


def test_theorem_6_1_catalytic_no_go_and_reference_saturation() -> None:
    v.verify_theorem_6_1()
