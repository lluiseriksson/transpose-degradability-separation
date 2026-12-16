"""Comprehensive Pytest Suite (-W error) for Cycle #105 Monograph:
Transpose Degradability Strictly Beyond Degradability.
"""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

import ast_audit
import verify_zero_float as vzf
import hp_certify as hpc


def test_layer1_ast_zero_float():
    ver_path = os.path.join(SRC, "verify_zero_float.py")
    counts = ast_audit.audit_file(ver_path)
    assert counts == (0, 0, 0), f"Expected AST=(0,0,0), got {counts}"


def test_layer1_exact_rational_all_5_theorems():
    cert = vzf.run_verification()
    assert cert["theorem2_witness_24H18"]["B9_24_rank"] == 7
    assert cert["theorem2_witness_24H18"]["B9_24_pivots_exact"] == [
        "1/3", "79/12", "493/79", "2769/493", "7920/923", "1291/165", "3200/1291", "0", "0"
    ]
    assert cert["theorem3_channel_353"]["dimensions"] == [3, 5, 3]
    assert cert["theorem3_channel_353"]["probabilities_exact"] == [
        "43/183", "25/183", "37/183", "13/61", "13/61"
    ]
    assert cert["theorem3_channel_353"]["sylvester_minors_YZ"] == [
        "86", "1996", "16088", "76368", "126432"
    ]
    assert cert["theorem3_channel_353"]["farkas_24H18_value"] == "-11/183"
    assert cert["theorem3_channel_353"]["marginal_E2_exact_match"] is True
    assert cert["theorem3_channel_353"]["marginal_E1_PT_exact_match"] is True
    assert cert["theorem3_channel_353"]["marginals_maximally_mixed"] is True
    assert cert["theorem4_nogo_343"]["polynomial_minor_identity_verified"] is True
    assert cert["theorem4_nogo_343"]["tiles_upb_W0_dim"] == 3
    assert cert["theorem4_nogo_343"]["tiles_upb_W0_symmetric"] is True
    assert cert["theorem5_lifting"]["componentwise_minimal_triple"] == [3, 5, 3]


def test_layer2_85dps_stinespring_and_intervals():
    cert = hpc.run_hp_certification()
    st = cert["stinespring_channel_353"]
    assert st["dims"] == [3, 5, 3]
    assert float(st["isometry_V_error"]) < 1e-80
    assert float(st["isometry_KD_error"]) < 1e-80
    assert float(st["purification_error"]) < 1e-78
    assert float(st["max_channel_identity_error_D_Phi_minus_T_Phic"]) < 1e-77

    sp = cert["spectral_and_capacity_enclosures"]
    q_lo = float(sp["quantum_capacity_Q_bits_interval"][0])
    q_hi = float(sp["quantum_capacity_Q_bits_interval"][1])
    assert 0.715234 < q_lo <= q_hi < 0.715236
    g_lo = float(sp["universal_degradability_gap_interval"][0])
    g_hi = float(sp["universal_degradability_gap_interval"][1])
    assert 0.003313 < g_lo <= g_hi < 0.003314
    assert float(sp["ccnr_realignment_norm_rho_p"]) > 1.16


def test_theorem4_generic_pentagon_upb_symmetric():
    """Independently verify that generic non-Tiles 3x3 pentagon UPBs also have
    dim(W_0) = 3 and SWAP_{E1, E2}|_{W_0} = +I."""
    import numpy as np

    def pent(th, ph):
        a0 = np.array([1, 0, 0], dtype=complex)
        a1 = np.array([0, 1, 0], dtype=complex)
        a2 = np.array([np.cos(th), 0, np.sin(th)], dtype=complex)
        a4 = np.array([0, np.cos(ph), np.sin(ph)], dtype=complex)
        a3 = np.cross(a2.conj(), a4.conj())
        a3 /= np.linalg.norm(a3)
        return [a0, a1, a2, a3, a4]

    S_swap = np.eye(27, dtype=complex).reshape(3, 3, 3, 3, 3, 3).transpose(0, 2, 1, 3, 4, 5).reshape(27, 27)
    for (th1, ph1, th2, ph2) in [(0.7, 0.9, 0.8, 1.1), (0.4, 1.2, 0.6, 0.5), (1.1, 0.3, 1.0, 1.3)]:
        A = pent(th1, ph1)
        Bp = pent(th2, ph2)
        B = [Bp[(2 * i) % 5] for i in range(5)]
        I3 = np.eye(3, dtype=complex)
        rows = []
        for i in range(5):
            for k in range(3):
                rows.append(np.kron(np.kron(A[i], B[i]), I3[k]).conj())
                rows.append(np.kron(np.kron(A[i], I3[k]), B[i]).conj())
        _, s, vh = np.linalg.svd(np.array(rows), full_matrices=True)
        assert np.sum(s < 1e-10) + max(0, 27 - len(s)) == 3
        W0 = vh[24:, :].conj().T
        eigs_sw = np.linalg.eigvalsh(0.5 * (W0.conj().T @ S_swap @ W0 + (W0.conj().T @ S_swap @ W0).conj().T))
        assert np.max(np.abs(eigs_sw - 1.0)) < 1e-12


def test_certificates_exist_and_valid_json():
    for fname in ["exact_rational_certificate.json", "hp_cert_85dps.json"]:
        p = os.path.join(ROOT, "certificates", fname)
        assert os.path.isfile(p), f"Missing {p}"
        with open(p, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        assert "layer" in data
