# Transpose Degradability Strictly Beyond Degradability

[![CI Verification](https://github.com/lluiseriksson/transpose-degradability-separation/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/transpose-degradability-separation/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Machine-verified companion repository for the monograph:

> **Transpose Degradability Strictly Beyond Degradability: Exact Weyl--Heisenberg Separation at $(3,5,3)$, the $(3,4,3)$ UPB No-Go Theorem, and Tripartite Marginal Geometry**  
> Lluis Eriksson (December 2026)

## Main Results

This repository certifies an unconditional affirmative resolution to **QIQCOP `op_7e7e4a25fef5c994`** (Brádler 2015; Singh & Datta, *npj Quantum Information* 2022) and establishes componentwise minimality and global dimension bounds for **QIQCOP `op_b315f0d0b6ddbdee`**:

1. **Theorem 1 (Tripartite Marginal Geometry & Dual Spectrahedra):** Equivalence between degradability / transpose degradability and membership of $\rho_{AE} = J(\Phi^c)/d_A$ in the compact convex spectrahedra $\mathcal{K}_{\mathrm{DEG}}(A;E)$ (2-extendable) and $\mathcal{K}_{\mathrm{TD}}(A;E)$ (partial-transpose extendable), with local-unitary and $A$-filtering invariance and closed-form dual support function $\mu_{\mathrm{DEG}}(H) = \frac{1}{2}\lambda_{\min}(H_{AE_1}\otimes I_{E_2} + I_{E_1}\otimes H_{AE_2})$.
2. **Theorem 2 (Weyl--Heisenberg Commutant Reduction & Analytic Witness Family):** Explicit $27\times 27$ permutation unitaries $P_{\mathrm{TD}}, P_{\mathrm{DEG}}$ reducing both spectrahedra to $9\times 9$ multiplicity blocks (with closed-form $9(G_{j,k})_{(j_1,k_1),(j_2,k_2)} = \omega^{j(k_2-k_1)+(j_1-j_2)(k-k_1-k_2)}$). On the 5-Pauli support $S = \{(0,0),(0,1),(0,2),(1,0),(2,1)\} \subset \mathbb{Z}_3^2$, the witness family $H_{c_1} = -\frac{c_1}{1+4c_1}P_{0,0} + c_1 P_{0,1} + \sum_{k\notin S} P_k$ satisfies $M_{\mathrm{DEG}}(H_{c_1}) \succeq 0$ for every $c_1 > 0$ via a self-contained $\mathrm{SWAP}$-block Schur-complement proof (and exact rational $LDL^\dagger$ pivots), yielding the universal degradability envelope $\sum_{k\notin S} p_k \ge \frac{1}{4}\max\{0, \sqrt{p_{0,0}} - \sqrt{p_{0,1}}\}^2$ for all degradable channels with $d_A = d_E = 3$.
3. **Theorem 3 (Exact Rational $(3,5,3)$ Separation & Exact Quantum Capacity):** For $p = (\frac{43}{183}, \frac{25}{183}, \frac{37}{183}, \frac{13}{61}, \frac{13}{61})$ on $S$, the support-minimal $(3,5,3)$ channel $\Phi_p : M_3(\mathbb{C}) \to M_5(\mathbb{C})$ is certified transpose-degradable by an explicit two-digit integer $5\times 5$ matrix $Y_{\mathbb{Z}} = 366\,Y \in M_5(\mathbb{Z}[i\sqrt{3}])$ with Sylvester leading principal minors $(86, 1996, 16088, 76368, 126432) > 0$ (yielding an explicit CPTP transpose-degrading channel $\mathcal{D}_p$ of Kraus rank 15), strictly non-degradable via $\operatorname{Tr}(24 H_{1/8}\rho_p) = -11/183 < 0$ (with $\|\cdot\|_1$-radius $11/2379$, optimal $H_{c_1^*}$ radius $\approx 0.006256$, and four explicit sparse perturbations $\Delta Y^{(m)}$ certifying open-ball persistence in $\Delta(S)$), and has exact single-letter quantum capacity $Q(\Phi_p) = Q^{(1)}(\Phi_p) = H(p) - \log_2 3 = 0.715234950699034684\ldots$ bits.
4. **Theorem 4 (Exact $(3,4,3)$ UPB No-Go Theorem):** Every support-minimal $(3,4,3)$ transpose-degradable channel is automatically ordinarily degradable, via the Chen--Đoković (2011) / Skowronek (2011) classification of rank-4 PPT-entangled two-qutrit states and a Hodge-duality antisymmetric vanishing lemma on $\mathbb{C}^3_A \otimes \Lambda^2(\mathbb{C}^3)$ driven by $s^2 t^2(r_{11}r_{22}-r_{12}^2) = -r_{11}r_{22}(s^2+t^2+1) < 0$.
5. **Theorem 5 (Componentwise Minimality, Global Lower Bounds & Lifting):** $(3,5,3)$ is unconditionally componentwise minimal in $\mathbb{N}^3$, attains the global lower bounds $d_B \ge 5$ and $d_A + d_B + d_E \ge 11$ over all finite-dimensional strictly transpose-degradable channels, and lifts via four witness-preserving rules to every $(d_A, d_B, d_E)$ with $d_A, d_E \ge 3$ and $\max\{d_A, d_E\} + 2 \le d_B \le d_A d_E$ (including $(d, d+2, d)$ for all $d \ge 3$).

## Four-Layer Verification Architecture

| Layer | Command / Path | Scope | Verified Status |
|---|---|---|---|
| **Layer 1 (Zero-Float AST)** | `python3 src/ast_audit.py src/verify_zero_float.py` | Zero float literals/calls/imports | `AST=(0,0,0)` |
| **Layer 1 (Exact $\mathbb{Q}(i\sqrt{3})$)** | `python3 -O src/verify_zero_float.py` | $27\times 27$ $P_{\mathrm{TD}}, P_{\mathrm{DEG}}$, $12\times c_1$ $LDL^\dagger$, $Y_{\mathbb{Z}}$, marginals, Tiles $\mathcal{W}_0$, lifting | PASS (0 error) |
| **Layer 2 (85-dps Interval + Stinespring)** | `python3 src/hp_certify.py` | Explicit $V_p, K_{\mathcal{D}}$, $\|\mathcal{D}_p\circ\Phi_p - \mathsf{T}_E\circ\Phi_p^c\|_F < 2.5\times 10^{-86}$, $Q(\Phi_p)$, CCNR | PASS (85-dps) |
| **Layer 2 (Test Suite)** | `pytest -W error -v tests/test_suite.py` | Full certificate & generic pentagon UPB checks | 5/5 PASS |
| **Layer 3 (Lean 4.36.0 pure-`Init`)** | `cd lean && lake build --wfail && lake env lean AuditAxioms.lean` | 27 theorems, zero Mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice` | `{propext, Quot.sound}` |
| **Layer 4 (Monograph)** | `paper/main.tex`, `paper/main.pdf` | Self-contained 5-theorem manuscript (`pdflatex`, 0 warnings / 0 overfulls) | PASS |

## Quick Reproduction

```bash
# Layer 1: Zero-float exact rational verification (Python stdlib only)
python3 src/ast_audit.py src/verify_zero_float.py
python3 -O src/verify_zero_float.py

# Layer 2: 85-digit interval arithmetic + Stinespring channel audit + pytest
pip install -r requirements.txt
python3 src/hp_certify.py
pytest -W error -v tests/test_suite.py

# Layer 3: Pure-Init Lean 4.36.0 formalization (requires elan / Lean v4.36.0)
cd lean
lake build --wfail
lake env lean AuditAxioms.lean
```

## Repository Layout

- `src/ast_audit.py` — Zero-float AST static analyzer.
- `src/verify_zero_float.py` — Exact $\mathbb{Q}(i\sqrt{3})$ verifier producing `certificates/exact_rational_certificate.json`.
- `src/hp_certify.py` — 85-dps `mpmath.iv` interval & Stinespring verifier producing `certificates/hp_cert_85dps.json`.
- `tests/test_suite.py` — Strict `pytest -W error` suite including generic non-Tiles $3\times 3$ pentagon UPBs.
- `lean/` — Pure-`Init` Lean 4.36.0 project (`Q3.lean`, `Theorem2_Witness.lean`, `Theorem3_Channel.lean`, `Theorem4_NoGo343.lean`, `AuditAxioms.lean`).
- `certificates/` — Machine-generated Layer 1, Layer 2, and Layer 3 audit certificates.
- `paper/` — LaTeX source (`main.tex`) and compiled PDF (`main.pdf`).
- `.github/workflows/ci.yml` — End-to-end GitHub Actions CI running Layers 1, 2, and 3 (real `lake build --wfail`).

## License

MIT License. Copyright (c) 2026 Lluis Eriksson.
