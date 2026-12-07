# Exact Covariant Quantum Error-Correction and Approximate Knill–Laflamme Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

This repository accompanies the manuscript *Exact Covariant Quantum Error-Correction and Approximate Knill–Laflamme Geometry* and provides a standalone zero-Mathlib Lean 4.36.0 formalization (`26/26` substantive axiom-audited theorems, zero `sorry`, `-DwarningAsError=true`) together with an AST-audited zero-float SymPy symbolic verification suite (`6/6` pytest suites).

## Main Results

1. **Theorem 2.1 (Exact Non-Asymptotic Eastin–Knill Law & Catalan-Orbit Phase Diagram):**
   - Universal weighted-Jensen floors $1 - F_{e,\mathrm{ext}}^* \ge \frac{1 - \sqrt{1 - \eta^2}}{2}$ and (via unitary dilation of $H_i = I_i - 2A_i$ on $\ket{\pm_L}$) the sharp matching worst-case floor $1 - F_{\mathrm{wc}}^* \ge \frac{1 - \sqrt{1 - \eta^2}}{2}$ for all $K \ge 2$, arbitrary local dimensions $d_i \ge 2$, and arbitrary erasure weights $p_i > 0$.
   - Half-filled Dicke exact saturation of BOTH $1 - F_e^*$ and $1 - F_{\mathrm{wc}}^*$ for all $m \ge 2$; untwisted $m = 1$ Dicke infidelity plateau $(5 - 2\sqrt{2})/8$; purely real $\pm 1$ **Catalan-orbit code** exact saturation of both $1 - F_e^*$ and $1 - F_{\mathrm{wc}}^*$ for all odd $n = 2k + 1 \ge 5$ ($C_k \ge 2$); exact $n = 3, m = 1$ Catalan obstruction ($C_1 = 1 < 2$) with balanced global optimum $F_e^* = \frac{2+\sqrt{3}}{4}$.
2. **Theorem 3.1 (Exact Finite-$K$ Barnum–Knill Petz Near-Optimality Law):**
   - $F_e(\mathcal{R}_P \circ \mathcal{E}) \ge (F_e^*)^2 + \frac{(1 - F_e^*)^2}{K^2 - 1}$ for every unital or non-unital CPTP channel on $\mathbb{C}^K$, saturated identically by $K$-dimensional depolarizing channels (and sharpened to denominator $K - 1$ for dephasing channels).
3. **Theorem 4.1 (Exact All-$\gamma$ Recovery Geometry & $\frac{7}{5}$ Petz Separation on the $4$-Qubit LNCY Code):**
   - Exact block-diagonal Petz characterization with small-$\gamma$ expansion $1 - F_e^{\mathrm{Petz}}(\gamma) = \frac{7}{4}\gamma^2 + (1 - \frac{1}{\sqrt{2}})\gamma^3 + O(\gamma^4)$ vs. explicit $11$-Kraus CPTP decoder $\mathcal{R}_{\mathrm{LNCY}}$ attaining $\frac{5}{4}\gamma^2 - \frac{1}{16}\gamma^4 + O(\gamma^5)$ and a uniform non-asymptotic $15$-block (spanning all $16$ Kraus dimensions) Bény–Oreshkov AM–GM + SOS dual upper bound proving $1 - F_e^*(\mathrm{LNCY}_\gamma) = \frac{5}{4}\gamma^2 + O(\gamma^3)$ and the exact asymptotic ratio $\frac{7}{5}$.
4. **Theorem 5.1 (Exact Nonlinear Minkowski $L^2$ Fidelity Law on $\mathbb{C}^K$):**
   - $(K\sqrt{F_e} - (K - 1))_+^2 \le F_{\mathrm{wc}} \le \frac{K F_e + 1}{K + 1}$, strictly tighter than $\varepsilon_{\mathrm{wc}} \le K\varepsilon_e$ and saturated at both endpoints for all $K \ge 2$.
5. **Theorem 6.1 (Catalytic No-Go & All-$(M,m)$ Reference-Frame-Assisted Exact QEC Saturation):**
   - Exact catalysis no-go ($\delta_{\mathrm{ref}} = 0$ gives zero gain) and exact saturation of $\delta_{\mathrm{ref}} = \Delta T_L / \Delta T_R = m/M$ at $F_e^* = 1$ for **every** integer $M \ge 2$ and **every** $1 \le m \le M$: via a $4M$-qubit Catalan-orbit reference code ($m = 1$), a $2M$-qubit Dicke-superposition reference code ($2 \le m \le M - 1$, $M \ge 3$), and the $4$-qubit constant-weight erasure code ($m = M$).

## Verification

```bash
# Lean 4.36.0 standalone build & axiom audit (26/26 theorems, zero sorry)
cd lean
lake build
lean -DwarningAsError=true CovariantQECGeometry.lean
lake env lean AuditAxioms.lean

# Zero-float exact SymPy & pytest suite
python scripts/verify_covariant_qec_geometry.py
pytest -v tests/test_covariant_qec_geometry.py
```

## Licenses

- Manuscript (`manuscript/main.tex`): **CC-BY-4.0**
- Code, Lean formalization, and verification scripts: **MIT** (see `LICENSE`)
