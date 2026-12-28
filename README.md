# Poonen–Stoll Canonical Wu-Deficiency `#A = 2 * k^2` Dichotomy & Mumford–Moonen–Zarhin Non-Weil Exceptional `(2,2)`-Hodge Representation (`X` vs. `X^2`)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Palomar `v0.4` (`module` headers, stock **Lean `v4.36.0`** + **Mathlib `v4.36.0`** rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `0 sorry`, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.ofReduceNat`, standard axioms `[propext, Classical.choice, Quot.sound]` only, verified with `leanchecker --fresh`) formalization of:
1. **Poonen–Stoll (1999) Canonical Wu-Deficiency Dichotomy (`T01`–`T06`)** for finite abelian groups carrying non-degenerate antisymmetric pairings into `AddCircle (1 : ℚ)`; and
2. **Mumford–Moonen–Zarhin (1999) $\mathfrak{sl}_2^3$ Abelian Fourfold $X$ (`70D`) vs. Square $X^2$ (`1,820D`) Non-Weil Exceptional $(2,2)$-Hodge Representation (`T07`–`T12`)** (`12` public theorems in `namespace W25B.PoonenStollMumford`).

## Formalized Results (`12 / 12` Theorems)

### Part I — Poonen–Stoll (1999) Canonical Wu-Deficiency Dichotomy (`T01`–`T06`)
1. `diagonal_addMonoidHom_and_two_torsion`: For any bi-additive antisymmetric pairing `e : A →+ A →+ AddCircle (1 : ℚ)`, the diagonal map `x ↦ e x x` is an `AddMonoidHom` taking `2`-torsion values (`∀ x, 2 • e x x = 0`).
2. `wu_element_exists_unique`: Pontryagin dual cardinality equality `Nat.card (A →+ AddCircle (1 : ℚ)) = Nat.card A` yields a unique canonical Wu element `c : A` satisfying `∀ x, e x x = e x c`, with `2 • c = 0` and `e c c ∈ {0, [1/2]}`.
3. `poonen_stoll_wu_deficiency_dichotomy`: Flagship Poonen–Stoll dichotomy:
   `((∃ k : ℕ, Nat.card A = k ^ 2) ↔ e c c = 0) ∧ ((∃ k : ℕ, Nat.card A = 2 * k ^ 2) ↔ e c c = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)))`.
4. `witness_nonalternating_yet_square_order_zmod2_sq`: Explicit counterexample on `ZMod 2 × ZMod 2` (`#A = 4 = 2^2`) to the naive converse `#A = k^2 ⇒ alternating` (nonzero Wu element `c = (1, 1) ≠ 0`, `e (1, 0) (1, 0) = [1/2] ≠ 0`, yet `e c c = 0` and `#A = 2^2`).
5. `witness_deficiency_nonsquare_zmod2_cubed_order_eight`: Explicit odd-deficiency witness on `ZMod 2 × ZMod 2 × ZMod 2` (`#A = 8 = 2 * 2^2`, `c = (1, 1, 1)`, `e c c = [1/2]`, and `¬ ∃ k, #A = k^2`).
6. `isogeny_style_pairing_quotient_squareness_invariance`: Iso-cardinality kernel/cokernel invariance (`Nat.card φ.ker = Nat.card (A' ⧸ φ.range) → Nat.card A = Nat.card A'`), preserving both `#A = k^2` and `#A = 2 * k^2` parity classes.

### Part II — Mumford–Moonen–Zarhin (1999) $\mathfrak{sl}_2^3$ Fourfold $X$ vs. $X^2$ Non-Weil Exceptional $(2,2)$-Hodge Classes (`T07`–`T12`)
7. `mumford_sl2_cubed_lie_relations_on_V8`: Exact $\mathfrak{sl}_2^3$ commutation relations `[H_i, E_i] = 2 E_i`, `[H_i, F_i] = -2 F_i`, `[E_i, F_i] = H_i` and cross-factor commutativity on $V_8 = \mathbb{Q}^8$.
8. `mumford_endomorphism_triviality_no_cm_no_qm`: $\operatorname{End}_{\mathfrak{sl}_2^3}(V_8) = \mathbb{Q} \cdot I_8$, certifying simplicity of $X$ with zero CM and zero QM Weil structure.
9. `mumford_single_fourfold_no_exceptional_hodge_class`: On the single fourfold $X$ (`70D` exterior space $\bigwedge^4 V_8$), `mumfordInvDim 1 = 1` and the $\mathfrak{sl}_2^3$ Lie-derivation kernel is $1$-dimensional, spanned uniquely by $\omega \wedge \omega$ (`0` exceptional $(2,2)$-classes on $X$).
10. `mumford_product_fourfold_sym2_ns_rank_six`: On $X^2$ (`1,820D` exterior space $\bigwedge^4(V_8 \oplus V_8)$), the `6` divisor-cup 4-forms in $\operatorname{Sym}^2 \operatorname{NS}(X^2)$ are $\mathfrak{sl}_2^3$-invariant with nonsingular $6 \times 6$ Gram determinant `573,308,928 > 0`, hence linearly independent of rank `6`.
11. `mumford_product_fourfold_two_explicit_nonweil_exceptional_classes`: Flagship Moonen–Zarhin–Mumford Hodge theorem: `mumfordInvDim 2 = 8` and the two explicit integer 4-forms `eExc1 = C₂ - C₁` and `eExc2 = C₂ + C₁ - 2 C₀` are $\mathfrak{sl}_2^3$-Lie-invariant, orthogonal to all `6` generators of $\operatorname{Sym}^2 \operatorname{NS}(X^2)$, have positive-definite $2 \times 2$ Gram matrix `diag(288, 864)` (`det = 248,832 > 0`), extend `sym2NSBasis16` to an `8`-element linearly independent invariant basis, and span a `2`-dimensional non-divisor, non-CM, non-QM exceptional $(2,2)$-Hodge space disjoint from $\operatorname{Sym}^2 \operatorname{NS}(X^2)$.
12. `k25_mutant_single_fourfold_or_broken_weight_rejected`: Sharpness & negative controls proving that dropping one $\mathfrak{sl}_2$ factor collapses simplicity ($\dim \operatorname{End}_{\mathfrak{sl}_2^2}(V_8) > 1$), no nonzero $\mathfrak{sl}_2^3$-invariant 4-form on $X$ is orthogonal to $\omega \wedge \omega$, and flipping the relative Casimir sign (`C₂ + C₁`) breaks orthogonality to $\operatorname{Sym}^2 \operatorname{NS}(X^2)$.

## Build & Fresh Kernel Verification

```bash
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
lake env leanchecker --fresh Audit
```
