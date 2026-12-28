/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Palomar v0.4 Solution (`module` header, stock Mathlib v4.36.0
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero incomplete proofs, zero `native_decide`,
zero `Lean.ofReduceBool`, zero `Lean.ofReduceNat`):

Complete proofs of all 12 theorems in `W25B.PoonenStollMumford`:
- Part I  (`T01`-`T06`): Poonen-Stoll (1999) Canonical Wu-Deficiency `#A = k^2` vs
  `#A = 2 * k^2` Dichotomy via Pontryagin dual character extension into `AddCircle (1 : ℚ)`,
  maximal-isotropic self-orthogonality, Wu-kernel / cyclic-radical reduction, `(Z/2Z)^2`
  non-alternating square-order counterexample, `(Z/2Z)^3` deficiency witness, and
  Cassels-Tate isogeny-style cardinality invariance.
- Part II (`T07`-`T12`): Mumford-Moonen-Zarhin (1999) `sl_2^3` Abelian Fourfold `X` (`70D`)
  vs. Product Fourfold `X^2` (`1,820D`) Non-Weil Exceptional `(2,2)`-Hodge Representation
  (`End_{sl_2^3}(V_8) ≅ ℚ`, `1D` invariant line `ℚ · (ω ∧ ω)` on `X`, `6D` divisor-cup
  subspace `Sym² NS(X²)`, and `2D` orthogonal Casimir exceptional `(2,2)`-Hodge classes
  `eExc1, eExc2` on `X²`, plus negative mutant & sharpness controls).
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

universe u

namespace W25B.PoonenStollMumford

-- ============================================================================
-- Part I Definitions: Explicit `ZMod 2` Diagonal Pairings into `AddCircle (1 : ℚ)`
-- ============================================================================

/-- Canonical `2`-torsion character `ZMod 2 →+ AddCircle (1 : ℚ)` sending `a ↦ [(a.val : ℚ) / 2]`. -/
def zmod2HalfHom : ZMod 2 →+ AddCircle (1 : ℚ) where
  toFun a := (((a.val : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ))
  map_zero' := by simp
  map_add' a b := by
    change QuotientAddGroup.mk (((a + b).val : ℚ) / 2) =
      QuotientAddGroup.mk ((a.val : ℚ) / 2 + (b.val : ℚ) / 2)
    rw [ZMod.val_add, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    let q : ℕ := (a.val + b.val) / 2
    let r : ℕ := (a.val + b.val) % 2
    have hdiv : 2 * q + r = a.val + b.val := Nat.div_add_mod (a.val + b.val) 2
    have hrat : (r : ℚ) = (a.val : ℚ) + (b.val : ℚ) - 2 * (q : ℚ) := by
      have hcast : (2 : ℚ) * (q : ℚ) + (r : ℚ) = (a.val : ℚ) + (b.val : ℚ) := by
        exact_mod_cast hdiv
      linarith
    refine ⟨(q : ℤ), ?_⟩
    rw [zsmul_eq_mul, mul_one]
    change ((q : ℤ) : ℚ) = -((r : ℚ) / 2) + ((a.val : ℚ) / 2 + (b.val : ℚ) / 2)
    rw [hrat]
    push_cast
    ring

/-- Diagonal antisymmetric pairing on `ZMod 2 × ZMod 2`:
`e (x₁, x₂) (y₁, y₂) = [(x₁.val * y₁.val + x₂.val * y₂.val) / 2]` in `AddCircle (1 : ℚ)`. -/
def diagPairing2 : (ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2) →+ AddCircle (1 : ℚ) where
  toFun x :=
    { toFun := fun y => zmod2HalfHom (x.1 * y.1) + zmod2HalfHom (x.2 * y.2)
    , map_zero' := by simp
    , map_add' := fun y z => by
        simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]
        exact add_add_add_comm _ _ _ _ }
  map_zero' := by ext y; simp
  map_add' x₁ x₂ := by
    ext y
    change zmod2HalfHom ((x₁.1 + x₂.1) * y.1) + zmod2HalfHom ((x₁.2 + x₂.2) * y.2) =
      (zmod2HalfHom (x₁.1 * y.1) + zmod2HalfHom (x₁.2 * y.2)) +
      (zmod2HalfHom (x₂.1 * y.1) + zmod2HalfHom (x₂.2 * y.2))
    simp only [add_mul, map_add]
    exact add_add_add_comm _ _ _ _

/-- Diagonal antisymmetric pairing on `ZMod 2 × ZMod 2 × ZMod 2` (`#A = 8 = 2 * 2^2`). -/
def diagPairing3 :
    (ZMod 2 × ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2 × ZMod 2) →+ AddCircle (1 : ℚ) where
  toFun x :=
    { toFun := fun y =>
        zmod2HalfHom (x.1 * y.1) + zmod2HalfHom (x.2.1 * y.2.1) + zmod2HalfHom (x.2.2 * y.2.2)
    , map_zero' := by simp
    , map_add' := fun y z => by
        change zmod2HalfHom (x.1 * (y.1 + z.1)) +
            zmod2HalfHom (x.2.1 * (y.2.1 + z.2.1)) +
            zmod2HalfHom (x.2.2 * (y.2.2 + z.2.2)) =
          (zmod2HalfHom (x.1 * y.1) + zmod2HalfHom (x.2.1 * y.2.1) + zmod2HalfHom (x.2.2 * y.2.2)) +
          (zmod2HalfHom (x.1 * z.1) + zmod2HalfHom (x.2.1 * z.2.1) + zmod2HalfHom (x.2.2 * z.2.2))
        simp only [mul_add, map_add]
        rw [add_add_add_comm (zmod2HalfHom (x.1 * y.1)) (zmod2HalfHom (x.1 * z.1))
          (zmod2HalfHom (x.2.1 * y.2.1)) (zmod2HalfHom (x.2.1 * z.2.1))]
        exact add_add_add_comm _ _ _ _ }
  map_zero' := by ext y; simp
  map_add' x₁ x₂ := by
    ext y
    change zmod2HalfHom ((x₁.1 + x₂.1) * y.1) +
        zmod2HalfHom ((x₁.2.1 + x₂.2.1) * y.2.1) +
        zmod2HalfHom ((x₁.2.2 + x₂.2.2) * y.2.2) =
      (zmod2HalfHom (x₁.1 * y.1) + zmod2HalfHom (x₁.2.1 * y.2.1) + zmod2HalfHom (x₁.2.2 * y.2.2)) +
      (zmod2HalfHom (x₂.1 * y.1) + zmod2HalfHom (x₂.2.1 * y.2.1) + zmod2HalfHom (x₂.2.2 * y.2.2))
    simp only [add_mul, map_add]
    rw [add_add_add_comm (zmod2HalfHom (x₁.1 * y.1)) (zmod2HalfHom (x₂.1 * y.1))
      (zmod2HalfHom (x₁.2.1 * y.2.1)) (zmod2HalfHom (x₂.2.1 * y.2.1))]
    exact add_add_add_comm _ _ _ _

-- ============================================================================
-- Part II Definitions: Mumford-Moonen-Zarhin `sl_2^3` Spin Action & `Wedge^4`
-- ============================================================================

/-- Most-significant spin bit `b₀ ∈ Bool` of `b ∈ Fin 8` (`false` = `+1`, `true` = `-1`). -/
def bit0 (b : Fin 8) : Bool := decide (4 ≤ b.val)

/-- Middle spin bit `b₁ ∈ Bool` of `b ∈ Fin 8` (`false` = `+1`, `true` = `-1`). -/
def bit1 (b : Fin 8) : Bool := decide (2 ≤ b.val % 4)

/-- Least-significant spin bit `b₂ ∈ Bool` of `b ∈ Fin 8` (`false` = `+1`, `true` = `-1`). -/
def bit2 (b : Fin 8) : Bool := decide (b.val % 2 = 1)

/-- Assemble a spin triple `(b₀, b₁, b₂) ∈ Bool³` into `Fin 8`. -/
def ofBits (b₀ b₁ b₂ : Bool) : Fin 8 :=
  ⟨(if b₀ then 4 else 0) + (if b₁ then 2 else 0) + (if b₂ then 1 else 0), by
    cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩

/-- `i`-th spin bit (`i ∈ Fin 3`) of `b ∈ Fin 8` (`false` = weight `+1`, `true` = weight `-1`). -/
def spinBit (i : Fin 3) (b : Fin 8) : Bool :=
  match i.val with
  | 0 => bit0 b
  | 1 => bit1 b
  | _ => bit2 b

/-- Flip the `i`-th spin bit of `b ∈ Fin 8`. -/
def flipBit (i : Fin 3) (b : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => ofBits (!bit0 b) (bit1 b) (bit2 b)
  | 1 => ofBits (bit0 b) (!bit1 b) (bit2 b)
  | _ => ofBits (bit0 b) (bit1 b) (!bit2 b)

/-- Diagonal Cartan weight operator `H_i` (`i ∈ Fin 3`) on `V_8 = ℚ^8`. -/
def sl2H (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  fun r c => if r = c then (if spinBit i c then (-1 : ℚ) else (1 : ℚ)) else 0

/-- Raising operator `E_i` (`i ∈ Fin 3`, flipping `true (-1) ↦ false (+1)`) on `V_8 = ℚ^8`. -/
def sl2E (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  fun r c => if spinBit i c = true ∧ r = flipBit i c then (1 : ℚ) else 0

/-- Lowering operator `F_i` (`i ∈ Fin 3`, flipping `false (+1) ↦ true (-1)`) on `V_8 = ℚ^8`. -/
def sl2F (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  fun r c => if spinBit i c = false ∧ r = flipBit i c then (1 : ℚ) else 0

/-- Direct-sum factor index (`false` = first copy `0..7`, `true` = second copy `8..15`) on `V_8 ⊕ V_8`. -/
def copyIdx (x : Fin 16) : Bool := decide (8 ≤ x.val)

/-- Spin index `Fin 8` within a factor of `V_8 ⊕ V_8`. -/
def localSpin (x : Fin 16) : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩

/-- Diagonal action of `H_i` on `V_{16} = V_8 ⊕ V_8`. -/
def sl2H16 (i : Fin 3) : Matrix (Fin 16) (Fin 16) ℚ :=
  fun r c => if copyIdx r = copyIdx c then sl2H i (localSpin r) (localSpin c) else 0

/-- Diagonal action of `E_i` on `V_{16} = V_8 ⊕ V_8`. -/
def sl2E16 (i : Fin 3) : Matrix (Fin 16) (Fin 16) ℚ :=
  fun r c => if copyIdx r = copyIdx c then sl2E i (localSpin r) (localSpin c) else 0

/-- Diagonal action of `F_i` on `V_{16} = V_8 ⊕ V_8`. -/
def sl2F16 (i : Fin 3) : Matrix (Fin 16) (Fin 16) ℚ :=
  fun r c => if copyIdx r = copyIdx c then sl2F i (localSpin r) (localSpin c) else 0

/-- Basis index of `⋀⁴ (ℚ^n)`: strictly increasing 4-tuples `0 ≤ i₀ < i₁ < i₂ < i₃ < n`
(`70` basis elements for `n = 8`, `1,820` basis elements for `n = 16`). -/
structure Quad (n : ℕ) : Type where
  i₀ : Fin n
  i₁ : Fin n
  i₂ : Fin n
  i₃ : Fin n
  h₀₁ : i₀ < i₁
  h₁₂ : i₁ < i₂
  h₂₃ : i₂ < i₃
  deriving DecidableEq

/-- Exterior 4-form space `⋀⁴ (ℚ^n)` represented in the canonical `Quad n` basis. -/
abbrev Wedge4 (n : ℕ) : Type := Quad n → ℚ

/-- Sum a function `f : Quad n → M` over all `binom(n, 4)` basis 4-tuples `0 ≤ i₀ < i₁ < i₂ < i₃ < n`. -/
def sumQuads {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Quad n → M) : M :=
  ∑ i₀ : Fin n,
    ∑ i₁ : Fin n,
      if h₀₁ : i₀ < i₁ then
        ∑ i₂ : Fin n,
          if h₁₂ : i₁ < i₂ then
            ∑ i₃ : Fin n,
              if h₂₃ : i₂ < i₃ then
                f ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃⟩
              else 0
          else 0
      else 0

/-- Basis cardinality `binom(n, 4)` of `Quad n` (`70` for `n = 8`, `1,820` for `n = 16`). -/
def quadCount (n : ℕ) : ℕ :=
  sumQuads (n := n) (fun _ => 1)

/-- Compare-and-swap helper tracking odd/even permutation parity. -/
def sort2 {n : ℕ} (a b : Fin n) (odd : Bool) : Fin n × Fin n × Bool :=
  if b < a then (b, a, !odd) else (a, b, odd)

/-- Antisymmetric extension of `α : Quad n → ℚ` to arbitrary 4-tuples `(a, b, c, d) ∈ (Fin n)⁴`
via the 5-comparator sorting network `(0,1), (2,3), (0,2), (1,3), (1,2)`. -/
def evalAlt4 {n : ℕ} (α : Wedge4 n) (a b c d : Fin n) : ℚ :=
  let (x₀, x₁, p₁) := sort2 a b false
  let (x₂, x₃, p₂) := sort2 c d p₁
  let (y₀, u₂, p₃) := sort2 x₀ x₂ p₂
  let (u₁, y₃, p₄) := sort2 x₁ x₃ p₃
  let (y₁, y₂, p₅) := sort2 u₁ u₂ p₄
  if h₀₁ : y₀ < y₁ then
    if h₁₂ : y₁ < y₂ then
      if h₂₃ : y₂ < y₃ then
        let val := α ⟨y₀, y₁, y₂, y₃, h₀₁, h₁₂, h₂₃⟩
        if p₅ then -val else val
      else 0
    else 0
  else 0

/-- Induced Lie derivation `D_A : ⋀⁴(ℚ^n) → ⋀⁴(ℚ^n)` of a linear operator `A : M_n(ℚ)`. -/
def derivWedge4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (α : Wedge4 n) (q : Quad n) : ℚ :=
  (∑ y : Fin n, A q.i₀ y * evalAlt4 α y q.i₁ q.i₂ q.i₃) +
  (∑ y : Fin n, A q.i₁ y * evalAlt4 α q.i₀ y q.i₂ q.i₃) +
  (∑ y : Fin n, A q.i₂ y * evalAlt4 α q.i₀ q.i₁ y q.i₃) +
  (∑ y : Fin n, A q.i₃ y * evalAlt4 α q.i₀ q.i₁ q.i₂ y)

/-- Standard Euclidean inner product on `⋀⁴(ℚ^n)` over all `binom(n, 4)` basis 4-vectors. -/
def dotWedge4 {n : ℕ} (α β : Wedge4 n) : ℚ :=
  sumQuads fun q => α q * β q

/-- Predicate asserting `α ∈ ⋀⁴(V_8)` is annihilated by all 9 generators of `sl_2^3`. -/
def IsSl2CubedInvariant8 (α : Wedge4 8) : Prop :=
  ∀ i : Fin 3,
    derivWedge4 (sl2H i) α = 0 ∧
    derivWedge4 (sl2E i) α = 0 ∧
    derivWedge4 (sl2F i) α = 0

/-- Predicate asserting `α ∈ ⋀⁴(V_8 ⊕ V_8)` is annihilated by all 9 generators of `sl_2^3`. -/
def IsSl2CubedInvariant16 (α : Wedge4 16) : Prop :=
  ∀ i : Fin 3,
    derivWedge4 (sl2H16 i) α = 0 ∧
    derivWedge4 (sl2E16 i) α = 0 ∧
    derivWedge4 (sl2F16 i) α = 0

/-- Weight `(w₀, w₁, w₂) ∈ ℤ³` of a 4-subset `q ∈ Quad (8 * m)` under `(H₀, H₁, H₂)`. -/
def quadSpinWeight (m : ℕ) (q : Quad (8 * m)) : ℤ × ℤ × ℤ :=
  let spinOf (x : Fin (8 * m)) : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩
  let wBit (i : Fin 3) (x : Fin (8 * m)) : ℤ := if spinBit i (spinOf x) then -1 else 1
  ( wBit 0 q.i₀ + wBit 0 q.i₁ + wBit 0 q.i₂ + wBit 0 q.i₃
  , wBit 1 q.i₀ + wBit 1 q.i₁ + wBit 1 q.i₂ + wBit 1 q.i₃
  , wBit 2 q.i₀ + wBit 2 q.i₁ + wBit 2 q.i₂ + wBit 2 q.i₃ )

/-- Weyl character multiplicity formula for `dim (⋀⁴(V_8^{⊕ m}))^{sl_2^3}`:
`∑_{e ∈ {0,1}³} (-1)^{e₀+e₁+e₂} mult(2e₀, 2e₁, 2e₂)`. -/
def mumfordInvDim (m : ℕ) : ℤ :=
  let mult (w : ℤ × ℤ × ℤ) : ℤ :=
    sumQuads (n := 8 * m) fun q => if quadSpinWeight m q = w then (1 : ℤ) else 0
  mult (0, 0, 0) - mult (2, 0, 0) - mult (0, 2, 0) - mult (0, 0, 2) +
  mult (2, 2, 0) + mult (2, 0, 2) + mult (0, 2, 2) - mult (2, 2, 2)

/-- Elementary `sl_2`-invariant symplectic pairing `ε : Bool → Bool → ℤ` on `ℚ²`. -/
def sl2Eps (u v : Bool) : ℤ :=
  match u, v with
  | false, true => 1
  | true, false => -1
  | _, _ => 0

/-- Unique `sl_2^3`-invariant alternating 2-form `ω = ε₀ ⊗ ε₁ ⊗ ε₂` on `V_8`. -/
def omegaV8Z (u v : Fin 8) : ℤ :=
  sl2Eps (bit0 u) (bit0 v) * sl2Eps (bit1 u) (bit1 v) * sl2Eps (bit2 u) (bit2 v)

/-- Exterior product `ω₁ ∧ ω₂ ∈ ⋀⁴(ℚ^n)` of two alternating 2-forms. -/
def wedge22Q {n : ℕ} (ω₁ ω₂ : Fin n → Fin n → ℚ) (q : Quad n) : ℚ :=
  ω₁ q.i₀ q.i₁ * ω₂ q.i₂ q.i₃ - ω₁ q.i₀ q.i₂ * ω₂ q.i₁ q.i₃ +
  ω₁ q.i₀ q.i₃ * ω₂ q.i₁ q.i₂ + ω₁ q.i₁ q.i₂ * ω₂ q.i₀ q.i₃ -
  ω₁ q.i₁ q.i₃ * ω₂ q.i₀ q.i₂ + ω₁ q.i₂ q.i₃ * ω₂ q.i₀ q.i₁

/-- Canonical polarization square `ω ∧ ω ∈ ⋀⁴(V_8)` (`70D` single fourfold `X`). -/
def omegaWedgeOmega8 : Wedge4 8 :=
  let ωQ : Fin 8 → Fin 8 → ℚ := fun u v => (omegaV8Z u v : ℚ)
  wedge22Q ωQ ωQ

/-- First-factor pullback 2-form `ω₁₁ = π₁* ω` on `V_8 ⊕ V_8`. -/
def omega11Q (x y : Fin 16) : ℚ :=
  if copyIdx x = false ∧ copyIdx y = false then (omegaV8Z (localSpin x) (localSpin y) : ℚ) else 0

/-- Cross-factor Poincaré correspondence 2-form `ω₁₂` on `V_8 ⊕ V_8`. -/
def omega12Q (x y : Fin 16) : ℚ :=
  if copyIdx x = false ∧ copyIdx y = true then
    (omegaV8Z (localSpin x) (localSpin y) : ℚ)
  else if copyIdx x = true ∧ copyIdx y = false then
    (omegaV8Z (localSpin x) (localSpin y) : ℚ)
  else 0

/-- Second-factor pullback 2-form `ω₂₂ = π₂* ω` on `V_8 ⊕ V_8`. -/
def omega22Q (x y : Fin 16) : ℚ :=
  if copyIdx x = true ∧ copyIdx y = true then (omegaV8Z (localSpin x) (localSpin y) : ℚ) else 0

/-- The `6` divisor-cup 4-forms `{ω₁₁∧ω₁₁, ω₁₁∧ω₁₂, ω₁₁∧ω₂₂, ω₁₂∧ω₁₂, ω₁₂∧ω₂₂, ω₂₂∧ω₂₂}`
spanning `Sym² NS(X²) ⊆ ⋀⁴(V_8 ⊕ V_8)`. -/
def sym2NSBasis16 (m : Fin 6) : Wedge4 16 :=
  match m.val with
  | 0 => wedge22Q omega11Q omega11Q
  | 1 => wedge22Q omega11Q omega12Q
  | 2 => wedge22Q omega11Q omega22Q
  | 3 => wedge22Q omega12Q omega12Q
  | 4 => wedge22Q omega12Q omega22Q
  | _ => wedge22Q omega22Q omega22Q

/-- `6 × 6` Gram matrix of `Sym² NS(X²)` inside `⋀⁴(V_8 ⊕ V_8)`. -/
def sym2NSGram6 : Matrix (Fin 6) (Fin 6) ℚ :=
  fun a b => dotWedge4 (sym2NSBasis16 a) (sym2NSBasis16 b)

/-- Symmetric `sl_2`-invariant `Sym² ℚ² ⊗ Sym² ℚ²` contraction `Γ`. -/
def sl2Gamma (u₁ u₂ v₁ v₂ : Bool) : ℤ :=
  sl2Eps u₁ v₁ * sl2Eps u₂ v₂ + sl2Eps u₁ v₂ * sl2Eps u₂ v₁

/-- Factor-`(2,2)` bi-skew Casimir kernel `Φ_k` (`k ∈ Fin 3`) on `V_8^{(1)} × V_8^{(1)} × V_8^{(2)} × V_8^{(2)}`. -/
def casimirKernelZ (k : Fin 3) (x₀ x₁ x₂ x₃ : Fin 16) : ℤ :=
  if copyIdx x₀ = false ∧ copyIdx x₁ = false ∧ copyIdx x₂ = true ∧ copyIdx x₃ = true then
    let u₀ := localSpin x₀
    let u₁ := localSpin x₁
    let v₀ := localSpin x₂
    let v₁ := localSpin x₃
    match k.val with
    | 0 =>
      sl2Eps (bit0 u₀) (bit0 u₁) * sl2Eps (bit0 v₀) (bit0 v₁) *
      sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) *
      sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)
    | 1 =>
      sl2Eps (bit1 u₀) (bit1 u₁) * sl2Eps (bit1 v₀) (bit1 v₁) *
      sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) *
      sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)
    | _ =>
      sl2Eps (bit2 u₀) (bit2 u₁) * sl2Eps (bit2 v₀) (bit2 v₁) *
      sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) *
      sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁)
  else 0

/-- Integer `(2,2)`-shuffle lift of `casimirKernelZ k` into `⋀⁴(ℤ⁸ ⊕ ℤ⁸)`. -/
def casimirForm16Z (k : Fin 3) (q : Quad 16) : ℤ :=
  casimirKernelZ k q.i₀ q.i₁ q.i₂ q.i₃ -
  casimirKernelZ k q.i₀ q.i₂ q.i₁ q.i₃ +
  casimirKernelZ k q.i₀ q.i₃ q.i₁ q.i₂ +
  casimirKernelZ k q.i₁ q.i₂ q.i₀ q.i₃ -
  casimirKernelZ k q.i₁ q.i₃ q.i₀ q.i₂ +
  casimirKernelZ k q.i₂ q.i₃ q.i₀ q.i₁

/-- First explicit integer Moonen-Zarhin-Mumford exceptional `(2,2)`-Hodge 4-form `C₂ - C₁`. -/
def eExc1Z (q : Quad 16) : ℤ := casimirForm16Z 2 q - casimirForm16Z 1 q

/-- Second explicit integer Moonen-Zarhin-Mumford exceptional `(2,2)`-Hodge 4-form `C₂ + C₁ - 2 C₀`. -/
def eExc2Z (q : Quad 16) : ℤ := casimirForm16Z 2 q + casimirForm16Z 1 q - 2 * casimirForm16Z 0 q

/-- Rational coercion of `eExc1Z` into `⋀⁴(V_8 ⊕ V_8)`. -/
def eExc1 : Wedge4 16 := fun q => (eExc1Z q : ℚ)

/-- Rational coercion of `eExc2Z` into `⋀⁴(V_8 ⊕ V_8)`. -/
def eExc2 : Wedge4 16 := fun q => (eExc2Z q : ℚ)

/-- Complete `8`-element `sl_2^3`-invariant `(2,2)`-Hodge basis `[sym2_0 .. sym2_5, eExc1, eExc2]` on `X²`. -/
def fullMumfordBasis16 (idx : Fin 8) : Wedge4 16 :=
  if h : idx.val < 6 then
    sym2NSBasis16 ⟨idx.val, h⟩
  else if idx.val = 6 then
    eExc1
  else
    eExc2

-- ============================================================================
-- Private Engine I: Pontryagin Duality into `AddCircle (1 : ℚ)` & Alternating Squareness
-- ============================================================================

private abbrev QCircle : Type := AddCircle (1 : ℚ)

private structure AltPairing (A : Type u) [AddCommGroup A] : Type u where
  toFun : A →+ A →+ QCircle
  alternating : ∀ x : A, toFun x x = 0
  nondeg_left : ∀ x : A, (∀ y : A, toFun x y = 0) → x = 0

private lemma qcircle_mk_eq_iff (a b : ℚ) :
    (QuotientAddGroup.mk a : QCircle) = QuotientAddGroup.mk b ↔ ∃ z : ℤ, a - b = (z : ℚ) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    linarith

private lemma qcircle_mk_eq_zero_iff (a : ℚ) :
    (QuotientAddGroup.mk a : QCircle) = 0 ↔ ∃ z : ℤ, a = (z : ℚ) := by
  simpa [sub_zero] using qcircle_mk_eq_iff a 0

private lemma qcircle_nsmul_mk (n : ℕ) (a : ℚ) :
    n • (QuotientAddGroup.mk a : QCircle) = QuotientAddGroup.mk ((n : ℚ) * a) := by
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

private lemma qcircle_divisible (u : QCircle) (m : ℕ) (hm : 0 < m) :
    ∃ w : QCircle, m • w = u := by
  rcases Quotient.exists_rep u with ⟨q, rfl⟩
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  refine ⟨QuotientAddGroup.mk (q / (m : ℚ)), ?_⟩
  change m • (QuotientAddGroup.mk (q / (m : ℚ)) : QCircle) = QuotientAddGroup.mk q
  rw [qcircle_nsmul_mk, mul_div_cancel₀ q hm_ne]

private noncomputable def finEquivQCircleTorsion (m : ℕ) (hm : 0 < m) :
    Fin m ≃ {w : QCircle // m • w = 0} := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  let toTorsion : Fin m → {w : QCircle // m • w = 0} := fun i =>
    ⟨QuotientAddGroup.mk ((i.1 : ℚ) / (m : ℚ)), by
      rw [qcircle_nsmul_mk, mul_div_cancel₀ _ hm_ne, qcircle_mk_eq_zero_iff]
      exact ⟨(i.1 : ℤ), by push_cast; rfl⟩⟩
  refine Equiv.ofBijective toTorsion ⟨?_, ?_⟩
  · intro i j hij
    have hmk : (QuotientAddGroup.mk ((i.1 : ℚ) / (m : ℚ)) : QCircle) =
        QuotientAddGroup.mk ((j.1 : ℚ) / (m : ℚ)) := congrArg Subtype.val hij
    rcases (qcircle_mk_eq_iff _ _).mp hmk with ⟨z, hz⟩
    have hmul : (i.1 : ℚ) - (j.1 : ℚ) = (z : ℚ) * (m : ℚ) := by
      have h1 := congrArg (fun t : ℚ => t * (m : ℚ)) hz
      change ((i.1 : ℚ) / (m : ℚ) - (j.1 : ℚ) / (m : ℚ)) * (m : ℚ) = (z : ℚ) * (m : ℚ) at h1
      rw [sub_mul, div_mul_cancel₀ _ hm_ne, div_mul_cancel₀ _ hm_ne] at h1
      exact h1
    have hint : (i.1 : ℤ) - (j.1 : ℤ) = z * (m : ℤ) := by exact_mod_cast hmul
    have hi_lt : (i.1 : ℤ) < (m : ℤ) := by exact_mod_cast i.2
    have hj_lt : (j.1 : ℤ) < (m : ℤ) := by exact_mod_cast j.2
    have hi_ge : (0 : ℤ) ≤ (i.1 : ℤ) := Nat.cast_nonneg i.1
    have hj_ge : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg j.1
    have hz0 : z = 0 := by
      by_contra hzne
      rcases lt_or_gt_of_ne hzne with hzlt | hzgt
      · have hzle : z ≤ -1 := by omega
        nlinarith
      · have hzge : 1 ≤ z := by omega
        nlinarith
    rw [hz0, zero_mul] at hint
    apply Fin.ext
    omega
  · rintro ⟨w, hw⟩
    rcases Quotient.exists_rep w with ⟨q, rfl⟩
    change m • (QuotientAddGroup.mk q : QCircle) = 0 at hw
    rw [qcircle_nsmul_mk, qcircle_mk_eq_zero_iff] at hw
    rcases hw with ⟨N, hN⟩
    have hq_eq : q = (N : ℚ) / (m : ℚ) := by
      rw [← hN, mul_div_cancel_left₀ q hm_ne]
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    let r_int : ℤ := N % (m : ℤ)
    let q_int : ℤ := N / (m : ℤ)
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg N (ne_of_gt hm_int_pos)
    have hr_lt_int : r_int < (m : ℤ) := Int.emod_lt_of_pos N hm_int_pos
    have hdiv_mod : (m : ℤ) * q_int + r_int = N := Int.mul_ediv_add_emod N (m : ℤ)
    let r_nat : ℕ := r_int.toNat
    have hr_cast : (r_nat : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r_nat < m := by
      have : (r_nat : ℤ) < (m : ℤ) := by rw [hr_cast]; exact hr_lt_int
      exact_mod_cast this
    refine ⟨⟨r_nat, hr_lt⟩, Subtype.ext ?_⟩
    dsimp only [toTorsion]
    change QuotientAddGroup.mk ((r_nat : ℚ) / (m : ℚ)) = QuotientAddGroup.mk q
    rw [hq_eq, qcircle_mk_eq_iff]
    refine ⟨-q_int, ?_⟩
    have hq_rat : (N : ℚ) = (m : ℚ) * (q_int : ℚ) + (r_nat : ℚ) := by
      have htmp : (m : ℤ) * q_int + (r_nat : ℤ) = N := by rw [hr_cast]; exact hdiv_mod
      exact_mod_cast htmp.symm
    rw [hq_rat]
    push_cast
    field_simp [hm_ne]
    ring

private lemma half_ne_zero : (((1 / 2 : ℚ) : QCircle)) ≠ 0 := by
  intro h0
  change (QuotientAddGroup.mk (1 / 2 : ℚ) : QCircle) = 0 at h0
  rw [qcircle_mk_eq_zero_iff] at h0
  rcases h0 with ⟨z, hz⟩
  have hmul : (1 : ℚ) = 2 * (z : ℚ) := by linarith
  have hint : (1 : ℤ) = 2 * z := by exact_mod_cast hmul
  omega

private lemma two_smul_half : 2 • (((1 / 2 : ℚ) : QCircle)) = 0 := by
  rw [qcircle_nsmul_mk, qcircle_mk_eq_zero_iff]
  refine ⟨1, ?_⟩
  norm_num

private lemma neg_half_eq_half : -(((1 / 2 : ℚ) : QCircle)) = ((1 / 2 : ℚ) : QCircle) := by
  symm
  apply eq_neg_of_add_eq_zero_left
  simpa [two_nsmul] using two_smul_half

private lemma two_torsion_qcircle_dichotomy (u : QCircle) (hu : 2 • u = 0) :
    u = 0 ∨ u = ((1 / 2 : ℚ) : QCircle) := by
  rcases Quotient.exists_rep u with ⟨q, rfl⟩
  change 2 • (QuotientAddGroup.mk q : QCircle) = 0 at hu
  rw [qcircle_nsmul_mk, qcircle_mk_eq_zero_iff] at hu
  rcases hu with ⟨N, hN⟩
  push_cast at hN
  have hq : q = (N : ℚ) / 2 := by linarith
  have hdiv : 2 * (N / 2) + (N % 2) = N := Int.mul_ediv_add_emod N 2
  have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hmod with hr0 | hr1
  · left
    rw [hq, qcircle_mk_eq_zero_iff]
    refine ⟨N / 2, ?_⟩
    have hN2 : N = 2 * (N / 2) := by omega
    have hNrat : (N : ℚ) = 2 * ((N / 2 : ℤ) : ℚ) := by exact_mod_cast hN2
    linarith
  · right
    change (QuotientAddGroup.mk q : QCircle) = QuotientAddGroup.mk (1 / 2 : ℚ)
    rw [hq, qcircle_mk_eq_iff]
    refine ⟨N / 2, ?_⟩
    have hN2 : N = 2 * (N / 2) + 1 := by omega
    have hNrat : (N : ℚ) = 2 * ((N / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast hN2
    linarith

private lemma finite_hom_qcircle (G : Type u) [AddCommGroup G] [Finite G] :
    Finite (G →+ QCircle) := by
  classical
  cases nonempty_fintype G
  let n : ℕ := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have : Finite {w : QCircle // n • w = 0} :=
    Finite.of_equiv (Fin n) (finEquivQCircleTorsion n hn_pos)
  let emb : (G →+ QCircle) → (G → {w : QCircle // n • w = 0}) := fun f g =>
    ⟨f g, by rw [← map_nsmul, card_nsmul_eq_zero, map_zero]⟩
  have hemb_inj : Function.Injective emb := by
    intro f₁ f₂ hEq
    ext g
    exact congrArg Subtype.val (congrFun hEq g)
  exact Finite.of_injective emb hemb_inj

private lemma extend_char_step {G : Type u} [AddCommGroup G] [Finite G]
    (K : AddSubgroup G) (χ : K →+ QCircle) (x : G) :
    ∃ χ' : ↥(K ⊔ AddSubgroup.zmultiples x) →+ QCircle,
      ∀ y : K, χ' ⟨y.1, AddSubgroup.mem_sup_left y.2⟩ = χ y := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ n • x ∈ K := by
    refine ⟨addOrderOf x, (isOfFinAddOrder_of_finite x).addOrderOf_pos, ?_⟩
    rw [addOrderOf_nsmul_eq_zero]
    exact K.zero_mem
  let m : ℕ := Nat.find hex
  have hm_spec : 0 < m ∧ m • x ∈ K := Nat.find_spec hex
  have hm_pos : 0 < m := hm_spec.1
  have hm_mem : m • x ∈ K := hm_spec.2
  rcases qcircle_divisible (χ ⟨m • x, hm_mem⟩) m hm_pos with ⟨w, hw⟩
  have hwd : ∀ (y₁ y₂ : G) (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K) (k₁ k₂ : ℤ),
      y₁ + k₁ • x = y₂ + k₂ • x →
      χ ⟨y₁, hy₁⟩ + k₁ • w = χ ⟨y₂, hy₂⟩ + k₂ • w := by
    intro y₁ y₂ hy₁ hy₂ k₁ k₂ heq
    have hdiff_eq : (k₁ - k₂) • x = y₂ - y₁ := by
      rw [sub_zsmul, ← sub_eq_add_neg]
      apply eq_of_sub_eq_zero
      calc
        (k₁ • x - k₂ • x) - (y₂ - y₁) = (y₁ + k₁ • x) - (y₂ + k₂ • x) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hdiff_mem : (k₁ - k₂) • x ∈ K := by
      rw [hdiff_eq]
      exact K.sub_mem hy₂ hy₁
    let d : ℤ := k₁ - k₂
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    let r_int : ℤ := d % (m : ℤ)
    let q_int : ℤ := d / (m : ℤ)
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg d (ne_of_gt hm_int_pos)
    have hr_lt_int : r_int < (m : ℤ) := Int.emod_lt_of_pos d hm_int_pos
    have hdiv_mod : (m : ℤ) * q_int + r_int = d := Int.mul_ediv_add_emod d (m : ℤ)
    have hmq_mem : ((m : ℤ) * q_int) • x ∈ K := by
      rw [mul_comm, mul_zsmul, natCast_zsmul]
      exact K.zsmul_mem hm_mem q_int
    have hr_mem_int : r_int • x ∈ K := by
      have hrd : r_int = d - (m : ℤ) * q_int := by linarith
      rw [hrd, sub_zsmul, ← sub_eq_add_neg]
      exact K.sub_mem hdiff_mem hmq_mem
    let r_nat : ℕ := r_int.toNat
    have hr_cast : (r_nat : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r_nat < m := by
      have : (r_nat : ℤ) < (m : ℤ) := by rw [hr_cast]; exact hr_lt_int
      exact_mod_cast this
    have hr_mem_nat : r_nat • x ∈ K := by
      rw [← natCast_zsmul, hr_cast]
      exact hr_mem_int
    have hr_zero : r_nat = 0 := by
      by_contra hr_ne
      exact Nat.find_min hex hr_lt ⟨Nat.pos_of_ne_zero hr_ne, hr_mem_nat⟩
    have hd_eq : d = q_int * (m : ℤ) := by
      have hr0_int : r_int = 0 := by rw [← hr_cast, hr_zero]; rfl
      linarith
    have hw_diff0 : (k₁ - k₂) • w = χ ⟨y₂, hy₂⟩ - χ ⟨y₁, hy₁⟩ := by
      change d • w = _
      rw [hd_eq, mul_zsmul, natCast_zsmul, hw, ← map_zsmul]
      have hsub_K : q_int • (⟨m • x, hm_mem⟩ : K) = ⟨y₂, hy₂⟩ - ⟨y₁, hy₁⟩ := by
        apply Subtype.ext
        change q_int • (m • x) = y₂ - y₁
        rw [← natCast_zsmul, ← mul_zsmul, ← hd_eq]
        exact hdiff_eq
      rw [hsub_K, map_sub]
    have hw_diff : k₁ • w - k₂ • w = χ ⟨y₂, hy₂⟩ - χ ⟨y₁, hy₁⟩ := by
      rw [sub_eq_add_neg (k₁ • w) (k₂ • w), ← sub_zsmul]
      exact hw_diff0
    apply eq_of_sub_eq_zero
    calc
      (χ ⟨y₁, hy₁⟩ + k₁ • w) - (χ ⟨y₂, hy₂⟩ + k₂ • w)
          = (k₁ • w - k₂ • w) - (χ ⟨y₂, hy₂⟩ - χ ⟨y₁, hy₁⟩) := by abel
      _ = 0 := sub_eq_zero.mpr hw_diff
  have hrep : ∀ g : ↥(K ⊔ AddSubgroup.zmultiples x),
      ∃ (y : G) (_hy : y ∈ K) (k : ℤ), y + k • x = g.1 := by
    intro g
    rcases AddSubgroup.mem_sup.mp g.2 with ⟨y, hy, z, hz, hyz⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨k, rfl⟩
    exact ⟨y, hy, k, hyz⟩
  let evalVal : ↥(K ⊔ AddSubgroup.zmultiples x) → QCircle := fun g =>
    let y := Classical.choose (hrep g)
    let hy := Classical.choose (Classical.choose_spec (hrep g))
    let k := Classical.choose (Classical.choose_spec (Classical.choose_spec (hrep g)))
    χ ⟨y, hy⟩ + k • w
  have heval_eq : ∀ (g : ↥(K ⊔ AddSubgroup.zmultiples x)) (y : G) (hy : y ∈ K) (k : ℤ),
      y + k • x = g.1 → evalVal g = χ ⟨y, hy⟩ + k • w := by
    intro g y hy k hEq
    let y₀ := Classical.choose (hrep g)
    let hy₀ := Classical.choose (Classical.choose_spec (hrep g))
    let k₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hrep g)))
    have hEq₀ : y₀ + k₀ • x = g.1 :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrep g)))
    exact hwd y₀ y hy₀ hy k₀ k (hEq₀.trans hEq.symm)
  refine ⟨
    { toFun := evalVal
    , map_zero' := by
        rw [heval_eq 0 0 K.zero_mem 0 (by simp)]
        have h0K : (⟨0, K.zero_mem⟩ : K) = 0 := rfl
        rw [h0K, map_zero, zero_zsmul, add_zero]
    , map_add' := by
        intro g₁ g₂
        rcases hrep g₁ with ⟨y₁, hy₁, k₁, h₁⟩
        rcases hrep g₂ with ⟨y₂, hy₂, k₂, h₂⟩
        rw [heval_eq g₁ y₁ hy₁ k₁ h₁, heval_eq g₂ y₂ hy₂ k₂ h₂]
        rw [heval_eq (g₁ + g₂) (y₁ + y₂) (K.add_mem hy₁ hy₂) (k₁ + k₂) (by
          change (y₁ + y₂) + (k₁ + k₂) • x = g₁.1 + g₂.1
          rw [add_zsmul, ← h₁, ← h₂]
          abel)]
        have hsub_add : (⟨y₁ + y₂, K.add_mem hy₁ hy₂⟩ : K) = ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
        rw [hsub_add, map_add, add_zsmul]
        abel }, ?_⟩
  intro y
  change evalVal ⟨y.1, AddSubgroup.mem_sup_left y.2⟩ = χ y
  rw [heval_eq ⟨y.1, AddSubgroup.mem_sup_left y.2⟩ y.1 y.2 0 (by simp)]
  simp

private lemma extend_char {G : Type u} [AddCommGroup G] [Finite G]
    (K : AddSubgroup G) (χ : K →+ QCircle) :
    ∃ χ_full : G →+ QCircle, ∀ y : K, χ_full y.1 = χ y := by
  classical
  have haux : ∀ (fuel : ℕ) (L : AddSubgroup G) (ψ : L →+ QCircle),
      Nat.card G - Nat.card L ≤ fuel →
      ∃ ψ_full : G →+ QCircle, ∀ y : L, ψ_full y.1 = ψ y := by
    intro fuel
    induction fuel with
    | zero =>
      intro L ψ hle
      by_cases hall : ∀ x : G, x ∈ L
      · refine ⟨
          { toFun := fun g => ψ ⟨g, hall g⟩
          , map_zero' := by
              have h0 : (⟨0, hall 0⟩ : L) = 0 := rfl
              rw [h0, map_zero]
          , map_add' := fun a b => by
              have hab : (⟨a + b, hall (a + b)⟩ : L) = ⟨a, hall a⟩ + ⟨b, hall b⟩ := rfl
              rw [hab, map_add] }, fun _ => rfl⟩
      · rcases not_forall.mp hall with ⟨x, hx⟩
        have hinj : Function.Injective (L.subtype : L → G) := Subtype.val_injective
        have hnot_surj : ¬ Function.Surjective (L.subtype : L → G) := by
          intro hsurj
          rcases hsurj x with ⟨y, rfl⟩
          exact hx y.2
        cases nonempty_fintype G
        cases nonempty_fintype L
        have hlt : Fintype.card L < Fintype.card G :=
          lt_of_le_of_ne (Fintype.card_le_of_injective L.subtype hinj) (fun hEq =>
            hnot_surj ((Fintype.bijective_iff_injective_and_card L.subtype).mpr ⟨hinj, hEq⟩).2)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
        omega
    | succ fuel' ih =>
      intro L ψ hle
      by_cases hall : ∀ x : G, x ∈ L
      · refine ⟨
          { toFun := fun g => ψ ⟨g, hall g⟩
          , map_zero' := by
              have h0 : (⟨0, hall 0⟩ : L) = 0 := rfl
              rw [h0, map_zero]
          , map_add' := fun a b => by
              have hab : (⟨a + b, hall (a + b)⟩ : L) = ⟨a, hall a⟩ + ⟨b, hall b⟩ := rfl
              rw [hab, map_add] }, fun _ => rfl⟩
      · rcases not_forall.mp hall with ⟨x, hx⟩
        let L' : AddSubgroup G := L ⊔ AddSubgroup.zmultiples x
        rcases extend_char_step L ψ x with ⟨ψ', hψ'⟩
        cases nonempty_fintype G
        cases nonempty_fintype L
        cases nonempty_fintype L'
        let inc : L → L' := fun y => ⟨y.1, AddSubgroup.mem_sup_left y.2⟩
        have hinc_inj : Function.Injective inc := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : L' → G) h)
        have hinc_not_surj : ¬ Function.Surjective inc := by
          intro hsurj
          have hxL' : x ∈ L' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)
          rcases hsurj ⟨x, hxL'⟩ with ⟨y, hy⟩
          have hyx : y.1 = x := congrArg Subtype.val hy
          rw [← hyx] at hx
          exact hx y.2
        have hcard_lt : Fintype.card L < Fintype.card L' :=
          lt_of_le_of_ne (Fintype.card_le_of_injective inc hinc_inj) (fun hEq =>
            hinc_not_surj ((Fintype.bijective_iff_injective_and_card inc).mpr ⟨hinc_inj, hEq⟩).2)
        have hcard_le_G : Fintype.card L' ≤ Fintype.card G :=
          Fintype.card_le_of_injective L'.subtype Subtype.val_injective
        have hle' : Nat.card G - Nat.card L' ≤ fuel' := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle ⊢
          omega
        rcases ih L' ψ' hle' with ⟨ψ_full, hfull⟩
        refine ⟨ψ_full, fun y => ?_⟩
        rw [← hψ' y]
        exact hfull ⟨y.1, AddSubgroup.mem_sup_left y.2⟩
  exact haux (Nat.card G - Nat.card K) K χ (le_refl _)

private lemma cyclic_zmultiples_card_and_dual {G : Type u} [AddCommGroup G] [Finite G]
    (x : G) (hx : x ≠ 0) :
    1 < Nat.card ↥(AddSubgroup.zmultiples x) ∧
    Nat.card (↥(AddSubgroup.zmultiples x) →+ QCircle) = Nat.card ↥(AddSubgroup.zmultiples x) := by
  classical
  let C : AddSubgroup G := AddSubgroup.zmultiples x
  let m : ℕ := addOrderOf x
  have hfin : IsOfFinAddOrder x := isOfFinAddOrder_of_finite x
  have hm_pos : 0 < m := hfin.addOrderOf_pos
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    have h1 : (1 : ℕ) • x = 0 := by rw [← hm1]; exact addOrderOf_nsmul_eq_zero x
    rw [one_nsmul] at h1
    exact hx h1
  let toC : Fin m → C := fun i =>
    ⟨i.1 • x, by rw [← natCast_zsmul]; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(i.1 : ℤ), rfl⟩⟩
  have htoC_bij : Function.Bijective toC := by
    constructor
    · intro i j hij
      have hval : i.1 • x = j.1 • x := congrArg Subtype.val hij
      have hord_inj : ∀ a b : ℕ, a ≤ b → b < m → a • x = b • x → a = b := by
        intro a b hle hblt heq
        have hsub : (b - a) • x = 0 := by
          have h1 : b = (b - a) + a := (Nat.sub_add_cancel hle).symm
          have h2 : ((b - a) + a) • x = a • x := by rw [← h1]; exact heq.symm
          rw [add_nsmul] at h2
          exact add_right_cancel (h2.trans (zero_add (a • x)).symm)
        have hdvd : m ∣ (b - a) := addOrderOf_dvd_of_nsmul_eq_zero hsub
        have hlt : b - a < m := Nat.lt_of_le_of_lt (Nat.sub_le b a) hblt
        have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      apply Fin.ext
      rcases le_total i.1 j.1 with hle | hle
      · exact hord_inj i.1 j.1 hle j.2 hval
      · exact (hord_inj j.1 i.1 hle i.2 hval.symm).symm
    · rintro ⟨c, hc⟩
      rcases AddSubgroup.mem_zmultiples_iff.mp hc with ⟨k, rfl⟩
      have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
      let r_int : ℤ := k % (m : ℤ)
      let q_int : ℤ := k / (m : ℤ)
      have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg k (ne_of_gt hm_int_pos)
      have hr_lt_int : r_int < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
      have hdiv_mod : (m : ℤ) * q_int + r_int = k := Int.mul_ediv_add_emod k (m : ℤ)
      let r_nat : ℕ := r_int.toNat
      have hr_cast : (r_nat : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
      have hr_lt : r_nat < m := by
        have : (r_nat : ℤ) < (m : ℤ) := by rw [hr_cast]; exact hr_lt_int
        exact_mod_cast this
      refine ⟨⟨r_nat, hr_lt⟩, Subtype.ext ?_⟩
      dsimp only [toC]
      rw [← natCast_zsmul, hr_cast, ← hdiv_mod, add_zsmul, mul_comm (m : ℤ) q_int,
        mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero, zero_add]
  let eFinC : Fin m ≃ C := Equiv.ofBijective toC htoC_bij
  have hcardC : Nat.card C = m := by rw [← Nat.card_congr eFinC, Nat.card_fin]
  refine ⟨by rw [hcardC]; exact hm_gt1, ?_⟩
  let xC : C := ⟨x, AddSubgroup.mem_zmultiples x⟩
  have hmxC : m • xC = 0 := Subtype.ext (addOrderOf_nsmul_eq_zero x)
  let ev : (C →+ QCircle) → {w : QCircle // m • w = 0} := fun f =>
    ⟨f xC, by rw [← map_nsmul, hmxC, map_zero]⟩
  have hev_bij : Function.Bijective ev := by
    constructor
    · intro f₁ f₂ hEq
      have hfx : f₁ xC = f₂ xC := congrArg Subtype.val hEq
      ext c
      rcases AddSubgroup.mem_zmultiples_iff.mp c.2 with ⟨k, hk⟩
      have hcx : c = k • xC := Subtype.ext hk.symm
      rw [hcx, map_zsmul, map_zsmul, hfx]
    · rintro ⟨w, hw⟩
      let idxOf : C → Fin m := eFinC.symm
      have hidx_spec : ∀ c : C, (idxOf c).1 • xC = c := fun c =>
        Subtype.ext (congrArg Subtype.val (eFinC.apply_symm_apply c))
      have hidx_zero : (idxOf 0).1 = 0 := by
        have h0 : eFinC ⟨0, hm_pos⟩ = 0 := by apply Subtype.ext; simp [eFinC, toC]
        have hsym := congrArg eFinC.symm h0
        rw [eFinC.symm_apply_apply] at hsym
        exact (congrArg Fin.val hsym).symm
      have hidx_one : (idxOf xC).1 = 1 := by
        have h1 : eFinC ⟨1, hm_gt1⟩ = xC := Subtype.ext (one_nsmul x)
        have hsym := congrArg eFinC.symm h1
        rw [eFinC.symm_apply_apply] at hsym
        exact (congrArg Fin.val hsym).symm
      refine ⟨
        { toFun := fun c => (idxOf c).1 • w
        , map_zero' := by rw [hidx_zero, zero_nsmul]
        , map_add' := fun c₁ c₂ => by
            let a := (idxOf c₁).1
            let b := (idxOf c₂).1
            let s := (idxOf (c₁ + c₂)).1
            have hab : (a + b) • xC = s • xC := by
              rw [add_nsmul, hidx_spec c₁, hidx_spec c₂, hidx_spec (c₁ + c₂)]
            have hab_val : (a + b) • x = s • x := congrArg Subtype.val hab
            have hmod_eq : (a + b) % m = s := by
              let q := (a + b) / m
              let r := (a + b) % m
              have hdiv : m * q + r = a + b := Nat.div_add_mod (a + b) m
              have hr_lt : r < m := Nat.mod_lt (a + b) hm_pos
              have hr_eq : eFinC ⟨r, hr_lt⟩ = c₁ + c₂ := by
                apply Subtype.ext
                change r • x = c₁.1 + c₂.1
                have h1 : (a + b) • x = r • x := by
                  have hmx0 : m • x = 0 := addOrderOf_nsmul_eq_zero x
                  rw [← hdiv, add_nsmul, mul_comm m q, mul_nsmul', hmx0, nsmul_zero, zero_add]
                have hc_val : (c₁ + c₂).1 = c₁.1 + c₂.1 := rfl
                rw [← h1, hab_val, ← hc_val, ← congrArg Subtype.val (hidx_spec (c₁ + c₂))]
                rfl
              have hsym := congrArg eFinC.symm hr_eq
              rw [eFinC.symm_apply_apply] at hsym
              exact congrArg Fin.val hsym
            have hdiv : m * ((a + b) / m) + s = a + b := by
              rw [← hmod_eq]; exact Nat.div_add_mod (a + b) m
            change s • w = a • w + b • w
            rw [← add_nsmul, ← hdiv, add_nsmul, mul_comm m ((a + b) / m),
              mul_nsmul', hw, nsmul_zero, zero_add] }, ?_⟩
      apply Subtype.ext
      change (idxOf xC).1 • w = w
      rw [hidx_one, one_nsmul]
  rw [hcardC]
  have eDual : (C →+ QCircle) ≃ Fin m :=
    (Equiv.ofBijective ev hev_bij).trans (finEquivQCircleTorsion m hm_pos).symm
  rw [Nat.card_congr eDual, Nat.card_fin]

private lemma card_hom_qcircle :
    ∀ (n : ℕ) (G : Type u) [AddCommGroup G] [Finite G],
      Nat.card G = n → Nat.card (G →+ QCircle) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro G _ _ hcard
  classical
  have hpos : 0 < n := by rw [← hcard]; exact Nat.card_pos
  by_cases hn1 : n = 1
  · subst hn1
    have hsub : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    have : Subsingleton G := hsub
    have hsub_hom : Subsingleton (G →+ QCircle) :=
      ⟨fun f₁ f₂ => by ext g; rw [Subsingleton.elim g 0, map_zero, map_zero]⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub_hom, ⟨0⟩⟩
  · have hex_ne : ∃ x : G, x ≠ 0 := by
      by_contra hall0
      have hall_zero : ∀ x : G, x = 0 := fun x => not_ne_iff.mp (fun hne => hall0 ⟨x, hne⟩)
      have hsubG : Subsingleton G := ⟨fun a b => by rw [hall_zero a, hall_zero b]⟩
      have h1 : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsubG, ⟨0⟩⟩
      omega
    rcases hex_ne with ⟨x, hx⟩
    let C : AddSubgroup G := AddSubgroup.zmultiples x
    rcases cyclic_zmultiples_card_and_dual x hx with ⟨hC_gt1, hC_dual⟩
    have hLagrangeG : Nat.card C * Nat.card (G ⧸ C) = n := by
      rw [← hcard]
      simpa [AddSubgroup.index] using AddSubgroup.card_mul_index C
    have hquot_lt : Nat.card (G ⧸ C) < n := by
      have hq_pos : 0 < Nat.card (G ⧸ C) := Nat.card_pos
      nlinarith
    have hIH_quot : Nat.card ((G ⧸ C) →+ QCircle) = Nat.card (G ⧸ C) :=
      ih (Nat.card (G ⧸ C)) hquot_lt (G ⧸ C) rfl
    let res : (G →+ QCircle) →+ (C →+ QCircle) :=
      { toFun := fun f => f.comp C.subtype
      , map_zero' := by ext c; rfl
      , map_add' := fun _ _ => by ext c; rfl }
    have hres_surj : Function.Surjective res := by
      intro χ
      rcases extend_char C χ with ⟨χ_full, hfull⟩
      refine ⟨χ_full, ?_⟩
      ext c
      exact hfull c
    let toKer : ((G ⧸ C) →+ QCircle) → ↥res.ker := fun ψ =>
      ⟨ψ.comp (QuotientAddGroup.mk' C), by
        ext c
        change ψ (QuotientAddGroup.mk c.1) = 0
        have hmk0 : (QuotientAddGroup.mk c.1 : G ⧸ C) = 0 :=
          (QuotientAddGroup.eq_zero_iff c.1).mpr c.2
        rw [hmk0, map_zero]⟩
    have htoKer_bij : Function.Bijective toKer := by
      constructor
      · intro ψ₁ ψ₂ hEq
        have hcomp : ψ₁.comp (QuotientAddGroup.mk' C) = ψ₂.comp (QuotientAddGroup.mk' C) :=
          congrArg Subtype.val hEq
        ext g
        exact DFunLike.congr_fun hcomp g
      · rintro ⟨f, hf⟩
        have hC_le : C ≤ f.ker := by
          intro c hc
          rw [AddMonoidHom.mem_ker]
          exact DFunLike.congr_fun hf ⟨c, hc⟩
        refine ⟨QuotientAddGroup.lift C f hC_le, Subtype.ext ?_⟩
        ext g
        rfl
    have hcard_ker : Nat.card ↥res.ker = Nat.card (G ⧸ C) := by
      rw [← Nat.card_congr (Equiv.ofBijective toKer htoKer_bij), hIH_quot]
    have eQuot : ((G →+ QCircle) ⧸ res.ker) ≃+ (C →+ QCircle) :=
      QuotientAddGroup.quotientKerEquivOfSurjective res hres_surj
    have hcard_quot_hom : Nat.card ((G →+ QCircle) ⧸ res.ker) = Nat.card C := by
      rw [Nat.card_congr eQuot.toEquiv, hC_dual]
    have : Finite (G →+ QCircle) := finite_hom_qcircle G
    have hLagrangeHom : Nat.card ↥res.ker * Nat.card ((G →+ QCircle) ⧸ res.ker) =
        Nat.card (G →+ QCircle) := by
      simpa [AddSubgroup.index] using AddSubgroup.card_mul_index res.ker
    rw [← hLagrangeHom, hcard_ker, hcard_quot_hom, mul_comm, hLagrangeG]

private def IsIsotropic {A : Type u} [AddCommGroup A]
    (B : AltPairing A) (H : AddSubgroup A) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, B.toFun x y = 0

private lemma alt_skew {A : Type u} [AddCommGroup A]
    (B : AltPairing A) (x y : A) :
    B.toFun x y = - B.toFun y x := by
  have hsum : B.toFun (x + y) (x + y) = 0 := B.alternating (x + y)
  simp only [map_add, AddMonoidHom.add_apply, B.alternating x, B.alternating y,
    zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private lemma isotropic_sup_zmultiples {A : Type u} [AddCommGroup A]
    (B : AltPairing A) (H : AddSubgroup A) (hIso : IsIsotropic B H)
    (z : A) (hz_perp : ∀ h ∈ H, B.toFun z h = 0) :
    IsIsotropic B (H ⊔ AddSubgroup.zmultiples z) := by
  intro u hu v hv
  rcases AddSubgroup.mem_sup.mp hu with ⟨h₁, hh₁, z₁, hz₁, rfl⟩
  rcases AddSubgroup.mem_sup.mp hv with ⟨h₂, hh₂, z₂, hz₂, rfl⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hz₁ with ⟨k₁, rfl⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hz₂ with ⟨k₂, rfl⟩
  have h_hz : B.toFun h₁ z = 0 := by rw [alt_skew B h₁ z, hz_perp h₁ hh₁, neg_zero]
  have h_zh : B.toFun z h₂ = 0 := hz_perp h₂ hh₂
  have h_hh : B.toFun h₁ h₂ = 0 := hIso h₁ hh₁ h₂ hh₂
  have h_zz : B.toFun z z = 0 := B.alternating z
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
    h_hh, h_hz, h_zh, h_zz, zsmul_zero, add_zero]

private lemma exists_self_orthogonal_isotropic {A : Type u} [AddCommGroup A] [Finite A]
    (B : AltPairing A) :
    ∃ M : AddSubgroup A,
      IsIsotropic B M ∧ ∀ z : A, (∀ m ∈ M, B.toFun z m = 0) ↔ z ∈ M := by
  classical
  have haux : ∀ (fuel : ℕ) (H : AddSubgroup A),
      IsIsotropic B H → Nat.card A - Nat.card H ≤ fuel →
      ∃ M : AddSubgroup A,
        IsIsotropic B M ∧ ∀ z : A, (∀ m ∈ M, B.toFun z m = 0) ↔ z ∈ M := by
    intro fuel
    induction fuel with
    | zero =>
      intro H hIso hle
      by_cases hex : ∃ z : A, (∀ h ∈ H, B.toFun z h = 0) ∧ z ∉ H
      · rcases hex with ⟨z, _, hz_not⟩
        cases nonempty_fintype A
        cases nonempty_fintype H
        have hinj : Function.Injective (H.subtype : H → A) := Subtype.val_injective
        have hnot_surj : ¬ Function.Surjective (H.subtype : H → A) := by
          intro hsurj; rcases hsurj z with ⟨y, rfl⟩; exact hz_not y.2
        have hlt : Fintype.card H < Fintype.card A :=
          lt_of_le_of_ne (Fintype.card_le_of_injective H.subtype hinj) (fun hEq =>
            hnot_surj ((Fintype.bijective_iff_injective_and_card H.subtype).mpr ⟨hinj, hEq⟩).2)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
        omega
      · exact ⟨H, hIso, fun z => ⟨fun hz => by_contra (fun hnot => hex ⟨z, hz, hnot⟩),
          fun hz m hm => hIso z hz m hm⟩⟩
    | succ fuel' ih =>
      intro H hIso hle
      by_cases hex : ∃ z : A, (∀ h ∈ H, B.toFun z h = 0) ∧ z ∉ H
      · rcases hex with ⟨z, hz_perp, hz_not⟩
        let H' : AddSubgroup A := H ⊔ AddSubgroup.zmultiples z
        have hIso' : IsIsotropic B H' := isotropic_sup_zmultiples B H hIso z hz_perp
        cases nonempty_fintype A
        cases nonempty_fintype H
        cases nonempty_fintype H'
        let inc : H → H' := fun y => ⟨y.1, AddSubgroup.mem_sup_left y.2⟩
        have hinc_inj : Function.Injective inc := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : H' → A) h)
        have hinc_not_surj : ¬ Function.Surjective inc := by
          intro hsurj
          have hzH' : z ∈ H' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples z)
          rcases hsurj ⟨z, hzH'⟩ with ⟨y, hy⟩
          have hyz : y.1 = z := congrArg Subtype.val hy
          rw [← hyz] at hz_not
          exact hz_not y.2
        have hcard_lt : Fintype.card H < Fintype.card H' :=
          lt_of_le_of_ne (Fintype.card_le_of_injective inc hinc_inj) (fun hEq =>
            hinc_not_surj ((Fintype.bijective_iff_injective_and_card inc).mpr ⟨hinc_inj, hEq⟩).2)
        have hcard_le_A : Fintype.card H' ≤ Fintype.card A :=
          Fintype.card_le_of_injective H'.subtype Subtype.val_injective
        have hle' : Nat.card A - Nat.card H' ≤ fuel' := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle ⊢
          omega
        exact ih H' hIso' hle'
      · exact ⟨H, hIso, fun z => ⟨fun hz => by_contra (fun hnot => hex ⟨z, hz, hnot⟩),
          fun hz m hm => hIso z hz m hm⟩⟩
  have hBotIso : IsIsotropic B (⊥ : AddSubgroup A) := by
    intro x hx y _
    rw [AddSubgroup.mem_bot.mp hx, map_zero, AddMonoidHom.zero_apply]
  exact haux (Nat.card A - Nat.card ↥(⊥ : AddSubgroup A)) ⊥ hBotIso (le_refl _)

private lemma alternating_card_square (A : Type u) [AddCommGroup A] [Finite A]
    (B : AltPairing A) : ∃ k : ℕ, Nat.card A = k ^ 2 := by
  classical
  rcases exists_self_orthogonal_isotropic B with ⟨M, _, hM_self⟩
  have : Finite (A →+ QCircle) := finite_hom_qcircle A
  cases nonempty_fintype A
  cases nonempty_fintype (A →+ QCircle)
  have hB_inj : Function.Injective B.toFun := by
    intro a₁ a₂ hEq
    have hsub : B.toFun (a₁ - a₂) = 0 := by rw [map_sub, hEq, sub_self]
    exact sub_eq_zero.mp (B.nondeg_left (a₁ - a₂) (fun y => DFunLike.congr_fun hsub y))
  have hcard_dual_A : Fintype.card A = Fintype.card (A →+ QCircle) := by
    have h1 := card_hom_qcircle (Nat.card A) A rfl
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  have hB_surj : Function.Surjective B.toFun :=
    ((Fintype.bijective_iff_injective_and_card B.toFun).mpr ⟨hB_inj, hcard_dual_A⟩).2
  let φ : A →+ (M →+ QCircle) :=
    { toFun := fun a => (B.toFun a).comp M.subtype
    , map_zero' := by ext m; simp
    , map_add' := fun _ _ => by ext m; simp }
  have hφ_surj : Function.Surjective φ := by
    intro χ
    rcases extend_char M χ with ⟨χ_full, hfull⟩
    rcases hB_surj χ_full with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext m
    change B.toFun a m.1 = χ m
    rw [ha]
    exact hfull m
  have hker_eq : φ.ker = M := by
    ext z
    rw [AddMonoidHom.mem_ker, ← hM_self z]
    exact ⟨fun hz m hm => DFunLike.congr_fun hz ⟨m, hm⟩, fun hz => by ext m; exact hz m.1 m.2⟩
  have eQuot : (A ⧸ φ.ker) ≃+ (M →+ QCircle) :=
    QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
  have hcard_quot_ker : Nat.card (A ⧸ φ.ker) = Nat.card M := by
    rw [Nat.card_congr eQuot.toEquiv]
    exact card_hom_qcircle (Nat.card M) M rfl
  have hLagrange : Nat.card ↥φ.ker * Nat.card (A ⧸ φ.ker) = Nat.card A := by
    simpa [AddSubgroup.index] using AddSubgroup.card_mul_index φ.ker
  refine ⟨Nat.card M, ?_⟩
  rw [← hLagrange, hcard_quot_ker, hker_eq, sq]

private lemma not_sq_and_two_mul_sq :
    ∀ n : ℕ, 0 < n → ¬ ((∃ k : ℕ, n = k ^ 2) ∧ (∃ m : ℕ, n = 2 * m ^ 2)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro hpos ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
  have hm_pos : 0 < m ^ 2 := by omega
  have hm_lt : m ^ 2 < n := by omega
  have hk_even : k % 2 = 0 := by
    have hmod : (k * k) % 2 = 0 := by
      have h1 : k * k = 2 * m ^ 2 := by rw [← sq, ← hk, hm]
      omega
    by_contra hodd
    have hr1 : k % 2 = 1 := by omega
    have hmul_mod : (k * k) % 2 = ((k % 2) * (k % 2)) % 2 := Nat.mul_mod k k 2
    rw [hr1] at hmul_mod
    omega
  let k' : ℕ := k / 2
  have hk_eq : k = 2 * k' := by omega
  have hm_two : m ^ 2 = 2 * k' ^ 2 := by
    have h4 : 4 * k' ^ 2 = 2 * m ^ 2 := by
      calc
        4 * k' ^ 2 = (2 * k') ^ 2 := by ring
        _ = n := by rw [← hk_eq, hk]
        _ = 2 * m ^ 2 := hm
    omega
  exact ih (m ^ 2) hm_lt hm_pos ⟨⟨m, rfl⟩, ⟨k', hm_two⟩⟩

private lemma two_torsion_hom_index_two {A : Type*} [AddCommGroup A] [Finite A]
    (φ : A →+ QCircle) (h2 : ∀ x : A, 2 • φ x = 0)
    (x₀ : A) (hx₀ : φ x₀ = ((1 / 2 : ℚ) : QCircle)) :
    Nat.card A = 2 * Nat.card ↥φ.ker ∧
    ∀ x : A, x ∈ φ.ker ∨ x - x₀ ∈ φ.ker := by
  have hsplit : ∀ x : A, x ∈ φ.ker ∨ x - x₀ ∈ φ.ker := by
    intro x
    rcases two_torsion_qcircle_dichotomy (φ x) (h2 x) with h0 | hhalf
    · left; exact h0
    · right
      rw [AddMonoidHom.mem_ker, map_sub, hhalf, hx₀, sub_self]
  let toRange : Fin 2 → ↥φ.range := fun i =>
    if i.val = 0 then
      ⟨0, ⟨0, map_zero φ⟩⟩
    else
      ⟨((1 / 2 : ℚ) : QCircle), ⟨x₀, hx₀⟩⟩
  have hbij : Function.Bijective toRange := by
    constructor
    · intro i j hij
      have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact half_ne_zero hv.symm
      · exfalso; exact half_ne_zero hv
      · rfl
    · rintro ⟨u, ⟨x, rfl⟩⟩
      rcases two_torsion_qcircle_dichotomy (φ x) (h2 x) with h0 | hhalf
      · refine ⟨0, Subtype.ext ?_⟩
        dsimp [toRange]
        exact h0.symm
      · refine ⟨1, Subtype.ext ?_⟩
        dsimp [toRange]
        exact hhalf.symm
  have hcard_range : Nat.card ↥φ.range = 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective toRange hbij), Nat.card_fin]
  have eQuot : (A ⧸ φ.ker) ≃+ ↥φ.range := QuotientAddGroup.quotientKerEquivRange φ
  have hLag : Nat.card ↥φ.ker * Nat.card (A ⧸ φ.ker) = Nat.card A := by
    simpa [AddSubgroup.index] using AddSubgroup.card_mul_index φ.ker
  refine ⟨?_, hsplit⟩
  rw [← hLag, Nat.card_congr eQuot.toEquiv, hcard_range, mul_comm]

-- ============================================================================
-- Exported Part I Theorems (`T01` - `T06`)
-- ============================================================================

/-- Theorem 1 (`diagonal_addMonoidHom_and_two_torsion`). -/
theorem diagonal_addMonoidHom_and_two_torsion
    {A : Type*} [AddCommGroup A]
    (e : A →+ A →+ AddCircle (1 : ℚ))
    (hanti : ∀ x y : A, e x y = - e y x) :
    (∀ x y : A, e (x + y) (x + y) = e x x + e y y) ∧
    (∀ x : A, 2 • e x x = 0) ∧
    ∃ δ : A →+ AddCircle (1 : ℚ), ∀ x : A, δ x = e x x := by
  have hadd : ∀ x y : A, e (x + y) (x + y) = e x x + e y y := by
    intro x y
    simp only [map_add, AddMonoidHom.add_apply]
    rw [hanti x y]
    abel
  have h2 : ∀ x : A, 2 • e x x = 0 := by
    intro x
    rw [two_nsmul]
    nth_rw 1 [hanti x x]
    exact neg_add_cancel (e x x)
  refine ⟨hadd, h2, ⟨{
    toFun := fun x => e x x
    map_zero' := by simp
    map_add' := hadd
  }, fun _ => rfl⟩⟩

/-- Theorem 2 (`wu_element_exists_unique`). -/
theorem wu_element_exists_unique
    {A : Type*} [AddCommGroup A] [Finite A]
    (e : A →+ A →+ AddCircle (1 : ℚ))
    (hanti : ∀ x y : A, e x y = - e y x)
    (hnd : Function.Injective e) :
    Nat.card (A →+ AddCircle (1 : ℚ)) = Nat.card A ∧
    (∃! c : A, ∀ x : A, e x x = e x c) ∧
    (∀ c : A, (∀ x : A, e x x = e x c) →
      2 • c = 0 ∧ (e c c = 0 ∨ e c c = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)))) := by
  classical
  have hcard : Nat.card (A →+ QCircle) = Nat.card A := card_hom_qcircle (Nat.card A) A rfl
  rcases diagonal_addMonoidHom_and_two_torsion e hanti with ⟨_, h2diag, ⟨δ, hδ⟩⟩
  have : Finite (A →+ QCircle) := finite_hom_qcircle A
  cases nonempty_fintype A
  cases nonempty_fintype (A →+ QCircle)
  have hcard_ft : Fintype.card A = Fintype.card (A →+ QCircle) := by
    have hc := hcard
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    exact hc.symm
  have he_surj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hnd, hcard_ft⟩).2
  rcases he_surj δ with ⟨c₀, hc₀⟩
  have hc₀_wu : ∀ x : A, e x x = e x c₀ := by
    intro x
    have hcx : e c₀ x = e x x := by rw [hc₀, hδ x]
    have hself_neg : - e x x = e x x := neg_eq_iff_eq_neg.mpr (hanti x x)
    rw [hanti x c₀, hcx, hself_neg]
  have huniq : ∀ c₁ c₂ : A, (∀ x : A, e x x = e x c₁) → (∀ x : A, e x x = e x c₂) → c₁ = c₂ := by
    intro c₁ c₂ h₁ h₂
    apply hnd
    ext x
    rw [hanti c₁ x, hanti c₂ x, ← h₁ x, ← h₂ x]
  have hprops : ∀ c : A, (∀ x : A, e x x = e x c) →
      2 • c = 0 ∧ (e c c = 0 ∨ e c c = ((1 / 2 : ℚ) : QCircle)) := by
    intro c hc
    have h2c_hom : e (2 • c) = e 0 := by
      ext x
      rw [map_zero, AddMonoidHom.zero_apply, hanti (2 • c) x, map_nsmul, ← hc x, h2diag x, neg_zero]
    exact ⟨hnd h2c_hom, two_torsion_qcircle_dichotomy (e c c) (h2diag c)⟩
  exact ⟨hcard, ⟨c₀, hc₀_wu, fun c' hc' => huniq c' c₀ hc' hc₀_wu⟩, hprops⟩

/-- Theorem 3 (`poonen_stoll_wu_deficiency_dichotomy`). -/
theorem poonen_stoll_wu_deficiency_dichotomy
    {A : Type*} [AddCommGroup A] [Finite A]
    (e : A →+ A →+ AddCircle (1 : ℚ))
    (hanti : ∀ x y : A, e x y = - e y x)
    (hnd : Function.Injective e)
    (c : A) (hc : ∀ x : A, e x x = e x c) :
    ((∃ k : ℕ, Nat.card A = k ^ 2) ↔ e c c = 0) ∧
    ((∃ k : ℕ, Nat.card A = 2 * k ^ 2) ↔ e c c = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) := by
  classical
  rcases diagonal_addMonoidHom_and_two_torsion e hanti with ⟨_, h2diag, ⟨φ, hφ⟩⟩
  have hφ_c : ∀ x : A, φ x = e x c := fun x => (hφ x).trans (hc x)
  have h2φ : ∀ x : A, 2 • φ x = 0 := fun x => by rw [hφ x]; exact h2diag x
  rcases (wu_element_exists_unique e hanti hnd).2.2 c hc with ⟨h2c, hdich⟩
  have hnd_left : ∀ x : A, (∀ y : A, e x y = 0) → x = 0 := by
    intro x hx
    apply hnd
    ext y
    rw [map_zero, AddMonoidHom.zero_apply, hx y]
  have hHalfToTwoSq : e c c = ((1 / 2 : ℚ) : QCircle) → ∃ k : ℕ, Nat.card A = 2 * k ^ 2 := by
    intro hcc_half
    have hφc_half : φ c = ((1 / 2 : ℚ) : QCircle) := by rw [hφ_c c, hcc_half]
    rcases two_torsion_hom_index_two φ h2φ c hφc_half with ⟨hcardA, hsplit⟩
    let B : AddSubgroup A := φ.ker
    let altB : AltPairing ↥B :=
      { toFun :=
          { toFun := fun y =>
              { toFun := fun z => e y.1 z.1
              , map_zero' := by simp
              , map_add' := fun _ _ => by simp }
          , map_zero' := by ext z; simp
          , map_add' := fun _ _ => by ext z; simp }
      , alternating := fun y => by
          change e y.1 y.1 = 0
          rw [← hφ y.1]
          exact y.2
      , nondeg_left := fun y hy => by
          apply Subtype.ext
          apply hnd_left y.1
          intro x
          have hyc : e y.1 c = 0 := by rw [← hφ_c y.1]; exact y.2
          rcases hsplit x with hxB | hxcB
          · exact hy ⟨x, hxB⟩
          · have hsub0 : e y.1 (x - c) = 0 := hy ⟨x - c, hxcB⟩
            have hx_eq : x = (x - c) + c := by abel
            rw [hx_eq, map_add, hsub0, hyc, add_zero] }
    rcases alternating_card_square ↥B altB with ⟨k, hkB⟩
    exact ⟨k, by rw [hcardA, hkB]⟩
  have hZeroToSq : e c c = 0 → ∃ k : ℕ, Nat.card A = k ^ 2 := by
    intro hcc0
    by_cases hc0 : c = 0
    · let altA : AltPairing A :=
        { toFun := e
        , alternating := fun x => by rw [hc x, hc0, map_zero]
        , nondeg_left := hnd_left }
      exact alternating_card_square A altA
    · have hex_ne : ∃ x₀ : A, φ x₀ ≠ 0 := by
        by_contra hall0
        have hall_z : ∀ x : A, φ x = 0 := fun x => not_ne_iff.mp (fun hne => hall0 ⟨x, hne⟩)
        have hc_zero : c = 0 := by
          apply hnd_left c
          intro x
          rw [hanti c x, ← hφ_c x, hall_z x, neg_zero]
        exact hc0 hc_zero
      rcases hex_ne with ⟨x₀, hx₀_ne⟩
      have hx₀_half : φ x₀ = ((1 / 2 : ℚ) : QCircle) := by
        rcases two_torsion_qcircle_dichotomy (φ x₀) (h2φ x₀) with h0 | hhalf
        · exact False.elim (hx₀_ne h0)
        · exact hhalf
      rcases two_torsion_hom_index_two φ h2φ x₀ hx₀_half with ⟨hcardA, hsplit⟩
      let B : AddSubgroup A := φ.ker
      have hc_memB : c ∈ B := by rw [AddMonoidHom.mem_ker, hφ_c c, hcc0]
      let cB : ↥B := ⟨c, hc_memB⟩
      have hcB_ne : cB ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      have h2cB : 2 • cB = 0 := Subtype.ext h2c
      let C : AddSubgroup ↥B := AddSubgroup.zmultiples cB
      let toC : Fin 2 → ↥C := fun i =>
        if i.val = 0 then 0 else ⟨cB, AddSubgroup.mem_zmultiples cB⟩
      have htoC_bij : Function.Bijective toC := by
        constructor
        · intro i j hij
          have hv := congrArg Subtype.val hij
          fin_cases i <;> fin_cases j
          · rfl
          · exfalso; exact hcB_ne hv.symm
          · exfalso; exact hcB_ne hv
          · rfl
        · rintro ⟨w, hw⟩
          rcases AddSubgroup.mem_zmultiples_iff.mp hw with ⟨k, rfl⟩
          have hdiv : 2 * (k / 2) + (k % 2) = k := Int.mul_ediv_add_emod k 2
          have hmod_cases : k % 2 = 0 ∨ k % 2 = 1 := by omega
          have h2z : (2 : ℤ) • cB = 0 := by
            change ((2 : ℕ) : ℤ) • cB = 0
            rw [natCast_zsmul]
            exact h2cB
          have hk_red : k • cB = (k % 2) • cB := by
            nth_rw 1 [← hdiv]
            rw [add_zsmul, mul_comm 2 (k / 2), mul_zsmul, h2z, zsmul_zero, zero_add]
          rcases hmod_cases with hr0 | hr1
          · refine ⟨0, Subtype.ext ?_⟩
            dsimp [toC]
            rw [hk_red, hr0, zero_zsmul]
          · refine ⟨1, Subtype.ext ?_⟩
            dsimp [toC]
            rw [hk_red, hr1, one_zsmul]
      have hcardC : Nat.card ↥C = 2 := by
        rw [← Nat.card_congr (Equiv.ofBijective toC htoC_bij), Nat.card_fin]
      have hcardB : Nat.card ↥B = 2 * Nat.card (↥B ⧸ C) := by
        have hLagB : Nat.card ↥C * Nat.card (↥B ⧸ C) = Nat.card ↥B := by
          simpa [AddSubgroup.index] using AddSubgroup.card_mul_index C
        rw [← hLagB, hcardC]
      let eB : ↥B →+ ↥B →+ QCircle :=
        { toFun := fun y =>
            { toFun := fun z => e y.1 z.1
            , map_zero' := by simp
            , map_add' := fun _ _ => by simp }
        , map_zero' := by ext z; simp
        , map_add' := fun _ _ => by ext z; simp }
      have hC_right : ∀ (y : ↥B), C ≤ (eB y).ker := by
        intro y w hw
        rcases AddSubgroup.mem_zmultiples_iff.mp hw with ⟨k, rfl⟩
        change e y.1 ((k • cB).1) = 0
        have hval : (k • cB).1 = k • c := rfl
        rw [hval, map_zsmul, ← hφ_c y.1, y.2, zsmul_zero]
      let eHalf : ↥B →+ ((↥B ⧸ C) →+ QCircle) :=
        { toFun := fun y => QuotientAddGroup.lift C (eB y) (hC_right y)
        , map_zero' := by ext z; simp [eB]
        , map_add' := by intro y₁ y₂; ext z; simp [eB] }
      have hC_left : C ≤ eHalf.ker := by
        intro w hw
        rw [AddMonoidHom.mem_ker]
        ext z
        change e w.1 z.1 = 0
        rcases AddSubgroup.mem_zmultiples_iff.mp hw with ⟨k, rfl⟩
        have hval : (k • cB).1 = k • c := rfl
        rw [hval, hanti (k • c) z.1, map_zsmul, ← hφ_c z.1, z.2, zsmul_zero, neg_zero]
      let eQ : (↥B ⧸ C) →+ (↥B ⧸ C) →+ QCircle :=
        QuotientAddGroup.lift C eHalf hC_left
      let altQ : AltPairing (↥B ⧸ C) :=
        { toFun := eQ
        , alternating := fun q => by
            rcases Quotient.exists_rep q with ⟨y, rfl⟩
            change e y.1 y.1 = 0
            rw [← hφ y.1]
            exact y.2
        , nondeg_left := fun q hq => by
            rcases Quotient.exists_rep q with ⟨y, rfl⟩
            have hyB : ∀ z : ↥B, e y.1 z.1 = 0 := fun z => hq (QuotientAddGroup.mk z)
            have h2x₀_memB : 2 • x₀ ∈ B := by
              rw [AddMonoidHom.mem_ker, map_nsmul, hx₀_half, two_smul_half]
            have h2_eyx₀ : 2 • (e y.1 x₀) = 0 := by
              rw [← map_nsmul]
              exact hyB ⟨2 • x₀, h2x₀_memB⟩
            apply (QuotientAddGroup.eq_zero_iff y).mpr
            rcases two_torsion_qcircle_dichotomy (e y.1 x₀) h2_eyx₀ with hyx0 | hyxhalf
            · have hy_zero : y.1 = 0 := by
                apply hnd_left y.1
                intro x
                rcases hsplit x with hxB | hxx₀B
                · exact hyB ⟨x, hxB⟩
                · have hsub0 : e y.1 (x - x₀) = 0 := hyB ⟨x - x₀, hxx₀B⟩
                  have hx_eq : x = (x - x₀) + x₀ := by abel
                  rw [hx_eq, map_add, hsub0, hyx0, add_zero]
              have hyB0 : y = 0 := Subtype.ext hy_zero
              rw [hyB0]
              exact C.zero_mem
            · have hy_eq_c : y.1 = c := by
                have hdiff0 : y.1 - c = 0 := by
                  apply hnd_left (y.1 - c)
                  intro x
                  have hcx0 : e c x₀ = ((1 / 2 : ℚ) : QCircle) := by
                    rw [hanti c x₀, ← hφ_c x₀, hx₀_half, neg_half_eq_half]
                  have hdiff_x₀ : e (y.1 - c) x₀ = 0 := by
                    rw [map_sub, AddMonoidHom.sub_apply, hyxhalf, hcx0, sub_self]
                  have hdiff_B : ∀ z : ↥B, e (y.1 - c) z.1 = 0 := by
                    intro z
                    rw [map_sub, AddMonoidHom.sub_apply, hyB z, hanti c z.1,
                      ← hφ_c z.1, z.2, neg_zero, sub_self]
                  rcases hsplit x with hxB | hxx₀B
                  · exact hdiff_B ⟨x, hxB⟩
                  · have hsub0 : e (y.1 - c) (x - x₀) = 0 := hdiff_B ⟨x - x₀, hxx₀B⟩
                    have hx_eq : x = (x - x₀) + x₀ := by abel
                    rw [hx_eq, map_add, hsub0, hdiff_x₀, add_zero]
                exact sub_eq_zero.mp hdiff0
              have hyBc : y = cB := Subtype.ext hy_eq_c
              rw [hyBc]
              exact AddSubgroup.mem_zmultiples cB }
      rcases alternating_card_square (↥B ⧸ C) altQ with ⟨m, hmQ⟩
      refine ⟨2 * m, ?_⟩
      rw [hcardA, hcardB, hmQ]
      ring
  have hposA : 0 < Nat.card A := Nat.card_pos
  constructor
  · constructor
    · intro hsq
      rcases hdich with h0 | hhalf
      · exact h0
      · exfalso
        exact not_sq_and_two_mul_sq (Nat.card A) hposA ⟨hsq, hHalfToTwoSq hhalf⟩
    · exact hZeroToSq
  · constructor
    · intro h2sq
      rcases hdich with h0 | hhalf
      · exfalso
        exact not_sq_and_two_mul_sq (Nat.card A) hposA ⟨hZeroToSq h0, h2sq⟩
      · exact hhalf
    · exact hHalfToTwoSq

private lemma zmod2_mul_val (a b : ZMod 2) : (a * b).val = a.val * b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_neg_eq_self (u : ZMod 2) : -u = u := by
  fin_cases u <;> rfl

private lemma zmod2HalfHom_eq_zero_iff (u : ZMod 2) : zmod2HalfHom u = 0 ↔ u = 0 := by
  have hu : u = 0 ∨ u = 1 := by revert u; decide
  rcases hu with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => map_zero zmod2HalfHom⟩
  · constructor
    · intro h
      have h1 : zmod2HalfHom 1 = ((1 / 2 : ℚ) : QCircle) := by
        change ((((1 : ZMod 2).val : ℚ) / 2 : ℚ) : QCircle) = ((1 / 2 : ℚ) : QCircle)
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        rw [hv1]; norm_num
      rw [h1] at h
      exact False.elim (half_ne_zero h)
    · intro h
      exact False.elim (one_ne_zero h)

/-- Theorem 4 (`witness_nonalternating_yet_square_order_zmod2_sq`). -/
theorem witness_nonalternating_yet_square_order_zmod2_sq :
    (∀ x y : ZMod 2 × ZMod 2,
      diagPairing2 x y =
        ((((x.1.val * y.1.val + x.2.val * y.2.val : ℚ) / 2 : ℚ)) : AddCircle (1 : ℚ))) ∧
    (∀ x y : ZMod 2 × ZMod 2, diagPairing2 x y = - diagPairing2 y x) ∧
    Function.Injective diagPairing2 ∧
    (∀ x : ZMod 2 × ZMod 2, diagPairing2 x x = diagPairing2 x (1, 1)) ∧
    ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 ∧
    diagPairing2 (1, 0) (1, 0) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
    diagPairing2 (1, 0) (1, 0) ≠ 0 ∧
    diagPairing2 (1, 1) (1, 1) = 0 ∧
    Nat.card (ZMod 2 × ZMod 2) = 2 ^ 2 := by
  have hformula : ∀ x y : ZMod 2 × ZMod 2,
      diagPairing2 x y =
        ((((x.1.val * y.1.val + x.2.val * y.2.val : ℚ) / 2 : ℚ)) : QCircle) := by
    intro x y
    change ((((x.1 * y.1).val : ℚ) / 2 : ℚ) : QCircle) +
        ((((x.2 * y.2).val : ℚ) / 2 : ℚ) : QCircle) = _
    rw [zmod2_mul_val x.1 y.1, zmod2_mul_val x.2 y.2, ← AddCircle.coe_add]
    push_cast
    rw [add_div]
  have hanti : ∀ x y : ZMod 2 × ZMod 2, diagPairing2 x y = - diagPairing2 y x := by
    intro x y
    change zmod2HalfHom (x.1 * y.1) + zmod2HalfHom (x.2 * y.2) =
      -(zmod2HalfHom (y.1 * x.1) + zmod2HalfHom (y.2 * x.2))
    rw [neg_add, ← map_neg, ← map_neg, zmod2_neg_eq_self, zmod2_neg_eq_self,
      mul_comm y.1 x.1, mul_comm y.2 x.2]
  have hinj : Function.Injective diagPairing2 := by
    intro x y hxy
    have hsub : diagPairing2 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 : diagPairing2 (x - y) (1, 0) = 0 := DFunLike.congr_fun hsub (1, 0)
    have h2 : diagPairing2 (x - y) (0, 1) = 0 := DFunLike.congr_fun hsub (0, 1)
    change zmod2HalfHom ((x - y).1 * 1) + zmod2HalfHom ((x - y).2 * 0) = 0 at h1
    change zmod2HalfHom ((x - y).1 * 0) + zmod2HalfHom ((x - y).2 * 1) = 0 at h2
    simp only [mul_one, mul_zero, map_zero, add_zero, zero_add] at h1 h2
    have hx1 : (x - y).1 = 0 := (zmod2HalfHom_eq_zero_iff _).mp h1
    have hx2 : (x - y).2 = 0 := (zmod2HalfHom_eq_zero_iff _).mp h2
    exact sub_eq_zero.mp (Prod.ext hx1 hx2)
  have hwu : ∀ x : ZMod 2 × ZMod 2, diagPairing2 x x = diagPairing2 x (1, 1) := by
    intro x
    have hidem : ∀ u : ZMod 2, u * u = u * 1 := fun u => by fin_cases u <;> rfl
    change zmod2HalfHom (x.1 * x.1) + zmod2HalfHom (x.2 * x.2) =
      zmod2HalfHom (x.1 * 1) + zmod2HalfHom (x.2 * 1)
    rw [hidem x.1, hidem x.2]
  have h10 : diagPairing2 (1, 0) (1, 0) = ((1 / 2 : ℚ) : QCircle) := by
    rw [hformula (1, 0) (1, 0)]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    rw [hv1, hv0]
    norm_num
  have h11_zero : diagPairing2 (1, 1) (1, 1) = 0 := by
    rw [hformula (1, 1) (1, 1)]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hv1]
    have h1eq : ((((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ)) / 2 : ℚ) = 1 := by
      norm_num
    rw [h1eq]
    exact AddCircle.coe_period (1 : ℚ)
  refine ⟨hformula, hanti, hinj, hwu, ?_, h10, ?_, h11_zero, ?_⟩
  · intro h0
    have : (1 : ZMod 2) = 0 := congrArg Prod.fst h0
    exact one_ne_zero this
  · rw [h10]; exact half_ne_zero
  · simp

/-- Theorem 5 (`witness_deficiency_nonsquare_zmod2_cubed_order_eight`). -/
theorem witness_deficiency_nonsquare_zmod2_cubed_order_eight :
    (∀ x y : ZMod 2 × ZMod 2 × ZMod 2,
      diagPairing3 x y =
        ((((x.1.val * y.1.val + x.2.1.val * y.2.1.val + x.2.2.val * y.2.2.val : ℚ) / 2 : ℚ)) :
          AddCircle (1 : ℚ))) ∧
    (∀ x y : ZMod 2 × ZMod 2 × ZMod 2, diagPairing3 x y = - diagPairing3 y x) ∧
    Function.Injective diagPairing3 ∧
    (∀ x : ZMod 2 × ZMod 2 × ZMod 2, diagPairing3 x x = diagPairing3 x (1, 1, 1)) ∧
    diagPairing3 (1, 1, 1) (1, 1, 1) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
    Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 2 * 2 ^ 2 ∧
    ¬ ∃ k : ℕ, Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = k ^ 2 := by
  have hformula : ∀ x y : ZMod 2 × ZMod 2 × ZMod 2,
      diagPairing3 x y =
        ((((x.1.val * y.1.val + x.2.1.val * y.2.1.val + x.2.2.val * y.2.2.val : ℚ) / 2 : ℚ)) :
          QCircle) := by
    intro x y
    change ((((x.1 * y.1).val : ℚ) / 2 : ℚ) : QCircle) +
        ((((x.2.1 * y.2.1).val : ℚ) / 2 : ℚ) : QCircle) +
        ((((x.2.2 * y.2.2).val : ℚ) / 2 : ℚ) : QCircle) = _
    rw [zmod2_mul_val x.1 y.1, zmod2_mul_val x.2.1 y.2.1, zmod2_mul_val x.2.2 y.2.2,
      ← AddCircle.coe_add, ← AddCircle.coe_add]
    push_cast
    rw [add_div, add_div]
  have hanti : ∀ x y : ZMod 2 × ZMod 2 × ZMod 2, diagPairing3 x y = - diagPairing3 y x := by
    intro x y
    change zmod2HalfHom (x.1 * y.1) + zmod2HalfHom (x.2.1 * y.2.1) + zmod2HalfHom (x.2.2 * y.2.2) =
      -(zmod2HalfHom (y.1 * x.1) + zmod2HalfHom (y.2.1 * x.2.1) + zmod2HalfHom (y.2.2 * x.2.2))
    rw [neg_add, neg_add, ← map_neg, ← map_neg, ← map_neg,
      zmod2_neg_eq_self, zmod2_neg_eq_self, zmod2_neg_eq_self,
      mul_comm y.1 x.1, mul_comm y.2.1 x.2.1, mul_comm y.2.2 x.2.2]
  have hinj : Function.Injective diagPairing3 := by
    intro x y hxy
    have hsub : diagPairing3 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 : diagPairing3 (x - y) (1, 0, 0) = 0 := DFunLike.congr_fun hsub (1, 0, 0)
    have h2 : diagPairing3 (x - y) (0, 1, 0) = 0 := DFunLike.congr_fun hsub (0, 1, 0)
    have h3 : diagPairing3 (x - y) (0, 0, 1) = 0 := DFunLike.congr_fun hsub (0, 0, 1)
    change zmod2HalfHom ((x - y).1 * 1) + zmod2HalfHom ((x - y).2.1 * 0) +
      zmod2HalfHom ((x - y).2.2 * 0) = 0 at h1
    change zmod2HalfHom ((x - y).1 * 0) + zmod2HalfHom ((x - y).2.1 * 1) +
      zmod2HalfHom ((x - y).2.2 * 0) = 0 at h2
    change zmod2HalfHom ((x - y).1 * 0) + zmod2HalfHom ((x - y).2.1 * 0) +
      zmod2HalfHom ((x - y).2.2 * 1) = 0 at h3
    simp only [mul_one, mul_zero, map_zero, add_zero, zero_add] at h1 h2 h3
    have hx1 : (x - y).1 = 0 := (zmod2HalfHom_eq_zero_iff _).mp h1
    have hx2 : (x - y).2.1 = 0 := (zmod2HalfHom_eq_zero_iff _).mp h2
    have hx3 : (x - y).2.2 = 0 := (zmod2HalfHom_eq_zero_iff _).mp h3
    exact sub_eq_zero.mp (Prod.ext hx1 (Prod.ext hx2 hx3))
  have hwu : ∀ x : ZMod 2 × ZMod 2 × ZMod 2, diagPairing3 x x = diagPairing3 x (1, 1, 1) := by
    intro x
    have hidem : ∀ u : ZMod 2, u * u = u * 1 := fun u => by fin_cases u <;> rfl
    change zmod2HalfHom (x.1 * x.1) + zmod2HalfHom (x.2.1 * x.2.1) + zmod2HalfHom (x.2.2 * x.2.2) =
      zmod2HalfHom (x.1 * 1) + zmod2HalfHom (x.2.1 * 1) + zmod2HalfHom (x.2.2 * 1)
    rw [hidem x.1, hidem x.2.1, hidem x.2.2]
  have h111 : diagPairing3 (1, 1, 1) (1, 1, 1) = ((1 / 2 : ℚ) : QCircle) := by
    rw [hformula (1, 1, 1) (1, 1, 1)]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hv1]
    have hsplit_32 : ((((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) +
        ((1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ)) / 2 : ℚ) = (1 / 2 : ℚ) + (1 : ℚ) := by
      norm_num
    rw [hsplit_32, AddCircle.coe_add_period]
  have hcard8 : Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 2 * 2 ^ 2 := by simp
  have hnotsq : ¬ ∃ k : ℕ, Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = k ^ 2 := by
    intro hsq
    exact not_sq_and_two_mul_sq (Nat.card (ZMod 2 × ZMod 2 × ZMod 2)) Nat.card_pos
      ⟨hsq, ⟨2, hcard8⟩⟩
  exact ⟨hformula, hanti, hinj, hwu, h111, hcard8, hnotsq⟩

/-- Theorem 6 (`isogeny_style_pairing_quotient_squareness_invariance`). -/
theorem isogeny_style_pairing_quotient_squareness_invariance
    {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] [Finite A] [Finite A']
    (φ : A →+ A')
    (h_ker_coker : Nat.card ↥φ.ker = Nat.card (A' ⧸ φ.range)) :
    Nat.card A = Nat.card A' ∧
    ((∃ k : ℕ, Nat.card A = k ^ 2) ↔ (∃ k : ℕ, Nat.card A' = k ^ 2)) ∧
    ((∃ k : ℕ, Nat.card A = 2 * k ^ 2) ↔ (∃ k : ℕ, Nat.card A' = 2 * k ^ 2)) := by
  have hLagA : Nat.card ↥φ.ker * Nat.card (A ⧸ φ.ker) = Nat.card A := by
    simpa [AddSubgroup.index] using AddSubgroup.card_mul_index φ.ker
  have hLagA' : Nat.card ↥φ.range * Nat.card (A' ⧸ φ.range) = Nat.card A' := by
    simpa [AddSubgroup.index] using AddSubgroup.card_mul_index φ.range
  have hQuotRange : Nat.card (A ⧸ φ.ker) = Nat.card ↥φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hEq : Nat.card A = Nat.card A' := by
    rw [← hLagA, ← hLagA', h_ker_coker, hQuotRange, mul_comm]
  exact ⟨hEq, by rw [hEq], by rw [hEq]⟩

-- ============================================================================
-- Private Engine II: Mumford-Moonen-Zarhin `sl_2^3` Representation & `Wedge^4`
-- ============================================================================

private def sl2HZ (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun r c => if r = c then (if spinBit i c then -1 else 1) else 0

private def sl2EZ (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun r c => if spinBit i c = true ∧ r = flipBit i c then 1 else 0

private def sl2FZ (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun r c => if spinBit i c = false ∧ r = flipBit i c then 1 else 0

private lemma mapMatrix_sl2HZ (i : Fin 3) :
    (Int.castRingHom ℚ).mapMatrix (sl2HZ i) = sl2H i := by
  ext r c
  change ((sl2HZ i r c : ℤ) : ℚ) = sl2H i r c
  dsimp [sl2HZ, sl2H]
  split_ifs <;> norm_num

private lemma mapMatrix_sl2EZ (i : Fin 3) :
    (Int.castRingHom ℚ).mapMatrix (sl2EZ i) = sl2E i := by
  ext r c
  change ((sl2EZ i r c : ℤ) : ℚ) = sl2E i r c
  dsimp [sl2EZ, sl2E]
  split_ifs <;> norm_num

private lemma mapMatrix_sl2FZ (i : Fin 3) :
    (Int.castRingHom ℚ).mapMatrix (sl2FZ i) = sl2F i := by
  ext r c
  change ((sl2FZ i r c : ℤ) : ℚ) = sl2F i r c
  dsimp [sl2FZ, sl2F]
  split_ifs <;> norm_num

private def matMul8Z (A B : Matrix (Fin 8) (Fin 8) ℤ) (r c : Fin 8) : ℤ :=
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c +
  A r 4 * B 4 c + A r 5 * B 5 c + A r 6 * B 6 c + A r 7 * B 7 c

private lemma mat8_mul_apply (A B : Matrix (Fin 8) (Fin 8) ℤ) (r c : Fin 8) :
    (A * B) r c = matMul8Z A B r c := by
  simp only [Matrix.mul_apply, Fin.sum_univ_eight, matMul8Z]

private def rawAllFin (n : ℕ) (p : ℕ → Bool) : Bool :=
  let rec loop : ℕ → Bool
    | 0 => true
    | k + 1 => loop k && p k
  loop n

private lemma rawAllFin_sound (n : ℕ) (p : ℕ → Bool) (h : rawAllFin n p = true) :
    ∀ x : Fin n, p x.val = true := by
  dsimp [rawAllFin] at h
  suffices ∀ m : ℕ, rawAllFin.loop p m = true → ∀ k : ℕ, k < m → p k = true by
    intro x; exact this n h x.val x.isLt
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro hm k hk
    simp only [rawAllFin.loop, Bool.and_eq_true] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hm.1 k hlt
    · exact hm.2

private def ofNat3 (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
private def ofNat8 (r : ℕ) : Fin 8 := ⟨r % 8, Nat.mod_lt _ (by decide)⟩

private lemma ofNat3_val (i : Fin 3) : ofNat3 i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma ofNat8_val (r : Fin 8) : ofNat8 r.val = r :=
  Fin.ext (Nat.mod_eq_of_lt r.isLt)

/-- Theorem 7 (`mumford_sl2_cubed_lie_relations_on_V8`). -/
theorem mumford_sl2_cubed_lie_relations_on_V8 :
    (∀ i : Fin 3,
      sl2H i * sl2E i - sl2E i * sl2H i = (2 : ℚ) • sl2E i ∧
      sl2H i * sl2F i - sl2F i * sl2H i = (-2 : ℚ) • sl2F i ∧
      sl2E i * sl2F i - sl2F i * sl2E i = sl2H i) ∧
    (∀ i j : Fin 3, i ≠ j →
      sl2H i * sl2H j - sl2H j * sl2H i = 0 ∧
      sl2H i * sl2E j - sl2E j * sl2H i = 0 ∧
      sl2H i * sl2F j - sl2F j * sl2H i = 0 ∧
      sl2E i * sl2E j - sl2E j * sl2E i = 0 ∧
      sl2E i * sl2F j - sl2F j * sl2E i = 0 ∧
      sl2F i * sl2F j - sl2F j * sl2F i = 0) := by
  have hZ_same : ∀ i : Fin 3,
      sl2HZ i * sl2EZ i - sl2EZ i * sl2HZ i = (2 : ℤ) • sl2EZ i ∧
      sl2HZ i * sl2FZ i - sl2FZ i * sl2HZ i = (-2 : ℤ) • sl2FZ i ∧
      sl2EZ i * sl2FZ i - sl2FZ i * sl2EZ i = sl2HZ i := by
    let chkSame (i r c : ℕ) : Bool :=
      let fi := ofNat3 i
      let fr := ofNat8 r
      let fc := ofNat8 c
      ((matMul8Z (sl2HZ fi) (sl2EZ fi) fr fc - matMul8Z (sl2EZ fi) (sl2HZ fi) fr fc == 2 * sl2EZ fi fr fc) &&
       (matMul8Z (sl2HZ fi) (sl2FZ fi) fr fc - matMul8Z (sl2FZ fi) (sl2HZ fi) fr fc == -2 * sl2FZ fi fr fc)) &&
       (matMul8Z (sl2EZ fi) (sl2FZ fi) fr fc - matMul8Z (sl2FZ fi) (sl2EZ fi) fr fc == sl2HZ fi fr fc)
    have hbool : rawAllFin 3 (fun i => rawAllFin 8 (fun r => rawAllFin 8 (fun c => chkSame i r c))) = true := rfl
    have hent : ∀ (i : Fin 3) (r c : Fin 8),
        matMul8Z (sl2HZ i) (sl2EZ i) r c - matMul8Z (sl2EZ i) (sl2HZ i) r c = 2 * sl2EZ i r c ∧
        matMul8Z (sl2HZ i) (sl2FZ i) r c - matMul8Z (sl2FZ i) (sl2HZ i) r c = -2 * sl2FZ i r c ∧
        matMul8Z (sl2EZ i) (sl2FZ i) r c - matMul8Z (sl2FZ i) (sl2EZ i) r c = sl2HZ i r c := by
      intro i r c
      have h1 := rawAllFin_sound 3 _ hbool i
      have h2 := rawAllFin_sound 8 _ h1 r
      have h3 := rawAllFin_sound 8 _ h2 c
      dsimp [chkSame] at h3
      rw [ofNat3_val i, ofNat8_val r, ofNat8_val c] at h3
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨h3.1.1, h3.1.2, h3.2⟩
    intro i
    refine ⟨Matrix.ext fun r c => ?_, Matrix.ext fun r c => ?_, Matrix.ext fun r c => ?_⟩
    · simp only [Matrix.sub_apply, Matrix.smul_apply, mat8_mul_apply, zsmul_eq_mul]
      exact (hent i r c).1
    · simp only [Matrix.sub_apply, Matrix.smul_apply, mat8_mul_apply, zsmul_eq_mul]
      exact (hent i r c).2.1
    · simp only [Matrix.sub_apply, mat8_mul_apply]
      exact (hent i r c).2.2
  have hZ_diff : ∀ i j : Fin 3, i ≠ j →
      sl2HZ i * sl2HZ j - sl2HZ j * sl2HZ i = (0 : Matrix (Fin 8) (Fin 8) ℤ) ∧
      sl2HZ i * sl2EZ j - sl2EZ j * sl2HZ i = (0 : Matrix (Fin 8) (Fin 8) ℤ) ∧
      sl2HZ i * sl2FZ j - sl2FZ j * sl2HZ i = (0 : Matrix (Fin 8) (Fin 8) ℤ) ∧
      sl2EZ i * sl2EZ j - sl2EZ j * sl2EZ i = (0 : Matrix (Fin 8) (Fin 8) ℤ) ∧
      sl2EZ i * sl2FZ j - sl2FZ j * sl2EZ i = (0 : Matrix (Fin 8) (Fin 8) ℤ) ∧
      sl2FZ i * sl2FZ j - sl2FZ j * sl2FZ i = (0 : Matrix (Fin 8) (Fin 8) ℤ) := by
    let chkDiff (i j r c : ℕ) : Bool :=
      let fi := ofNat3 i
      let fj := ofNat3 j
      let fr := ofNat8 r
      let fc := ofNat8 c
      (i == j) || (
        (((((matMul8Z (sl2HZ fi) (sl2HZ fj) fr fc - matMul8Z (sl2HZ fj) (sl2HZ fi) fr fc == 0) &&
            (matMul8Z (sl2HZ fi) (sl2EZ fj) fr fc - matMul8Z (sl2EZ fj) (sl2HZ fi) fr fc == 0)) &&
           (matMul8Z (sl2HZ fi) (sl2FZ fj) fr fc - matMul8Z (sl2FZ fj) (sl2HZ fi) fr fc == 0)) &&
          (matMul8Z (sl2EZ fi) (sl2EZ fj) fr fc - matMul8Z (sl2EZ fj) (sl2EZ fi) fr fc == 0)) &&
         (matMul8Z (sl2EZ fi) (sl2FZ fj) fr fc - matMul8Z (sl2FZ fj) (sl2EZ fi) fr fc == 0)) &&
        (matMul8Z (sl2FZ fi) (sl2FZ fj) fr fc - matMul8Z (sl2FZ fj) (sl2FZ fi) fr fc == 0))
    have hbool : rawAllFin 3 (fun i => rawAllFin 3 (fun j => rawAllFin 8 (fun r => rawAllFin 8 (fun c => chkDiff i j r c)))) = true := rfl
    have hent : ∀ (i j : Fin 3), i ≠ j → ∀ (r c : Fin 8),
        matMul8Z (sl2HZ i) (sl2HZ j) r c - matMul8Z (sl2HZ j) (sl2HZ i) r c = 0 ∧
        matMul8Z (sl2HZ i) (sl2EZ j) r c - matMul8Z (sl2EZ j) (sl2HZ i) r c = 0 ∧
        matMul8Z (sl2HZ i) (sl2FZ j) r c - matMul8Z (sl2FZ j) (sl2HZ i) r c = 0 ∧
        matMul8Z (sl2EZ i) (sl2EZ j) r c - matMul8Z (sl2EZ j) (sl2EZ i) r c = 0 ∧
        matMul8Z (sl2EZ i) (sl2FZ j) r c - matMul8Z (sl2FZ j) (sl2EZ i) r c = 0 ∧
        matMul8Z (sl2FZ i) (sl2FZ j) r c - matMul8Z (sl2FZ j) (sl2FZ i) r c = 0 := by
      intro i j hij r c
      have h1 := rawAllFin_sound 3 _ hbool i
      have h2 := rawAllFin_sound 3 _ h1 j
      have h3 := rawAllFin_sound 8 _ h2 r
      have h4 := rawAllFin_sound 8 _ h3 c
      dsimp [chkDiff] at h4
      rw [ofNat3_val i, ofNat3_val j, ofNat8_val r, ofNat8_val c] at h4
      have hneq : (i.val == j.val) = false :=
        Bool.eq_false_iff.mpr fun h => hij (Fin.ext (beq_iff_eq.mp h))
      rw [hneq, Bool.false_or] at h4
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      exact ⟨h4.1.1.1.1.1, h4.1.1.1.1.2, h4.1.1.1.2, h4.1.1.2, h4.1.2, h4.2⟩
    intro i j hij
    refine ⟨Matrix.ext fun r c => ?_, Matrix.ext fun r c => ?_, Matrix.ext fun r c => ?_,
            Matrix.ext fun r c => ?_, Matrix.ext fun r c => ?_, Matrix.ext fun r c => ?_⟩
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat8_mul_apply]
      exact (hent i j hij r c).1
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat8_mul_apply]
      exact (hent i j hij r c).2.1
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat8_mul_apply]
      exact (hent i j hij r c).2.2.1
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat8_mul_apply]
      exact (hent i j hij r c).2.2.2.1
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat8_mul_apply]
      exact (hent i j hij r c).2.2.2.2.1
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat8_mul_apply]
      exact (hent i j hij r c).2.2.2.2.2
  let Φ : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  constructor
  · intro i
    rcases hZ_same i with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have hm := congrArg Φ h1
      simp only [Φ, map_sub, map_mul, mapMatrix_sl2HZ, mapMatrix_sl2EZ] at hm
      rw [hm]
      ext r c
      have hrc := congrFun (congrFun (mapMatrix_sl2EZ i) r) c
      change (((((2 : ℤ) • sl2EZ i) r c : ℤ) : ℚ)) = ((2 : ℚ) • sl2E i) r c
      rw [Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul,
          Int.cast_mul, Int.cast_ofNat, ← hrc]
      rfl
    · have hm := congrArg Φ h2
      simp only [Φ, map_sub, map_mul, mapMatrix_sl2HZ, mapMatrix_sl2FZ] at hm
      rw [hm]
      ext r c
      have hrc := congrFun (congrFun (mapMatrix_sl2FZ i) r) c
      change (((((-2 : ℤ) • sl2FZ i) r c : ℤ) : ℚ)) = ((-2 : ℚ) • sl2F i) r c
      rw [Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul,
          Int.cast_mul, Int.cast_neg, Int.cast_ofNat, ← hrc]
      rfl
    · have hm := congrArg Φ h3
      simp only [Φ, map_sub, map_mul, mapMatrix_sl2HZ, mapMatrix_sl2EZ, mapMatrix_sl2FZ] at hm
      exact hm
  · intro i j hij
    rcases hZ_diff i j hij with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Φ, map_sub, map_mul, map_zero, mapMatrix_sl2HZ] using congrArg Φ h1
    · simpa only [Φ, map_sub, map_mul, map_zero, mapMatrix_sl2HZ, mapMatrix_sl2EZ] using congrArg Φ h2
    · simpa only [Φ, map_sub, map_mul, map_zero, mapMatrix_sl2HZ, mapMatrix_sl2FZ] using congrArg Φ h3
    · simpa only [Φ, map_sub, map_mul, map_zero, mapMatrix_sl2EZ] using congrArg Φ h4
    · simpa only [Φ, map_sub, map_mul, map_zero, mapMatrix_sl2EZ, mapMatrix_sl2FZ] using congrArg Φ h5
    · simpa only [Φ, map_sub, map_mul, map_zero, mapMatrix_sl2FZ] using congrArg Φ h6

private lemma exists_diff_spinBit {r s : Fin 8} (hne : r ≠ s) :
    ∃ i : Fin 3, spinBit i r ≠ spinBit i s := by
  by_contra hall
  have hEq : ∀ i : Fin 3, spinBit i r = spinBit i s := fun i =>
    not_ne_iff.mp (fun h => hall ⟨i, h⟩)
  have hdec : ∀ a b : Fin 8, (∀ i : Fin 3, spinBit i a = spinBit i b) → a = b := by decide
  exact hne (hdec r s hEq)

private lemma flipBit_involutive (i : Fin 3) (b : Fin 8) :
    flipBit i (flipBit i b) = b := by
  revert i b; decide

private lemma spinBit_flipBit (i : Fin 3) (b : Fin 8) :
    spinBit i (flipBit i b) = !spinBit i b := by
  revert i b; decide

/-- Theorem 8 (`mumford_endomorphism_triviality_no_cm_no_qm`). -/
theorem mumford_endomorphism_triviality_no_cm_no_qm (T : Matrix (Fin 8) (Fin 8) ℚ) :
    (∀ i : Fin 3,
      T * sl2H i = sl2H i * T ∧
      T * sl2E i = sl2E i * T ∧
      T * sl2F i = sl2F i * T) ↔
    ∃ c : ℚ, T = c • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
  constructor
  · intro hcomm
    have hoff : ∀ r s : Fin 8, r ≠ s → T r s = 0 := by
      intro r s hne
      rcases exists_diff_spinBit hne with ⟨i, hbit⟩
      have hHi := congrFun (congrFun (hcomm i).1 r) s
      have hL : (T * sl2H i) r s = T r s * (if spinBit i s then -1 else 1) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single s]
        · simp [sl2H]
        · intro k _ hks; simp [sl2H, hks]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
      have hR : (sl2H i * T) r s = (if spinBit i r then -1 else 1) * T r s := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [sl2H]
        · intro k _ hkr; simp [sl2H, Ne.symm hkr]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ r))
      rw [hL, hR] at hHi
      cases hbr : spinBit i r <;> cases hbs : spinBit i s
      · exact False.elim (hbit (hbr.trans hbs.symm))
      · rw [hbr, hbs] at hHi; simp at hHi; linarith
      · rw [hbr, hbs] at hHi; simp at hHi; linarith
      · exact False.elim (hbit (hbr.trans hbs.symm))
    have hdiag_step : ∀ (i : Fin 3) (b : Fin 8), spinBit i b = true →
        T b b = T (flipBit i b) (flipBit i b) := by
      intro i b hb
      let b' := flipBit i b
      have hEi := congrFun (congrFun (hcomm i).2.1 b') b
      have hL : (T * sl2E i) b' b = T b' b' := by
        rw [Matrix.mul_apply, Finset.sum_eq_single b']
        · simp [sl2E, hb, b']
        · intro k _ hkb'; simp [sl2E, hkb', b']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ b'))
      have hR : (sl2E i * T) b' b = T b b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single b]
        · simp [sl2E, hb, b']
        · intro k _ hkb
          have hnot : ¬ (spinBit i k = true ∧ b' = flipBit i k) := by
            rintro ⟨_, hEq⟩
            have hfk := congrArg (flipBit i) hEq
            rw [flipBit_involutive i b, flipBit_involutive i k] at hfk
            exact hkb hfk.symm
          simp [sl2E, hnot]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
      linarith
    have hdiag : ∀ b : Fin 8, T b b = T 0 0 := by
      intro b
      fin_cases b
      · rfl
      · exact hdiag_step 2 1 rfl
      · exact hdiag_step 1 2 rfl
      · exact (hdiag_step 2 3 rfl).trans (hdiag_step 1 2 rfl)
      · exact hdiag_step 0 4 rfl
      · exact (hdiag_step 2 5 rfl).trans (hdiag_step 0 4 rfl)
      · exact (hdiag_step 1 6 rfl).trans (hdiag_step 0 4 rfl)
      · exact (hdiag_step 2 7 rfl).trans ((hdiag_step 1 6 rfl).trans (hdiag_step 0 4 rfl))
    refine ⟨T 0 0, ?_⟩
    ext r s
    by_cases hrs : r = s
    · subst hrs; simp [hdiag r]
    · simp [hoff r s hrs, Matrix.one_apply, hrs]
  · rintro ⟨c, rfl⟩ i
    simp [Matrix.smul_mul, Matrix.mul_smul]

-- ============================================================================
-- Depth-64 Fast Integer `sumQuads` & Totally-Alternating 4-Tensor Engine
-- ============================================================================

private def sumFinAux (n : ℕ) (f : Fin n → ℤ) : (k : ℕ) → k ≤ n → ℤ
  | 0, _ => 0
  | k + 1, hk => sumFinAux n f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

private lemma sumFinAux_castSucc (n : ℕ) (f : Fin (n + 1) → ℤ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      sumFinAux n (fun i => f i.castSucc) k hk =
        sumFinAux (n + 1) f k (Nat.le_succ_of_le hk) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    dsimp [sumFinAux]
    rw [ih (Nat.le_of_succ_le hk)]

private lemma finset_sum_eq_sumFinAux :
    ∀ (n : ℕ) (f : Fin n → ℤ), (∑ i : Fin n, f i) = sumFinAux n f n (le_refl n) := by
  intro n
  induction n with
  | zero => intro f; simp [sumFinAux]
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ih (fun i => f i.castSucc), sumFinAux_castSucc]
    rfl

private def fastSumQuadsZ (n : ℕ) (f : Quad n → ℤ) : ℤ :=
  sumFinAux n (fun i₀ =>
    sumFinAux n (fun i₁ =>
      if h₀₁ : i₀ < i₁ then
        sumFinAux n (fun i₂ =>
          if h₁₂ : i₁ < i₂ then
            sumFinAux n (fun i₃ =>
              if h₂₃ : i₂ < i₃ then
                f ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃⟩
              else 0) n (le_refl n)
          else 0) n (le_refl n)
      else 0) n (le_refl n)) n (le_refl n)

private lemma sumQuads_int_eq_fast (n : ℕ) (f : Quad n → ℤ) :
    sumQuads f = fastSumQuadsZ n f := by
  dsimp [sumQuads, fastSumQuadsZ]
  rw [finset_sum_eq_sumFinAux]
  congr 1; ext i₀
  rw [finset_sum_eq_sumFinAux]
  congr 1; ext i₁
  split_ifs with h₀₁
  · rw [finset_sum_eq_sumFinAux]
    congr 1; ext i₂
    split_ifs with h₁₂
    · rw [finset_sum_eq_sumFinAux]
    · rfl
  · rfl

private lemma sumQuads_nat_cast_int (n : ℕ) (f : Quad n → ℕ) :
    ((sumQuads f : ℕ) : ℤ) = fastSumQuadsZ n (fun q => (f q : ℤ)) := by
  rw [← sumQuads_int_eq_fast]
  dsimp [sumQuads]
  push_cast
  apply Finset.sum_congr rfl; intro i₀ _
  apply Finset.sum_congr rfl; intro i₁ _
  split_ifs with h₀₁
  · push_cast
    apply Finset.sum_congr rfl; intro i₂ _
    split_ifs with h₁₂
    · push_cast
      apply Finset.sum_congr rfl; intro i₃ _
      split_ifs <;> simp
    · simp
  · simp

private lemma sumQuads_intCast_rat {n : ℕ} (f : Quad n → ℤ) :
    sumQuads (fun q => (f q : ℚ)) = ((fastSumQuadsZ n f : ℤ) : ℚ) := by
  rw [← sumQuads_int_eq_fast]
  dsimp [sumQuads]
  push_cast
  apply Finset.sum_congr rfl; intro i₀ _
  apply Finset.sum_congr rfl; intro i₁ _
  split_ifs with h₀₁
  · push_cast
    apply Finset.sum_congr rfl; intro i₂ _
    split_ifs with h₁₂
    · push_cast
      apply Finset.sum_congr rfl; intro i₃ _
      split_ifs <;> simp
    · simp
  · simp

private lemma dotWedge4_intCast {n : ℕ} (α β : Quad n → ℤ) :
    dotWedge4 (fun q => (α q : ℚ)) (fun q => (β q : ℚ)) =
      ((fastSumQuadsZ n (fun q => α q * β q) : ℤ) : ℚ) := by
  dsimp [dotWedge4]
  simpa using sumQuads_intCast_rat (fun q => α q * β q)

private lemma sumQuads_add {n : ℕ} (f g : Quad n → ℚ) :
    sumQuads (fun q => f q + g q) = sumQuads f + sumQuads g := by
  dsimp [sumQuads]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i₀ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i₁ _
  split_ifs with h₀₁
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i₂ _
    split_ifs with h₁₂
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i₃ _
      split_ifs <;> ring
    · ring
  · ring

private lemma sumQuads_smul {n : ℕ} (c : ℚ) (f : Quad n → ℚ) :
    sumQuads (fun q => c * f q) = c * sumQuads f := by
  dsimp [sumQuads]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i₀ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i₁ _
  split_ifs with h₀₁
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i₂ _
    split_ifs with h₁₂
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i₃ _
      split_ifs <;> ring
    · ring
  · ring

private lemma sumQuads_zero {n : ℕ} : sumQuads (n := n) (fun _ => (0 : ℚ)) = 0 := by
  dsimp [sumQuads]
  apply Finset.sum_eq_zero; intro i₀ _
  apply Finset.sum_eq_zero; intro i₁ _
  split_ifs with h₀₁
  · apply Finset.sum_eq_zero; intro i₂ _
    split_ifs with h₁₂
    · apply Finset.sum_eq_zero; intro i₃ _
      split_ifs <;> rfl
    · rfl
  · rfl

private lemma dotWedge4_add_right {n : ℕ} (α β₁ β₂ : Wedge4 n) :
    dotWedge4 α (β₁ + β₂) = dotWedge4 α β₁ + dotWedge4 α β₂ := by
  dsimp [dotWedge4]
  have h : (fun q => α q * (β₁ q + β₂ q)) = (fun q => α q * β₁ q + α q * β₂ q) := by
    ext q; ring
  change sumQuads (fun q => α q * (β₁ q + β₂ q)) = _
  rw [h, sumQuads_add]

private lemma dotWedge4_smul_right {n : ℕ} (c : ℚ) (α β : Wedge4 n) :
    dotWedge4 α (c • β) = c * dotWedge4 α β := by
  dsimp [dotWedge4]
  have h : (fun q => α q * (c * β q)) = (fun q => c * (α q * β q)) := by
    ext q; ring
  change sumQuads (fun q => α q * (c * β q)) = _
  rw [h, sumQuads_smul]

private lemma dotWedge4_comm {n : ℕ} (α β : Wedge4 n) :
    dotWedge4 α β = dotWedge4 β α := by
  dsimp [dotWedge4]
  congr 1; ext q; ring

private lemma dotWedge4_zero_right {n : ℕ} (α : Wedge4 n) :
    dotWedge4 α 0 = 0 := by
  dsimp [dotWedge4]
  have h : (fun q : Quad n => α q * (0 : ℚ)) = (fun _ => 0) := by ext q; ring
  change sumQuads (fun q => α q * 0) = 0
  rw [h, sumQuads_zero]

private lemma dotWedge4_finset_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (α : Wedge4 n) (f : ι → Wedge4 n) :
    dotWedge4 α (∑ i ∈ s, f i) = ∑ i ∈ s, dotWedge4 α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotWedge4_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, dotWedge4_add_right, ih, Finset.sum_insert ha]

private structure IsAlt4Q {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℚ) : Prop where
  swap01 : ∀ a b c d, F b a c d = - F a b c d
  swap12 : ∀ a b c d, F a c b d = - F a b c d
  swap23 : ∀ a b c d, F a b d c = - F a b c d
  eq01 : ∀ a c d, F a a c d = 0
  eq12 : ∀ a b d, F a b b d = 0
  eq23 : ∀ a b c, F a b c c = 0

private lemma isAlt4Q_swap02 {n : ℕ} {F : Fin n → Fin n → Fin n → Fin n → ℚ}
    (hF : IsAlt4Q F) (a b c d : Fin n) : F c b a d = - F a b c d := by
  rw [hF.swap01 b c a d, hF.swap12 b a c d, hF.swap01 a b c d]
  ring

private lemma isAlt4Q_swap13 {n : ℕ} {F : Fin n → Fin n → Fin n → Fin n → ℚ}
    (hF : IsAlt4Q F) (a b c d : Fin n) : F a d c b = - F a b c d := by
  rw [hF.swap12 a c d b, hF.swap23 a c b d, hF.swap12 a b c d]
  ring

private lemma evalAlt4_quad {n : ℕ} (α : Wedge4 n) (q : Quad n) :
    evalAlt4 α q.i₀ q.i₁ q.i₂ q.i₃ = α q := by
  have h10 : ¬ (q.i₁ < q.i₀) := not_lt_of_gt q.h₀₁
  have h32 : ¬ (q.i₃ < q.i₂) := not_lt_of_gt q.h₂₃
  have h20 : ¬ (q.i₂ < q.i₀) := not_lt_of_gt (lt_trans q.h₀₁ q.h₁₂)
  have h31 : ¬ (q.i₃ < q.i₁) := not_lt_of_gt (lt_trans q.h₁₂ q.h₂₃)
  have h21 : ¬ (q.i₂ < q.i₁) := not_lt_of_gt q.h₁₂
  dsimp [evalAlt4, sort2]
  simp only [h10, h32, h20, h31, h21, ↓reduceIte, q.h₀₁, q.h₁₂, q.h₂₃, ↓reduceDIte]
  rfl

private lemma evalAlt4_of_isAlt4Q {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → ℚ) (hF : IsAlt4Q F)
    (a b c d : Fin n) :
    evalAlt4 (fun q => F q.i₀ q.i₁ q.i₂ q.i₃) a b c d = F a b c d := by
  let sgn (p : Bool) (v : ℚ) : ℚ := if p then -v else v
  have hsgn_not : ∀ (p : Bool) (v : ℚ), sgn (!p) (-v) = sgn p v := by
    intro p v; cases p <;> simp [sgn]
  have hsgn_zero : ∀ p : Bool, sgn p 0 = 0 := fun p => by cases p <;> simp [sgn]
  dsimp only [evalAlt4]
  have h1 : (sort2 a b false).1 ≤ (sort2 a b false).2.1 ∧
      sgn (sort2 a b false).2.2 (F (sort2 a b false).1 (sort2 a b false).2.1 c d) = F a b c d := by
    dsimp [sort2]
    split_ifs with hlt
    · exact ⟨le_of_lt hlt, by simp [sgn, hF.swap01 a b c d]⟩
    · exact ⟨le_of_not_gt hlt, rfl⟩
  set x₀ := (sort2 a b false).1
  set x₁ := (sort2 a b false).2.1
  set p₁ := (sort2 a b false).2.2
  have h2 : (sort2 c d p₁).1 ≤ (sort2 c d p₁).2.1 ∧
      sgn (sort2 c d p₁).2.2 (F x₀ x₁ (sort2 c d p₁).1 (sort2 c d p₁).2.1) = F a b c d := by
    dsimp [sort2]
    split_ifs with hlt
    · refine ⟨le_of_lt hlt, ?_⟩
      rw [hF.swap23 x₀ x₁ c d, hsgn_not p₁]
      exact h1.2
    · exact ⟨le_of_not_gt hlt, h1.2⟩
  set x₂ := (sort2 c d p₁).1
  set x₃ := (sort2 c d p₁).2.1
  set p₂ := (sort2 c d p₁).2.2
  have h3 : (sort2 x₀ x₂ p₂).1 ≤ x₁ ∧ (sort2 x₀ x₂ p₂).1 ≤ x₃ ∧
      (sort2 x₀ x₂ p₂).1 ≤ (sort2 x₀ x₂ p₂).2.1 ∧
      ((sort2 x₀ x₂ p₂).2.1 ≤ x₁ ∨ (sort2 x₀ x₂ p₂).2.1 ≤ x₃) ∧
      sgn (sort2 x₀ x₂ p₂).2.2 (F (sort2 x₀ x₂ p₂).1 x₁ (sort2 x₀ x₂ p₂).2.1 x₃) = F a b c d := by
    dsimp [sort2]
    split_ifs with hlt
    · refine ⟨le_trans (le_of_lt hlt) h1.1, h2.1, le_of_lt hlt, Or.inl h1.1, ?_⟩
      rw [isAlt4Q_swap02 hF x₀ x₁ x₂ x₃, hsgn_not p₂]
      exact h2.2
    · exact ⟨h1.1, le_trans (le_of_not_gt hlt) h2.1, le_of_not_gt hlt, Or.inr h2.1, h2.2⟩
  set y₀ := (sort2 x₀ x₂ p₂).1
  set u₂ := (sort2 x₀ x₂ p₂).2.1
  set p₃ := (sort2 x₀ x₂ p₂).2.2
  have h4 : y₀ ≤ (sort2 x₁ x₃ p₃).1 ∧ y₀ ≤ u₂ ∧
      (sort2 x₁ x₃ p₃).1 ≤ (sort2 x₁ x₃ p₃).2.1 ∧
      u₂ ≤ (sort2 x₁ x₃ p₃).2.1 ∧
      sgn (sort2 x₁ x₃ p₃).2.2 (F y₀ (sort2 x₁ x₃ p₃).1 u₂ (sort2 x₁ x₃ p₃).2.1) = F a b c d := by
    dsimp [sort2]
    split_ifs with hlt
    · have hu2 : u₂ ≤ x₁ := by
        rcases h3.2.2.2.1 with hle1 | hle3
        · exact hle1
        · exact le_trans hle3 (le_of_lt hlt)
      refine ⟨h3.2.1, h3.2.2.1, le_of_lt hlt, hu2, ?_⟩
      rw [isAlt4Q_swap13 hF y₀ x₁ u₂ x₃, hsgn_not p₃]
      exact h3.2.2.2.2
    · have hu2 : u₂ ≤ x₃ := by
        rcases h3.2.2.2.1 with hle1 | hle3
        · exact le_trans hle1 (le_of_not_gt hlt)
        · exact hle3
      exact ⟨h3.1, h3.2.2.1, le_of_not_gt hlt, hu2, h3.2.2.2.2⟩
  set u₁ := (sort2 x₁ x₃ p₃).1
  set y₃ := (sort2 x₁ x₃ p₃).2.1
  set p₄ := (sort2 x₁ x₃ p₃).2.2
  have h5 : y₀ ≤ (sort2 u₁ u₂ p₄).1 ∧
      (sort2 u₁ u₂ p₄).1 ≤ (sort2 u₁ u₂ p₄).2.1 ∧
      (sort2 u₁ u₂ p₄).2.1 ≤ y₃ ∧
      sgn (sort2 u₁ u₂ p₄).2.2 (F y₀ (sort2 u₁ u₂ p₄).1 (sort2 u₁ u₂ p₄).2.1 y₃) = F a b c d := by
    dsimp [sort2]
    split_ifs with hlt
    · refine ⟨h4.2.1, le_of_lt hlt, h4.2.2.1, ?_⟩
      rw [hF.swap12 y₀ u₁ u₂ y₃, hsgn_not p₄]
      exact h4.2.2.2.2
    · exact ⟨h4.1, le_of_not_gt hlt, h4.2.2.2.1, h4.2.2.2.2⟩
  set y₁ := (sort2 u₁ u₂ p₄).1
  set y₂ := (sort2 u₁ u₂ p₄).2.1
  set p₅ := (sort2 u₁ u₂ p₄).2.2
  by_cases h₀₁ : y₀ < y₁
  · rw [dif_pos h₀₁]
    by_cases h₁₂ : y₁ < y₂
    · rw [dif_pos h₁₂]
      by_cases h₂₃ : y₂ < y₃
      · rw [dif_pos h₂₃]
        exact h5.2.2.2
      · rw [dif_neg h₂₃]
        have hy23 : y₂ = y₃ := le_antisymm h5.2.2.1 (le_of_not_gt h₂₃)
        rw [← h5.2.2.2, hy23, hF.eq23, hsgn_zero]
    · rw [dif_neg h₁₂]
      have hy12 : y₁ = y₂ := le_antisymm h5.2.1 (le_of_not_gt h₁₂)
      rw [← h5.2.2.2, hy12, hF.eq12, hsgn_zero]
  · rw [dif_neg h₀₁]
    have hy01 : y₀ = y₁ := le_antisymm h5.1 (le_of_not_gt h₀₁)
    rw [← h5.2.2.2, hy01, hF.eq01, hsgn_zero]

private def shuffleLift4Q {n : ℕ} (K : Fin n → Fin n → Fin n → Fin n → ℚ)
    (a b c d : Fin n) : ℚ :=
  K a b c d - K a c b d + K a d b c + K b c a d - K b d a c + K c d a b

private lemma isAlt4Q_shuffleLift4Q {n : ℕ}
    (K : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hL_skew : ∀ a b c d, K b a c d = - K a b c d)
    (hL_diag : ∀ a c d, K a a c d = 0)
    (hR_skew : ∀ a b c d, K a b d c = - K a b c d)
    (hR_diag : ∀ a b c, K a b c c = 0) :
    IsAlt4Q (shuffleLift4Q K) := by
  refine
    { swap01 := fun a b c d => by
        dsimp [shuffleLift4Q]
        rw [hL_skew a b c d, hR_skew c d a b]
        ring
    , swap12 := fun a b c d => by
        dsimp [shuffleLift4Q]
        rw [hL_skew b c a d, hR_skew a d b c]
        ring
    , swap23 := fun a b c d => by
        dsimp [shuffleLift4Q]
        rw [hR_skew a b c d, hL_skew c d a b]
        ring
    , eq01 := fun a c d => by
        dsimp [shuffleLift4Q]
        rw [hL_diag a c d, hR_diag c d a]
        ring
    , eq12 := fun a b d => by
        dsimp [shuffleLift4Q]
        rw [hL_diag b a d, hR_diag a d b]
        ring
    , eq23 := fun a b c => by
        dsimp [shuffleLift4Q]
        rw [hR_diag a b c, hL_diag c a b]
        ring }

private def derivKernel4Q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (K : Fin n → Fin n → Fin n → Fin n → ℚ) (x₀ x₁ x₂ x₃ : Fin n) : ℚ :=
  (∑ y : Fin n, A x₀ y * K y x₁ x₂ x₃) +
  (∑ y : Fin n, A x₁ y * K x₀ y x₂ x₃) +
  (∑ y : Fin n, A x₂ y * K x₀ x₁ y x₃) +
  (∑ y : Fin n, A x₃ y * K x₀ x₁ x₂ y)

private lemma derivWedge4_shuffleLift4Q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (K : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hL_skew : ∀ a b c d, K b a c d = - K a b c d)
    (hL_diag : ∀ a c d, K a a c d = 0)
    (hR_skew : ∀ a b c d, K a b d c = - K a b c d)
    (hR_diag : ∀ a b c, K a b c c = 0)
    (q : Quad n) :
    derivWedge4 A (fun t => shuffleLift4Q K t.i₀ t.i₁ t.i₂ t.i₃) q =
      shuffleLift4Q (derivKernel4Q A K) q.i₀ q.i₁ q.i₂ q.i₃ := by
  have hAlt := isAlt4Q_shuffleLift4Q K hL_skew hL_diag hR_skew hR_diag
  dsimp [derivWedge4]
  simp_rw [evalAlt4_of_isAlt4Q (shuffleLift4Q K) hAlt]
  dsimp [shuffleLift4Q, derivKernel4Q]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private def deriv2Q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (ω : Fin n → Fin n → ℚ) (x y : Fin n) : ℚ :=
  (∑ z : Fin n, A x z * ω z y) + (∑ z : Fin n, A y z * ω x z)

private lemma derivWedge4_wedge22Q_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (ω₁ ω₂ : Fin n → Fin n → ℚ)
    (h₁_skew : ∀ x y, ω₁ y x = - ω₁ x y) (h₁_diag : ∀ x, ω₁ x x = 0)
    (h₂_skew : ∀ x y, ω₂ y x = - ω₂ x y) (h₂_diag : ∀ x, ω₂ x x = 0)
    (hd₁ : deriv2Q A ω₁ = 0) (hd₂ : deriv2Q A ω₂ = 0) :
    derivWedge4 A (wedge22Q ω₁ ω₂) = 0 := by
  let K : Fin n → Fin n → Fin n → Fin n → ℚ := fun a b c d => ω₁ a b * ω₂ c d
  have hw_eq : wedge22Q ω₁ ω₂ = fun t => shuffleLift4Q K t.i₀ t.i₁ t.i₂ t.i₃ := rfl
  rw [hw_eq]
  ext q
  rw [derivWedge4_shuffleLift4Q A K
    (fun a b c d => by dsimp [K]; rw [h₁_skew a b]; ring)
    (fun a c d => by dsimp [K]; rw [h₁_diag a, zero_mul])
    (fun a b c d => by dsimp [K]; rw [h₂_skew c d]; ring)
    (fun a b c => by dsimp [K]; rw [h₂_diag c, mul_zero])]
  have hK0 : ∀ a b c d : Fin n, derivKernel4Q A K a b c d = 0 := by
    intro a b c d
    have h1 : (∑ y : Fin n, A a y * K y b c d) + (∑ y : Fin n, A b y * K a y c d) =
        deriv2Q A ω₁ a b * ω₂ c d := by
      dsimp [K, deriv2Q]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro y _; ring)
    have h2 : (∑ y : Fin n, A c y * K a b y d) + (∑ y : Fin n, A d y * K a b c y) =
        ω₁ a b * deriv2Q A ω₂ c d := by
      dsimp [K, deriv2Q]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro y _; ring)
    calc
      derivKernel4Q A K a b c d
          = ((∑ y : Fin n, A a y * K y b c d) + (∑ y : Fin n, A b y * K a y c d)) +
            ((∑ y : Fin n, A c y * K a b y d) + (∑ y : Fin n, A d y * K a b c y)) := by
              dsimp [derivKernel4Q]; ring
      _ = deriv2Q A ω₁ a b * ω₂ c d + ω₁ a b * deriv2Q A ω₂ c d := by rw [h1, h2]
      _ = 0 := by
          have hd1_ab : deriv2Q A ω₁ a b = 0 := congrFun (congrFun hd₁ a) b
          have hd2_cd : deriv2Q A ω₂ c d = 0 := congrFun (congrFun hd₂ c) d
          rw [hd1_ab, hd2_cd]
          ring
  dsimp [shuffleLift4Q, Pi.zero_apply]
  simp [hK0]

-- ============================================================================
-- Lie Invariance of `ω` (`V_8`), `ω₁₁, ω₁₂, ω₂₂`, and `casimirForm16Z` (`V_{16}`)
-- ============================================================================

private lemma omegaV8Z_skew (u v : Fin 8) : omegaV8Z v u = - omegaV8Z u v := by
  revert u v; decide

private lemma omegaV8Z_diag (u : Fin 8) : omegaV8Z u u = 0 := by
  revert u; decide

private def deriv2Z {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (ω : Fin n → Fin n → ℤ) (x y : Fin n) : ℤ :=
  sumFinAux n (fun z => A x z * ω z y) n (le_refl n) +
  sumFinAux n (fun z => A y z * ω x z) n (le_refl n)

private lemma deriv2Z_omegaV8Z_zero :
    ∀ (i : Fin 3) (x y : Fin 8),
      deriv2Z (sl2HZ i) omegaV8Z x y = 0 ∧
      deriv2Z (sl2EZ i) omegaV8Z x y = 0 ∧
      deriv2Z (sl2FZ i) omegaV8Z x y = 0 := by
  decide

private lemma deriv2Q_intCast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (ω : Fin n → Fin n → ℤ) (h : ∀ x y : Fin n, deriv2Z A ω x y = 0) :
    deriv2Q ((Int.castRingHom ℚ).mapMatrix A) (fun x y => (ω x y : ℚ)) = 0 := by
  ext x y
  have hxy : deriv2Z A ω x y = 0 := h x y
  have hcast : deriv2Q ((Int.castRingHom ℚ).mapMatrix A) (fun u v => (ω u v : ℚ)) x y =
      ((deriv2Z A ω x y : ℤ) : ℚ) := by
    dsimp [deriv2Q, deriv2Z]
    rw [← finset_sum_eq_sumFinAux, ← finset_sum_eq_sumFinAux]
    push_cast
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro z _; simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    · apply Finset.sum_congr rfl; intro z _; simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hcast, hxy, Int.cast_zero]
  rfl

private def mkV16 (copy : Bool) (b : Fin 8) : Fin 16 :=
  ⟨(if copy then 8 else 0) + b.val, by have hb := b.isLt; cases copy <;> simp <;> omega⟩

private lemma mkV16_copyIdx (copy : Bool) (b : Fin 8) : copyIdx (mkV16 copy b) = copy := by
  revert copy b; decide

private lemma mkV16_localSpin (copy : Bool) (b : Fin 8) : localSpin (mkV16 copy b) = b := by
  revert copy b; decide

private lemma mkV16_eta (x : Fin 16) : mkV16 (copyIdx x) (localSpin x) = x := by
  revert x; decide

private lemma sum_sl2H16_apply (i : Fin 3) (x : Fin 16) (g : Fin 16 → ℚ) :
    (∑ y : Fin 16, sl2H16 i x y * g y) =
      (if spinBit i (localSpin x) then (-1 : ℚ) else 1) * g x := by
  rw [Finset.sum_eq_single x]
  · simp [sl2H16, sl2H]
  · intro y _ hyx
    dsimp [sl2H16, sl2H]
    by_cases hcopy : copyIdx x = copyIdx y
    · have hspin : localSpin x ≠ localSpin y := by
        intro hls
        apply hyx
        rw [← mkV16_eta x, ← mkV16_eta y, hcopy, hls]
      simp [hcopy, hspin]
    · simp [hcopy]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ x))

private lemma sum_sl2E16_apply (i : Fin 3) (x : Fin 16) (g : Fin 16 → ℚ) :
    (∑ y : Fin 16, sl2E16 i x y * g y) =
      if !spinBit i (localSpin x) then g (mkV16 (copyIdx x) (flipBit i (localSpin x))) else 0 := by
  let y_target := mkV16 (copyIdx x) (flipBit i (localSpin x))
  rw [Finset.sum_eq_single y_target]
  · dsimp [sl2E16, sl2E]
    rw [mkV16_copyIdx, mkV16_localSpin, flipBit_involutive, spinBit_flipBit]
    cases spinBit i (localSpin x) <;> simp [y_target]
  · intro y _ hy_ne
    dsimp [sl2E16, sl2E]
    by_cases hcopy : copyIdx x = copyIdx y
    · rw [if_pos hcopy]
      have hnot : ¬ (spinBit i (localSpin y) = true ∧ localSpin x = flipBit i (localSpin y)) := by
        rintro ⟨_, hEq⟩
        apply hy_ne
        have hfl : flipBit i (localSpin x) = localSpin y := by
          rw [hEq, flipBit_involutive]
        dsimp [y_target]
        rw [hcopy, hfl, mkV16_eta]
      rw [if_neg hnot, zero_mul]
    · rw [if_neg hcopy, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ y_target))

private lemma sum_sl2F16_apply (i : Fin 3) (x : Fin 16) (g : Fin 16 → ℚ) :
    (∑ y : Fin 16, sl2F16 i x y * g y) =
      if spinBit i (localSpin x) then g (mkV16 (copyIdx x) (flipBit i (localSpin x))) else 0 := by
  let y_target := mkV16 (copyIdx x) (flipBit i (localSpin x))
  rw [Finset.sum_eq_single y_target]
  · dsimp [sl2F16, sl2F]
    rw [mkV16_copyIdx, mkV16_localSpin, flipBit_involutive, spinBit_flipBit]
    cases spinBit i (localSpin x) <;> simp [y_target]
  · intro y _ hy_ne
    dsimp [sl2F16, sl2F]
    by_cases hcopy : copyIdx x = copyIdx y
    · rw [if_pos hcopy]
      have hnot : ¬ (spinBit i (localSpin y) = false ∧ localSpin x = flipBit i (localSpin y)) := by
        rintro ⟨_, hEq⟩
        apply hy_ne
        have hfl : flipBit i (localSpin x) = localSpin y := by
          rw [hEq, flipBit_involutive]
        dsimp [y_target]
        rw [hcopy, hfl, mkV16_eta]
      rw [if_neg hnot, zero_mul]
    · rw [if_neg hcopy, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ y_target))

private def omega11Z (x y : Fin 16) : ℤ :=
  if copyIdx x = false ∧ copyIdx y = false then omegaV8Z (localSpin x) (localSpin y) else 0

private def omega12Z (x y : Fin 16) : ℤ :=
  if copyIdx x = false ∧ copyIdx y = true then
    omegaV8Z (localSpin x) (localSpin y)
  else if copyIdx x = true ∧ copyIdx y = false then
    omegaV8Z (localSpin x) (localSpin y)
  else 0

private def omega22Z (x y : Fin 16) : ℤ :=
  if copyIdx x = true ∧ copyIdx y = true then omegaV8Z (localSpin x) (localSpin y) else 0

private lemma omega16_cast_eq :
    (fun x y => (omega11Z x y : ℚ)) = omega11Q ∧
    (fun x y => (omega12Z x y : ℚ)) = omega12Q ∧
    (fun x y => (omega22Z x y : ℚ)) = omega22Q := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext x y; dsimp [omega11Z, omega11Q, omega12Z, omega12Q, omega22Z, omega22Q]; split_ifs <;> norm_num)

private lemma omega16Q_skew_and_diag :
    (∀ x y, omega11Q y x = - omega11Q x y) ∧ (∀ x, omega11Q x x = 0) ∧
    (∀ x y, omega12Q y x = - omega12Q x y) ∧ (∀ x, omega12Q x x = 0) ∧
    (∀ x y, omega22Q y x = - omega22Q x y) ∧ (∀ x, omega22Q x x = 0) := by
  have h11s : ∀ x y : Fin 16, omega11Z y x = - omega11Z x y := by decide
  have h11d : ∀ x : Fin 16, omega11Z x x = 0 := by decide
  have h12s : ∀ x y : Fin 16, omega12Z y x = - omega12Z x y := by decide
  have h12d : ∀ x : Fin 16, omega12Z x x = 0 := by decide
  have h22s : ∀ x y : Fin 16, omega22Z y x = - omega22Z x y := by decide
  have h22d : ∀ x : Fin 16, omega22Z x x = 0 := by decide
  rcases omega16_cast_eq with ⟨e11, e12, e22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; rw [← congrFun (congrFun e11 y) x, ← congrFun (congrFun e11 x) y]; exact_mod_cast h11s x y
  · intro x; rw [← congrFun (congrFun e11 x) x]; exact_mod_cast h11d x
  · intro x y; rw [← congrFun (congrFun e12 y) x, ← congrFun (congrFun e12 x) y]; exact_mod_cast h12s x y
  · intro x; rw [← congrFun (congrFun e12 x) x]; exact_mod_cast h12d x
  · intro x y; rw [← congrFun (congrFun e22 y) x, ← congrFun (congrFun e22 x) y]; exact_mod_cast h22s x y
  · intro x; rw [← congrFun (congrFun e22 x) x]; exact_mod_cast h22d x

private lemma omegaV8Z_lie_pointwise (i : Fin 3) (u v : Fin 8) :
    ((if spinBit i u then (-1 : ℤ) else 1) + (if spinBit i v then -1 else 1)) * omegaV8Z u v = 0 ∧
    ((if !spinBit i u then omegaV8Z (flipBit i u) v else 0) +
     (if !spinBit i v then omegaV8Z u (flipBit i v) else 0)) = 0 ∧
    ((if spinBit i u then omegaV8Z (flipBit i u) v else 0) +
     (if spinBit i v then omegaV8Z u (flipBit i v) else 0)) = 0 := by
  revert i u v; decide

private def maskedOmega16Q (mask : Bool → Bool → Bool) (x y : Fin 16) : ℚ :=
  if mask (copyIdx x) (copyIdx y) then (omegaV8Z (localSpin x) (localSpin y) : ℚ) else 0

private lemma deriv2Q_maskedOmega16Q_zero (mask : Bool → Bool → Bool) (i : Fin 3) :
    deriv2Q (sl2H16 i) (maskedOmega16Q mask) = 0 ∧
    deriv2Q (sl2E16 i) (maskedOmega16Q mask) = 0 ∧
    deriv2Q (sl2F16 i) (maskedOmega16Q mask) = 0 := by
  have hpt := fun u v => omegaV8Z_lie_pointwise i u v
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    dsimp [deriv2Q]
    rw [sum_sl2H16_apply, sum_sl2H16_apply]
    dsimp [maskedOmega16Q]
    cases mask (copyIdx x) (copyIdx y)
    · simp
    · simp only [↓reduceIte]
      have hQ : ((((if spinBit i (localSpin x) then (-1 : ℤ) else 1) +
                   (if spinBit i (localSpin y) then -1 else 1)) *
                   omegaV8Z (localSpin x) (localSpin y) : ℤ) : ℚ) = 0 := by
        exact_mod_cast (hpt (localSpin x) (localSpin y)).1
      cases hbx : spinBit i (localSpin x) <;> cases hby : spinBit i (localSpin y) <;>
        (simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; push_cast at hQ; linarith)
  · ext x y
    dsimp [deriv2Q]
    rw [sum_sl2E16_apply, sum_sl2E16_apply]
    dsimp [maskedOmega16Q]
    simp only [mkV16_copyIdx, mkV16_localSpin]
    cases mask (copyIdx x) (copyIdx y)
    · simp
    · simp only [↓reduceIte]
      have hQ : ((((if !spinBit i (localSpin x) then omegaV8Z (flipBit i (localSpin x)) (localSpin y) else 0) +
                   (if !spinBit i (localSpin y) then omegaV8Z (localSpin x) (flipBit i (localSpin y)) else 0) : ℤ) : ℚ)) = 0 := by
        exact_mod_cast (hpt (localSpin x) (localSpin y)).2.1
      cases hbx : spinBit i (localSpin x) <;> cases hby : spinBit i (localSpin y) <;>
        (simp only [hbx, hby, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; push_cast at hQ; linarith)
  · ext x y
    dsimp [deriv2Q]
    rw [sum_sl2F16_apply, sum_sl2F16_apply]
    dsimp [maskedOmega16Q]
    simp only [mkV16_copyIdx, mkV16_localSpin]
    cases mask (copyIdx x) (copyIdx y)
    · simp
    · simp only [↓reduceIte]
      have hQ : ((((if spinBit i (localSpin x) then omegaV8Z (flipBit i (localSpin x)) (localSpin y) else 0) +
                   (if spinBit i (localSpin y) then omegaV8Z (localSpin x) (flipBit i (localSpin y)) else 0) : ℤ) : ℚ)) = 0 := by
        exact_mod_cast (hpt (localSpin x) (localSpin y)).2.2
      cases hbx : spinBit i (localSpin x) <;> cases hby : spinBit i (localSpin y) <;>
        (simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; push_cast at hQ; linarith)

private lemma sym2NSBasis16_invariant (m : Fin 6) : IsSl2CubedInvariant16 (sym2NSBasis16 m) := by
  rcases omega16Q_skew_and_diag with ⟨s11, d11, s12, d12, s22, d22⟩
  have hm11 : omega11Q = maskedOmega16Q (fun cx cy => !cx && !cy) := by
    ext x y; dsimp [omega11Q, maskedOmega16Q]; cases copyIdx x <;> cases copyIdx y <;> simp
  have hm12 : omega12Q = maskedOmega16Q (fun cx cy => (!cx && cy) || (cx && !cy)) := by
    ext x y; dsimp [omega12Q, maskedOmega16Q]; cases copyIdx x <;> cases copyIdx y <;> simp
  have hm22 : omega22Q = maskedOmega16Q (fun cx cy => cx && cy) := by
    ext x y; dsimp [omega22Q, maskedOmega16Q]; cases copyIdx x <;> cases copyIdx y <;> simp
  intro i
  have q11 := deriv2Q_maskedOmega16Q_zero (fun cx cy => !cx && !cy) i
  rw [← hm11] at q11
  have q12 := deriv2Q_maskedOmega16Q_zero (fun cx cy => (!cx && cy) || (cx && !cy)) i
  rw [← hm12] at q12
  have q22 := deriv2Q_maskedOmega16Q_zero (fun cx cy => cx && cy) i
  rw [← hm22] at q22
  rcases q11 with ⟨q11H, q11E, q11F⟩
  rcases q12 with ⟨q12H, q12E, q12F⟩
  rcases q22 with ⟨q22H, q22E, q22F⟩
  fin_cases m <;> dsimp [sym2NSBasis16]
  · exact ⟨derivWedge4_wedge22Q_zero _ _ _ s11 d11 s11 d11 q11H q11H,
           derivWedge4_wedge22Q_zero _ _ _ s11 d11 s11 d11 q11E q11E,
           derivWedge4_wedge22Q_zero _ _ _ s11 d11 s11 d11 q11F q11F⟩
  · exact ⟨derivWedge4_wedge22Q_zero _ _ _ s11 d11 s12 d12 q11H q12H,
           derivWedge4_wedge22Q_zero _ _ _ s11 d11 s12 d12 q11E q12E,
           derivWedge4_wedge22Q_zero _ _ _ s11 d11 s12 d12 q11F q12F⟩
  · exact ⟨derivWedge4_wedge22Q_zero _ _ _ s11 d11 s22 d22 q11H q22H,
           derivWedge4_wedge22Q_zero _ _ _ s11 d11 s22 d22 q11E q22E,
           derivWedge4_wedge22Q_zero _ _ _ s11 d11 s22 d22 q11F q22F⟩
  · exact ⟨derivWedge4_wedge22Q_zero _ _ _ s12 d12 s12 d12 q12H q12H,
           derivWedge4_wedge22Q_zero _ _ _ s12 d12 s12 d12 q12E q12E,
           derivWedge4_wedge22Q_zero _ _ _ s12 d12 s12 d12 q12F q12F⟩
  · exact ⟨derivWedge4_wedge22Q_zero _ _ _ s12 d12 s22 d22 q12H q22H,
           derivWedge4_wedge22Q_zero _ _ _ s12 d12 s22 d22 q12E q22E,
           derivWedge4_wedge22Q_zero _ _ _ s12 d12 s22 d22 q12F q22F⟩
  · exact ⟨derivWedge4_wedge22Q_zero _ _ _ s22 d22 s22 d22 q22H q22H,
           derivWedge4_wedge22Q_zero _ _ _ s22 d22 s22 d22 q22E q22E,
           derivWedge4_wedge22Q_zero _ _ _ s22 d22 s22 d22 q22F q22F⟩

-- Factored 1-bit `Bool⁴` invariance for `casimirKernelZ` (`16` cases instead of `16^4`!)
private def bitAnti (a b c d : Bool) : ℤ := sl2Eps a b * sl2Eps c d

private lemma sl2Eps_skew (a b : Bool) : sl2Eps b a = - sl2Eps a b := by
  cases a <;> cases b <;> rfl

private lemma sl2Eps_diag (a : Bool) : sl2Eps a a = 0 := by
  cases a <;> rfl

private lemma sl2Gamma_symmL (a b c d : Bool) : sl2Gamma b a c d = sl2Gamma a b c d := by
  dsimp [sl2Gamma]; ring

private lemma sl2Gamma_symmR (a b c d : Bool) : sl2Gamma a b d c = sl2Gamma a b c d := by
  dsimp [sl2Gamma]; ring

private lemma casimirKernelZ_biskew (k : Fin 3) :
    (∀ a b c d, casimirKernelZ k b a c d = - casimirKernelZ k a b c d) ∧
    (∀ a c d, casimirKernelZ k a a c d = 0) ∧
    (∀ a b c d, casimirKernelZ k a b d c = - casimirKernelZ k a b c d) ∧
    (∀ a b c, casimirKernelZ k a b c c = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    dsimp [casimirKernelZ]
    by_cases hc : copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true
    · have hc' : copyIdx b = false ∧ copyIdx a = false ∧ copyIdx c = true ∧ copyIdx d = true :=
        ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2⟩
      rw [if_pos hc', if_pos hc]
      fin_cases k <;> dsimp <;>
        simp only [sl2Eps_skew (bit0 (localSpin b)) (bit0 (localSpin a)),
                   sl2Eps_skew (bit1 (localSpin b)) (bit1 (localSpin a)),
                   sl2Eps_skew (bit2 (localSpin b)) (bit2 (localSpin a)),
                   sl2Gamma_symmL] <;> ring
    · have hc' : ¬ (copyIdx b = false ∧ copyIdx a = false ∧ copyIdx c = true ∧ copyIdx d = true) := by
        rintro ⟨h1, h2, h3, h4⟩; exact hc ⟨h2, h1, h3, h4⟩
      rw [if_neg hc', if_neg hc]; ring
  · intro a c d
    dsimp [casimirKernelZ]
    split_ifs
    · fin_cases k <;> dsimp <;> simp [sl2Eps_diag]
    · rfl
  · intro a b c d
    dsimp [casimirKernelZ]
    by_cases hc : copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true
    · have hc' : copyIdx a = false ∧ copyIdx b = false ∧ copyIdx d = true ∧ copyIdx c = true :=
        ⟨hc.1, hc.2.1, hc.2.2.2, hc.2.2.1⟩
      rw [if_pos hc', if_pos hc]
      fin_cases k <;> dsimp <;>
        simp only [sl2Eps_skew (bit0 (localSpin d)) (bit0 (localSpin c)),
                   sl2Eps_skew (bit1 (localSpin d)) (bit1 (localSpin c)),
                   sl2Eps_skew (bit2 (localSpin d)) (bit2 (localSpin c)),
                   sl2Gamma_symmR] <;> ring
    · have hc' : ¬ (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx d = true ∧ copyIdx c = true) := by
        rintro ⟨h1, h2, h3, h4⟩; exact hc ⟨h1, h2, h4, h3⟩
      rw [if_neg hc', if_neg hc]; ring
  · intro a b c
    dsimp [casimirKernelZ]
    split_ifs
    · fin_cases k <;> dsimp <;> simp [sl2Eps_diag]
    · rfl

private lemma bit_invariance_16cases :
    (∀ F : Bool → Bool → Bool → Bool → ℤ,
      (F = bitAnti ∨ F = sl2Gamma) →
      ∀ a b c d : Bool,
        ((if a then (-1:ℤ) else 1) + (if b then -1 else 1) +
         (if c then -1 else 1) + (if d then -1 else 1)) * F a b c d = 0 ∧
        ((if !a then F (!a) b c d else 0) + (if !b then F a (!b) c d else 0) +
         (if !c then F a b (!c) d else 0) + (if !d then F a b c (!d) else 0)) = 0 ∧
        ((if a then F (!a) b c d else 0) + (if b then F a (!b) c d else 0) +
         (if c then F a b (!c) d else 0) + (if d then F a b c (!d) else 0)) = 0) := by
  intro F hF a b c d
  rcases hF with rfl | rfl <;> (cases a <;> cases b <;> cases c <;> cases d <;> decide)

private def casimirSpinV8 (k : Fin 3) (u₀ u₁ v₀ v₁ : Fin 8) : ℤ :=
  match k.val with
  | 0 =>
    bitAnti (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) *
    sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) *
    sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)
  | 1 =>
    bitAnti (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) *
    sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) *
    sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)
  | _ =>
    bitAnti (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) *
    sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) *
    sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁)

private lemma bits_flipBit :
    (∀ u : Fin 8, bit0 (flipBit 0 u) = !bit0 u ∧ bit1 (flipBit 0 u) = bit1 u ∧ bit2 (flipBit 0 u) = bit2 u) ∧
    (∀ u : Fin 8, bit0 (flipBit 1 u) = bit0 u ∧ bit1 (flipBit 1 u) = !bit1 u ∧ bit2 (flipBit 1 u) = bit2 u) ∧
    (∀ u : Fin 8, bit0 (flipBit 2 u) = bit0 u ∧ bit1 (flipBit 2 u) = bit1 u ∧ bit2 (flipBit 2 u) = !bit2 u) := by
  refine ⟨by decide, by decide, by decide⟩

private lemma factor_zero_1 (w a g₁ g₂ : ℤ) (h : w * a = 0) : w * (a * g₁ * g₂) = 0 := by
  calc w * (a * g₁ * g₂) = (w * a) * (g₁ * g₂) := by ring
  _ = 0 := by rw [h, zero_mul]

private lemma factor_zero_2 (w a g₁ g₂ : ℤ) (h : w * g₁ = 0) : w * (a * g₁ * g₂) = 0 := by
  calc w * (a * g₁ * g₂) = (w * g₁) * (a * g₂) := by ring
  _ = 0 := by rw [h, zero_mul]

private lemma factor_zero_3 (w a g₁ g₂ : ℤ) (h : w * g₂ = 0) : w * (a * g₁ * g₂) = 0 := by
  calc w * (a * g₁ * g₂) = (w * g₂) * (a * g₁) := by ring
  _ = 0 := by rw [h, zero_mul]

private lemma casimirSpinV8_lie_zero (k i : Fin 3) (u₀ u₁ v₀ v₁ : Fin 8) :
    ((if spinBit i u₀ then (-1:ℤ) else 1) + (if spinBit i u₁ then -1 else 1) +
     (if spinBit i v₀ then -1 else 1) + (if spinBit i v₁ then -1 else 1)) *
      casimirSpinV8 k u₀ u₁ v₀ v₁ = 0 ∧
    ((if !spinBit i u₀ then casimirSpinV8 k (flipBit i u₀) u₁ v₀ v₁ else 0) +
     (if !spinBit i u₁ then casimirSpinV8 k u₀ (flipBit i u₁) v₀ v₁ else 0) +
     (if !spinBit i v₀ then casimirSpinV8 k u₀ u₁ (flipBit i v₀) v₁ else 0) +
     (if !spinBit i v₁ then casimirSpinV8 k u₀ u₁ v₀ (flipBit i v₁) else 0)) = 0 ∧
    ((if spinBit i u₀ then casimirSpinV8 k (flipBit i u₀) u₁ v₀ v₁ else 0) +
     (if spinBit i u₁ then casimirSpinV8 k u₀ (flipBit i u₁) v₀ v₁ else 0) +
     (if spinBit i v₀ then casimirSpinV8 k u₀ u₁ (flipBit i v₀) v₁ else 0) +
     (if spinBit i v₁ then casimirSpinV8 k u₀ u₁ v₀ (flipBit i v₁) else 0)) = 0 := by
  have hAnti := fun a b c d => bit_invariance_16cases bitAnti (Or.inl rfl) a b c d
  have hGam := fun a b c d => bit_invariance_16cases sl2Gamma (Or.inr rfl) a b c d
  rcases bits_flipBit with ⟨hfb0, hfb1, hfb2⟩
  fin_cases i <;> fin_cases k
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb0 _).1, (hfb0 _).2.1, (hfb0 _).2.2]
    rcases hAnti (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_1 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => t * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hE
      simp only [add_mul, ite_mul, zero_mul] at hE'; exact hE'
    · have hF' := congrArg (fun t => t * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hF
      simp only [add_mul, ite_mul, zero_mul] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb0 _).1, (hfb0 _).2.1, (hfb0 _).2.2]
    rcases hGam (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_2 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => bitAnti (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * t * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hE
      simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul] at hE'; exact hE'
    · have hF' := congrArg (fun t => bitAnti (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * t * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hF
      simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb0 _).1, (hfb0 _).2.1, (hfb0 _).2.2]
    rcases hGam (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_2 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => bitAnti (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) * t * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁)) hE
      simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul] at hE'; exact hE'
    · have hF' := congrArg (fun t => bitAnti (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) * t * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁)) hF
      simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb1 _).1, (hfb1 _).2.1, (hfb1 _).2.2]
    rcases hGam (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_2 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => bitAnti (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * t * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hE
      simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul] at hE'; exact hE'
    · have hF' := congrArg (fun t => bitAnti (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * t * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hF
      simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb1 _).1, (hfb1 _).2.1, (hfb1 _).2.2]
    rcases hAnti (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_1 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => t * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hE
      simp only [add_mul, ite_mul, zero_mul] at hE'; exact hE'
    · have hF' := congrArg (fun t => t * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * sl2Gamma (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁)) hF
      simp only [add_mul, ite_mul, zero_mul] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb1 _).1, (hfb1 _).2.1, (hfb1 _).2.2]
    rcases hGam (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_3 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => bitAnti (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * t) hE
      simp only [mul_add, mul_ite, mul_zero] at hE'; exact hE'
    · have hF' := congrArg (fun t => bitAnti (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * t) hF
      simp only [mul_add, mul_ite, mul_zero] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb2 _).1, (hfb2 _).2.1, (hfb2 _).2.2]
    rcases hGam (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_3 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => bitAnti (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * t) hE
      simp only [mul_add, mul_ite, mul_zero] at hE'; exact hE'
    · have hF' := congrArg (fun t => bitAnti (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * t) hF
      simp only [mul_add, mul_ite, mul_zero] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb2 _).1, (hfb2 _).2.1, (hfb2 _).2.2]
    rcases hGam (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_3 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => bitAnti (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * t) hE
      simp only [mul_add, mul_ite, mul_zero] at hE'; exact hE'
    · have hF' := congrArg (fun t => bitAnti (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁) * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * t) hF
      simp only [mul_add, mul_ite, mul_zero] at hF'; exact hF'
  · dsimp [spinBit, casimirSpinV8]
    simp only [(hfb2 _).1, (hfb2 _).2.1, (hfb2 _).2.2]
    rcases hAnti (bit2 u₀) (bit2 u₁) (bit2 v₀) (bit2 v₁) with ⟨hH, hE, hF⟩
    refine ⟨factor_zero_1 _ _ _ _ hH, ?_, ?_⟩
    · have hE' := congrArg (fun t => t * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁)) hE
      simp only [add_mul, ite_mul, zero_mul] at hE'; exact hE'
    · have hF' := congrArg (fun t => t * sl2Gamma (bit0 u₀) (bit0 u₁) (bit0 v₀) (bit0 v₁) * sl2Gamma (bit1 u₀) (bit1 u₁) (bit1 v₀) (bit1 v₁)) hF
      simp only [add_mul, ite_mul, zero_mul] at hF'; exact hF'

private lemma casimirKernelZ_eq_spin (k : Fin 3) (x₀ x₁ x₂ x₃ : Fin 16) :
    casimirKernelZ k x₀ x₁ x₂ x₃ =
      if copyIdx x₀ = false ∧ copyIdx x₁ = false ∧ copyIdx x₂ = true ∧ copyIdx x₃ = true then
        casimirSpinV8 k (localSpin x₀) (localSpin x₁) (localSpin x₂) (localSpin x₃)
      else 0 := by
  fin_cases k <;> rfl

private lemma casimirForm16_invariant (k : Fin 3) :
    IsSl2CubedInvariant16 (fun q => (casimirForm16Z k q : ℚ)) := by
  let KQ : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℚ :=
    fun a b c d => (casimirKernelZ k a b c d : ℚ)
  rcases casimirKernelZ_biskew k with ⟨hLs, hLd, hRs, hRd⟩
  have hLsQ : ∀ a b c d, KQ b a c d = - KQ a b c d := fun a b c d => by dsimp [KQ]; exact_mod_cast hLs a b c d
  have hLdQ : ∀ a c d, KQ a a c d = 0 := fun a c d => by dsimp [KQ]; exact_mod_cast hLd a c d
  have hRsQ : ∀ a b c d, KQ a b d c = - KQ a b c d := fun a b c d => by dsimp [KQ]; exact_mod_cast hRs a b c d
  have hRdQ : ∀ a b c, KQ a b c c = 0 := fun a b c => by dsimp [KQ]; exact_mod_cast hRd a b c
  have hFormEq : (fun q : Quad 16 => (casimirForm16Z k q : ℚ)) =
      (fun q : Quad 16 => shuffleLift4Q KQ q.i₀ q.i₁ q.i₂ q.i₃) := by
    ext q; dsimp [casimirForm16Z, shuffleLift4Q, KQ]; push_cast; rfl
  rw [hFormEq]
  intro i
  have hKerH : ∀ a b c d, derivKernel4Q (sl2H16 i) KQ a b c d = 0 := by
    intro a b c d
    dsimp [derivKernel4Q]
    rw [sum_sl2H16_apply, sum_sl2H16_apply, sum_sl2H16_apply, sum_sl2H16_apply]
    dsimp [KQ]
    simp only [casimirKernelZ_eq_spin]
    by_cases hc : copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true
    · have htrue : (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true) = True :=
        propext ⟨fun _ => trivial, fun _ => hc⟩
      simp only [htrue, ↓reduceIte]
      have hZ := (casimirSpinV8_lie_zero k i (localSpin a) (localSpin b) (localSpin c) (localSpin d)).1
      have hQ : ((((if spinBit i (localSpin a) then (-1:ℤ) else 1) +
                   (if spinBit i (localSpin b) then -1 else 1) +
                   (if spinBit i (localSpin c) then -1 else 1) +
                   (if spinBit i (localSpin d) then -1 else 1)) *
                   casimirSpinV8 k (localSpin a) (localSpin b) (localSpin c) (localSpin d) : ℤ) : ℚ) = 0 := by
        exact_mod_cast hZ
      rw [← hQ]
      push_cast
      cases spinBit i (localSpin a) <;> cases spinBit i (localSpin b) <;>
        cases spinBit i (localSpin c) <;> cases spinBit i (localSpin d) <;>
        ring
    · have hfalse : (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true) = False :=
        propext ⟨hc, False.elim⟩
      simp only [hfalse, ↓reduceIte, Int.cast_zero, mul_zero, add_zero]
  have hKerE : ∀ a b c d, derivKernel4Q (sl2E16 i) KQ a b c d = 0 := by
    intro a b c d
    dsimp [derivKernel4Q]
    rw [sum_sl2E16_apply, sum_sl2E16_apply, sum_sl2E16_apply, sum_sl2E16_apply]
    dsimp [KQ]
    simp only [casimirKernelZ_eq_spin, mkV16_copyIdx, mkV16_localSpin]
    by_cases hc : copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true
    · have htrue : (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true) = True :=
        propext ⟨fun _ => trivial, fun _ => hc⟩
      simp only [htrue, ↓reduceIte]
      have hZ := (casimirSpinV8_lie_zero k i (localSpin a) (localSpin b) (localSpin c) (localSpin d)).2.1
      have hQ : ((((if !spinBit i (localSpin a) then casimirSpinV8 k (flipBit i (localSpin a)) (localSpin b) (localSpin c) (localSpin d) else 0) +
                   (if !spinBit i (localSpin b) then casimirSpinV8 k (localSpin a) (flipBit i (localSpin b)) (localSpin c) (localSpin d) else 0) +
                   (if !spinBit i (localSpin c) then casimirSpinV8 k (localSpin a) (localSpin b) (flipBit i (localSpin c)) (localSpin d) else 0) +
                   (if !spinBit i (localSpin d) then casimirSpinV8 k (localSpin a) (localSpin b) (localSpin c) (flipBit i (localSpin d)) else 0) : ℤ) : ℚ)) = 0 := by
        exact_mod_cast hZ
      cases hba : spinBit i (localSpin a) <;> cases hbb : spinBit i (localSpin b) <;>
        cases hbc : spinBit i (localSpin c) <;> cases hbd : spinBit i (localSpin d) <;>
        (simp only [hba, hbb, hbc, hbd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; push_cast at hQ; linarith)
    · have hfalse : (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true) = False :=
        propext ⟨hc, False.elim⟩
      simp only [hfalse, ↓reduceIte, Int.cast_zero, ite_self, add_zero]
  have hKerF : ∀ a b c d, derivKernel4Q (sl2F16 i) KQ a b c d = 0 := by
    intro a b c d
    dsimp [derivKernel4Q]
    rw [sum_sl2F16_apply, sum_sl2F16_apply, sum_sl2F16_apply, sum_sl2F16_apply]
    dsimp [KQ]
    simp only [casimirKernelZ_eq_spin, mkV16_copyIdx, mkV16_localSpin]
    by_cases hc : copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true
    · have htrue : (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true) = True :=
        propext ⟨fun _ => trivial, fun _ => hc⟩
      simp only [htrue, ↓reduceIte]
      have hZ := (casimirSpinV8_lie_zero k i (localSpin a) (localSpin b) (localSpin c) (localSpin d)).2.2
      have hQ : ((((if spinBit i (localSpin a) then casimirSpinV8 k (flipBit i (localSpin a)) (localSpin b) (localSpin c) (localSpin d) else 0) +
                   (if spinBit i (localSpin b) then casimirSpinV8 k (localSpin a) (flipBit i (localSpin b)) (localSpin c) (localSpin d) else 0) +
                   (if spinBit i (localSpin c) then casimirSpinV8 k (localSpin a) (localSpin b) (flipBit i (localSpin c)) (localSpin d) else 0) +
                   (if spinBit i (localSpin d) then casimirSpinV8 k (localSpin a) (localSpin b) (localSpin c) (flipBit i (localSpin d)) else 0) : ℤ) : ℚ)) = 0 := by
        exact_mod_cast hZ
      cases hba : spinBit i (localSpin a) <;> cases hbb : spinBit i (localSpin b) <;>
        cases hbc : spinBit i (localSpin c) <;> cases hbd : spinBit i (localSpin d) <;>
        (simp only [hba, hbb, hbc, hbd, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; push_cast at hQ; linarith)
    · have hfalse : (copyIdx a = false ∧ copyIdx b = false ∧ copyIdx c = true ∧ copyIdx d = true) = False :=
        propext ⟨hc, False.elim⟩
      simp only [hfalse, ↓reduceIte, Int.cast_zero, ite_self, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · ext q; rw [derivWedge4_shuffleLift4Q _ _ hLsQ hLdQ hRsQ hRdQ]; dsimp [shuffleLift4Q]; simp [hKerH]
  · ext q; rw [derivWedge4_shuffleLift4Q _ _ hLsQ hLdQ hRsQ hRdQ]; dsimp [shuffleLift4Q]; simp [hKerE]
  · ext q; rw [derivWedge4_shuffleLift4Q _ _ hLsQ hLdQ hRsQ hRdQ]; dsimp [shuffleLift4Q]; simp [hKerF]

private lemma derivWedge4_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (α β : Wedge4 n) :
    derivWedge4 A (α + β) = derivWedge4 A α + derivWedge4 A β := by
  have heval_add : ∀ a b c d : Fin n, evalAlt4 (α + β) a b c d = evalAlt4 α a b c d + evalAlt4 β a b c d := by
    intro a b c d
    dsimp [evalAlt4]
    split_ifs <;> simp <;> ring
  ext q
  dsimp [derivWedge4, Pi.add_apply]
  simp only [heval_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma derivWedge4_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (α β : Wedge4 n) :
    derivWedge4 A (α - β) = derivWedge4 A α - derivWedge4 A β := by
  have heval_sub : ∀ a b c d : Fin n, evalAlt4 (α - β) a b c d = evalAlt4 α a b c d - evalAlt4 β a b c d := by
    intro a b c d
    dsimp [evalAlt4]
    split_ifs <;> simp <;> ring
  ext q
  dsimp [derivWedge4, Pi.sub_apply]
  simp only [heval_sub, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma derivWedge4_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (α : Wedge4 n) :
    derivWedge4 A (c • α) = c • derivWedge4 A α := by
  have heval_smul : ∀ a b d e : Fin n, evalAlt4 (c • α) a b d e = c * evalAlt4 α a b d e := by
    intro a b d e
    dsimp [evalAlt4]
    split_ifs <;> simp <;> ring
  ext q
  dsimp [derivWedge4, Pi.smul_apply, smul_eq_mul]
  simp only [heval_smul, mul_add, Finset.mul_sum]
  congr 1; congr 1; congr 1
  all_goals (apply Finset.sum_congr rfl; intro y _; ring)

-- ============================================================================
-- Exported Part II Theorems (`T09` - `T12`)
-- ============================================================================

private def q8_0 : Quad 8 := ⟨0, 1, 6, 7, by decide, by decide, by decide⟩
private def q8_1 : Quad 8 := ⟨0, 2, 5, 7, by decide, by decide, by decide⟩
private def q8_2 : Quad 8 := ⟨0, 3, 4, 7, by decide, by decide, by decide⟩
private def q8_3 : Quad 8 := ⟨0, 3, 5, 6, by decide, by decide, by decide⟩
private def q8_4 : Quad 8 := ⟨1, 2, 4, 7, by decide, by decide, by decide⟩
private def q8_5 : Quad 8 := ⟨1, 2, 5, 6, by decide, by decide, by decide⟩
private def q8_6 : Quad 8 := ⟨1, 3, 4, 6, by decide, by decide, by decide⟩
private def q8_7 : Quad 8 := ⟨2, 3, 4, 5, by decide, by decide, by decide⟩

private def quad8WeightAxis (i : Fin 3) (q : Quad 8) : ℤ :=
  (if spinBit i q.i₀ then -1 else 1) +
  (if spinBit i q.i₁ then -1 else 1) +
  (if spinBit i q.i₂ then -1 else 1) +
  (if spinBit i q.i₃ then -1 else 1)

private lemma derivWedge4_sl2H8_eq (i : Fin 3) (α : Wedge4 8) (q : Quad 8) :
    derivWedge4 (sl2H i) α q = (quad8WeightAxis i q : ℚ) * α q := by
  have hsum : ∀ (x : Fin 8) (g : Fin 8 → ℚ),
      (∑ y : Fin 8, sl2H i x y * g y) = (if spinBit i x then (-1 : ℚ) else 1) * g x := by
    intro x g
    rw [Finset.sum_eq_single x]
    · simp [sl2H]
    · intro y _ hyx; simp [sl2H, Ne.symm hyx]
    · intro hm; exact False.elim (hm (Finset.mem_univ x))
  dsimp [derivWedge4]
  rw [hsum, hsum, hsum, hsum, evalAlt4_quad α q]
  dsimp [quad8WeightAxis]
  push_cast
  cases spinBit i q.i₀ <;> cases spinBit i q.i₁ <;>
    cases spinBit i q.i₂ <;> cases spinBit i q.i₃ <;> ring

private lemma quad8_classify (q : Quad 8) :
    (quad8WeightAxis 0 q ≠ 0 ∨ quad8WeightAxis 1 q ≠ 0 ∨ quad8WeightAxis 2 q ≠ 0) ∨
    (q = q8_0 ∨ q = q8_1 ∨ q = q8_2 ∨ q = q8_3 ∨ q = q8_4 ∨ q = q8_5 ∨ q = q8_6 ∨ q = q8_7) := by
  have hdec : ∀ (i₀ i₁ i₂ i₃ : Fin 8),
      (h₀₁ : i₀ < i₁) → (h₁₂ : i₁ < i₂) → (h₂₃ : i₂ < i₃) →
      let t : Quad 8 := ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃⟩
      (quad8WeightAxis 0 t ≠ 0 ∨ quad8WeightAxis 1 t ≠ 0 ∨ quad8WeightAxis 2 t ≠ 0) ∨
      (t = q8_0 ∨ t = q8_1 ∨ t = q8_2 ∨ t = q8_3 ∨ t = q8_4 ∨ t = q8_5 ∨ t = q8_6 ∨ t = q8_7) := by
    decide
  rcases q with ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃⟩
  exact hdec i₀ i₁ i₂ i₃ h₀₁ h₁₂ h₂₃

private def omegaWedgeOmega8Z (q : Quad 8) : ℤ :=
  omegaV8Z q.i₀ q.i₁ * omegaV8Z q.i₂ q.i₃ - omegaV8Z q.i₀ q.i₂ * omegaV8Z q.i₁ q.i₃ +
  omegaV8Z q.i₀ q.i₃ * omegaV8Z q.i₁ q.i₂ + omegaV8Z q.i₁ q.i₂ * omegaV8Z q.i₀ q.i₃ -
  omegaV8Z q.i₁ q.i₃ * omegaV8Z q.i₀ q.i₂ + omegaV8Z q.i₂ q.i₃ * omegaV8Z q.i₀ q.i₁

private lemma sum_sl2E8_apply (i : Fin 3) (x : Fin 8) (g : Fin 8 → ℚ) :
    (∑ y : Fin 8, sl2E i x y * g y) =
      if !spinBit i x then g (flipBit i x) else 0 := by
  rw [Finset.sum_eq_single (flipBit i x)]
  · dsimp [sl2E]
    rw [flipBit_involutive, spinBit_flipBit]
    cases spinBit i x <;> simp
  · intro y _ hy_ne
    dsimp [sl2E]
    have hnot : ¬ (spinBit i y = true ∧ x = flipBit i y) := by
      rintro ⟨_, hEq⟩
      apply hy_ne
      rw [hEq, flipBit_involutive]
    rw [if_neg hnot, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ (flipBit i x)))

private lemma mumfordInvDim_eq_fast (m : ℕ) :
    mumfordInvDim m =
      let mult (w : ℤ × ℤ × ℤ) : ℤ :=
        fastSumQuadsZ (8 * m) fun q => if quadSpinWeight m q = w then (1 : ℤ) else 0
      mult (0, 0, 0) - mult (2, 0, 0) - mult (0, 2, 0) - mult (0, 0, 2) +
      mult (2, 2, 0) + mult (2, 0, 2) + mult (0, 2, 2) - mult (2, 2, 2) := by
  dsimp [mumfordInvDim]
  simp only [sumQuads_int_eq_fast]

/-- Theorem 9 (`mumford_single_fourfold_no_exceptional_hodge_class`). -/
theorem mumford_single_fourfold_no_exceptional_hodge_class :
    quadCount 8 = 70 ∧
    mumfordInvDim 1 = 1 ∧
    IsSl2CubedInvariant8 omegaWedgeOmega8 ∧
    dotWedge4 omegaWedgeOmega8 omegaWedgeOmega8 = 24 ∧
    (∀ α : Wedge4 8, IsSl2CubedInvariant8 α ↔ ∃ c : ℚ, α = c • omegaWedgeOmega8) := by
  have hlen70 : quadCount 8 = 70 := by
    have hZ : ((quadCount 8 : ℕ) : ℤ) = 70 := by
      dsimp [quadCount]
      rw [sumQuads_nat_cast_int]
      decide
    exact_mod_cast hZ
  have hinvDim1 : mumfordInvDim 1 = 1 := by
    rw [mumfordInvDim_eq_fast]
    decide
  let ωQ : Fin 8 → Fin 8 → ℚ := fun u v => (omegaV8Z u v : ℚ)
  have hω_skew : ∀ x y, ωQ y x = - ωQ x y := fun x y => by dsimp [ωQ]; exact_mod_cast omegaV8Z_skew x y
  have hω_diag : ∀ x, ωQ x x = 0 := fun x => by dsimp [ωQ]; exact_mod_cast omegaV8Z_diag x
  have hOmegaSqInv : IsSl2CubedInvariant8 omegaWedgeOmega8 := by
    intro i
    have qH : deriv2Q (sl2H i) ωQ = 0 := by
      rw [← mapMatrix_sl2HZ i]; exact deriv2Q_intCast _ _ (fun x y => (deriv2Z_omegaV8Z_zero i x y).1)
    have qE : deriv2Q (sl2E i) ωQ = 0 := by
      rw [← mapMatrix_sl2EZ i]; exact deriv2Q_intCast _ _ (fun x y => (deriv2Z_omegaV8Z_zero i x y).2.1)
    have qF : deriv2Q (sl2F i) ωQ = 0 := by
      rw [← mapMatrix_sl2FZ i]; exact deriv2Q_intCast _ _ (fun x y => (deriv2Z_omegaV8Z_zero i x y).2.2)
    exact ⟨derivWedge4_wedge22Q_zero _ _ _ hω_skew hω_diag hω_skew hω_diag qH qH,
           derivWedge4_wedge22Q_zero _ _ _ hω_skew hω_diag hω_skew hω_diag qE qE,
           derivWedge4_wedge22Q_zero _ _ _ hω_skew hω_diag hω_skew hω_diag qF qF⟩
  have hCastOmega : omegaWedgeOmega8 = fun q => (omegaWedgeOmega8Z q : ℚ) := by
    ext q; dsimp [omegaWedgeOmega8, wedge22Q, omegaWedgeOmega8Z]; push_cast; rfl
  have hNorm24 : dotWedge4 omegaWedgeOmega8 omegaWedgeOmega8 = 24 := by
    rw [hCastOmega, dotWedge4_intCast]
    have hZ24 : fastSumQuadsZ 8 (fun q => omegaWedgeOmega8Z q * omegaWedgeOmega8Z q) = 24 := by decide
    rw [hZ24]; norm_num
  refine ⟨hlen70, hinvDim1, hOmegaSqInv, hNorm24, ?_⟩
  intro α
  constructor
  · intro hInv
    have hNonZeroWt : ∀ q : Quad 8,
        (quad8WeightAxis 0 q ≠ 0 ∨ quad8WeightAxis 1 q ≠ 0 ∨ quad8WeightAxis 2 q ≠ 0) →
        α q = 0 := by
      intro q hwt
      rcases hwt with hw0 | hw1 | hw2
      · have h0 := congrFun (hInv 0).1 q
        rw [derivWedge4_sl2H8_eq 0 α q] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hw0)
      · have h1 := congrFun (hInv 1).1 q
        rw [derivWedge4_sl2H8_eq 1 α q] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hw1)
      · have h2 := congrFun (hInv 2).1 q
        rw [derivWedge4_sl2H8_eq 2 α q] at h2
        exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hw2)
    let p1 : Quad 8 := ⟨0, 1, 2, 7, by decide, by decide, by decide⟩
    let p2 : Quad 8 := ⟨0, 1, 4, 7, by decide, by decide, by decide⟩
    let p3 : Quad 8 := ⟨0, 2, 4, 7, by decide, by decide, by decide⟩
    let p4 : Quad 8 := ⟨0, 1, 3, 6, by decide, by decide, by decide⟩
    let p5 : Quad 8 := ⟨0, 1, 5, 6, by decide, by decide, by decide⟩
    let p6 : Quad 8 := ⟨0, 2, 5, 6, by decide, by decide, by decide⟩
    let p7 : Quad 8 := ⟨0, 2, 3, 5, by decide, by decide, by decide⟩
    have eq1 : α q8_0 - α q8_1 + α q8_4 = 0 := by
      have h := congrFun (hInv 0).2.1 p1
      dsimp [derivWedge4, p1] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 0 (0 : Fin 8) then evalAlt4 α (flipBit 0 0) 1 2 7 else 0) +
          (if !spinBit 0 (1 : Fin 8) then evalAlt4 α 0 (flipBit 0 1) 2 7 else 0) +
          (if !spinBit 0 (2 : Fin 8) then evalAlt4 α 0 1 (flipBit 0 2) 7 else 0) +
          (if !spinBit 0 (7 : Fin 8) then evalAlt4 α 0 1 2 (flipBit 0 7) else 0) =
          α q8_4 + (-α q8_1) + α q8_0 + 0 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    have eq2 : α q8_0 + α q8_2 - α q8_4 = 0 := by
      have h := congrFun (hInv 1).2.1 p2
      dsimp [derivWedge4, p2] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 1 (0 : Fin 8) then evalAlt4 α (flipBit 1 0) 1 4 7 else 0) +
          (if !spinBit 1 (1 : Fin 8) then evalAlt4 α 0 (flipBit 1 1) 4 7 else 0) +
          (if !spinBit 1 (4 : Fin 8) then evalAlt4 α 0 1 (flipBit 1 4) 7 else 0) +
          (if !spinBit 1 (7 : Fin 8) then evalAlt4 α 0 1 4 (flipBit 1 7) else 0) =
          (-α q8_4) + α q8_2 + α q8_0 + 0 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    have eq3 : α q8_1 + α q8_2 + α q8_4 = 0 := by
      have h := congrFun (hInv 2).2.1 p3
      dsimp [derivWedge4, p3] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 2 (0 : Fin 8) then evalAlt4 α (flipBit 2 0) 2 4 7 else 0) +
          (if !spinBit 2 (2 : Fin 8) then evalAlt4 α 0 (flipBit 2 2) 4 7 else 0) +
          (if !spinBit 2 (4 : Fin 8) then evalAlt4 α 0 2 (flipBit 2 4) 7 else 0) +
          (if !spinBit 2 (7 : Fin 8) then evalAlt4 α 0 2 4 (flipBit 2 7) else 0) =
          α q8_4 + α q8_2 + α q8_1 + 0 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    have eq4 : -α q8_0 - α q8_3 + α q8_6 = 0 := by
      have h := congrFun (hInv 0).2.1 p4
      dsimp [derivWedge4, p4] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 0 (0 : Fin 8) then evalAlt4 α (flipBit 0 0) 1 3 6 else 0) +
          (if !spinBit 0 (1 : Fin 8) then evalAlt4 α 0 (flipBit 0 1) 3 6 else 0) +
          (if !spinBit 0 (3 : Fin 8) then evalAlt4 α 0 1 (flipBit 0 3) 6 else 0) +
          (if !spinBit 0 (6 : Fin 8) then evalAlt4 α 0 1 3 (flipBit 0 6) else 0) =
          α q8_6 + (-α q8_3) + (-α q8_0) + 0 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    have eq5 : -α q8_0 + α q8_3 - α q8_5 = 0 := by
      have h := congrFun (hInv 1).2.1 p5
      dsimp [derivWedge4, p5] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 1 (0 : Fin 8) then evalAlt4 α (flipBit 1 0) 1 5 6 else 0) +
          (if !spinBit 1 (1 : Fin 8) then evalAlt4 α 0 (flipBit 1 1) 5 6 else 0) +
          (if !spinBit 1 (5 : Fin 8) then evalAlt4 α 0 1 (flipBit 1 5) 6 else 0) +
          (if !spinBit 1 (6 : Fin 8) then evalAlt4 α 0 1 5 (flipBit 1 6) else 0) =
          (-α q8_5) + α q8_3 + (-α q8_0) + 0 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    have eq6 : α q8_1 + α q8_3 + α q8_5 = 0 := by
      have h := congrFun (hInv 2).2.1 p6
      dsimp [derivWedge4, p6] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 2 (0 : Fin 8) then evalAlt4 α (flipBit 2 0) 2 5 6 else 0) +
          (if !spinBit 2 (2 : Fin 8) then evalAlt4 α 0 (flipBit 2 2) 5 6 else 0) +
          (if !spinBit 2 (5 : Fin 8) then evalAlt4 α 0 2 (flipBit 2 5) 6 else 0) +
          (if !spinBit 2 (6 : Fin 8) then evalAlt4 α 0 2 5 (flipBit 2 6) else 0) =
          α q8_5 + α q8_3 + 0 + α q8_1 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    have eq7 : -α q8_1 + α q8_3 + α q8_7 = 0 := by
      have h := congrFun (hInv 0).2.1 p7
      dsimp [derivWedge4, p7] at h
      rw [sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply, sum_sl2E8_apply] at h
      have hstep :
          (if !spinBit 0 (0 : Fin 8) then evalAlt4 α (flipBit 0 0) 2 3 5 else 0) +
          (if !spinBit 0 (2 : Fin 8) then evalAlt4 α 0 (flipBit 0 2) 3 5 else 0) +
          (if !spinBit 0 (3 : Fin 8) then evalAlt4 α 0 2 (flipBit 0 3) 5 else 0) +
          (if !spinBit 0 (5 : Fin 8) then evalAlt4 α 0 2 3 (flipBit 0 5) else 0) =
          α q8_7 + α q8_3 + (-α q8_1) + 0 := rfl
      change _ = (0 : ℚ) at h
      rw [hstep] at h; linarith
    refine ⟨-(α q8_0 / 2), ?_⟩
    have hwZ :
        omegaWedgeOmega8Z q8_0 = -2 ∧ omegaWedgeOmega8Z q8_1 = -2 ∧
        omegaWedgeOmega8Z q8_2 = 2 ∧ omegaWedgeOmega8Z q8_3 = 0 ∧
        omegaWedgeOmega8Z q8_4 = 0 ∧ omegaWedgeOmega8Z q8_5 = 2 ∧
        omegaWedgeOmega8Z q8_6 = -2 ∧ omegaWedgeOmega8Z q8_7 = -2 := by
      decide
    have hw_nonzw : ∀ q : Quad 8,
        (quad8WeightAxis 0 q ≠ 0 ∨ quad8WeightAxis 1 q ≠ 0 ∨ quad8WeightAxis 2 q ≠ 0) →
        omegaWedgeOmega8 q = 0 := by
      intro q hwt
      rcases hwt with hw0 | hw1 | hw2
      · have h0 := congrFun (hOmegaSqInv 0).1 q
        rw [derivWedge4_sl2H8_eq 0 omegaWedgeOmega8 q] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hw0)
      · have h1 := congrFun (hOmegaSqInv 1).1 q
        rw [derivWedge4_sl2H8_eq 1 omegaWedgeOmega8 q] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hw1)
      · have h2 := congrFun (hOmegaSqInv 2).1 q
        rw [derivWedge4_sl2H8_eq 2 omegaWedgeOmega8 q] at h2
        exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hw2)
    ext q
    change α q = -(α q8_0 / 2) * omegaWedgeOmega8 q
    rcases quad8_classify q with hwt | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [hNonZeroWt q hwt, hw_nonzw q hwt, mul_zero]
    · rw [hCastOmega]; change α q8_0 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_0 : ℚ); rw [hwZ.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_1 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_1 : ℚ); rw [hwZ.2.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_2 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_2 : ℚ); rw [hwZ.2.2.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_3 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_3 : ℚ); rw [hwZ.2.2.2.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_4 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_4 : ℚ); rw [hwZ.2.2.2.2.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_5 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_5 : ℚ); rw [hwZ.2.2.2.2.2.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_6 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_6 : ℚ); rw [hwZ.2.2.2.2.2.2.1]; push_cast; linarith
    · rw [hCastOmega]; change α q8_7 = -(α q8_0 / 2) * (omegaWedgeOmega8Z q8_7 : ℚ); rw [hwZ.2.2.2.2.2.2.2]; push_cast; linarith
  · rintro ⟨c, rfl⟩ i
    rcases hOmegaSqInv i with ⟨hH, hE, hF⟩
    exact ⟨by rw [derivWedge4_smul, hH, smul_zero],
           by rw [derivWedge4_smul, hE, smul_zero],
           by rw [derivWedge4_smul, hF, smul_zero]⟩

private def wedge22Z {n : ℕ} (ω₁ ω₂ : Fin n → Fin n → ℤ) (q : Quad n) : ℤ :=
  ω₁ q.i₀ q.i₁ * ω₂ q.i₂ q.i₃ - ω₁ q.i₀ q.i₂ * ω₂ q.i₁ q.i₃ +
  ω₁ q.i₀ q.i₃ * ω₂ q.i₁ q.i₂ + ω₁ q.i₁ q.i₂ * ω₂ q.i₀ q.i₃ -
  ω₁ q.i₁ q.i₃ * ω₂ q.i₀ q.i₂ + ω₁ q.i₂ q.i₃ * ω₂ q.i₀ q.i₁

private def sym2NSBasis16Z (m : Fin 6) : Quad 16 → ℤ :=
  match m.val with
  | 0 => wedge22Z omega11Z omega11Z
  | 1 => wedge22Z omega11Z omega12Z
  | 2 => wedge22Z omega11Z omega22Z
  | 3 => wedge22Z omega12Z omega12Z
  | 4 => wedge22Z omega12Z omega22Z
  | _ => wedge22Z omega22Z omega22Z

private lemma sym2NSBasis16_cast (m : Fin 6) :
    sym2NSBasis16 m = fun q => (sym2NSBasis16Z m q : ℚ) := by
  rcases omega16_cast_eq with ⟨e11, e12, e22⟩
  fin_cases m <;> (
    ext q
    simp only [sym2NSBasis16, sym2NSBasis16Z, wedge22Q, wedge22Z, ← e11, ← e12, ← e22]
    push_cast
    rfl)

-- Pure `Nat`/`Bool`/`Int` depth-64 evaluator (zero `Fin`/`Quad`/`Decidable` proof terms in WHNF!)
private def rawSumUpTo (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => rawSumUpTo g k + g k

private lemma sumFinAux_eq_rawSumUpTo (n : ℕ) (f : Fin n → ℤ) (g : ℕ → ℤ)
    (hfg : ∀ i : Fin n, f i = g i.val) :
    ∀ (k : ℕ) (hk : k ≤ n), sumFinAux n f k hk = rawSumUpTo g k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    dsimp [sumFinAux, rawSumUpTo]
    rw [ih (Nat.le_of_succ_le hk), hfg ⟨k, hk⟩]

private def rawQuadsZ (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ :=
  rawSumUpTo (fun i₀ =>
    rawSumUpTo (fun i₁ =>
      if Nat.ble (i₀ + 1) i₁ then
        rawSumUpTo (fun i₂ =>
          if Nat.ble (i₁ + 1) i₂ then
            rawSumUpTo (fun i₃ =>
              if Nat.ble (i₂ + 1) i₃ then
                F i₀ i₁ i₂ i₃
              else 0) n
          else 0) n
      else 0) n) n

private lemma fastSumQuadsZ_eq_raw (n : ℕ) (f : Quad n → ℤ) (F : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hfF : ∀ q : Quad n, f q = F q.i₀.val q.i₁.val q.i₂.val q.i₃.val) :
    fastSumQuadsZ n f = rawQuadsZ n F := by
  dsimp [fastSumQuadsZ, rawQuadsZ]
  apply sumFinAux_eq_rawSumUpTo; intro i₀
  apply sumFinAux_eq_rawSumUpTo; intro i₁
  by_cases h₀₁ : i₀ < i₁
  · have hb₀₁ : Nat.ble (i₀.val + 1) i₁.val = true := Nat.ble_eq.mpr h₀₁
    rw [dif_pos h₀₁, hb₀₁, if_pos rfl]
    apply sumFinAux_eq_rawSumUpTo; intro i₂
    by_cases h₁₂ : i₁ < i₂
    · have hb₁₂ : Nat.ble (i₁.val + 1) i₂.val = true := Nat.ble_eq.mpr h₁₂
      rw [dif_pos h₁₂, hb₁₂, if_pos rfl]
      apply sumFinAux_eq_rawSumUpTo; intro i₃
      by_cases h₂₃ : i₂ < i₃
      · have hb₂₃ : Nat.ble (i₂.val + 1) i₃.val = true := Nat.ble_eq.mpr h₂₃
        rw [dif_pos h₂₃, hb₂₃, if_pos rfl]
        exact hfF ⟨i₀, i₁, i₂, i₃, h₀₁, h₁₂, h₂₃⟩
      · have hb₂₃ : Nat.ble (i₂.val + 1) i₃.val = false :=
          Bool.eq_false_iff.mpr fun h => h₂₃ (Nat.ble_eq.mp h)
        rw [dif_neg h₂₃, hb₂₃]; rfl
    · have hb₁₂ : Nat.ble (i₁.val + 1) i₂.val = false :=
        Bool.eq_false_iff.mpr fun h => h₁₂ (Nat.ble_eq.mp h)
      rw [dif_neg h₁₂, hb₁₂]; rfl
  · have hb₀₁ : Nat.ble (i₀.val + 1) i₁.val = false :=
      Bool.eq_false_iff.mpr fun h => h₀₁ (Nat.ble_eq.mp h)
    rw [dif_neg h₀₁, hb₀₁]; rfl

private def rawSumRange (g : ℕ → ℤ) (lo : ℕ) : ℕ → ℤ
  | 0 => 0
  | cnt + 1 => rawSumRange g lo cnt + g (lo + cnt)

private lemma rawSumUpTo_ble_eq_range (g : ℕ → ℤ) (lo : ℕ) :
    ∀ (n : ℕ), rawSumUpTo (fun i => if Nat.ble lo i then g i else 0) n =
      rawSumRange g lo (n - lo) := by
  intro n
  induction n with
  | zero => simp [rawSumUpTo, rawSumRange]
  | succ n ih =>
    by_cases hle : lo ≤ n
    · have hsub : n + 1 - lo = (n - lo) + 1 := by omega
      have hadd : lo + (n - lo) = n := by omega
      have hble : Nat.ble lo n = true := Nat.ble_eq.mpr hle
      rw [hsub]
      dsimp [rawSumUpTo, rawSumRange]
      rw [ih, hble, hadd]
      simp only [↓reduceIte]
    · have hsub0 : n + 1 - lo = 0 := by omega
      have hsub0' : n - lo = 0 := by omega
      have hble : Nat.ble lo n = false := Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)
      rw [hsub0]
      dsimp [rawSumUpTo, rawSumRange]
      rw [ih, hsub0', hble]
      rfl

private def rawQuadsFastZ (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ :=
  rawSumRange (fun i₀ =>
    rawSumRange (fun i₁ =>
      rawSumRange (fun i₂ =>
        rawSumRange (fun i₃ => F i₀ i₁ i₂ i₃) (i₂ + 1) (n - (i₂ + 1)))
        (i₁ + 1) (n - (i₁ + 1)))
      (i₀ + 1) (n - (i₀ + 1)))
    0 n

private lemma rawQuadsZ_eq_fast (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) :
    rawQuadsZ n F = rawQuadsFastZ n F := by
  dsimp [rawQuadsZ, rawQuadsFastZ]
  have h0 : rawSumUpTo (fun i₀ =>
      rawSumUpTo (fun i₁ =>
        if Nat.ble (i₀ + 1) i₁ then
          rawSumUpTo (fun i₂ =>
            if Nat.ble (i₁ + 1) i₂ then
              rawSumUpTo (fun i₃ => if Nat.ble (i₂ + 1) i₃ then F i₀ i₁ i₂ i₃ else 0) n
            else 0) n
        else 0) n) n =
    rawSumRange (fun i₀ =>
      rawSumRange (fun i₁ =>
        rawSumRange (fun i₂ =>
          rawSumRange (fun i₃ => F i₀ i₁ i₂ i₃) (i₂ + 1) (n - (i₂ + 1)))
          (i₁ + 1) (n - (i₁ + 1)))
        (i₀ + 1) (n - (i₀ + 1))) 0 (n - 0) := by
    rw [← rawSumUpTo_ble_eq_range _ 0 n]
    congr 1; ext i₀
    have hb0 : Nat.ble 0 i₀ = true := Nat.ble_eq.mpr (Nat.zero_le i₀)
    rw [hb0]
    simp only [↓reduceIte]
    rw [← rawSumUpTo_ble_eq_range _ (i₀ + 1) n]
    congr 1; ext i₁
    split_ifs with h1
    · rw [← rawSumUpTo_ble_eq_range _ (i₁ + 1) n]
      congr 1; ext i₂
      split_ifs with h2
      · rw [← rawSumUpTo_ble_eq_range _ (i₂ + 1) n]
      · rfl
    · rfl
  simpa using h0

private lemma fastSumQuadsZ_eq_rawFast (n : ℕ) (f : Quad n → ℤ) (F : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hfF : ∀ q : Quad n, f q = F q.i₀.val q.i₁.val q.i₂.val q.i₃.val) :
    fastSumQuadsZ n f = rawQuadsFastZ n F :=
  (fastSumQuadsZ_eq_raw n f F hfF).trans (rawQuadsZ_eq_fast n F)

private def rawBit0 (u : ℕ) : Bool :=
  match u with
  | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 => true
  | _ => false

private def rawBit1 (u : ℕ) : Bool :=
  match u with
  | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 => true
  | _ => false

private def rawBit2 (u : ℕ) : Bool :=
  match u with
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 => true
  | _ => false

private def rawCopy (x : ℕ) : Bool :=
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => false
  | _ => true

private lemma rawBits_eq (x : Fin 16) :
    copyIdx x = rawCopy x.val ∧
    bit0 (localSpin x) = rawBit0 x.val ∧
    bit1 (localSpin x) = rawBit1 x.val ∧
    bit2 (localSpin x) = rawBit2 x.val := by
  revert x; decide

private def rawOmegaV8 (x y : ℕ) : ℤ :=
  sl2Eps (rawBit0 x) (rawBit0 y) * sl2Eps (rawBit1 x) (rawBit1 y) * sl2Eps (rawBit2 x) (rawBit2 y)

private def rawOmega11 (x y : ℕ) : ℤ :=
  if !rawCopy x && !rawCopy y then rawOmegaV8 x y else 0

private def rawOmega12 (x y : ℕ) : ℤ :=
  if (!rawCopy x && rawCopy y) || (rawCopy x && !rawCopy y) then rawOmegaV8 x y else 0

private def rawOmega22 (x y : ℕ) : ℤ :=
  if rawCopy x && rawCopy y then rawOmegaV8 x y else 0

private lemma rawOmegas_eq (x y : Fin 16) :
    omega11Z x y = rawOmega11 x.val y.val ∧
    omega12Z x y = rawOmega12 x.val y.val ∧
    omega22Z x y = rawOmega22 x.val y.val := by
  revert x y; decide

private def rawWedge22 (ω₁ ω₂ : ℕ → ℕ → ℤ) (a b c d : ℕ) : ℤ :=
  ω₁ a b * ω₂ c d - ω₁ a c * ω₂ b d + ω₁ a d * ω₂ b c +
  ω₁ b c * ω₂ a d - ω₁ b d * ω₂ a c + ω₁ c d * ω₂ a b

private def rawSym2NS (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ :=
  match m with
  | 0 => rawWedge22 rawOmega11 rawOmega11
  | 1 => rawWedge22 rawOmega11 rawOmega12
  | 2 => rawWedge22 rawOmega11 rawOmega22
  | 3 => rawWedge22 rawOmega12 rawOmega12
  | 4 => rawWedge22 rawOmega12 rawOmega22
  | _ => rawWedge22 rawOmega22 rawOmega22

private lemma sym2NSBasis16Z_eq_raw (m : Fin 6) (q : Quad 16) :
    sym2NSBasis16Z m q = rawSym2NS m.val q.i₀.val q.i₁.val q.i₂.val q.i₃.val := by
  fin_cases m <;> simp [sym2NSBasis16Z, rawSym2NS, wedge22Z, rawWedge22, rawOmegas_eq]

private lemma casimirKernelZ_zero_of_gt (k : Fin 3) (a b c d : Fin 16) (h : c < b) :
    casimirKernelZ k a b c d = 0 := by
  dsimp [casimirKernelZ]
  split_ifs with hc
  · exfalso
    have hb : ¬ (8 ≤ b.val) := by simpa [copyIdx] using hc.2.1
    have hc8 : 8 ≤ c.val := by simpa [copyIdx] using hc.2.2.1
    have hlt : c.val < b.val := h
    omega
  · rfl

private def rawCasimir (k : ℕ) (a b c d : ℕ) : ℤ :=
  if !rawCopy a && !rawCopy b && rawCopy c && rawCopy d then
    match k with
    | 0 =>
      sl2Eps (rawBit0 a) (rawBit0 b) * sl2Eps (rawBit0 c) (rawBit0 d) *
      sl2Gamma (rawBit1 a) (rawBit1 b) (rawBit1 c) (rawBit1 d) *
      sl2Gamma (rawBit2 a) (rawBit2 b) (rawBit2 c) (rawBit2 d)
    | 1 =>
      sl2Eps (rawBit1 a) (rawBit1 b) * sl2Eps (rawBit1 c) (rawBit1 d) *
      sl2Gamma (rawBit0 a) (rawBit0 b) (rawBit0 c) (rawBit0 d) *
      sl2Gamma (rawBit2 a) (rawBit2 b) (rawBit2 c) (rawBit2 d)
    | _ =>
      sl2Eps (rawBit2 a) (rawBit2 b) * sl2Eps (rawBit2 c) (rawBit2 d) *
      sl2Gamma (rawBit0 a) (rawBit0 b) (rawBit0 c) (rawBit0 d) *
      sl2Gamma (rawBit1 a) (rawBit1 b) (rawBit1 c) (rawBit1 d)
  else 0

private lemma casimirForm16Z_eq_raw (k : Fin 3) (q : Quad 16) :
    casimirForm16Z k q = rawCasimir k.val q.i₀.val q.i₁.val q.i₂.val q.i₃.val := by
  dsimp [casimirForm16Z]
  rw [casimirKernelZ_zero_of_gt k q.i₀ q.i₂ q.i₁ q.i₃ q.h₁₂,
      casimirKernelZ_zero_of_gt k q.i₀ q.i₃ q.i₁ q.i₂ (lt_trans q.h₁₂ q.h₂₃),
      casimirKernelZ_zero_of_gt k q.i₁ q.i₂ q.i₀ q.i₃ (lt_trans q.h₀₁ q.h₁₂),
      casimirKernelZ_zero_of_gt k q.i₁ q.i₃ q.i₀ q.i₂ (lt_trans q.h₀₁ (lt_trans q.h₁₂ q.h₂₃)),
      casimirKernelZ_zero_of_gt k q.i₂ q.i₃ q.i₀ q.i₁ (lt_trans q.h₀₁ (lt_trans q.h₁₂ q.h₂₃))]
  simp only [sub_zero, add_zero]
  have ha := rawBits_eq q.i₀
  have hb := rawBits_eq q.i₁
  have hc := rawBits_eq q.i₂
  have hd := rawBits_eq q.i₃
  dsimp [casimirKernelZ, rawCasimir]
  rw [ha.1, hb.1, hc.1, hd.1, ha.2.1, hb.2.1, hc.2.1, hd.2.1,
      ha.2.2.1, hb.2.2.1, hc.2.2.1, hd.2.2.1, ha.2.2.2, hb.2.2.2, hc.2.2.2, hd.2.2.2]
  cases rawCopy q.i₀.val <;> cases rawCopy q.i₁.val <;>
    cases rawCopy q.i₂.val <;> cases rawCopy q.i₃.val <;>
    (fin_cases k <;> (dsimp only; simp))

private def rawExc1 (a b c d : ℕ) : ℤ := rawCasimir 2 a b c d - rawCasimir 1 a b c d
private def rawExc2 (a b c d : ℕ) : ℤ := rawCasimir 2 a b c d + rawCasimir 1 a b c d - 2 * rawCasimir 0 a b c d

private lemma eExcZ_eq_raw (q : Quad 16) :
    eExc1Z q = rawExc1 q.i₀.val q.i₁.val q.i₂.val q.i₃.val ∧
    eExc2Z q = rawExc2 q.i₀.val q.i₁.val q.i₂.val q.i₃.val := by
  refine ⟨?_, ?_⟩
  · dsimp [eExc1Z, rawExc1]
    rw [casimirForm16Z_eq_raw 2 q, casimirForm16Z_eq_raw 1 q]
    rfl
  · dsimp [eExc2Z, rawExc2]
    rw [casimirForm16Z_eq_raw 2 q, casimirForm16Z_eq_raw 1 q, casimirForm16Z_eq_raw 0 q]
    rfl

private def expectedGram6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![24, 0, 0, 0, 0, 0;
     0, 24, 0, 0, 0, 0;
     0, 0, 16, -8, 0, 0;
     0, 0, -8, 112, 0, 0;
     0, 0, 0, 0, 24, 0;
     0, 0, 0, 0, 0, 24]

private def expectedGram6Entry (a b : ℕ) : ℤ :=
  match a, b with
  | 0, 0 => 24
  | 1, 1 => 24
  | 2, 2 => 16
  | 2, 3 => -8
  | 3, 2 => -8
  | 3, 3 => 112
  | 4, 4 => 24
  | 5, 5 => 24
  | _, _ => 0

private def checkGramRow (a : ℕ) : Bool :=
  rawAllFin 6 (fun b =>
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => rawSym2NS a i₀ i₁ i₂ i₃ * rawSym2NS b i₀ i₁ i₂ i₃) ==
      expectedGram6Entry a b)

private lemma checkGramRow_0 : checkGramRow 0 = true := rfl
private lemma checkGramRow_1 : checkGramRow 1 = true := rfl
private lemma checkGramRow_2 : checkGramRow 2 = true := rfl
private lemma checkGramRow_3 : checkGramRow 3 = true := rfl
private lemma checkGramRow_4 : checkGramRow 4 = true := rfl
private lemma checkGramRow_5 : checkGramRow 5 = true := rfl

private lemma sym2NSGram6_eq_expected : sym2NSGram6 = expectedGram6 := by
  have hrow : ∀ a : Fin 6, checkGramRow a.val = true := by
    intro a; fin_cases a
    · exact checkGramRow_0
    · exact checkGramRow_1
    · exact checkGramRow_2
    · exact checkGramRow_3
    · exact checkGramRow_4
    · exact checkGramRow_5
  have hraw : ∀ (a b : Fin 6),
      rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => rawSym2NS a.val i₀ i₁ i₂ i₃ * rawSym2NS b.val i₀ i₁ i₂ i₃) =
        expectedGram6Entry a.val b.val := by
    intro a b
    have hb := rawAllFin_sound 6 _ (hrow a) b
    simpa [beq_iff_eq] using hb
  ext a b
  dsimp [sym2NSGram6]
  rw [sym2NSBasis16_cast a, sym2NSBasis16_cast b, dotWedge4_intCast,
      fastSumQuadsZ_eq_rawFast 16 _
        (fun i₀ i₁ i₂ i₃ => rawSym2NS a.val i₀ i₁ i₂ i₃ * rawSym2NS b.val i₀ i₁ i₂ i₃)
        (fun q => by rw [sym2NSBasis16Z_eq_raw a q, sym2NSBasis16Z_eq_raw b q]),
      hraw a b]
  fin_cases a <;> fin_cases b <;> norm_num [expectedGram6Entry, expectedGram6]

/-- Theorem 10 (`mumford_product_fourfold_sym2_ns_rank_six`). -/
theorem mumford_product_fourfold_sym2_ns_rank_six :
    quadCount 16 = 1820 ∧
    (∀ m : Fin 6, IsSl2CubedInvariant16 (sym2NSBasis16 m)) ∧
    sym2NSGram6.det = 573308928 ∧
    LinearIndependent ℚ sym2NSBasis16 := by
  have hlen1820 : quadCount 16 = 1820 := by
    have hZ : ((quadCount 16 : ℕ) : ℤ) = 1820 := by
      dsimp [quadCount]
      rw [sumQuads_nat_cast_int,
          fastSumQuadsZ_eq_raw 16 _ (fun _ _ _ _ => (1 : ℤ)) (fun _ => Nat.cast_one)]
      rfl
    exact_mod_cast hZ
  have hdet : sym2NSGram6.det = 573308928 := by
    rw [sym2NSGram6_eq_expected]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, expectedGram6]
    norm_num
  have hlin : LinearIndependent ℚ sym2NSBasis16 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdot : ∀ a : Fin 6, ∑ b : Fin 6, c b * expectedGram6 a b = 0 := by
      intro a
      have h0 : dotWedge4 (sym2NSBasis16 a) (∑ b : Fin 6, c b • sym2NSBasis16 b) = 0 := by
        rw [hc, dotWedge4_zero_right]
      rw [dotWedge4_finset_sum_right] at h0
      have h1 : (∑ b : Fin 6, dotWedge4 (sym2NSBasis16 a) (c b • sym2NSBasis16 b)) =
          ∑ b : Fin 6, c b * expectedGram6 a b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [dotWedge4_smul_right, ← sym2NSGram6_eq_expected]
        rfl
      rw [← h1]
      exact h0
    have e0 := hdot 0; simp [Fin.sum_univ_six, expectedGram6] at e0
    have e1 := hdot 1; simp [Fin.sum_univ_six, expectedGram6] at e1
    have e2 := hdot 2; simp [Fin.sum_univ_six, expectedGram6] at e2
    have e3 := hdot 3; simp [Fin.sum_univ_six, expectedGram6] at e3
    have e4 := hdot 4; simp [Fin.sum_univ_six, expectedGram6] at e4
    have e5 := hdot 5; simp [Fin.sum_univ_six, expectedGram6] at e5
    intro m
    fin_cases m <;> (dsimp; linarith)
  exact ⟨hlen1820, sym2NSBasis16_invariant, hdet, hlin⟩

private def rawWeightTuple (i₀ i₁ i₂ i₃ : ℕ) : ℤ × ℤ × ℤ :=
  let w0 (x : ℕ) : ℤ := if rawBit0 x then -1 else 1
  let w1 (x : ℕ) : ℤ := if rawBit1 x then -1 else 1
  let w2 (x : ℕ) : ℤ := if rawBit2 x then -1 else 1
  ( w0 i₀ + w0 i₁ + w0 i₂ + w0 i₃
  , w1 i₀ + w1 i₁ + w1 i₂ + w1 i₃
  , w2 i₀ + w2 i₁ + w2 i₂ + w2 i₃ )

private lemma quadSpinWeight2_eq_raw (q : Quad 16) :
    quadSpinWeight 2 q = rawWeightTuple q.i₀.val q.i₁.val q.i₂.val q.i₃.val := by
  have h0 := rawBits_eq q.i₀
  have h1 := rawBits_eq q.i₁
  have h2 := rawBits_eq q.i₂
  have h3 := rawBits_eq q.i₃
  dsimp [quadSpinWeight, rawWeightTuple, spinBit]
  change ( (if bit0 (localSpin q.i₀) then (-1:ℤ) else 1) + (if bit0 (localSpin q.i₁) then -1 else 1) +
           (if bit0 (localSpin q.i₂) then -1 else 1) + (if bit0 (localSpin q.i₃) then -1 else 1)
         , (if bit1 (localSpin q.i₀) then (-1:ℤ) else 1) + (if bit1 (localSpin q.i₁) then -1 else 1) +
           (if bit1 (localSpin q.i₂) then -1 else 1) + (if bit1 (localSpin q.i₃) then -1 else 1)
         , (if bit2 (localSpin q.i₀) then (-1:ℤ) else 1) + (if bit2 (localSpin q.i₁) then -1 else 1) +
           (if bit2 (localSpin q.i₂) then -1 else 1) + (if bit2 (localSpin q.i₃) then -1 else 1) ) = _
  rw [h0.2.1, h1.2.1, h2.2.1, h3.2.1, h0.2.2.1, h1.2.2.1, h2.2.2.1, h3.2.2.1,
      h0.2.2.2, h1.2.2.2, h2.2.2.2, h3.2.2.2]

private def rawWeightEq (w : ℤ × ℤ × ℤ) (i₀ i₁ i₂ i₃ : ℕ) : Bool :=
  let t := rawWeightTuple i₀ i₁ i₂ i₃
  (t.1 == w.1) && (t.2.1 == w.2.1) && (t.2.2 == w.2.2)

private lemma fastMult2_eq_raw (w : ℤ × ℤ × ℤ) :
    fastSumQuadsZ 16 (fun q => if quadSpinWeight 2 q = w then (1 : ℤ) else 0) =
      rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq w i₀ i₁ i₂ i₃ then 1 else 0) := by
  apply fastSumQuadsZ_eq_rawFast
  intro q
  rw [quadSpinWeight2_eq_raw q]
  dsimp [rawWeightEq]
  by_cases h : rawWeightTuple q.i₀.val q.i₁.val q.i₂.val q.i₃.val = w
  · rw [ite_cond_eq_true _ _ (eq_true h)]
    rcases w with ⟨w0, w1, w2⟩
    simp [h]
  · rw [ite_cond_eq_false _ _ (eq_false h)]
    have hb : ((rawWeightTuple q.i₀.val q.i₁.val q.i₂.val q.i₃.val).1 == w.1 &&
               (rawWeightTuple q.i₀.val q.i₁.val q.i₂.val q.i₃.val).2.1 == w.2.1 &&
               (rawWeightTuple q.i₀.val q.i₁.val q.i₂.val q.i₃.val).2.2 == w.2.2) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      simp only [Bool.and_eq_true, beq_iff_eq] at htrue
      apply h
      ext
      · exact htrue.1.1
      · exact htrue.1.2
      · exact htrue.2
    simp only [hb, Bool.false_eq_true, ↓reduceIte]

private lemma mumfordInvDim2_raw :
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (0, 0, 0) i₀ i₁ i₂ i₃ then 1 else 0) -
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (2, 0, 0) i₀ i₁ i₂ i₃ then 1 else 0) -
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (0, 2, 0) i₀ i₁ i₂ i₃ then 1 else 0) -
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (0, 0, 2) i₀ i₁ i₂ i₃ then 1 else 0) +
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (2, 2, 0) i₀ i₁ i₂ i₃ then 1 else 0) +
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (2, 0, 2) i₀ i₁ i₂ i₃ then 1 else 0) +
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (0, 2, 2) i₀ i₁ i₂ i₃ then 1 else 0) -
    rawQuadsFastZ 16 (fun i₀ i₁ i₂ i₃ => if rawWeightEq (2, 2, 2) i₀ i₁ i₂ i₃ then 1 else 0) = 8 := rfl

private lemma eExc1_orth_raw :
    rawAllFin 6 (fun m =>
      rawQuadsFastZ 16 (fun a b c d => rawExc1 a b c d * rawSym2NS m a b c d) == 0) = true := rfl

private lemma eExc2_orth_raw :
    rawAllFin 6 (fun m =>
      rawQuadsFastZ 16 (fun a b c d => rawExc2 a b c d * rawSym2NS m a b c d) == 0) = true := rfl

/-- Theorem 11 (`mumford_product_fourfold_two_explicit_nonweil_exceptional_classes`). -/
theorem mumford_product_fourfold_two_explicit_nonweil_exceptional_classes :
    mumfordInvDim 2 = 8 ∧
    IsSl2CubedInvariant16 eExc1 ∧
    IsSl2CubedInvariant16 eExc2 ∧
    (∀ m : Fin 6, dotWedge4 eExc1 (sym2NSBasis16 m) = 0 ∧ dotWedge4 eExc2 (sym2NSBasis16 m) = 0) ∧
    dotWedge4 eExc1 eExc1 = 288 ∧
    dotWedge4 eExc1 eExc2 = 0 ∧
    dotWedge4 eExc2 eExc2 = 864 ∧
    LinearIndependent ℚ fullMumfordBasis16 ∧
    (∀ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) →
      a • eExc1 + b • eExc2 ∉ Submodule.span ℚ (Set.range sym2NSBasis16)) := by
  have hinvDim2 : mumfordInvDim 2 = 8 := by
    rw [mumfordInvDim_eq_fast]
    dsimp only
    rw [fastMult2_eq_raw (0, 0, 0), fastMult2_eq_raw (2, 0, 0),
        fastMult2_eq_raw (0, 2, 0), fastMult2_eq_raw (0, 0, 2),
        fastMult2_eq_raw (2, 2, 0), fastMult2_eq_raw (2, 0, 2),
        fastMult2_eq_raw (0, 2, 2), fastMult2_eq_raw (2, 2, 2)]
    exact mumfordInvDim2_raw
  let C0 : Wedge4 16 := fun q => (casimirForm16Z 0 q : ℚ)
  let C1 : Wedge4 16 := fun q => (casimirForm16Z 1 q : ℚ)
  let C2 : Wedge4 16 := fun q => (casimirForm16Z 2 q : ℚ)
  have hC0 := casimirForm16_invariant 0
  have hC1 := casimirForm16_invariant 1
  have hC2 := casimirForm16_invariant 2
  have he1_eq : eExc1 = C2 - C1 := by ext q; dsimp [eExc1, eExc1Z, C2, C1]; push_cast; rfl
  have he2_eq : eExc2 = C2 + C1 - (2 : ℚ) • C0 := by
    ext q; dsimp [eExc2, eExc2Z, C2, C1, C0]; push_cast; rfl
  have he1_inv : IsSl2CubedInvariant16 eExc1 := by
    rw [he1_eq]
    intro i
    exact ⟨by rw [derivWedge4_sub, (hC2 i).1, (hC1 i).1, sub_self],
           by rw [derivWedge4_sub, (hC2 i).2.1, (hC1 i).2.1, sub_self],
           by rw [derivWedge4_sub, (hC2 i).2.2, (hC1 i).2.2, sub_self]⟩
  have he2_inv : IsSl2CubedInvariant16 eExc2 := by
    rw [he2_eq]
    intro i
    exact ⟨by rw [derivWedge4_sub, derivWedge4_add, derivWedge4_smul, (hC2 i).1, (hC1 i).1, (hC0 i).1]; simp,
           by rw [derivWedge4_sub, derivWedge4_add, derivWedge4_smul, (hC2 i).2.1, (hC1 i).2.1, (hC0 i).2.1]; simp,
           by rw [derivWedge4_sub, derivWedge4_add, derivWedge4_smul, (hC2 i).2.2, (hC1 i).2.2, (hC0 i).2.2]; simp⟩
  have horth : ∀ m : Fin 6, dotWedge4 eExc1 (sym2NSBasis16 m) = 0 ∧ dotWedge4 eExc2 (sym2NSBasis16 m) = 0 := by
    have hZ1 : ∀ m : Fin 6, rawQuadsFastZ 16 (fun a b c d => rawExc1 a b c d * rawSym2NS m.val a b c d) = 0 := by
      intro m
      simpa [beq_iff_eq] using rawAllFin_sound 6 _ eExc1_orth_raw m
    have hZ2 : ∀ m : Fin 6, rawQuadsFastZ 16 (fun a b c d => rawExc2 a b c d * rawSym2NS m.val a b c d) = 0 := by
      intro m
      simpa [beq_iff_eq] using rawAllFin_sound 6 _ eExc2_orth_raw m
    intro m
    constructor
    · unfold eExc1
      rw [sym2NSBasis16_cast m, dotWedge4_intCast,
          fastSumQuadsZ_eq_rawFast 16 _
            (fun a b c d => rawExc1 a b c d * rawSym2NS m.val a b c d)
            (fun q => by rw [(eExcZ_eq_raw q).1, sym2NSBasis16Z_eq_raw m q]),
          hZ1 m]
      norm_num
    · unfold eExc2
      rw [sym2NSBasis16_cast m, dotWedge4_intCast,
          fastSumQuadsZ_eq_rawFast 16 _
            (fun a b c d => rawExc2 a b c d * rawSym2NS m.val a b c d)
            (fun q => by rw [(eExcZ_eq_raw q).2, sym2NSBasis16Z_eq_raw m q]),
          hZ2 m]
      norm_num
  have hd11 : dotWedge4 eExc1 eExc1 = 288 := by
    unfold eExc1
    rw [dotWedge4_intCast,
        fastSumQuadsZ_eq_rawFast 16 _ (fun a b c d => rawExc1 a b c d * rawExc1 a b c d)
          (fun q => by rw [(eExcZ_eq_raw q).1])]
    have h : rawQuadsFastZ 16 (fun a b c d => rawExc1 a b c d * rawExc1 a b c d) = 288 := rfl
    rw [h]; norm_num
  have hd12 : dotWedge4 eExc1 eExc2 = 0 := by
    unfold eExc1 eExc2
    rw [dotWedge4_intCast,
        fastSumQuadsZ_eq_rawFast 16 _ (fun a b c d => rawExc1 a b c d * rawExc2 a b c d)
          (fun q => by rw [(eExcZ_eq_raw q).1, (eExcZ_eq_raw q).2])]
    have h : rawQuadsFastZ 16 (fun a b c d => rawExc1 a b c d * rawExc2 a b c d) = 0 := rfl
    rw [h]; norm_num
  have hd22 : dotWedge4 eExc2 eExc2 = 864 := by
    unfold eExc2
    rw [dotWedge4_intCast,
        fastSumQuadsZ_eq_rawFast 16 _ (fun a b c d => rawExc2 a b c d * rawExc2 a b c d)
          (fun q => by rw [(eExcZ_eq_raw q).2])]
    have h : rawQuadsFastZ 16 (fun a b c d => rawExc2 a b c d * rawExc2 a b c d) = 864 := rfl
    rw [h]; norm_num
  have hd21 : dotWedge4 eExc2 eExc1 = 0 := by rw [dotWedge4_comm, hd12]
  have hlin6 := mumford_product_fourfold_sym2_ns_rank_six.2.2.2
  have hlin8 : LinearIndependent ℚ fullMumfordBasis16 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit_sum : (∑ idx : Fin 8, c idx • fullMumfordBasis16 idx) =
        (∑ m : Fin 6, c ⟨m.val, by omega⟩ • sym2NSBasis16 m) + c 6 • eExc1 + c 7 • eExc2 := by
      simp [Fin.sum_univ_eight, Fin.sum_univ_six, fullMumfordBasis16]
    rw [hsplit_sum] at hc
    have hc6 : c 6 = 0 := by
      have h0 : dotWedge4 eExc1 ((∑ m : Fin 6, c ⟨m.val, by omega⟩ • sym2NSBasis16 m) + c 6 • eExc1 + c 7 • eExc2) = 0 := by
        rw [hc, dotWedge4_zero_right]
      rw [dotWedge4_add_right, dotWedge4_add_right, dotWedge4_finset_sum_right,
        dotWedge4_smul_right, dotWedge4_smul_right, hd11, hd12] at h0
      have hsum0 : (∑ m : Fin 6, dotWedge4 eExc1 (c ⟨m.val, by omega⟩ • sym2NSBasis16 m)) = 0 := by
        apply Finset.sum_eq_zero; intro m _; rw [dotWedge4_smul_right, (horth m).1, mul_zero]
      rw [hsum0] at h0
      linarith
    have hc7 : c 7 = 0 := by
      have h0 : dotWedge4 eExc2 ((∑ m : Fin 6, c ⟨m.val, by omega⟩ • sym2NSBasis16 m) + c 6 • eExc1 + c 7 • eExc2) = 0 := by
        rw [hc, dotWedge4_zero_right]
      rw [dotWedge4_add_right, dotWedge4_add_right, dotWedge4_finset_sum_right,
        dotWedge4_smul_right, dotWedge4_smul_right, hd21, hd22] at h0
      have hsum0 : (∑ m : Fin 6, dotWedge4 eExc2 (c ⟨m.val, by omega⟩ • sym2NSBasis16 m)) = 0 := by
        apply Finset.sum_eq_zero; intro m _; rw [dotWedge4_smul_right, (horth m).2, mul_zero]
      rw [hsum0] at h0
      linarith
    rw [hc6, hc7, zero_smul, zero_smul, add_zero, add_zero] at hc
    have h6 := Fintype.linearIndependent_iff.mp hlin6 (fun m : Fin 6 => c ⟨m.val, by omega⟩) hc
    intro idx
    fin_cases idx
    · exact h6 0
    · exact h6 1
    · exact h6 2
    · exact h6 3
    · exact h6 4
    · exact h6 5
    · exact hc6
    · exact hc7
  have hdisjoint : ∀ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) →
      a • eExc1 + b • eExc2 ∉ Submodule.span ℚ (Set.range sym2NSBasis16) := by
    intro a b hab hmem
    let v := a • eExc1 + b • eExc2
    have horth_span : ∀ w ∈ Submodule.span ℚ (Set.range sym2NSBasis16), dotWedge4 v w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨m, rfl⟩
        dsimp [v]
        rw [dotWedge4_comm, dotWedge4_add_right, dotWedge4_smul_right, dotWedge4_smul_right,
          dotWedge4_comm (sym2NSBasis16 m) eExc1, dotWedge4_comm (sym2NSBasis16 m) eExc2,
          (horth m).1, (horth m).2]
        ring
      · exact dotWedge4_zero_right v
      · intro x y _ _ hx hy; rw [dotWedge4_add_right, hx, hy, add_zero]
      · intro r x _ hx; rw [dotWedge4_smul_right, hx, mul_zero]
    have hvv0 : dotWedge4 v v = 0 := horth_span v hmem
    have hvv_calc : dotWedge4 v v = 288 * a ^ 2 + 864 * b ^ 2 := by
      dsimp [v]
      rw [dotWedge4_add_right, dotWedge4_smul_right, dotWedge4_smul_right,
        dotWedge4_comm (a • eExc1 + b • eExc2) eExc1,
        dotWedge4_comm (a • eExc1 + b • eExc2) eExc2,
        dotWedge4_add_right, dotWedge4_add_right,
        dotWedge4_smul_right, dotWedge4_smul_right,
        dotWedge4_smul_right, dotWedge4_smul_right,
        hd11, hd12, hd21, hd22]
      ring
    rw [hvv_calc] at hvv0
    rcases hab with ha | hb
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      linarith
    · have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      linarith
  exact ⟨hinvDim2, he1_inv, he2_inv, horth, hd11, hd12, hd22, hlin8, hdisjoint⟩

/-- Theorem 12 (`k25_mutant_single_fourfold_or_broken_weight_rejected`). -/
theorem k25_mutant_single_fourfold_or_broken_weight_rejected :
    ((∀ i : Fin 2,
        sl2H 2 * sl2H ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ =
          sl2H ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ * sl2H 2 ∧
        sl2H 2 * sl2E ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ =
          sl2E ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ * sl2H 2 ∧
        sl2H 2 * sl2F ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ =
          sl2F ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ * sl2H 2) ∧
      ¬ ∃ c : ℚ, sl2H 2 = c • (1 : Matrix (Fin 8) (Fin 8) ℚ)) ∧
    (∀ α : Wedge4 8, IsSl2CubedInvariant8 α → dotWedge4 α omegaWedgeOmega8 = 0 → α = 0) ∧
    dotWedge4 (fun q => ((casimirForm16Z 2 q + casimirForm16Z 1 q : ℤ) : ℚ)) (sym2NSBasis16 3) ≠ 0 := by
  have hrel := mumford_sl2_cubed_lie_relations_on_V8.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    have hne : (2 : Fin 3) ≠ ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ := by
      fin_cases i <;> decide
    rcases hrel 2 ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩ hne with ⟨hH, hE, hF, _, _, _⟩
    exact ⟨sub_eq_zero.mp hH, sub_eq_zero.mp hE, sub_eq_zero.mp hF⟩
  · rintro ⟨c, hc⟩
    have h00 : sl2H 2 0 0 = (c • (1 : Matrix (Fin 8) (Fin 8) ℚ)) 0 0 := congrFun (congrFun hc 0) 0
    have h11 : sl2H 2 1 1 = (c • (1 : Matrix (Fin 8) (Fin 8) ℚ)) 1 1 := congrFun (congrFun hc 1) 1
    have hv0 : sl2H 2 0 0 = 1 := by decide
    have hv1 : sl2H 2 1 1 = -1 := by decide
    simp [hv0, hv1] at h00 h11
    linarith
  · intro α hInv hOrth
    rcases mumford_single_fourfold_no_exceptional_hodge_class with ⟨_, _, _, hNorm24, hChar⟩
    rcases (hChar α).mp hInv with ⟨c, rfl⟩
    rw [dotWedge4_comm, dotWedge4_smul_right, hNorm24] at hOrth
    have hc0 : c = 0 := by linarith
    rw [hc0, zero_smul]
  · rw [sym2NSBasis16_cast 3, dotWedge4_intCast,
        fastSumQuadsZ_eq_raw 16 _
          (fun a b c d => (rawCasimir 2 a b c d + rawCasimir 1 a b c d) * rawSym2NS 3 a b c d)
          (fun q => by
            rw [casimirForm16Z_eq_raw 2 q, casimirForm16Z_eq_raw 1 q, sym2NSBasis16Z_eq_raw 3 q]
            rfl)]
    have hZVal : rawQuadsZ 16
        (fun a b c d => (rawCasimir 2 a b c d + rawCasimir 1 a b c d) * rawSym2NS 3 a b c d) = -144 := rfl
    rw [hZVal]
    norm_num

end W25B.PoonenStollMumford
