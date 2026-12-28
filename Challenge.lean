/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Palomar v0.4 Challenge Specification (`module` header, stock Mathlib v4.36.0
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 0 sibling imports, 0% overlap with
`openai/math@0364b3e06d` PR #11 Family-387):

Part I  (T01-T06): Poonen-Stoll (1999) Canonical Wu-Deficiency `#A = k^2` vs
                   `#A = 2 * k^2` Dichotomy for finite abelian groups with
                   non-degenerate antisymmetric pairings `A × A → AddCircle (1 : ℚ)`.
Part II (T07-T12): Mumford-Moonen-Zarhin (1999) `sl_2^3` Abelian Fourfold `X` (`70D`)
                   vs. Square `X^2` (`1,820D`) Non-Weil Exceptional `(2,2)`-Hodge
                   Representation (`End_{sl_2^3}(V_8) ≅ ℚ`, `invDim 1 = 1` vs
                   `invDim 2 = 8`, `rank Sym^2 NS(X^2) = 6`, and two explicit
                   orthogonal non-divisor, non-CM, non-QM integer 4-forms on `X^2`).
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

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
-- Exported Challenge Theorems (`12` Theorems: `6` Poonen-Stoll + `6` Mumford)
-- ============================================================================

/-- Theorem 1 (`diagonal_addMonoidHom_and_two_torsion`): For any bi-additive antisymmetric
pairing `e : A →+ A →+ AddCircle (1 : ℚ)`, the diagonal map `x ↦ e x x` is additive
(`AddMonoidHom`) and takes `2`-torsion values (`∀ x, 2 • e x x = 0`). -/
theorem diagonal_addMonoidHom_and_two_torsion
    {A : Type*} [AddCommGroup A]
    (e : A →+ A →+ AddCircle (1 : ℚ))
    (hanti : ∀ x y : A, e x y = - e y x) :
    (∀ x y : A, e (x + y) (x + y) = e x x + e y y) ∧
    (∀ x : A, 2 • e x x = 0) ∧
    ∃ δ : A →+ AddCircle (1 : ℚ), ∀ x : A, δ x = e x x := by
  sorry

/-- Theorem 2 (`wu_element_exists_unique`): For any finite abelian group `A` and injective
antisymmetric pairing `e : A →+ A →+ AddCircle (1 : ℚ)`, Pontryagin dual cardinality equality
`Nat.card (A →+ AddCircle (1 : ℚ)) = Nat.card A` yields a unique canonical Wu element `c : A`
satisfying `∀ x, e x x = e x c`, with `2 • c = 0` and `e c c ∈ {0, 1/2}`. -/
theorem wu_element_exists_unique
    {A : Type*} [AddCommGroup A] [Finite A]
    (e : A →+ A →+ AddCircle (1 : ℚ))
    (hanti : ∀ x y : A, e x y = - e y x)
    (hnd : Function.Injective e) :
    Nat.card (A →+ AddCircle (1 : ℚ)) = Nat.card A ∧
    (∃! c : A, ∀ x : A, e x x = e x c) ∧
    (∀ c : A, (∀ x : A, e x x = e x c) →
      2 • c = 0 ∧ (e c c = 0 ∨ e c c = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)))) := by
  sorry

/-- Theorem 3 (`poonen_stoll_wu_deficiency_dichotomy`): Flagship Poonen-Stoll (1999) dichotomy:
for any finite abelian group `A` with injective antisymmetric `e : A →+ A →+ AddCircle (1 : ℚ)`
and Wu element `c : A` (`∀ x, e x x = e x c`), `#A` is a square iff `e c c = 0`, and `#A` is
twice a square (`2 * k ^ 2`) iff `e c c = [1/2]`. -/
theorem poonen_stoll_wu_deficiency_dichotomy
    {A : Type*} [AddCommGroup A] [Finite A]
    (e : A →+ A →+ AddCircle (1 : ℚ))
    (hanti : ∀ x y : A, e x y = - e y x)
    (hnd : Function.Injective e)
    (c : A) (hc : ∀ x : A, e x x = e x c) :
    ((∃ k : ℕ, Nat.card A = k ^ 2) ↔ e c c = 0) ∧
    ((∃ k : ℕ, Nat.card A = 2 * k ^ 2) ↔ e c c = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) := by
  sorry

/-- Theorem 4 (`witness_nonalternating_yet_square_order_zmod2_sq`): Poonen-Stoll counterexample
to `#A = k^2 ⇒ alternating`: on `ZMod 2 × ZMod 2` (`Nat.card = 2^2`), `diagPairing2` is
antisymmetric and injective with nonzero Wu element `c = (1, 1) ≠ 0` (non-alternating since
`e (1, 0) (1, 0) = [1/2] ≠ 0`), yet `e c c = 0` and `Nat.card (ZMod 2 × ZMod 2) = 2 ^ 2`. -/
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
  sorry

/-- Theorem 5 (`witness_deficiency_nonsquare_zmod2_cubed_order_eight`): Odd Wu-deficiency
witness on `ZMod 2 × ZMod 2 × ZMod 2` (`Nat.card = 8 = 2 * 2^2`): `diagPairing3` is
antisymmetric and injective with Wu element `c = (1, 1, 1)`, `e c c = [1/2]`, and `#A` is not a square. -/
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
  sorry

/-- Theorem 6 (`isogeny_style_pairing_quotient_squareness_invariance`): Finite-group
Cassels-Tate isogeny invariance: any homomorphism `φ : A →+ A'` between finite abelian groups
with equal kernel and cokernel cardinalities satisfies `Nat.card A = Nat.card A'`, preserving
both `#A = k^2` and `#A = 2 * k^2` parity classes. -/
theorem isogeny_style_pairing_quotient_squareness_invariance
    {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] [Finite A] [Finite A']
    (φ : A →+ A')
    (h_ker_coker : Nat.card ↥φ.ker = Nat.card (A' ⧸ φ.range)) :
    Nat.card A = Nat.card A' ∧
    ((∃ k : ℕ, Nat.card A = k ^ 2) ↔ (∃ k : ℕ, Nat.card A' = k ^ 2)) ∧
    ((∃ k : ℕ, Nat.card A = 2 * k ^ 2) ↔ (∃ k : ℕ, Nat.card A' = 2 * k ^ 2)) := by
  sorry

/-- Theorem 7 (`mumford_sl2_cubed_lie_relations_on_V8`): The explicit operators
`(sl2H i, sl2E i, sl2F i)_{i ∈ Fin 3}` on `V_8 = ℚ^8` satisfy the `sl_2` commutation relations
`[H_i, E_i] = 2 E_i`, `[H_i, F_i] = -2 F_i`, `[E_i, F_i] = H_i`, and pairwise commute for `i ≠ j`. -/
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
  sorry

/-- Theorem 8 (`mumford_endomorphism_triviality_no_cm_no_qm`): Every linear endomorphism
`T : M_8(ℚ)` commuting with `(sl2H i, sl2E i, sl2F i)_{i ∈ Fin 3}` is a scalar multiple of the
identity (`∃ c : ℚ, T = c • 1`), certifying `End_{sl_2^3}(V_8) ≅ ℚ` (`0` CM and `0` QM structure). -/
theorem mumford_endomorphism_triviality_no_cm_no_qm (T : Matrix (Fin 8) (Fin 8) ℚ) :
    (∀ i : Fin 3,
      T * sl2H i = sl2H i * T ∧
      T * sl2E i = sl2E i * T ∧
      T * sl2F i = sl2F i * T) ↔
    ∃ c : ℚ, T = c • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
  sorry

/-- Theorem 9 (`mumford_single_fourfold_no_exceptional_hodge_class`): On Mumford's single
fourfold `X` (`70D` exterior space `⋀⁴ V_8`), `mumfordInvDim 1 = 1` and the joint `sl_2^3`
Lie-derivation kernel is `1`-dimensional, spanned uniquely by `omegaWedgeOmega8` (`ω ∧ ω`). -/
theorem mumford_single_fourfold_no_exceptional_hodge_class :
    quadCount 8 = 70 ∧
    mumfordInvDim 1 = 1 ∧
    IsSl2CubedInvariant8 omegaWedgeOmega8 ∧
    dotWedge4 omegaWedgeOmega8 omegaWedgeOmega8 = 24 ∧
    (∀ α : Wedge4 8, IsSl2CubedInvariant8 α ↔ ∃ c : ℚ, α = c • omegaWedgeOmega8) := by
  sorry

/-- Theorem 10 (`mumford_product_fourfold_sym2_ns_rank_six`): On `X²` (`1,820D` exterior space
`⋀⁴(V_8 ⊕ V_8)`), all `6` divisor-cup 4-forms `sym2NSBasis16` in `Sym² NS(X²)` are
`sl_2^3`-Lie-invariant, have nonsingular Gram determinant `573308928 > 0`, and are `ℚ`-linearly
independent (`rank Sym² NS(X²) = 6`). -/
theorem mumford_product_fourfold_sym2_ns_rank_six :
    quadCount 16 = 1820 ∧
    (∀ m : Fin 6, IsSl2CubedInvariant16 (sym2NSBasis16 m)) ∧
    sym2NSGram6.det = 573308928 ∧
    LinearIndependent ℚ sym2NSBasis16 := by
  sorry

/-- Theorem 11 (`mumford_product_fourfold_two_explicit_nonweil_exceptional_classes`):
Flagship Moonen-Zarhin-Mumford Hodge Theorem: on `X²`, `mumfordInvDim 2 = 8` and the two
explicit integer 4-forms `eExc1, eExc2` are `sl_2^3`-Lie-invariant, orthogonal to all `6`
generators of `Sym² NS(X²)`, have positive-definite `2 × 2` Gram matrix `diag(288, 864)`
(`det = 248832 > 0`), extend `sym2NSBasis16` to an `8`-element `ℚ`-linearly independent
invariant basis `fullMumfordBasis16`, and span a `2`-dimensional space disjoint (except at `0`)
from `Sym² NS(X²)`. -/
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
  sorry

/-- Theorem 12 (`k25_mutant_single_fourfold_or_broken_weight_rejected`): Sharpness & negative
controls: (i) dropping the third `sl_2` factor (`sl_2²` instead of `sl_2³`) admits a non-scalar
commuting endomorphism `sl2H 2` (`dim End_{sl_2²}(V_8) > 1`); (ii) on the single fourfold `X`,
every `sl_2³`-invariant 4-form orthogonal to `ω ∧ ω` vanishes (`α = 0`); and (iii) flipping the
relative Casimir sign in `eExc1` (`C₂ + C₁`) breaks orthogonality to `Sym² NS(X²)`. -/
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
  sorry

end W25B.PoonenStollMumford
