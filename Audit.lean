/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Compile-time axiom, `Challenge` definition-body parity, and kernel `Expr` type
parity audit (`Challenge` vs `Solution`, zero incomplete proofs, zero `Lean.ofReduceBool`,
zero `Lean.ofReduceNat`).
-/
module

import all Solution
public meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``W25B.PoonenStollMumford.diagonal_addMonoidHom_and_two_torsion,
    ``W25B.PoonenStollMumford.wu_element_exists_unique,
    ``W25B.PoonenStollMumford.poonen_stoll_wu_deficiency_dichotomy,
    ``W25B.PoonenStollMumford.witness_nonalternating_yet_square_order_zmod2_sq,
    ``W25B.PoonenStollMumford.witness_deficiency_nonsquare_zmod2_cubed_order_eight,
    ``W25B.PoonenStollMumford.isogeny_style_pairing_quotient_squareness_invariance,
    ``W25B.PoonenStollMumford.mumford_sl2_cubed_lie_relations_on_V8,
    ``W25B.PoonenStollMumford.mumford_endomorphism_triviality_no_cm_no_qm,
    ``W25B.PoonenStollMumford.mumford_single_fourfold_no_exceptional_hodge_class,
    ``W25B.PoonenStollMumford.mumford_product_fourfold_sym2_ns_rank_six,
    ``W25B.PoonenStollMumford.mumford_product_fourfold_two_explicit_nonweil_exceptional_classes,
    ``W25B.PoonenStollMumford.k25_mutant_single_fourfold_or_broken_weight_rejected
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let envS := (← getEnv).setExporting false
  initSearchPath (← findSysroot)
  let envCRaw ← importModules #[
    { module := `Challenge, importAll := true }
  ] {} (loadExts := false)
  let envC := envCRaw.setExporting false

  let some chalModIdxC := envC.getModuleIdx? `Challenge
    | throwError "Missing module index for Challenge in Challenge environment"
  let some solModIdxS := envS.getModuleIdx? `Solution
    | throwError "Missing module index for Solution in Solution environment"

  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    let some ciS := envS.find? thm
      | throwError m!"Missing {thm} in Solution environment"
    let some ciC := envC.find? thm
      | throwError m!"Missing {thm} in Challenge environment"
    if ciC.levelParams != ciS.levelParams then
      throwError m!"LevelParams mismatch for {thm}: {ciC.levelParams} vs {ciS.levelParams}"
    if !(ciC.type == ciS.type) then
      throwError m!"Kernel Expr type mismatch for {thm}:\nChallenge: {ciC.type}\nSolution:  {ciS.type}"

  -- Forbid `Lean.ofReduceBool` and `Lean.ofReduceNat` across all constants defined in `Solution`
  let forbiddenBool := Name.mkStr2 "Lean" "ofReduceBool"
  let forbiddenNat := Name.mkStr2 "Lean" "ofReduceNat"
  for (nm, ciS) in envS.constants.toList do
    if envS.getModuleIdxFor? nm == some solModIdxS then
      let hasForbidden (e : Expr) : Bool :=
        e.foldConsts false fun c acc => acc || c == forbiddenBool || c == forbiddenNat
      let badT := hasForbidden ciS.type
      let badV := match ciS.value? (allowOpaque := true) with
        | some v => hasForbidden v
        | none => false
      if badT || badV then
        throwError m!"Forbidden Lean.ofReduceBool / Lean.ofReduceNat found in Solution constant {nm}"

  -- Verify exact kernel definition-body parity across all non-theorem, non-private `Challenge` constants
  let mut checkedDefs : Nat := 0
  for (nm, ciC) in envC.constants.toList do
    let modIdx? := envC.getModuleIdxFor? nm
    if modIdx? == some chalModIdxC && !targets.contains nm && !(nm.toString.startsWith "_private.") then
      checkedDefs := checkedDefs + 1
      let some ciS := envS.find? nm
        | throwError m!"Missing Challenge constant in Solution: {nm}"
      if ciC.levelParams != ciS.levelParams then
        throwError m!"LevelParams mismatch on {nm}"
      if !(ciC.type == ciS.type) then
        throwError m!"Kernel type mismatch on {nm}"
      match ciC, ciS with
      | .defnInfo dvC, .defnInfo dvS =>
        if !(dvC.value == dvS.value) then
          throwError m!"Kernel definition-body mismatch on {nm}"
      | .thmInfo _, .thmInfo _ => pure ()
      | .opaqueInfo _, .opaqueInfo _ => pure ()
      | .thmInfo _, .opaqueInfo _ =>
        if (nm.toString.splitOn "._proof_").length <= 1 then
          throwError m!"ConstantInfo thm/opaque mismatch on non-auxiliary constant {nm}"
      | .opaqueInfo _, .thmInfo _ =>
        if (nm.toString.splitOn "._proof_").length <= 1 then
          throwError m!"ConstantInfo opaque/thm mismatch on non-auxiliary constant {nm}"
      | .inductInfo ivC, .inductInfo ivS =>
        if ivC.ctors != ivS.ctors || ivC.numParams != ivS.numParams then
          throwError m!"Kernel inductive mismatch on {nm}"
      | .ctorInfo cvC, .ctorInfo cvS =>
        if cvC.induct != cvS.induct || cvC.numFields != cvS.numFields then
          throwError m!"Kernel constructor mismatch on {nm}"
      | .recInfo _, .recInfo _ => pure ()
      | _, _ => throwError m!"ConstantInfo kind mismatch on {nm}"

  logInfo m!"[AUDIT PASS] All 12 W25B.PoonenStollMumford theorems verified over stock Mathlib v4.36.0: exact Challenge/Solution kernel Expr type parity, {checkedDefs} Challenge definitions body-matched, zero Lean.ofReduceBool/ofReduceNat, and standard axioms only."

#check W25B.PoonenStollMumford.diagonal_addMonoidHom_and_two_torsion
#check W25B.PoonenStollMumford.wu_element_exists_unique
#check W25B.PoonenStollMumford.poonen_stoll_wu_deficiency_dichotomy
#check W25B.PoonenStollMumford.witness_nonalternating_yet_square_order_zmod2_sq
#check W25B.PoonenStollMumford.witness_deficiency_nonsquare_zmod2_cubed_order_eight
#check W25B.PoonenStollMumford.isogeny_style_pairing_quotient_squareness_invariance
#check W25B.PoonenStollMumford.mumford_sl2_cubed_lie_relations_on_V8
#check W25B.PoonenStollMumford.mumford_endomorphism_triviality_no_cm_no_qm
#check W25B.PoonenStollMumford.mumford_single_fourfold_no_exceptional_hodge_class
#check W25B.PoonenStollMumford.mumford_product_fourfold_sym2_ns_rank_six
#check W25B.PoonenStollMumford.mumford_product_fourfold_two_explicit_nonweil_exceptional_classes
#check W25B.PoonenStollMumford.k25_mutant_single_fourfold_or_broken_weight_rejected
#print axioms W25B.PoonenStollMumford.poonen_stoll_wu_deficiency_dichotomy
#print axioms W25B.PoonenStollMumford.mumford_product_fourfold_two_explicit_nonweil_exceptional_classes
