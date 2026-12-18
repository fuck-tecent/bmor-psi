import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TransferLocalPhases
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotRowPhase
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DyadicCharacterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Algebra.BigOperators.Associated
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AveragedArithmeticTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferIntegerPhases.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem transfer_equation_mod_left (p L R M : ℕ) (v w s : ℤ)
    (hpL : p ∣ L) (h : v * R - w * L = s * M) :
    (v : ZMod p) * (R : ZMod p) = (s : ZMod p) * (M : ZMod p) := by
  have hL : (L : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hpL
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at he
  simpa only [hL, mul_zero, sub_zero] using he

theorem transfer_equation_mod_right (p L R M : ℕ) (v w s : ℤ)
    (hpR : p ∣ R) (h : v * R - w * L = s * M) :
    -(w : ZMod p) * (L : ZMod p) = (s : ZMod p) * (M : ZMod p) := by
  have hR : (R : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hpR
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at he
  simpa only [hR, mul_zero, zero_sub, neg_mul] using he

theorem transfer_equation_mod_outside (p L R M : ℕ) (v w s : ℤ)
    (h : v * R - w * L = s * M) :
    (v : ZMod p) * (R : ZMod p) - (w : ZMod p) * (L : ZMod p) =
      (s : ZMod p) * (M : ZMod p) := by
  have he := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at he
  exact he

theorem zmod_natCast_ne_zero_of_coprime {p : ℕ} [Fact p.Prime] (a : ℕ)
    (h : a.Coprime p) : (a : ZMod p) ≠ 0 :=
  isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime a p).mpr h)

theorem transfer_left_additive_integer {p : ℕ} [Fact p.Prime]
    (L R M D : ℕ) (v w s : ℤ) (t : ZMod p)
    (hpL : p ∣ L) (hM : M.Coprime p) (hR : R.Coprime p) (hD : D.Coprime p)
    (hrel : v * R - w * L = s * M) :
    ZMod.stdAddChar (t * ((v : ZMod p) / ((M : ZMod p) * (D : ZMod p)))) =
      ZMod.stdAddChar (t * ((s : ZMod p) / ((R : ZMod p) * (D : ZMod p)))) :=
  transfer_left_additive _ _ _ _ _ _
    (zmod_natCast_ne_zero_of_coprime M hM)
    (zmod_natCast_ne_zero_of_coprime R hR)
    (zmod_natCast_ne_zero_of_coprime D hD)
    (transfer_equation_mod_left p L R M v w s hpL hrel)

theorem transfer_right_additive_integer {p : ℕ} [Fact p.Prime]
    (L R M D : ℕ) (v w s : ℤ) (t : ZMod p)
    (hpR : p ∣ R) (hM : M.Coprime p) (hL : L.Coprime p) (hD : D.Coprime p)
    (hrel : v * R - w * L = s * M) :
    star (ZMod.stdAddChar (t * ((w : ZMod p) / ((M : ZMod p) * (D : ZMod p))))) =
      ZMod.stdAddChar (t * ((s : ZMod p) / ((L : ZMod p) * (D : ZMod p)))) :=
  transfer_right_additive _ _ _ _ _ _
    (zmod_natCast_ne_zero_of_coprime M hM)
    (zmod_natCast_ne_zero_of_coprime L hL)
    (zmod_natCast_ne_zero_of_coprime D hD)
    (transfer_equation_mod_right p L R M v w s hpR hrel)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferRowProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate


theorem transfer_left_row {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (P D v s t : ZMod p) (R : I → ZMod p)
    (ν S O : ℂ) (b : ℤ)
    (hP : P ≠ 0) (hD : D ≠ 0) (hR : (∏ i, R i) ≠ 0) (hs : s ≠ 0)
    (hrel : v * (∏ i, R i) = s * P) :
    ZMod.stdAddChar (t * (v / (P * D))) * ν * χ P ^ b * S * O =
      ZMod.stdAddChar (t * (s / ((∏ i, R i) * D))) *
        (ν * χ (v / s) ^ b) * S * (∏ i, χ (R i) ^ b) * O := by
  rw [transfer_left_additive P (∏ i, R i) D v s t hP hR hD hrel,
    transfer_incoming_character χ P (∏ i, R i) v s hs hrel b,
    character_product_power χ R b]
  ring


theorem transfer_right_row {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (P D w s t : ZMod p) (L : I → ZMod p)
    (ν S O : ℂ) (b : ℤ)
    (hP : P ≠ 0) (hD : D ≠ 0) (hL : (∏ i, L i) ≠ 0) (hs : s ≠ 0)
    (hrel : -w * (∏ i, L i) = s * P) :
    conj (ZMod.stdAddChar (t * (w / (P * D))) * ν * χ P ^ b * S * O) =
      ZMod.stdAddChar (t * (s / ((∏ i, L i) * D))) *
        (conj ν * χ (-w / s) ^ (-b)) * conj S * (∏ i, χ (L i) ^ (-b)) * conj O := by
  have hc : conj (χ P ^ b) = χ (-w / s) ^ (-b) * ∏ i, χ (L i) ^ (-b) := by
    rw [transfer_incoming_character χ P (∏ i, L i) (-w) s hs hrel b, map_mul,
      conjugate_character_power, conjugate_character_power, character_product_power]
  rw [map_mul, map_mul, map_mul, map_mul, hc,
    transfer_right_additive P (∏ i, L i) D w s t hP hL hD hrel]
  ring


theorem transfer_outside_row {p : ℕ} [Fact p.Prime]
    (P L R D v w s t : ZMod p) (νv νw C SL SR : ℂ)
    (hP : P ≠ 0) (hL : L ≠ 0) (hR : R ≠ 0) (hD : D ≠ 0)
    (hC : ‖C‖ = 1) (hrel : v * R - w * L = s * P) :
    (ZMod.stdAddChar (t * (v / (P * L * D))) * νv * C * SL) *
      conj (ZMod.stdAddChar (t * (w / (P * R * D))) * νw * C * SR) =
    ZMod.stdAddChar (t * (s / (L * R * D))) * (νv * conj νw) * SL * conj SR := by
  have hCC : C * conj C = 1 := by
    rw [Complex.mul_conj', hC]
    norm_num
  simp only [map_mul (starRingEnd ℂ)]
  calc
    _ = (ZMod.stdAddChar (t * (v / (P * L * D))) *
        conj (ZMod.stdAddChar (t * (w / (P * R * D))))) *
        (νv * conj νw) * (C * conj C) * SL * conj SR := by ring
    _ = _ := by
      rw [transfer_outside_additive P L R D v w s t hP hL hR hD hrel, hCC, mul_one]


theorem character_row_norm_one {I : Type*} [Fintype I] {p : ℕ}
    (χ : DirichletCharacter ℂ p) (q : I → ZMod p) (b : I → ℤ)
    (hq : ∀ i, IsUnit (q i)) : ‖∏ i, χ (q i) ^ b i‖ = 1 := by
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨u, hu⟩ := hq i
  rw [← hu, norm_zpow, χ.unit_norm_eq_one, one_zpow]


theorem transfer_phase_product {H Y : Type*} [Fintype H] [Fintype Y]
    (left right : H → ℂ) (outLeft outRight : Y → ℂ) :
    ((∏ h, left h) * ∏ y, outLeft y) * conj ((∏ h, right h) * ∏ y, outRight y) =
      (∏ h, left h) * (∏ h, conj (right h)) * ∏ y, outLeft y * conj (outRight y) := by
  rw [map_mul, map_prod, map_prod, Finset.prod_mul_distrib]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferGraphRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def transferredLabels {H Y K : Type*} (L R : H → K) (U : Y → K) : (Bool × H) ⊕ Y → K
  | .inl (true, h) => L h
  | .inl (false, h) => R h
  | .inr y => U y


theorem transferredGraph_left_row {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (L R : H → ZMod p) (U : Y → ZMod p) (h : H) :
    (∏ j, χ (transferredLabels L R U j) ^ transferredGraph b (.inl (true, h)) j) =
      (∏ k, χ (L k) ^ b (some (.inl h)) (some (.inl k))) *
      (∏ k, χ (R k) ^ b (some (.inl h)) none) *
      (∏ y, χ (U y) ^ b (some (.inl h)) (some (.inr y))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [transferredLabels, transferredGraph, transferCopySign, ite_true,
    Bool.true_eq_false, ite_false, one_mul]


theorem transferredGraph_right_row {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (L R : H → ZMod p) (U : Y → ZMod p) (h : H) :
    (∏ j, χ (transferredLabels L R U j) ^ transferredGraph b (.inl (false, h)) j) =
      (∏ k, χ (L k) ^ (-b (some (.inl h)) none)) *
      (∏ k, χ (R k) ^ (-b (some (.inl h)) (some (.inl k)))) *
      (∏ y, χ (U y) ^ (-b (some (.inl h)) (some (.inr y)))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [transferredLabels, transferredGraph, transferCopySign, ite_true,
    Bool.false_eq_true, ite_false, neg_one_mul]

theorem transferredGraph_outside_row {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (L R : H → ZMod p) (U : Y → ZMod p) (y : Y) :
    (∏ j, χ (transferredLabels L R U j) ^ transferredGraph b (.inr y) j) =
      (∏ k, χ (L k) ^ b (some (.inr y)) (some (.inl k))) *
      (∏ k, χ (R k) ^ (-b (some (.inr y)) (some (.inl k)))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [transferredLabels, transferredGraph, transferCopySign, ite_true,
    Bool.false_eq_true, ite_false, one_mul, neg_one_mul, zpow_zero, Finset.prod_const_one, mul_one]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferGraphPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate


noncomputable def retainedGraphRow {I : Type*} [Fintype I] {p : ℕ}
    (χ : DirichletCharacter ℂ p) (b : Option I → Option I → ℤ)
    (i : I) (P : ZMod p) (q : I → ZMod p) : ℂ :=
  χ P ^ b (some i) none * ∏ j, χ (q j) ^ b (some i) (some j)

noncomputable def updatedGraphRow {H Y : Type*} [Fintype H] [Fintype Y] {p : ℕ}
    (χ : DirichletCharacter ℂ p) (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (i : (Bool × H) ⊕ Y) (L R : H → ZMod p) (U : Y → ZMod p) : ℂ :=
  ∏ j, χ (transferredLabels L R U j) ^ transferredGraph b i j


theorem transfer_left_graph_factor {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (h : H)
    (P D v s t : ZMod p) (L R : H → ZMod p) (U : Y → ZMod p) (ν : ℂ)
    (hP : P ≠ 0) (hD : D ≠ 0) (hR : (∏ k, R k) ≠ 0) (hs : s ≠ 0)
    (hrel : v * (∏ k, R k) = s * P) :
    ZMod.stdAddChar (t * (v / (P * D))) * ν *
      retainedGraphRow χ b (.inl h) P (Sum.elim L U) =
    ZMod.stdAddChar (t * (s / ((∏ k, R k) * D))) *
      (ν * χ (v / s) ^ b (some (.inl h)) none) *
      updatedGraphRow χ b (.inl (true, h)) L R U := by
  unfold retainedGraphRow updatedGraphRow
  rw [Fintype.prod_sum_type, transferredGraph_left_row]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have he := transfer_left_row χ P D v s t R ν
    (∏ k, χ (L k) ^ b (some (.inl h)) (some (.inl k)))
    (∏ y, χ (U y) ^ b (some (.inl h)) (some (.inr y)))
    (b (some (.inl h)) none) hP hD hR hs hrel
  calc
    _ = ZMod.stdAddChar (t * (v / (P * D))) * ν * χ P ^ b (some (.inl h)) none *
        (∏ k, χ (L k) ^ b (some (.inl h)) (some (.inl k))) *
        ∏ y, χ (U y) ^ b (some (.inl h)) (some (.inr y)) := by ring
    _ = _ := by rw [he]; ring

theorem transfer_right_graph_factor {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (h : H)
    (P D w s t : ZMod p) (L R : H → ZMod p) (U : Y → ZMod p) (ν : ℂ)
    (hP : P ≠ 0) (hD : D ≠ 0) (hL : (∏ k, L k) ≠ 0) (hs : s ≠ 0)
    (hrel : -w * (∏ k, L k) = s * P) :
    conj (ZMod.stdAddChar (t * (w / (P * D))) * ν *
      retainedGraphRow χ b (.inl h) P (Sum.elim R U)) =
    ZMod.stdAddChar (t * (s / ((∏ k, L k) * D))) *
      (conj ν * χ (-w / s) ^ (-b (some (.inl h)) none)) *
      updatedGraphRow χ b (.inl (false, h)) L R U := by
  unfold retainedGraphRow updatedGraphRow
  rw [Fintype.prod_sum_type, transferredGraph_right_row]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have he := transfer_right_row χ P D w s t L ν
    (∏ k, χ (R k) ^ b (some (.inl h)) (some (.inl k)))
    (∏ y, χ (U y) ^ b (some (.inl h)) (some (.inr y)))
    (b (some (.inl h)) none) hP hD hL hs hrel
  calc
    _ = conj (ZMod.stdAddChar (t * (w / (P * D))) * ν * χ P ^ b (some (.inl h)) none *
        (∏ k, χ (R k) ^ b (some (.inl h)) (some (.inl k))) *
        ∏ y, χ (U y) ^ b (some (.inl h)) (some (.inr y))) := by congr 1; ring
    _ = _ := by
      rw [he]
      simp only [map_prod (starRingEnd ℂ), conjugate_character_power]
      ring


theorem transfer_common_row_norm_one {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (y : Y)
    (P : ZMod p) (U : Y → ZMod p) (hP : IsUnit P)
    (hU : ∀ z, z ≠ y → IsUnit (U z)) (hb : b (some (.inr y)) (some (.inr y)) = 0) :
    ‖χ P ^ b (some (.inr y)) none *
      ∏ z, χ (U z) ^ b (some (.inr y)) (some (.inr z))‖ = 1 := by
  classical
  obtain ⟨u, hu⟩ := hP
  rw [norm_mul, ← hu, norm_zpow, χ.unit_norm_eq_one, one_zpow, one_mul, norm_prod]
  apply Finset.prod_eq_one
  intro z _
  by_cases hz : z = y
  · subst z
    rw [hb, zpow_zero, norm_one]
  · obtain ⟨a, ha⟩ := hU z hz
    rw [← ha, norm_zpow, χ.unit_norm_eq_one, one_zpow]


theorem transfer_outside_graph_factor {H Y : Type*} [Fintype H] [Fintype Y]
    {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (y : Y)
    (P LP RP D v w s t : ZMod p) (L R : H → ZMod p) (U : Y → ZMod p)
    (νv νw : ℂ) (hP : P ≠ 0) (hL : LP ≠ 0) (hR : RP ≠ 0) (hD : D ≠ 0)
    (hcommon : ‖χ P ^ b (some (.inr y)) none *
      ∏ z, χ (U z) ^ b (some (.inr y)) (some (.inr z))‖ = 1)
    (hrel : v * RP - w * LP = s * P) :
    (ZMod.stdAddChar (t * (v / (P * LP * D))) * νv *
      retainedGraphRow χ b (.inr y) P (Sum.elim L U)) *
      conj (ZMod.stdAddChar (t * (w / (P * RP * D))) * νw *
        retainedGraphRow χ b (.inr y) P (Sum.elim R U)) =
    ZMod.stdAddChar (t * (s / (LP * RP * D))) * (νv * conj νw) *
      updatedGraphRow χ b (.inr y) L R U := by
  unfold retainedGraphRow updatedGraphRow
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, transferredGraph_outside_row]
  simp only [Sum.elim_inl, Sum.elim_inr]
  let C := χ P ^ b (some (.inr y)) none *
    ∏ z, χ (U z) ^ b (some (.inr y)) (some (.inr z))
  let SL := ∏ k, χ (L k) ^ b (some (.inr y)) (some (.inl k))
  let SR := ∏ k, χ (R k) ^ b (some (.inr y)) (some (.inl k))
  have he := transfer_outside_row P LP RP D v w s t νv νw C SL SR hP hL hR hD hcommon hrel
  calc
    _ = (ZMod.stdAddChar (t * (v / (P * LP * D))) * νv * C * SL) *
        conj (ZMod.stdAddChar (t * (w / (P * RP * D))) * νw * C * SR) := by
      dsimp [C, SL, SR]
      apply congrArg₂ (fun a b : ℂ => a * conj b) <;> ring
    _ = _ := by
      rw [he]
      dsimp [SL, SR]
      simp only [map_prod (starRingEnd ℂ), conjugate_character_power]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferredPivotSubstitution.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


def reconstructedPivot (N s : ℤ) : ℕ := (N / s).toNat

theorem reconstructedPivot_of_eq (N s : ℤ) (hs : s ≠ 0) (M : ℕ)
    (h : N = s * M) : reconstructedPivot N s = M := by
  rw [reconstructedPivot, Int.ediv_eq_of_eq_mul_right hs h, Int.toNat_natCast]

def validTransferredPivot (T : Finset ℕ) (N s : ℤ) : Prop :=
  s ≠ 0 ∧ s ∣ N ∧ 0 < N / s ∧ reconstructedPivot N s ∈ T

theorem validTransferredPivot_of_eq (T : Finset ℕ) (N s : ℤ) (hs : s ≠ 0)
    (M : ℕ) (hM : 0 < M) (hMT : M ∈ T) (h : N = s * M) :
    validTransferredPivot T N s := by
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [h]
    exact dvd_mul_right s M
  · rw [Int.ediv_eq_of_eq_mul_right hs h]
    exact_mod_cast hM
  · rw [reconstructedPivot_of_eq N s hs M h]
    exact hMT

theorem validTransferredPivot_equation (T : Finset ℕ) (N s : ℤ)
    (h : validTransferredPivot T N s) :
    N = s * reconstructedPivot N s := by
  rw [reconstructedPivot, Int.toNat_of_nonneg h.2.2.1.le]
  exact (Int.mul_ediv_cancel' h.2.1).symm


theorem transferred_pivot_substitution (T : Finset ℕ)
    (hT : ∀ M ∈ T, 0 < M) (N s : ℤ) (f : ℕ → ℂ) :
    (∑ M ∈ T, if s ≠ 0 ∧ N = s * M then f M else 0) =
      if validTransferredPivot T N s then f (reconstructedPivot N s) else 0 := by
  by_cases h : validTransferredPivot T N s
  · rw [ite_eq_left h, Finset.sum_eq_single (reconstructedPivot N s)]
    · rw [ite_eq_left ⟨h.1, validTransferredPivot_equation T N s h⟩]
    · intro M _ hne
      rw [ite_eq_right]
      rintro ⟨hs, he⟩
      exact hne (reconstructedPivot_of_eq N s hs M he).symm
    · exact fun hn => (hn h.2.2.2).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro M hMT
    rw [ite_eq_right]
    rintro ⟨hs, he⟩
    exact h (validTransferredPivot_of_eq T N s hs M (hT M hMT) hMT he)


theorem offDiagonal_pivot_substitution {A : Type*} [Fintype A]
    (T : Finset ℕ) (hT : ∀ M ∈ T, 0 < M) (S : Finset ℤ)
    (L : A → ℕ) (v : A → ℤ) (c : ℕ → A → ℂ) :
    (∑ M ∈ T, ∑ s ∈ S, ∑ a, ∑ b,
      if s ≠ 0 ∧ v a * L b - v b * L a = s * M then c M a * conj (c M b) else 0) =
    ∑ s ∈ S, ∑ a, ∑ b,
      if validTransferredPivot T (v a * L b - v b * L a) s
      then c (reconstructedPivot (v a * L b - v b * L a) s) a *
        conj (c (reconstructedPivot (v a * L b - v b * L a) s) b) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact transferred_pivot_substitution T hT _ s (fun M => c M a * conj (c M b))


theorem sum_pivotOffDiagonal_eq_substitution {A : Type*} [Fintype A]
    (T : Finset ℕ) (hT : ∀ M ∈ T, 0 < M) (B H V : ℕ)
    (L : A → ℕ) (v : A → ℤ) (c : ℕ → A → ℂ)
    (hv : ∀ a, (v a).natAbs ≤ B) (hL : ∀ a, L a ≤ H)
    (hscale : ∀ M ∈ T, 2 * B * H ≤ V * M) :
    (∑ M ∈ T, pivotOffDiagonal M L v (c M)) =
      ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
        if validTransferredPivot T (v a * L b - v b * L a) s
        then c (reconstructedPivot (v a * L b - v b * L a) s) a *
          conj (c (reconstructedPivot (v a * L b - v b * L a) s) b) else 0 := by
  calc
    _ = ∑ M ∈ T, ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
        if s ≠ 0 ∧ v a * L b - v b * L a = s * M then c M a * conj (c M b) else 0 := by
      apply Finset.sum_congr rfl
      intro M hMT
      exact pivotOffDiagonal_eq_frequency_sum M B H V (hT M hMT) L v (c M)
        hv hL (hscale M hMT)
    _ = _ := offDiagonal_pivot_substitution T hT (transferFrequencyRange V) L v c

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RecursiveTransferWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def historyPivot {State : Type*} (sys : TransferHistorySystem State)
    (σ : State) (s v w : ℤ) : ℕ :=
  reconstructedPivot (v * sys.rightProduct σ - w * sys.leftProduct σ) s

theorem ValidTransferNode.historyPivot_eq {State : Type*} {sys : TransferHistorySystem State}
    {σ : State} {s v w : ℤ} {P : ℕ} (h : ValidTransferNode sys σ s v w P) :
    historyPivot sys σ s v w = P :=
  reconstructedPivot_of_eq _ _ h.root_ne_zero P h.relation


noncomputable def recursiveTransferWeight {State : Type*} (sys : TransferHistorySystem State)
    (leaf : State → ℤ → ℂ) (cutoff : State → ℤ → ℤ → ℤ → ℝ) :
    (n : ℕ) → State → FrequencyTree ℤ n → ℂ
  | 0, σ, v => leaf σ v
  | n + 1, σ, t =>
      let v := frequencyRoot n t.2.1
      let w := frequencyRoot n t.2.2
      let P := historyPivot sys σ t.1 v w
      if ValidTransferNode sys σ t.1 v w P then
        (cutoff σ t.1 v w : ℂ) *
          recursiveTransferWeight sys leaf cutoff n (sys.leftState σ P) t.2.1 *
          star (recursiveTransferWeight sys leaf cutoff n (sys.rightState σ P) t.2.2)
      else 0


theorem recursiveTransferWeight_node {State : Type*} (sys : TransferHistorySystem State)
    (leaf : State → ℤ → ℂ) (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ (n + 1)) (P : ℕ)
    (hP : ValidTransferNode sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P) :
    recursiveTransferWeight sys leaf cutoff (n + 1) σ t =
      (cutoff σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) : ℂ) *
        recursiveTransferWeight sys leaf cutoff n (sys.leftState σ P) t.2.1 *
        star (recursiveTransferWeight sys leaf cutoff n (sys.rightState σ P) t.2.2) := by
  simp only [recursiveTransferWeight, hP.historyPivot_eq, hP, ite_true]

theorem recursiveTransferWeight_nonzero_valid {State : Type*} (sys : TransferHistorySystem State)
    (leaf : State → ℤ → ℂ) (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n)
    (ht : recursiveTransferWeight sys leaf cutoff n σ t ≠ 0) :
    ValidTransferHistory sys n σ t := by
  induction n generalizing σ with
  | zero => trivial
  | succ n ih =>
    let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    by_cases hP : ValidTransferNode sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
    · rw [recursiveTransferWeight_node sys leaf cutoff n σ t P hP] at ht
      have hl : recursiveTransferWeight sys leaf cutoff n (sys.leftState σ P) t.2.1 ≠ 0 := by
        intro hz
        simp only [hz, mul_zero, zero_mul, ne_eq, not_true_eq_false] at ht
      have hr : recursiveTransferWeight sys leaf cutoff n (sys.rightState σ P) t.2.2 ≠ 0 := by
        intro hz
        simp only [hz, star_zero, mul_zero, ne_eq, not_true_eq_false] at ht
      exact ⟨P, hP, ih _ _ hl, ih _ _ hr⟩
    · exact False.elim (ht (by simp only [recursiveTransferWeight, P, hP, ite_false]))


theorem recursiveTransferWeight_square_le {State : Type*} (sys : TransferHistorySystem State)
    (leaf : State → ℤ → ℂ) (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hleaf : ∀ σ v, ‖leaf σ v‖ ^ 2 ≤ B)
    (hcut : ∀ σ s v w, |cutoff σ s v w| ≤ 1)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    ‖recursiveTransferWeight sys leaf cutoff n σ t‖ ^ 2 ≤ B ^ (2 ^ n) := by
  induction n generalizing σ with
  | zero => simpa only [recursiveTransferWeight, pow_zero, pow_one] using hleaf σ t
  | succ n ih =>
    let P := historyPivot sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
    by_cases hP : ValidTransferNode sys σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) P
    · rw [recursiveTransferWeight_node sys leaf cutoff n σ t P hP,
        norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
      have hc : |cutoff σ t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)| ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hcut σ t.1 _ _) 2
      calc
        _ ≤ (1 * B ^ (2 ^ n)) * B ^ (2 ^ n) :=
          mul_le_mul (mul_le_mul hc (ih _ _) (sq_nonneg _) (by norm_num))
            (ih _ _) (sq_nonneg _) (by positivity)
        _ = _ := by rw [one_mul, ← pow_add, pow_succ]; congr 1; omega
    · simp only [recursiveTransferWeight, P, hP, ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity


theorem recursiveTransferWeight_square_exp_le {State : Type*} (sys : TransferHistorySystem State)
    (leaf : State → ℤ → ℂ) (cutoff : State → ℤ → ℤ → ℤ → ℝ)
    (Δ K : ℝ) (hleaf : ∀ σ v, ‖leaf σ v‖ ^ 2 ≤ Real.exp (-Δ + K))
    (hcut : ∀ σ s v w, |cutoff σ s v w| ≤ 1)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    ‖recursiveTransferWeight sys leaf cutoff n σ t‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * K) := by
  apply (recursiveTransferWeight_square_le sys leaf cutoff _ (Real.exp_pos _).le hleaf hcut n σ t).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  ring


theorem archimedeanLeafFactor_square_exp_le (X M s c Δ C K : ℝ)
    (ψhat : ℝ → ℂ) (hc : |c| ≤ 1)
    (hψ : ∀ u, ‖ψhat u‖ ≤ Real.exp K)
    (hwindow : c ≠ 0 → 0 < M ∧ X * Real.exp (Δ - C) ≤ M) :
    ‖archimedeanLeafFactor X M s c ψhat‖ ^ 2 ≤ Real.exp (-Δ + (C + 2 * K)) := by
  by_cases hc0 : c = 0
  · simp only [archimedeanLeafFactor, hc0, mul_zero, Complex.ofReal_zero,
      zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (Real.exp_pos _).le
  · obtain ⟨hM, hMX⟩ := hwindow hc0
    have hratio : Real.sqrt (X / M) * Real.exp K ≤ Real.exp (K + (C - Δ) / 2) := by
      calc
        _ ≤ Real.exp ((C - Δ) / 2) * Real.exp K :=
          mul_le_mul_of_nonneg_right (sqrt_ratio_le_exp X M Δ C hM hMX) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hb := archimedeanLeafFactor_norm_le X M s c (Real.exp K)
      (Real.exp (K + (C - Δ) / 2)) ψhat hc hψ (Real.exp_pos _).le hratio
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    ring


theorem recursive_archimedean_square_exp_le {State : Type*}
    (sys : TransferHistorySystem State) (M : State → ℕ) (c : State → ℤ → ℝ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (X Δ C K : ℝ) (ψhat : ℝ → ℂ)
    (hc : ∀ σ v, |c σ v| ≤ 1) (hψ : ∀ u, ‖ψhat u‖ ≤ Real.exp K)
    (hwindow : ∀ σ v, c σ v ≠ 0 → 0 < M σ ∧ X * Real.exp (Δ - C) ≤ M σ)
    (hcut : ∀ σ s v w, |cutoff σ s v w| ≤ 1)
    (n : ℕ) (σ : State) (t : FrequencyTree ℤ n) :
    ‖recursiveTransferWeight sys
      (fun σ v => archimedeanLeafFactor X (M σ) v (c σ v) ψhat) cutoff n σ t‖ ^ 2 ≤
      Real.exp (-(2 ^ n : ℕ) * Δ + (2 ^ n : ℕ) * (C + 2 * K)) := by
  apply recursiveTransferWeight_square_exp_le sys _ cutoff Δ (C + 2 * K) _ hcut n σ t
  intro τ v
  apply archimedeanLeafFactor_square_exp_le X (M τ) v (c τ v) Δ C K ψhat (hc τ v) hψ
  intro hn
  obtain ⟨hp, hb⟩ := hwindow τ v hn
  exact ⟨by exact_mod_cast hp, hb⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferTupleCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem transferredLabels_prod {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ) :
    (∏ i, transferredLabels L R U i) = (∏ h, L h) * (∏ h, R h) * (∏ y, U y) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  rfl

theorem tupleCofactor_sum_left {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ) (h : H) (hL : L h ≠ 0) :
    tupleCofactor (Sum.elim L U) (.inl h) = tupleCofactor L h * ∏ y, U y := by
  apply mul_left_cancel₀ hL
  calc
    _ = ∏ i, Sum.elim L U i := tupleCofactor_mul (Sum.elim L U) (.inl h)
    _ = (∏ k, L k) * ∏ y, U y := Fintype.prod_sum_type _
    _ = (L h * tupleCofactor L h) * ∏ y, U y := by rw [tupleCofactor_mul]
    _ = _ := by ring

theorem tupleCofactor_sum_right {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ) (y : Y) (hU : U y ≠ 0) :
    tupleCofactor (Sum.elim L U) (.inr y) = (∏ h, L h) * tupleCofactor U y := by
  apply mul_left_cancel₀ hU
  calc
    _ = ∏ i, Sum.elim L U i := tupleCofactor_mul (Sum.elim L U) (.inr y)
    _ = (∏ k, L k) * ∏ y, U y := Fintype.prod_sum_type _
    _ = (∏ k, L k) * (U y * tupleCofactor U y) := by rw [tupleCofactor_mul]
    _ = _ := by ring

theorem tupleCofactor_transferred_left {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ) (h : H) (hL : L h ≠ 0) :
    tupleCofactor (transferredLabels L R U) (.inl (true, h)) =
      tupleCofactor L h * (∏ k, R k) * ∏ y, U y := by
  apply mul_left_cancel₀ hL
  calc
    _ = ∏ i, transferredLabels L R U i := tupleCofactor_mul _ (.inl (true, h))
    _ = (∏ k, L k) * (∏ k, R k) * ∏ y, U y := transferredLabels_prod L R U
    _ = (L h * tupleCofactor L h) * (∏ k, R k) * ∏ y, U y := by rw [tupleCofactor_mul]
    _ = _ := by ring

theorem tupleCofactor_transferred_right {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ) (h : H) (hR : R h ≠ 0) :
    tupleCofactor (transferredLabels L R U) (.inl (false, h)) =
      (∏ k, L k) * tupleCofactor R h * ∏ y, U y := by
  apply mul_left_cancel₀ hR
  calc
    _ = ∏ i, transferredLabels L R U i := tupleCofactor_mul _ (.inl (false, h))
    _ = (∏ k, L k) * (∏ k, R k) * ∏ y, U y := transferredLabels_prod L R U
    _ = (∏ k, L k) * (R h * tupleCofactor R h) * ∏ y, U y := by rw [tupleCofactor_mul]
    _ = _ := by ring

theorem tupleCofactor_transferred_outside {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ) (y : Y) (hU : U y ≠ 0) :
    tupleCofactor (transferredLabels L R U) (.inr y) =
      (∏ h, L h) * (∏ h, R h) * tupleCofactor U y := by
  apply mul_left_cancel₀ hU
  calc
    _ = ∏ i, transferredLabels L R U i := tupleCofactor_mul _ (.inr y)
    _ = (∏ k, L k) * (∏ k, R k) * ∏ y, U y := transferredLabels_prod L R U
    _ = (∏ k, L k) * (∏ k, R k) * (U y * tupleCofactor U y) := by rw [tupleCofactor_mul]
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferAdditiveProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

section
variable {H Y : Type*} [Fintype H] [Fintype Y]
variable (L R : H → ℕ) (U : Y → ℕ)
variable [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]

noncomputable def transferredAdditiveRow (t : ∀ p : ℕ, ZMod p) (s : ℤ) : (Bool × H) ⊕ Y → ℂ
  | .inl (true, h) => ZMod.stdAddChar (t (L h) * ((s : ZMod (L h)) /
      (tupleCofactor (transferredLabels L R U) (.inl (true, h)) : ZMod (L h))))
  | .inl (false, h) => ZMod.stdAddChar (t (R h) * ((s : ZMod (R h)) /
      (tupleCofactor (transferredLabels L R U) (.inl (false, h)) : ZMod (R h))))
  | .inr y => ZMod.stdAddChar (t (U y) * ((s : ZMod (U y)) /
      (tupleCofactor (transferredLabels L R U) (.inr y) : ZMod (U y))))

theorem transfer_additive_product (t : ∀ p : ℕ, ZMod p) (M : ℕ) (v w s : ℤ)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (hLeft : ∀ h, M.Coprime (L h) ∧ (∏ k, R k).Coprime (L h) ∧
      (tupleCofactor L h * ∏ y, U y).Coprime (L h))
    (hRight : ∀ h, M.Coprime (R h) ∧ (∏ k, L k).Coprime (R h) ∧
      (tupleCofactor R h * ∏ y, U y).Coprime (R h))
    (hOutside : ∀ y, M.Coprime (U y) ∧ (∏ h, L h).Coprime (U y) ∧
      (∏ h, R h).Coprime (U y) ∧ (tupleCofactor U y).Coprime (U y)) :
    ((∏ h, ZMod.stdAddChar (t (L h) * ((v : ZMod (L h)) /
          ((M * (tupleCofactor L h * ∏ y, U y) : ℕ) : ZMod (L h))))) *
      ∏ y, ZMod.stdAddChar (t (U y) * ((v : ZMod (U y)) /
          ((M * (∏ h, L h) * tupleCofactor U y : ℕ) : ZMod (U y))))) *
      conj ((∏ h, ZMod.stdAddChar (t (R h) * ((w : ZMod (R h)) /
          ((M * (tupleCofactor R h * ∏ y, U y) : ℕ) : ZMod (R h))))) *
        ∏ y, ZMod.stdAddChar (t (U y) * ((w : ZMod (U y)) /
          ((M * (∏ h, R h) * tupleCofactor U y : ℕ) : ZMod (U y))))) =
    ∏ i, transferredAdditiveRow L R U t s i := by
  have hL (h : H) : ZMod.stdAddChar (t (L h) * ((v : ZMod (L h)) /
        ((M * (tupleCofactor L h * ∏ y, U y) : ℕ) : ZMod (L h)))) =
      transferredAdditiveRow L R U t s (.inl (true, h)) := by
    have he := transfer_left_additive_integer (L := ∏ k, L k) (R := ∏ k, R k)
      (M := M) (D := tupleCofactor L h * ∏ y, U y) v w s (t (L h))
      (Finset.dvd_prod_of_mem L (Finset.mem_univ h))
      (hLeft h).1 (hLeft h).2.1 (hLeft h).2.2 hrel
    simpa only [Nat.cast_mul, transferredAdditiveRow,
      tupleCofactor_transferred_left L R U h (Fact.out : (L h).Prime).ne_zero,
      mul_assoc, mul_left_comm, mul_comm] using he
  have hR (h : H) : conj (ZMod.stdAddChar (t (R h) * ((w : ZMod (R h)) /
        ((M * (tupleCofactor R h * ∏ y, U y) : ℕ) : ZMod (R h))))) =
      transferredAdditiveRow L R U t s (.inl (false, h)) := by
    have he := transfer_right_additive_integer (L := ∏ k, L k) (R := ∏ k, R k)
      (M := M) (D := tupleCofactor R h * ∏ y, U y) v w s (t (R h))
      (Finset.dvd_prod_of_mem R (Finset.mem_univ h))
      (hRight h).1 (hRight h).2.1 (hRight h).2.2 hrel
    simpa only [Nat.cast_mul, transferredAdditiveRow, Complex.star_def,
      tupleCofactor_transferred_right L R U h (Fact.out : (R h).Prime).ne_zero,
      mul_assoc, mul_left_comm, mul_comm] using he
  have hY (y : Y) :
      ZMod.stdAddChar (t (U y) * ((v : ZMod (U y)) /
        ((M * (∏ h, L h) * tupleCofactor U y : ℕ) : ZMod (U y)))) *
      conj (ZMod.stdAddChar (t (U y) * ((w : ZMod (U y)) /
        ((M * (∏ h, R h) * tupleCofactor U y : ℕ) : ZMod (U y))))) =
      transferredAdditiveRow L R U t s (.inr y) := by
    have he := transfer_outside_additive (M : ZMod (U y)) (∏ h, L h : ℕ) (∏ h, R h : ℕ)
      (tupleCofactor U y) v w s (t (U y))
      (zmod_natCast_ne_zero_of_coprime M (hOutside y).1)
      (zmod_natCast_ne_zero_of_coprime _ (hOutside y).2.1)
      (zmod_natCast_ne_zero_of_coprime _ (hOutside y).2.2.1)
      (zmod_natCast_ne_zero_of_coprime _ (hOutside y).2.2.2)
      (transfer_equation_mod_outside (U y) (∏ h, L h) (∏ h, R h) M v w s hrel)
    simpa only [Nat.cast_mul, Int.cast_natCast, transferredAdditiveRow,
      tupleCofactor_transferred_outside L R U y (Fact.out : (U y).Prime).ne_zero] using he
  rw [transfer_phase_product, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  rw [show (∏ h, ZMod.stdAddChar (t (L h) * ((v : ZMod (L h)) /
        ((M * (tupleCofactor L h * ∏ y, U y) : ℕ) : ZMod (L h))))) =
      ∏ h, transferredAdditiveRow L R U t s (.inl (true, h)) by
        exact Finset.prod_congr rfl (fun h _ => hL h)]
  rw [show (∏ h, conj (ZMod.stdAddChar (t (R h) * ((w : ZMod (R h)) /
        ((M * (tupleCofactor R h * ∏ y, U y) : ℕ) : ZMod (R h)))))) =
      ∏ h, transferredAdditiveRow L R U t s (.inl (false, h)) by
        exact Finset.prod_congr rfl (fun h _ => hR h)]
  congr 1
  exact Finset.prod_congr rfl (fun y _ => hY y)

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferTupleSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem transferred_left_denominators {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    (hc : Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)))
    (h : H) : (∏ k, R k).Coprime (L h) ∧
      (tupleCofactor L h * ∏ y, U y).Coprime (L h) := by
  have hR : (L h).Coprime (∏ k, R k) := Nat.coprime_prod_right_iff.mpr (by
    intro k _
    exact @hc (.inl (true, h)) (.inl (false, k)) (by simp))
  have hU : (L h).Coprime (∏ y, U y) := Nat.coprime_prod_right_iff.mpr (by
    intro y _
    exact @hc (.inl (true, h)) (.inr y) (by simp))
  have hL : Pairwise (fun h k => (L h).Coprime (L k)) := by
    intro h k hhk
    exact @hc (.inl (true, h)) (.inl (true, k)) (by simpa using hhk)
  exact ⟨hR.symm, (tupleCofactor_coprime L hL h).mul_left hU.symm⟩

theorem transferred_right_denominators {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    (hc : Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)))
    (h : H) : (∏ k, L k).Coprime (R h) ∧
      (tupleCofactor R h * ∏ y, U y).Coprime (R h) := by
  have hL : (R h).Coprime (∏ k, L k) := Nat.coprime_prod_right_iff.mpr (by
    intro k _
    exact @hc (.inl (false, h)) (.inl (true, k)) (by simp))
  have hU : (R h).Coprime (∏ y, U y) := Nat.coprime_prod_right_iff.mpr (by
    intro y _
    exact @hc (.inl (false, h)) (.inr y) (by simp))
  have hR : Pairwise (fun h k => (R h).Coprime (R k)) := by
    intro h k hhk
    exact @hc (.inl (false, h)) (.inl (false, k)) (by simpa using hhk)
  exact ⟨hL.symm, (tupleCofactor_coprime R hR h).mul_left hU.symm⟩

theorem transferred_outside_denominators {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    (hc : Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)))
    (y : Y) : (∏ h, L h).Coprime (U y) ∧ (∏ h, R h).Coprime (U y) ∧
      (tupleCofactor U y).Coprime (U y) := by
  have hL : (U y).Coprime (∏ h, L h) := Nat.coprime_prod_right_iff.mpr (by
    intro h _
    exact @hc (.inr y) (.inl (true, h)) (by simp))
  have hR : (U y).Coprime (∏ h, R h) := Nat.coprime_prod_right_iff.mpr (by
    intro h _
    exact @hc (.inr y) (.inl (false, h)) (by simp))
  have hU : Pairwise (fun y z => (U y).Coprime (U z)) := by
    intro y z hyz
    exact @hc (.inr y) (.inr z) (by simpa using hyz)
  exact ⟨hL.symm, hR.symm, tupleCofactor_coprime U hU y⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferCharacterProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

section
variable {H Y : Type*} [Fintype H] [Fintype Y]
variable (L R : H → ℕ) (U : Y → ℕ)
variable [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]

noncomputable def transferredCharacterFactor
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (v w s : ℤ) : (Bool × H) ⊕ Y → ℂ
  | .inl (true, h) =>
      (νL h * χH h (L h) ((v : ZMod (L h)) / (s : ZMod (L h))) ^ b (some (.inl h)) none) *
        updatedGraphRow (χH h (L h)) b (.inl (true, h))
          (fun k => (L k : ZMod (L h))) (fun k => (R k : ZMod (L h))) (fun y => (U y : ZMod (L h)))
  | .inl (false, h) =>
      (conj (νR h) * χH h (R h) ((-w : ZMod (R h)) / (s : ZMod (R h))) ^ (-b (some (.inl h)) none)) *
        updatedGraphRow (χH h (R h)) b (.inl (false, h))
          (fun k => (L k : ZMod (R h))) (fun k => (R k : ZMod (R h))) (fun y => (U y : ZMod (R h)))
  | .inr y => (νYL y * conj (νYR y)) *
      updatedGraphRow (χY y (U y)) b (.inr y)
        (fun k => (L k : ZMod (U y))) (fun k => (R k : ZMod (U y))) (fun z => (U z : ZMod (U y)))

theorem transfer_character_product
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (M : ℕ) (v w s : ℤ)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (hc : Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)))
    (hM : ∀ i, M.Coprime (transferredLabels L R U i))
    (hs : ∀ i, IsUnit (s : ZMod (transferredLabels L R U i)))
    (hb : ∀ y, b (some (.inr y)) (some (.inr y)) = 0) :
    ((∏ h, νL h * retainedGraphRow (χH h (L h)) b (.inl h) (M : ZMod (L h))
        (Sum.elim (fun k => (L k : ZMod (L h))) (fun y => (U y : ZMod (L h))))) *
      ∏ y, νYL y * retainedGraphRow (χY y (U y)) b (.inr y) (M : ZMod (U y))
        (Sum.elim (fun k => (L k : ZMod (U y))) (fun z => (U z : ZMod (U y))))) *
      conj ((∏ h, νR h * retainedGraphRow (χH h (R h)) b (.inl h) (M : ZMod (R h))
        (Sum.elim (fun k => (R k : ZMod (R h))) (fun y => (U y : ZMod (R h))))) *
        ∏ y, νYR y * retainedGraphRow (χY y (U y)) b (.inr y) (M : ZMod (U y))
          (Sum.elim (fun k => (R k : ZMod (U y))) (fun z => (U z : ZMod (U y))))) =
    ∏ i, transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s i := by
  have hL (h : H) : νL h * retainedGraphRow (χH h (L h)) b (.inl h) (M : ZMod (L h))
      (Sum.elim (fun k => (L k : ZMod (L h))) (fun y => (U y : ZMod (L h)))) =
      transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s (.inl (true, h)) := by
    have he := transfer_left_graph_factor (χH h (L h)) b h (M : ZMod (L h)) 1 v s 0
      (fun k => (L k : ZMod (L h))) (fun k => (R k : ZMod (L h)))
      (fun y => (U y : ZMod (L h))) (νL h)
      (zmod_natCast_ne_zero_of_coprime M (hM (.inl (true, h)))) one_ne_zero
      (by simpa only [← Nat.cast_prod] using (zmod_natCast_ne_zero_of_coprime (p := L h)
        (∏ k, R k) (transferred_left_denominators L R U hc h).1))
      (isUnit_iff_ne_zero.mp (hs (.inl (true, h))))
      (by simpa only [← Nat.cast_prod] using (transfer_equation_mod_left (L h)
        (∏ k, L k) (∏ k, R k) M v w s (Finset.dvd_prod_of_mem L (Finset.mem_univ h)) hrel))
    simpa only [zero_mul, AddChar.map_zero_eq_one, one_mul, transferredCharacterFactor] using he
  have hR (h : H) : conj (νR h * retainedGraphRow (χH h (R h)) b (.inl h) (M : ZMod (R h))
      (Sum.elim (fun k => (R k : ZMod (R h))) (fun y => (U y : ZMod (R h))))) =
      transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s (.inl (false, h)) := by
    have he := transfer_right_graph_factor (χH h (R h)) b h (M : ZMod (R h)) 1 w s 0
      (fun k => (L k : ZMod (R h))) (fun k => (R k : ZMod (R h)))
      (fun y => (U y : ZMod (R h))) (νR h)
      (zmod_natCast_ne_zero_of_coprime M (hM (.inl (false, h)))) one_ne_zero
      (by simpa only [← Nat.cast_prod] using (zmod_natCast_ne_zero_of_coprime (p := R h)
        (∏ k, L k) (transferred_right_denominators L R U hc h).1))
      (isUnit_iff_ne_zero.mp (hs (.inl (false, h))))
      (by simpa only [← Nat.cast_prod] using (transfer_equation_mod_right (R h)
        (∏ k, L k) (∏ k, R k) M v w s (Finset.dvd_prod_of_mem R (Finset.mem_univ h)) hrel))
    simpa only [zero_mul, AddChar.map_zero_eq_one, one_mul, transferredCharacterFactor] using he
  have hY (y : Y) :
      (νYL y * retainedGraphRow (χY y (U y)) b (.inr y) (M : ZMod (U y))
        (Sum.elim (fun k => (L k : ZMod (U y))) (fun z => (U z : ZMod (U y))))) *
      conj (νYR y * retainedGraphRow (χY y (U y)) b (.inr y) (M : ZMod (U y))
        (Sum.elim (fun k => (R k : ZMod (U y))) (fun z => (U z : ZMod (U y))))) =
      transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s (.inr y) := by
    have hcommon := transfer_common_row_norm_one (χY y (U y)) b y (M : ZMod (U y))
      (fun z => (U z : ZMod (U y))) ((ZMod.isUnit_iff_coprime M (U y)).mpr (hM (.inr y)))
      (fun z hz => (ZMod.isUnit_iff_coprime (U z) (U y)).mpr
        (@hc (.inr z) (.inr y) (by simpa using hz))) (hb y)
    have he := transfer_outside_graph_factor (χY y (U y)) b y (M : ZMod (U y))
      (∏ h, L h : ℕ) (∏ h, R h : ℕ) 1 v w s 0
      (fun k => (L k : ZMod (U y))) (fun k => (R k : ZMod (U y)))
      (fun z => (U z : ZMod (U y))) (νYL y) (νYR y)
      (zmod_natCast_ne_zero_of_coprime M (hM (.inr y)))
      (zmod_natCast_ne_zero_of_coprime _ (transferred_outside_denominators L R U hc y).1)
      (zmod_natCast_ne_zero_of_coprime _ (transferred_outside_denominators L R U hc y).2.1)
      one_ne_zero hcommon
      (transfer_equation_mod_outside (U y) (∏ h, L h) (∏ h, R h) M v w s hrel)
    simpa only [zero_mul, AddChar.map_zero_eq_one, one_mul, transferredCharacterFactor] using he
  rw [transfer_phase_product, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  rw [show (∏ h, νL h * retainedGraphRow (χH h (L h)) b (.inl h) (M : ZMod (L h))
      (Sum.elim (fun k => (L k : ZMod (L h))) (fun y => (U y : ZMod (L h))))) =
      ∏ h, transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s (.inl (true, h))
      by exact Finset.prod_congr rfl (fun h _ => hL h)]
  rw [show (∏ h, conj (νR h * retainedGraphRow (χH h (R h)) b (.inl h) (M : ZMod (R h))
      (Sum.elim (fun k => (R k : ZMod (R h))) (fun y => (U y : ZMod (R h)))))) =
      ∏ h, transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s (.inl (false, h))
      by exact Finset.prod_congr rfl (fun h _ => hR h)]
  congr 1
  exact Finset.prod_congr rfl (fun y _ => hY y)

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferCompletePhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

section
variable {H Y : Type*} [Fintype H] [Fintype Y]
variable (L : H → ℕ) (U : Y → ℕ)
variable [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]

noncomputable def retainedAdditiveBranch (t : ∀ p : ℕ, ZMod p) (M : ℕ) (v : ℤ) : ℂ :=
  (∏ h, ZMod.stdAddChar (t (L h) * ((v : ZMod (L h)) /
      ((M * (tupleCofactor L h * ∏ y, U y) : ℕ) : ZMod (L h))))) *
  ∏ y, ZMod.stdAddChar (t (U y) * ((v : ZMod (U y)) /
      ((M * (∏ h, L h) * tupleCofactor U y : ℕ) : ZMod (U y))))

noncomputable def retainedCharacterBranch
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νH : H → ℂ) (νY : Y → ℂ) (M : ℕ) : ℂ :=
  (∏ h, νH h * retainedGraphRow (χH h (L h)) b (.inl h) (M : ZMod (L h))
    (Sum.elim (fun k => (L k : ZMod (L h))) (fun y => (U y : ZMod (L h))))) *
  ∏ y, νY y * retainedGraphRow (χY y (U y)) b (.inr y) (M : ZMod (U y))
    (Sum.elim (fun k => (L k : ZMod (U y))) (fun z => (U z : ZMod (U y))))

noncomputable def retainedPrimePhase (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νH : H → ℂ) (νY : Y → ℂ) (M : ℕ) (v : ℤ) : ℂ :=
  retainedAdditiveBranch L U t M v * retainedCharacterBranch L U χH χY b νH νY M

end


theorem transfer_complete_phase {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (M : ℕ) (v w s : ℤ)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (hc : Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)))
    (hM : ∀ i, M.Coprime (transferredLabels L R U i))
    (hs : ∀ i, IsUnit (s : ZMod (transferredLabels L R U i)))
    (hb : ∀ y, b (some (.inr y)) (some (.inr y)) = 0) :
    retainedPrimePhase L U t χH χY b νL νYL M v *
      conj (retainedPrimePhase R U t χH χY b νR νYR M w) =
    ∏ i, transferredAdditiveRow L R U t s i *
      transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s i := by
  have hA := transfer_additive_product L R U t M v w s hrel
    (fun h => ⟨hM (.inl (true, h)), transferred_left_denominators L R U hc h⟩)
    (fun h => ⟨hM (.inl (false, h)), transferred_right_denominators L R U hc h⟩)
    (fun y => ⟨hM (.inr y), transferred_outside_denominators L R U hc y⟩)
  change retainedAdditiveBranch L U t M v * conj (retainedAdditiveBranch R U t M w) = _ at hA
  have hC := transfer_character_product L R U χH χY b νL νR νYL νYR M v w s hrel hc hM hs hb
  change retainedCharacterBranch L U χH χY b νL νYL M *
    conj (retainedCharacterBranch R U χH χY b νR νYR M) = _ at hC
  unfold retainedPrimePhase
  rw [map_mul (starRingEnd ℂ)]
  calc
    _ = (retainedAdditiveBranch L U t M v * conj (retainedAdditiveBranch R U t M w)) *
        (retainedCharacterBranch L U χH χY b νL νYL M *
          conj (retainedCharacterBranch R U χH χY b νR νYR M)) := by ring
    _ = _ := by rw [hA, hC, Finset.prod_mul_distrib]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferCopiedSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem transferredLabels_pairwise {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    (hL : Pairwise (fun h k => (L h).Coprime (L k)))
    (hR : Pairwise (fun h k => (R h).Coprime (R k)))
    (hU : Pairwise (fun y z => (U y).Coprime (U z)))
    (hLR : (∏ h, L h).Coprime (∏ h, R h))
    (hLU : (∏ h, L h).Coprime (∏ y, U y))
    (hRU : (∏ h, R h).Coprime (∏ y, U y)) :
    Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)) := by
  have hLR' (h k : H) : (L h).Coprime (R k) :=
    (hLR.coprime_dvd_left (Finset.dvd_prod_of_mem L (Finset.mem_univ h))).coprime_dvd_right
      (Finset.dvd_prod_of_mem R (Finset.mem_univ k))
  have hLU' (h : H) (y : Y) : (L h).Coprime (U y) :=
    (hLU.coprime_dvd_left (Finset.dvd_prod_of_mem L (Finset.mem_univ h))).coprime_dvd_right
      (Finset.dvd_prod_of_mem U (Finset.mem_univ y))
  have hRU' (h : H) (y : Y) : (R h).Coprime (U y) :=
    (hRU.coprime_dvd_left (Finset.dvd_prod_of_mem R (Finset.mem_univ h))).coprime_dvd_right
      (Finset.dvd_prod_of_mem U (Finset.mem_univ y))
  intro i j hij
  cases i with
  | inl i =>
    obtain ⟨ti, h⟩ := i
    cases j with
    | inl j =>
      obtain ⟨tj, k⟩ := j
      cases ti <;> cases tj
      · exact hR (by simpa using hij)
      · exact (hLR' k h).symm
      · exact hLR' h k
      · exact hL (by simpa using hij)
    | inr y =>
      cases ti
      · exact hRU' h y
      · exact hLU' h y
  | inr y =>
    cases j with
    | inl j =>
      obtain ⟨t, h⟩ := j
      cases t
      · exact (hRU' h y).symm
      · exact (hLU' h y).symm
    | inr z => exact hU (by simpa using hij)

theorem transferredLabels_pivot_coprime {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ) (M : ℕ)
    (hL : M.Coprime (∏ h, L h)) (hR : M.Coprime (∏ h, R h))
    (hU : M.Coprime (∏ y, U y)) :
    ∀ i, M.Coprime (transferredLabels L R U i) := by
  intro i
  cases i with
  | inl i =>
    obtain ⟨t, h⟩ := i
    cases t
    · exact hR.coprime_dvd_right (Finset.dvd_prod_of_mem R (Finset.mem_univ h))
    · exact hL.coprime_dvd_right (Finset.dvd_prod_of_mem L (Finset.mem_univ h))
  | inr y => exact hU.coprime_dvd_right (Finset.dvd_prod_of_mem U (Finset.mem_univ y))

theorem prime_large_frequency_unit {p : ℕ} [Fact p.Prime] (s : ℤ)
    (hs : s ≠ 0) (hlarge : s.natAbs < p) : IsUnit (s : ZMod p) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hz
  have hle := Int.natAbs_le_of_dvd_ne_zero hd hs
  simp only [Int.natAbs_natCast] at hle
  exact (not_le_of_gt hlarge) hle

theorem transferredLabels_frequency_unit {H Y : Type*}
    (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (s : ℤ) (hs : s ≠ 0)
    (hL : ∀ h, s.natAbs < L h) (hR : ∀ h, s.natAbs < R h) (hU : ∀ y, s.natAbs < U y) :
    ∀ i, IsUnit (s : ZMod (transferredLabels L R U i)) := by
  intro i
  cases i with
  | inl i =>
    obtain ⟨t, h⟩ := i
    cases t
    · exact prime_large_frequency_unit (p := R h) s hs (hR h)
    · exact prime_large_frequency_unit (p := L h) s hs (hL h)
  | inr y => exact prime_large_frequency_unit (p := U y) s hs (hU y)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferPhaseSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem prime_product_factors_large {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (V : ℕ) (hV : ∀ i, V < p i)
    (q : ℕ) (hq : q.Prime) (hdiv : q ∣ ∏ i, p i) : V < q := by
  obtain ⟨i, _, hi⟩ := (hq.prime.dvd_finsetProd_iff p).mp hdiv
  have he : q = p i := ((Nat.dvd_prime (hp i)).mp hi).resolve_left hq.ne_one
  rw [he]
  exact hV i


theorem transfer_copied_support_of_ranges {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (M B K V : ℕ) (v w s : ℤ) (hMpos : 0 < M) (hs : s ≠ 0)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B)
    (hLbound : (∏ h, L h) ≤ K) (hRbound : (∏ h, R h) ≤ K)
    (hscale : 2 * B * K ≤ V * M)
    (hL : Pairwise (fun h k => (L h).Coprime (L k)))
    (hR : Pairwise (fun h k => (R h).Coprime (R k)))
    (hU : Pairwise (fun y z => (U y).Coprime (U z)))
    (hLU : (∏ h, L h).Coprime (∏ y, U y)) (hRU : (∏ h, R h).Coprime (∏ y, U y))
    (hML : M.Coprime (∏ h, L h)) (hMR : M.Coprime (∏ h, R h)) (hMU : M.Coprime (∏ y, U y))
    (hlargeL : ∀ h, V < L h) (hlargeR : ∀ h, V < R h) (hlargeU : ∀ y, V < U y) :
    s.natAbs ≤ V ∧
      Pairwise (fun i j => (transferredLabels L R U i).Coprime (transferredLabels L R U j)) ∧
      (∀ i, M.Coprime (transferredLabels L R U i)) ∧
      (∀ i, IsUnit (s : ZMod (transferredLabels L R U i))) := by
  have hsV := transferred_frequency_bound M (∏ h, L h) (∏ h, R h) B K V s v w
    hMpos hv hw hLbound hRbound hscale hrel
  have hLR : (∏ h, L h).Coprime (∏ h, R h) :=
    transferred_products_coprime _ _ v w s M hs hrel
      (fun q hq hd _ => hsV.trans_lt (prime_product_factors_large L
        (fun h => Fact.out) V hlargeL q hq hd))
      (common_prime_pivot_unit M _ _ hML.symm)
  exact ⟨hsV, transferredLabels_pairwise L R U hL hR hU hLR hLU hRU,
    transferredLabels_pivot_coprime L R U M hML hMR hMU,
    transferredLabels_frequency_unit L R U s hs
      (fun h => hsV.trans_lt (hlargeL h)) (fun h => hsV.trans_lt (hlargeR h))
      (fun y => hsV.trans_lt (hlargeU y))⟩

theorem transfer_complete_phase_of_ranges {H Y : Type*} [Fintype H] [Fintype Y]
    (L R : H → ℕ) (U : Y → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (t : ∀ p : ℕ, ZMod p)
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νL νR : H → ℂ) (νYL νYR : Y → ℂ) (M : ℕ) (v w s : ℤ)
    (hrel : v * (∏ h, R h) - w * (∏ h, L h) = s * M)
    (B K V : ℕ) (hMpos : 0 < M) (hs : s ≠ 0)
    (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B)
    (hLbound : (∏ h, L h) ≤ K) (hRbound : (∏ h, R h) ≤ K)
    (hscale : 2 * B * K ≤ V * M)
    (hL : Pairwise (fun h k => (L h).Coprime (L k)))
    (hR : Pairwise (fun h k => (R h).Coprime (R k)))
    (hU : Pairwise (fun y z => (U y).Coprime (U z)))
    (hLU : (∏ h, L h).Coprime (∏ y, U y)) (hRU : (∏ h, R h).Coprime (∏ y, U y))
    (hML : M.Coprime (∏ h, L h)) (hMR : M.Coprime (∏ h, R h)) (hMU : M.Coprime (∏ y, U y))
    (hlargeL : ∀ h, V < L h) (hlargeR : ∀ h, V < R h) (hlargeU : ∀ y, V < U y)
    (hb : ∀ y, b (some (.inr y)) (some (.inr y)) = 0) :
    retainedPrimePhase L U t χH χY b νL νYL M v *
      conj (retainedPrimePhase R U t χH χY b νR νYR M w) =
    ∏ i, transferredAdditiveRow L R U t s i *
      transferredCharacterFactor L R U χH χY b νL νR νYL νYR v w s i := by
  obtain ⟨_, hc, hM, hsu⟩ := transfer_copied_support_of_ranges L R U M B K V v w s
    hMpos hs hrel hv hw hLbound hRbound hscale hL hR hU hLU hRU hML hMR hMU
    hlargeL hlargeR hlargeU
  exact transfer_complete_phase L R U t χH χY b νL νR νYL νYR M v w s hrel hc hM hsu hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SupportedPivotTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical


theorem pivot_square_split_on_support {A : Type*} [Fintype A]
    (M : ℕ) [NeZero M] (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hL : ∀ a, c a ≠ 0 → (L a).Coprime M) :
    (∑ u : Fin M, ‖groupedCoefficient (fun a => pivotResidueKey M (L a) (v a)) c u‖ ^ 2) =
      (pivotDiagonal L v c).re + (pivotOffDiagonal M L v c).re := by
  have hh := diagonal_real_eq_sum_sq (fun a => pivotResidueKey M (L a) (v a)) c (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul] at hh
  rw [← hh, ← Complex.add_re]
  congr 1
  unfold pivotDiagonal pivotOffDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : c a = 0
  · simp [ha]
  by_cases hb : c b = 0
  · simp [hb]
  simp only [pivotResidueKey_eq_iff M (L a) (L b) (hL a ha) (hL b hb)]
  by_cases hz : v a * L b - v b * L a = 0
  · simp [hz]
  · by_cases hd : (M : ℤ) ∣ v a * L b - v b * L a <;> simp [hz, hd]

theorem pivotDiagonal_nonneg_on_support {A : Type*} [Fintype A]
    (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hpos : ∀ a, c a ≠ 0 → 0 < L a) (hv : ∀ a, c a ≠ 0 → v a ≠ 0)
    (hlarge : ∀ a, c a ≠ 0 → ∀ q, q.Prime → q ∣ L a → (v a).natAbs < q) :
    0 ≤ (pivotDiagonal L v c).re := by
  have he : pivotDiagonal L v c =
      ∑ a, ∑ b, if (L a, v a) = (L b, v b) then c a * conj (c b) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : c a = 0
    · simp [ha]
    by_cases hb : c b = 0
    · simp [hb]
    simp only [pivot_zero_numerator_iff (L a) (L b) (hpos a ha) (v a) (v b)
      (hv a ha) (hv b hb) (hlarge a ha) (hlarge b hb), Prod.mk.injEq]
  rw [he]
  convert finite_key_square_nonneg (fun a => (L a, v a)) c using 1
  congr 2
  funext a
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (L a, v a) = (L b, v b) <;> simp only [h, ite_true, ite_false]

theorem pivotOffDiagonal_frequency_on_support {A : Type*} [Fintype A]
    (M B H V : ℕ) (hM : 0 < M) (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hv : ∀ a, c a ≠ 0 → (v a).natAbs ≤ B)
    (hL : ∀ a, c a ≠ 0 → L a ≤ H) (hscale : 2 * B * H ≤ V * M) :
    pivotOffDiagonal M L v c = ∑ s ∈ transferFrequencyRange V,
      ∑ a, ∑ b, if s ≠ 0 ∧ v a * L b - v b * L a = s * M
        then c a * conj (c b) else 0 := by
  have he (a b : A) :
      (if v a * L b - v b * L a ≠ 0 ∧ (M : ℤ) ∣ v a * L b - v b * L a
        then c a * conj (c b) else 0) =
      ∑ s ∈ transferFrequencyRange V,
        if s ≠ 0 ∧ v a * L b - v b * L a = s * M then c a * conj (c b) else 0 := by
    by_cases ha : c a = 0
    · simp [ha]
    by_cases hb : c b = 0
    · simp [hb]
    exact transferred_frequency_sum_bounded M (L a) (L b) B H V hM (v a) (v b)
      (hv a ha) (hv b hb) (hL a ha) (hL b hb) hscale _
  unfold pivotOffDiagonal
  simp_rw [he]
  calc
    _ = ∑ a, ∑ s ∈ transferFrequencyRange V, ∑ b,
        if s ≠ 0 ∧ v a * L b - v b * L a = s * M then c a * conj (c b) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm


theorem pivotDiagonal_nonneg_of_positive_support {A : Type*} [Fintype A]
    (L : A → ℕ) (v : A → ℤ) (c : A → ℂ)
    (hpos : ∀ a, c a ≠ 0 → 0 < L a) : 0 ≤ (pivotDiagonal L v c).re := by
  have hh := finite_key_square_nonneg (fun a => (v a : ℚ) / (L a : ℚ)) c
  convert hh using 1
  congr 2
  unfold pivotDiagonal
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : c a = 0
  · simp [ha]
  by_cases hb : c b = 0
  · simp [hb]
  have hLa : (L a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hpos a ha))
  have hLb : (L b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hpos b hb))
  have he : v a * L b - v b * L a = 0 ↔
      (v a : ℚ) / (L a : ℚ) = (v b : ℚ) / (L b : ℚ) := by
    rw [div_eq_div_iff hLa hLb]
    constructor
    · intro h
      exact_mod_cast sub_eq_zero.mp h
    · intro h
      exact sub_eq_zero.mpr (by exact_mod_cast h)
  by_cases hz : v a * L b - v b * L a = 0
  · simp only [hz, he.mp hz, ite_true]
  · simp only [hz, mt he.mpr hz, ite_false]


theorem sum_pivotOffDiagonal_substitution_on_support {A : Type*} [Fintype A]
    (T : Finset ℕ) (hT : ∀ M ∈ T, 0 < M) (B H V : ℕ)
    (L : A → ℕ) (v : A → ℤ) (c : ℕ → A → ℂ)
    (hv : ∀ M ∈ T, ∀ a, c M a ≠ 0 → (v a).natAbs ≤ B)
    (hL : ∀ M ∈ T, ∀ a, c M a ≠ 0 → L a ≤ H)
    (hscale : ∀ M ∈ T, 2 * B * H ≤ V * M) :
    (∑ M ∈ T, pivotOffDiagonal M L v (c M)) =
      ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
        if validTransferredPivot T (v a * L b - v b * L a) s
        then c (reconstructedPivot (v a * L b - v b * L a) s) a *
          conj (c (reconstructedPivot (v a * L b - v b * L a) s) b) else 0 := by
  calc
    _ = ∑ M ∈ T, ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
        if s ≠ 0 ∧ v a * L b - v b * L a = s * M then c M a * conj (c M b) else 0 := by
      apply Finset.sum_congr rfl
      intro M hMT
      exact pivotOffDiagonal_frequency_on_support M B H V (hT M hMT) L v (c M)
        (hv M hMT) (hL M hMT) (hscale M hMT)
    _ = _ := offDiagonal_pivot_substitution T hT (transferFrequencyRange V) L v c

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalPivotTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def positiveIntegerPivotKey (M : ℕ) (hM : 0 < M) (L : ℕ) (v : ℤ) : Fin M := by
  letI : NeZero M := ⟨Nat.ne_of_gt hM⟩
  exact pivotResidueKey M L v

theorem transferPrimeTupleProduct_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (x : Fin n → P) : 0 < ∏ i, (x i : ℕ) :=
  Finset.prod_pos (fun i _ => (hP (x i) (x i).property).pos)

noncomputable def primeTuplePivotKey (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (x : Fin n → P) (L : ℕ) (v : ℤ) : Fin (∏ i, (x i : ℕ)) :=
  positiveIntegerPivotKey _ (transferPrimeTupleProduct_pos P hP x) L v


theorem original_pivot_transfer_real {A : Type*} [Fintype A]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hTpos : ∀ M ∈ T, 0 < M)
    (hT : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (row : ∀ x : Fin n → P, Fin (∏ i, (x i : ℕ)) → ℂ)
    (hrow : ∀ x ∈ S, ∀ u, ‖row x u‖ ≤ 1)
    (L : A → ℕ) (v : A → ℤ) (c : ℕ → A → ℂ)
    (hL : ∀ M ∈ T, ∀ a, c M a ≠ 0 → (L a).Coprime M) :
    ‖∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
      ∑ a, row x (primeTuplePivotKey P hP x (L a) (v a)) * c (∏ i, (x i : ℕ)) a‖ ^ 2 ≤
      ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) *
        ((∑ M ∈ T, (pivotDiagonal L v (c M)).re) +
          (∑ M ∈ T, pivotOffDiagonal M L v (c M)).re) := by
  let B : (M : ℕ) → Fin M → ℂ := fun M =>
    if hM : 0 < M then
      groupedCoefficient (fun a => positiveIntegerPivotKey M hM (L a) (v a)) (c M)
    else fun _ => 0
  have he : (∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
      ∑ a, row x (primeTuplePivotKey P hP x (L a) (v a)) * c (∏ i, (x i : ℕ)) a) =
      ∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
        ∑ u, row x u * B (∏ i, (x i : ℕ)) u := by
    apply Finset.sum_congr rfl
    intro x _
    have hx := transferPrimeTupleProduct_pos P hP x
    simp only [B, dite_eq_left hx]
    congr 1
    exact pivot_residue_grouping (fun a => primeTuplePivotKey P hP x (L a) (v a))
      (row x) (c (∏ i, (x i : ℕ)))
  rw [he]
  have hb := pivot_integer_transfer P hP Q hQP hQ S hS T hT row hrow B
  apply hb.trans_eq
  congr 1
  calc
    _ = ∑ M ∈ T, ((pivotDiagonal L v (c M)).re + (pivotOffDiagonal M L v (c M)).re) := by
      apply Finset.sum_congr rfl
      intro M hMT
      have hM := hTpos M hMT
      let : NeZero M := ⟨Nat.ne_of_gt hM⟩
      simpa only [B, dite_eq_left hM, positiveIntegerPivotKey] using
        pivot_square_split_on_support M L v (c M) (hL M hMT)
    _ = _ := by rw [Finset.sum_add_distrib, Complex.re_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalAveragedTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def reconstructedOffDiagonal {A : Type*} [Fintype A]
    (T : Finset ℕ) (V : ℕ) (L : A → ℕ) (v : A → ℤ) (c : ℕ → A → ℂ) : ℂ :=
  ∑ s ∈ transferFrequencyRange V, ∑ a, ∑ b,
    if validTransferredPivot T (v a * L b - v b * L a) s then
      c (reconstructedPivot (v a * L b - v b * L a) s) a *
        conj (c (reconstructedPivot (v a * L b - v b * L a) s) b) else 0


theorem original_averaged_pivot_transfer {A Y : Type*} [Fintype A] [Fintype Y]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (S : Finset (Fin n → P)) (hS : ∀ x ∈ S, Function.Injective x)
    (T : Finset ℕ) (hTpos : ∀ M ∈ T, 0 < M)
    (hT : ∀ x ∈ S, (∏ i, (x i : ℕ)) ∈ T)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hmass : ∑ y, μ y ≤ 1)
    (row : Y → (x : Fin n → P) → Fin (∏ i, (x i : ℕ)) → ℂ)
    (hrow : ∀ y x, x ∈ S → ∀ u, ‖row y x u‖ ≤ 1)
    (L : A → ℕ) (v : A → ℤ) (c : Y → ℕ → A → ℂ)
    (hcoprime : ∀ y M, M ∈ T → ∀ a, c y M a ≠ 0 → (L a).Coprime M)
    (hpositive : ∀ y M, M ∈ T → ∀ a, c y M a ≠ 0 → 0 < L a)
    (B H V : ℕ)
    (hv : ∀ y M, M ∈ T → ∀ a, c y M a ≠ 0 → (v a).natAbs ≤ B)
    (hL : ∀ y M, M ∈ T → ∀ a, c y M a ≠ 0 → L a ≤ H)
    (hscale : ∀ M ∈ T, 2 * B * H ≤ V * M)
    (d : ℝ) (hcost : ((n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹) ≤ Real.exp d) :
    Real.exp (-d) *
      ‖∑ y, (μ y : ℂ) * (∑ x ∈ S, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
        ∑ a, row y x (primeTuplePivotKey P hP x (L a) (v a)) * c y (∏ i, (x i : ℕ)) a)‖ ^ 2 ≤
      (∑ y, μ y * (∑ M ∈ T, (pivotDiagonal L v (c y M)).re)) +
        ‖∑ y, (μ y : ℂ) * reconstructedOffDiagonal T V L v (c y)‖ := by
  let η : Y → ℂ := fun y => ∑ x ∈ S,
    (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
      ∑ a, row y x (primeTuplePivotKey P hP x (L a) (v a)) * c y (∏ i, (x i : ℕ)) a
  let D : Y → ℝ := fun y => ∑ M ∈ T, (pivotDiagonal L v (c y M)).re
  let θ : Y → ℂ := fun y => reconstructedOffDiagonal T V L v (c y)
  let K := (n.factorial : ℝ) * ∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹
  have hlocal (y : Y) : ‖η y‖ ^ 2 ≤ K * (D y + (θ y).re) := by
    have ht := original_pivot_transfer_real P hP Q hQP hQ S hS T hTpos hT
      (row y) (hrow y) L v (c y) (hcoprime y)
    have he := sum_pivotOffDiagonal_substitution_on_support T hTpos B H V L v (c y)
      (hv y) (hL y) hscale
    rw [he] at ht
    exact ht
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 ≤ ∑ y, μ y * D y := by
    apply Finset.sum_nonneg
    intro y _
    apply mul_nonneg (hμ y)
    apply Finset.sum_nonneg
    intro M hMT
    exact pivotDiagonal_nonneg_of_positive_support L v (c y M) (hpositive y M hMT)
  exact normalized_arithmetic_transfer _ _ _ K d hD hcost
    (averaged_arithmetic_transfer μ hμ hmass η θ D K hK hlocal)

end Ostmann

end OAI

end
