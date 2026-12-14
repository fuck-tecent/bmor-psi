import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveCore
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsBase
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsAux

open scoped BigOperators Classical
open Finset Filter

namespace Chen1978

/-!
# Evaluation of Higher-Order Switched Terms (`Γ₁₆..Γ₂₁`, `r = 4, 5, 6`)

Proves the asymptotic upper bounds on `Gamma16..Gamma21` using `switched_prefix_sum_upper`,
`roughCount_le_two`, `primeCount_le_asymp`, and the elementary ordered-simplex bound
`ordSum_le_pow_div_factorial`, handling the degenerate boundary case `a₃ = a₄` (`s = κ₃`).
-/

/-! ### 1. Reusable Elementary Helpers -/

lemma siftBand_subset_primeBinY' {N d : ℕ} {Y a b : ℝ} :
    siftBand N d (Y ^ a) (Y ^ b) ⊆ primeBinY Y a b := by
  intro p hp
  rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hhi⟩
  exact mem_primeBinY_iff.mpr ⟨hpP, hlo, hhi⟩

lemma siftBand_empty_of_eq' (N d : ℕ) (z : ℝ) : siftBand N d z z = ∅ := by
  ext p; simp only [mem_siftBand, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, _, h1, h2⟩; linarith

lemma rpow_log_Pmax_div_log_eq {Y P_max : ℝ} (hY : 1 < Y) (hP : 0 < P_max) :
    Y ^ (Real.log P_max / Real.log Y) = P_max := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < Y),
    mul_div_cancel₀ _ (Real.log_pos hY).ne', Real.exp_log hP]

lemma siftBand_subset_primeBinY_Pmax {N d : ℕ} {Y a b P_max : ℝ}
    (hY : 1 < Y) (hP : 0 < P_max) (hYbP : Y ^ b ≤ P_max) :
    siftBand N d (Y ^ a) (Y ^ b) ⊆ primeBinY Y a (Real.log P_max / Real.log Y) := by
  intro p hp
  rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hhi⟩
  refine mem_primeBinY_iff.mpr ⟨hpP, hlo, ?_⟩
  rw [rpow_log_Pmax_div_log_eq hY hP]
  exact lt_of_lt_of_le hhi hYbP

lemma Pset_subset_primeBinY_filter_gt {N q : ℕ} {Y a P_max : ℝ}
    (hY : 1 < Y) (hP : 0 < P_max) (hYq : Y ^ a ≤ (q : ℝ)) :
    (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆
      (primeBinY Y a (Real.log P_max / Real.log Y)).filter (q < ·) := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨_, hpP, hqp, hpPmax⟩
  refine Finset.mem_filter.mpr ⟨mem_primeBinY_iff.mpr ⟨hpP, hYq.trans hqp.le, ?_⟩,
    by exact_mod_cast hqp⟩
  rwa [rpow_log_Pmax_div_log_eq hY hP]

lemma Pset_subset_primeBinY_of_ceil {N : ℕ} {Y a P_max : ℝ}
    (hY : 1 < Y) (hP : 0 < P_max) (hYa1 : 1 ≤ Y ^ a) :
    (Finset.Icc 1 N).filter (fun p : ℕ =>
        p.Prime ∧ ((Nat.ceil (Y ^ a) - 1 : ℕ) : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max) ⊆
      primeBinY Y a (Real.log P_max / Real.log Y) := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨_, hpP, hlo, hpPmax⟩
  have hceil1 : 1 ≤ Nat.ceil (Y ^ a) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : Y ^ a ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
  have hlt_nat : Nat.ceil (Y ^ a) - 1 < p := by exact_mod_cast hlo
  have hge_ceil : Nat.ceil (Y ^ a) ≤ p := by omega
  have hYa_le : Y ^ a ≤ (p : ℝ) := Nat.ceil_le.mp hge_ceil
  refine mem_primeBinY_iff.mpr ⟨hpP, hYa_le, ?_⟩
  rwa [rpow_log_Pmax_div_log_eq hY hP]

lemma Y_rpow_ge_N2eta {k N d : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    (hd : sigmaWeight N spec.Vs d ≠ 0) {c : ℝ} (hc : (1 / 5 : ℝ) ≤ c) :
    (N : ℝ) ^ (2 * (δ₀ ^ (1 + k) / 10)) ≤ (dBar N d) ^ c := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hW := dBar_ge_W hN spec hd
  have hW1 : 1 ≤ Wlevel k N := Wlevel_ge_one k hN1
  calc (N : ℝ) ^ (2 * (δ₀ ^ (1 + k) / 10))
      = (N : ℝ) ^ (δ₀ ^ (1 + k) * (1 / 5 : ℝ)) := by congr 1; ring
    _ = (Wlevel k N) ^ (1 / 5 : ℝ) := by unfold Wlevel; rw [Real.rpow_mul hNpos.le]
    _ ≤ (Wlevel k N) ^ c := Real.rpow_le_rpow_of_exponent_le hW1 hc
    _ ≤ (dBar N d) ^ c := Real.rpow_le_rpow (by linarith) hW (by linarith)

lemma Y_rpow_ge_Neta {k N d : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    (hd : sigmaWeight N spec.Vs d ≠ 0) {c : ℝ} (hc : (1 / 5 : ℝ) ≤ c) :
    (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (dBar N d) ^ c := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hη : 0 < δ₀ ^ (1 + k) / 10 := div_pos (pow_pos δ₀_pos _) (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (Y_rpow_ge_N2eta hN spec hd hc)

lemma log_div_le_two {a b : ℝ} (ha : (1 / 5 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 10 / 21) :
    Real.log (b / a) ≤ 2 := by
  have h1 : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have h2 : b / a ≤ 50 / 21 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma log_N_ge_one_of_ge_four {N : ℕ} (hN : 4 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have he : Real.exp 1 ≤ (N : ℝ) :=
    (le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4) (by exact_mod_cast hN))
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he

lemma thirty_two_le_one_add_log_pow5 {N : ℕ} (hN : 4 ≤ N) :
    (32 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5 := by
  have h1 := log_N_ge_one_of_ge_four hN
  have h2 : (2 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
  calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
    _ ≤ (1 + Real.log (N : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5

private lemma pow_add_le_pow_add_linear {x δ : ℝ} (hx : 0 ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ m : ℕ, (x + δ) ^ m ≤ x ^ m + (m : ℝ) * (x + 1) ^ m * δ
  | 0 => by simp
  | m + 1 => by
      have ih := pow_add_le_pow_add_linear hx hδ0 hδ1 m
      have h1 : (x + δ) ^ (m + 1) = (x + δ) * (x + δ) ^ m := by ring
      have h2 : (x + δ) * (x + δ) ^ m ≤ (x + δ) * (x ^ m + (m : ℝ) * (x + 1) ^ m * δ) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hxm : x ^ m ≤ (x + 1) ^ (m + 1) := by
        calc x ^ m ≤ (x + 1) ^ m := pow_le_pow_left₀ hx (by linarith) m
          _ ≤ (x + 1) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ m)
      have hxd : (x + δ) * (x + 1) ^ m ≤ (x + 1) ^ (m + 1) := by
        calc (x + δ) * (x + 1) ^ m ≤ (x + 1) * (x + 1) ^ m :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) m)
          _ = (x + 1) ^ (m + 1) := by ring
      have h3 : (x + δ) * (x ^ m + (m : ℝ) * (x + 1) ^ m * δ) =
          x ^ (m + 1) + δ * x ^ m + (m : ℝ) * ((x + δ) * (x + 1) ^ m) * δ := by ring
      have h4 : δ * x ^ m ≤ δ * (x + 1) ^ (m + 1) := mul_le_mul_of_nonneg_left hxm hδ0
      have h5 : (m : ℝ) * ((x + δ) * (x + 1) ^ m) * δ ≤ (m : ℝ) * (x + 1) ^ (m + 1) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxd (Nat.cast_nonneg m)) hδ0
      have h6 : x ^ (m + 1) + δ * (x + 1) ^ (m + 1) + (m : ℝ) * (x + 1) ^ (m + 1) * δ =
          x ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (x + 1) ^ (m + 1) * δ := by
        push_cast; ring
      linarith

lemma mul_le_mul_add_eps {A B A₀ B₀ δ ε : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hε : 0 < ε)
    (hδ : δ = min 1 (ε / (A₀ + B₀ + 2)))
    (hA : A ≤ A₀ + δ) (hB : B ≤ B₀ + δ) :
    A * B ≤ A₀ * B₀ + ε := by
  have hδ1 : δ ≤ 1 := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ ε / (A₀ + B₀ + 2) := hδ ▸ min_le_right _ _
  have hδ_nn : 0 ≤ δ := hδ ▸ le_min zero_le_one (by positivity)
  have hmul_le : A * B ≤ (A₀ + δ) * (B₀ + δ) :=
    mul_le_mul hA hB hB0 (by linarith)
  have hden_pos : 0 < A₀ + B₀ + 2 := by linarith
  have hδ_mul : δ * (A₀ + B₀ + 2) ≤ ε := by
    have := mul_le_mul_of_nonneg_right hδ2 hden_pos.le
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
  have hsq : δ * δ ≤ δ := by nlinarith only [hδ_nn, hδ1]
  have hexp : (A₀ + δ) * (B₀ + δ) = A₀ * B₀ + δ * (A₀ + B₀) + δ * δ := by ring
  linarith

lemma card_image_prod3_le {S₁ S₂ S₃ : Finset ℕ} {P_max : ℝ} (hP : 0 ≤ P_max)
    (h1 : ∀ p ∈ S₁, 1 ≤ p ∧ (p : ℝ) < P_max)
    (h2 : ∀ p ∈ S₂, 1 ≤ p ∧ (p : ℝ) < P_max)
    (h3 : ∀ p ∈ S₃, 1 ≤ p ∧ (p : ℝ) < P_max)
    {T : Finset (ℕ × ℕ × ℕ)} (hT : T ⊆ S₁ ×ˢ (S₂ ×ˢ S₃)) :
    ((T.image (fun x => x.1 * x.2.1 * x.2.2)).card : ℝ) ≤ P_max ^ 3 := by
  have hsub : ∀ {S : Finset ℕ}, (∀ p ∈ S, 1 ≤ p ∧ (p : ℝ) < P_max) →
      (S.card : ℝ) ≤ P_max := fun {S} hS => by
    have hSsub : S ⊆ Finset.Icc 1 ⌊P_max⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hS p hp).1, Nat.le_floor (hS p hp).2.le⟩
    have hc : S.card ≤ ⌊P_max⌋₊ := by
      have := Finset.card_le_card hSsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hP)
  have hcard1 : (T.image (fun x => x.1 * x.2.1 * x.2.2)).card ≤ S₁.card * (S₂.card * S₃.card) := by
    calc (T.image (fun x => x.1 * x.2.1 * x.2.2)).card ≤ T.card := Finset.card_image_le
      _ ≤ (S₁ ×ˢ (S₂ ×ˢ S₃)).card := Finset.card_le_card hT
      _ = S₁.card * (S₂.card * S₃.card) := by simp [Finset.card_product]
  have hcardR : ((T.image (fun x => x.1 * x.2.1 * x.2.2)).card : ℝ) ≤
      (S₁.card : ℝ) * ((S₂.card : ℝ) * (S₃.card : ℝ)) := by exact_mod_cast hcard1
  have hc1 := hsub h1
  have hc2 := hsub h2
  have hc3 := hsub h3
  have h23 : (S₂.card : ℝ) * (S₃.card : ℝ) ≤ P_max * P_max :=
    mul_le_mul hc2 hc3 (Nat.cast_nonneg _) hP
  have h123 : (S₁.card : ℝ) * ((S₂.card : ℝ) * (S₃.card : ℝ)) ≤ P_max * (P_max * P_max) :=
    mul_le_mul hc1 h23 (by positivity) hP
  exact hcardR.trans (h123.trans_eq (by ring))

/-! ### 2. Ordered-Simplex Reciprocal Sum Asymptotic Bounds -/

lemma primeBinY_recip_fixed_upper (k : ℕ) {a b ε : ℝ}
    (ha : (1 / 5 : ℝ) ≤ a) (hab : a < b) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 →
      ∑ p ∈ primeBinY (dBar N d) a b, (1 : ℝ) / (p : ℝ) ≤ Real.log (b / a) + ε := by
  set α : ℝ := δ₀ ^ (1 + k)
  have hα : 0 < α := pow_pos δ₀_pos _
  set L₁ : ℝ := max 2 (2 * (ChenMertens.mertensC + 1) / ((1 / 5 : ℝ) * α * ε))
  set N₁ : ℕ := max 4 (max (Nat.ceil (Real.exp L₁)) (Nat.ceil ((2 : ℝ) ^ (((1 / 5 : ℝ) * α)⁻¹))))
  refine ⟨N₁, le_max_left _ _, fun N hN spec d hd => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : L₁ ≤ Real.log (N : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN))))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [le_max_left 2 (2 * (ChenMertens.mertensC + 1) / ((1 / 5 : ℝ) * α * ε))]
  have hY_geW : (N : ℝ) ^ α ≤ dBar N d := dBar_ge_W hN2 spec hd
  have hY_gt1 : 1 < dBar N d :=
    lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) hα) hY_geW
  have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log (dBar N d) := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log (dBar N d) := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hY_geW
  have hlogY_pos : 0 < Real.log (dBar N d) := lt_of_lt_of_le (mul_pos hα hlogN_pos) hlogY_ge
  have hYa_ge2 : 2 ≤ (dBar N d) ^ a := by
    have hNge2 : (2 : ℝ) ^ (((1 / 5 : ℝ) * α)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    calc (2 : ℝ) = ((2 : ℝ) ^ (((1 / 5 : ℝ) * α)⁻¹)) ^ ((1 / 5 : ℝ) * α) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((1 / 5 : ℝ) * α) := Real.rpow_le_rpow (by positivity) hNge2 (by positivity)
      _ = ((N : ℝ) ^ α) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul hNpos.le, mul_comm]
      _ ≤ (dBar N d) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hY_geW (by norm_num)
      _ ≤ (dBar N d) ^ a := Real.rpow_le_rpow_of_exponent_le hY_gt1.le ha
  have hmert := (abs_le.mp (primeBinY_recip_sub_log_bound hY_gt1 (by linarith) hab.le hYa_ge2)).2
  have herr : 2 * (ChenMertens.mertensC + 1) / (a * Real.log (dBar N d)) ≤ ε := by
    have h1 : 2 * (ChenMertens.mertensC + 1) / ((1 / 5 : ℝ) * α * ε) ≤ Real.log (N : ℝ) :=
      (le_max_right _ _).trans hlogN_ge
    have h2 : 2 * (ChenMertens.mertensC + 1) ≤ (1 / 5 : ℝ) * α * ε * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 5 : ℝ) * α * ε)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h3 : (1 / 5 : ℝ) * α * Real.log (N : ℝ) ≤ a * Real.log (dBar N d) := by
      calc (1 / 5 : ℝ) * α * Real.log (N : ℝ) = (1 / 5 : ℝ) * (α * Real.log (N : ℝ)) := by ring
        _ ≤ a * Real.log (dBar N d) := mul_le_mul ha hlogY_ge (by positivity) (by linarith)
    rw [div_le_iff₀ (mul_pos (by linarith) hlogY_pos)]
    nlinarith only [h2, h3, hε]
  linarith

lemma ordSum_primeBinY_fixed_upper (k m : ℕ) {a b ε : ℝ}
    (ha : (1 / 5 : ℝ) ≤ a) (hab : a < b) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 →
      ordSum m (primeBinY (dBar N d) a b) (fun p => (1 : ℝ) / (p : ℝ)) ≤
        (Real.log (b / a)) ^ m / (m.factorial : ℝ) + ε := by
  set L : ℝ := Real.log (b / a)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div (by linarith)).mpr hab.le)
  set δ : ℝ := min 1 (ε / ((m : ℝ) * (L + 1) ^ m + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨N₀, hN₀4, hRec⟩ := primeBinY_recip_fixed_upper k ha hab hδ
  refine ⟨N₀, hN₀4, fun N hN spec d hd => ?_⟩
  have hsum := hRec N hN spec d hd
  have hsum_nn : 0 ≤ ∑ p ∈ primeBinY (dBar N d) a b, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hord := ordSum_le_pow_div_factorial (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    (fun _ => by positivity) (primeBinY (dBar N d) a b) m
  have hpow : (∑ p ∈ primeBinY (dBar N d) a b, (1 : ℝ) / (p : ℝ)) ^ m ≤ (L + δ) ^ m :=
    pow_le_pow_left₀ hsum_nn hsum m
  have hlin := pow_add_le_pow_add_linear hL_nn hδ.le (min_le_left _ _) m
  have hδ_err : (m : ℝ) * (L + 1) ^ m * δ ≤ ε := by
    have h1 : δ ≤ ε / ((m : ℝ) * (L + 1) ^ m + 1) := min_le_right _ _
    have hden : 0 < (m : ℝ) * (L + 1) ^ m + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at h2
    have h3 : (m : ℝ) * (L + 1) ^ m * δ ≤ ((m : ℝ) * (L + 1) ^ m + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdiv_err : (m : ℝ) * (L + 1) ^ m * δ / (m.factorial : ℝ) ≤ ε :=
    (div_le_self (by positivity) hfac1).trans hδ_err
  calc ordSum m (primeBinY (dBar N d) a b) (fun p => (1 : ℝ) / (p : ℝ))
      ≤ (∑ p ∈ primeBinY (dBar N d) a b, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ) := hord
    _ ≤ (L + δ) ^ m / (m.factorial : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
    _ ≤ (L ^ m + (m : ℝ) * (L + 1) ^ m * δ) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hlin (by positivity)
    _ = L ^ m / (m.factorial : ℝ) + (m : ℝ) * (L + 1) ^ m * δ / (m.factorial : ℝ) := by ring
    _ ≤ L ^ m / (m.factorial : ℝ) + ε := by linarith

lemma ordSum_primeBinY_Pmax_upper (k m : ℕ) {a b_hi ε : ℝ}
    (ha : (1 / 5 : ℝ) ≤ a) (hab : a ≤ b_hi) (hb : b_hi ≤ 10 / 21) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 →
      ordSum m (primeBinY (dBar N d) a (Real.log (Pmax N spec.Vs b_hi) / Real.log (dBar N d)))
          (fun p => (1 : ℝ) / (p : ℝ)) ≤
        (Real.log (b_hi / a)) ^ m / (m.factorial : ℝ) + ε := by
  set L : ℝ := Real.log (b_hi / a)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div (by linarith)).mpr hab)
  set δ : ℝ := min 1 (ε / ((m : ℝ) * (L + 1) ^ m + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨N₀, hN₀4, hRec⟩ := primeBinY_recip_upper_of_le_Pmax k (a_min := 1 / 5) (b_hi := b_hi)
    (ε := δ) (by norm_num) (ha.trans hab) (by linarith) hδ
  refine ⟨N₀, hN₀4, fun N hN spec d hd => ?_⟩
  have hsum := (hRec N hN spec d hd a ha hab).2
  set b_eff := Real.log (Pmax N spec.Vs b_hi) / Real.log (dBar N d)
  have hsum_nn : 0 ≤ ∑ p ∈ primeBinY (dBar N d) a b_eff, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hord := ordSum_le_pow_div_factorial (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    (fun _ => by positivity) (primeBinY (dBar N d) a b_eff) m
  have hpow : (∑ p ∈ primeBinY (dBar N d) a b_eff, (1 : ℝ) / (p : ℝ)) ^ m ≤ (L + δ) ^ m :=
    pow_le_pow_left₀ hsum_nn hsum m
  have hlin := pow_add_le_pow_add_linear hL_nn hδ.le (min_le_left _ _) m
  have hδ_err : (m : ℝ) * (L + 1) ^ m * δ ≤ ε := by
    have h1 : δ ≤ ε / ((m : ℝ) * (L + 1) ^ m + 1) := min_le_right _ _
    have hden : 0 < (m : ℝ) * (L + 1) ^ m + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at h2
    have h3 : (m : ℝ) * (L + 1) ^ m * δ ≤ ((m : ℝ) * (L + 1) ^ m + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdiv_err : (m : ℝ) * (L + 1) ^ m * δ / (m.factorial : ℝ) ≤ ε :=
    (div_le_self (by positivity) hfac1).trans hδ_err
  calc ordSum m (primeBinY (dBar N d) a b_eff) (fun p => (1 : ℝ) / (p : ℝ))
      ≤ (∑ p ∈ primeBinY (dBar N d) a b_eff, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ) := hord
    _ ≤ (L + δ) ^ m / (m.factorial : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
    _ ≤ (L ^ m + (m : ℝ) * (L + 1) ^ m * δ) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hlin (by positivity)
    _ = L ^ m / (m.factorial : ℝ) + (m : ℝ) * (L + 1) ^ m * δ / (m.factorial : ℝ) := by ring
    _ ≤ L ^ m / (m.factorial : ℝ) + ε := by linarith

/-! ### 3. Per-`d` Mass Bounds (`r = 4` and `r = 5, 6`) and Mini-Bridges -/

private lemma r4_Pmax_pow4_le (k : ℕ) {b_hi ε' : ℝ}
    (hb_lo : 0 ≤ b_hi) (hb_hi : b_hi ≤ 10 / 21) (hε' : 0 < ε') :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 →
      (Pmax N spec.Vs b_hi) ^ 4 ≤ ε' * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
  have h2δ : 0 < 2 * δ₀ := by linarith [δ₀_pos]
  obtain ⟨N_log, hNlog4, hLog⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε' / (2 : ℝ) ^ (4 * k)) (α := 2 * δ₀) (by positivity) h2δ 1
  refine ⟨N_log, hNlog4, fun N hN spec d hd => ?_⟩
  have hN4 : 4 ≤ N := hNlog4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hY_gt1 : 1 < dBar N d :=
    lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hd)
  have hY_pos : 0 < dBar N d := by linarith
  have hlogY_pos : 0 < Real.log (dBar N d) := Real.log_pos hY_gt1
  have hY_leQ : dBar N d ≤ Qlevel N := div_le_self (Qlevel_pos hN1).le hd_ge1
  have hQ_leN : Qlevel N ≤ (N : ℝ) := by
    unfold Qlevel δ₀
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNgt1.le (by norm_num : (1 / 2 - 1 / 10000 : ℝ) ≤ 1)
  have hlogY_leN : Real.log (dBar N d) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hY_pos (hY_leQ.trans hQ_leN)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := log_N_ge_one_of_ge_four hN4
  have hΔle2 : Δgrid N ≤ 2 := by
    unfold Δgrid
    have h1 : 1 / (Real.log (N : ℝ)) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hlogN1
    linarith
  have hP_hi := (Pmax_bounds_of_support hN2 spec hd hb_lo (by linarith)).2
  have hP_nn : 0 ≤ Pmax N spec.Vs b_hi :=
    le_trans (Real.rpow_nonneg hY_pos.le _) (Pmax_bounds_of_support hN2 spec hd hb_lo (by linarith)).1
  have hP4 : (Pmax N spec.Vs b_hi) ^ 4 ≤ (dBar N d) ^ (2 : ℝ) * (2 : ℝ) ^ (4 * k) := by
    have h1 : (Pmax N spec.Vs b_hi) ^ 4 ≤ ((dBar N d) ^ b_hi * (Δgrid N) ^ k) ^ 4 :=
      pow_le_pow_left₀ hP_nn hP_hi 4
    have h2 : ((dBar N d) ^ b_hi) ^ 4 ≤ (dBar N d) ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hY_gt1.le (by push_cast; linarith)
    have h3 : ((Δgrid N) ^ k) ^ 4 ≤ (2 : ℝ) ^ (4 * k) := by
      rw [← pow_mul, mul_comm k 4]
      exact pow_le_pow_left₀ (Δgrid_pos hN2).le hΔle2 (4 * k)
    calc (Pmax N spec.Vs b_hi) ^ 4 ≤ ((dBar N d) ^ b_hi * (Δgrid N) ^ k) ^ 4 := h1
      _ = ((dBar N d) ^ b_hi) ^ 4 * ((Δgrid N) ^ k) ^ 4 := mul_pow _ _ 4
      _ ≤ (dBar N d) ^ (2 : ℝ) * (2 : ℝ) ^ (4 * k) :=
          mul_le_mul h2 h3 (by positivity) (Real.rpow_nonneg hY_pos.le _)
  have hNd_ge : (dBar N d) ^ (2 : ℝ) * (N : ℝ) ^ (2 * δ₀) ≤ (N : ℝ) / (d : ℝ) := by
    have hQ_mul : Qlevel N * (N : ℝ) ^ (2 * δ₀) = (N : ℝ) ^ ((1 / 2 : ℝ) + δ₀) := by
      unfold Qlevel; rw [← Real.rpow_add hNpos]; congr 1; ring
    have hN_eq : (N : ℝ) = Qlevel N * (N : ℝ) ^ ((1 / 2 : ℝ) + δ₀) := by
      unfold Qlevel; rw [← Real.rpow_add hNpos]; norm_num
    have hY2 : (dBar N d) ^ (2 : ℝ) = dBar N d * dBar N d := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    calc (dBar N d) ^ (2 : ℝ) * (N : ℝ) ^ (2 * δ₀)
        = dBar N d * (dBar N d * (N : ℝ) ^ (2 * δ₀)) := by rw [hY2]; ring
      _ ≤ dBar N d * (Qlevel N * (N : ℝ) ^ (2 * δ₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_leQ (Real.rpow_nonneg hNpos.le _)) hY_pos.le
      _ = (Qlevel N / (d : ℝ)) * (N : ℝ) ^ ((1 / 2 : ℝ) + δ₀) := by rw [hQ_mul]; rfl
      _ = (N : ℝ) / (d : ℝ) := by rw [div_mul_eq_mul_div, ← hN_eq]
  have h2k_le : (2 : ℝ) ^ (4 * k) ≤ ε' * (N : ℝ) ^ (2 * δ₀) / Real.log (dBar N d) := by
    have hl := hLog N hN
    rw [pow_one] at hl
    have hmul : (2 : ℝ) ^ (4 * k) * Real.log (N : ℝ) ≤ ε' * (N : ℝ) ^ (2 * δ₀) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (4 * k) := by positivity
      have := mul_le_mul_of_nonneg_left hl hpos.le
      have hcan : (2 : ℝ) ^ (4 * k) * (ε' / (2 : ℝ) ^ (4 * k) * (N : ℝ) ^ (2 * δ₀)) =
          ε' * (N : ℝ) ^ (2 * δ₀) := by field_simp [hpos.ne']
      linarith
    rw [le_div_iff₀ hlogY_pos]
    exact (mul_le_mul_of_nonneg_left hlogY_leN (by positivity)).trans hmul
  calc (Pmax N spec.Vs b_hi) ^ 4
      ≤ (dBar N d) ^ (2 : ℝ) * (2 : ℝ) ^ (4 * k) := hP4
    _ ≤ (dBar N d) ^ (2 : ℝ) * (ε' * (N : ℝ) ^ (2 * δ₀) / Real.log (dBar N d)) :=
        mul_le_mul_of_nonneg_left h2k_le (Real.rpow_nonneg hY_pos.le _)
    _ = ε' * (((dBar N d) ^ (2 : ℝ) * (N : ℝ) ^ (2 * δ₀)) / Real.log (dBar N d)) := by ring
    _ ≤ ε' * (((N : ℝ) / (d : ℝ)) / Real.log (dBar N d)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNd_ge hlogY_pos.le) hε'.le
    _ = ε' * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by rw [div_div]

private lemma r56_n1_inner_le (k : ℕ) {a_sift : ℝ} (ha : (1 / 5 : ℝ) ≤ a_sift) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 → ∀ b lo : ℕ, ∀ P_max : ℝ,
      1 ≤ b → maxPrimeFac b ≤ lo → (dBar N d) ^ a_sift ≤ (maxPrimeFac b : ℝ) →
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (lo : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
        if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0) ≤
        (2 * (1 / a_sift)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * ((1 : ℝ) / (b : ℝ)) := by
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  obtain ⟨N_pnt, hNpnt4, hPnt⟩ := primeCount_le_asymp hη (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨N_pnt, hNpnt4, fun N hN spec d hd b lo P_max hb1 hmp_le hYa_le => ?_⟩
  have hN4 : 4 ≤ N := hNpnt4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hY_gt1 : 1 < dBar N d :=
    lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hd)
  have hY_pos : 0 < dBar N d := by linarith
  have hlogY_pos : 0 < Real.log (dBar N d) := Real.log_pos hY_gt1
  set X : ℝ := (N : ℝ) / ((d : ℝ) * (b : ℝ))
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  by_cases hX_le : X ≤ (maxPrimeFac b : ℝ)
  · have hzero : (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
        p.Prime ∧ (lo : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
        if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨_, hpP, hlo_lt, _⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hmp_lt : (maxPrimeFac b : ℝ) < (p : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast hmp_le) hlo_lt
      have hlt1 : (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have h1 : (N : ℝ) ≤ (maxPrimeFac b : ℝ) * ((d : ℝ) * (b : ℝ)) := by
          exact (div_le_iff₀ (mul_pos hd_pos hb_pos)).mp hX_le
        have h2 : (maxPrimeFac b : ℝ) * ((d : ℝ) * (b : ℝ)) < (p : ℝ) * ((d : ℝ) * (b : ℝ)) :=
          mul_lt_mul_of_pos_right hmp_lt (mul_pos hd_pos hb_pos)
        linarith
      exact if_neg (not_le_of_gt hlt1)
    rw [hzero]; positivity
  · push Not at hX_le
    set Pset := (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ (lo : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max)
    set Qset := Pset.filter (fun p : ℕ => (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)))
    have hsum_eq : (∑ p ∈ Pset,
        if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0) = (Qset.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hQsub : Qset ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpPset, hge1⟩
      rcases Finset.mem_filter.mp hpPset with ⟨_, hpP, _, _⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hp_leX : (p : ℝ) ≤ X := by
        have h1 : (d : ℝ) * (b : ℝ) * (p : ℝ) ≤ (N : ℝ) :=
          (one_le_div (by positivity)).mp hge1
        dsimp only [X]
        rw [le_div_iff₀ (mul_pos hd_pos hb_pos)]
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, Nat.le_floor hp_leX⟩, hpP⟩
    have hle_pi : (Qset.card : ℝ) ≤ primeCount X := by
      unfold primeCount; exact Nat.cast_le.mpr (Finset.card_le_card hQsub)
    have hNη_leX : (N : ℝ) ^ η ≤ X := by
      have h1 : (N : ℝ) ^ η ≤ (N : ℝ) ^ (2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
      have h2 := Y_rpow_ge_N2eta hN2 spec hd ha
      exact (h1.trans h2).trans (hYa_le.trans hX_le.le)
    have hpi_ub := hPnt N hN X hNη_leX
    have hlogX_ge : a_sift * Real.log (dBar N d) ≤ Real.log X := by
      calc a_sift * Real.log (dBar N d) = Real.log ((dBar N d) ^ a_sift) := (Real.log_rpow hY_pos a_sift).symm
        _ ≤ Real.log X := Real.log_le_log (Real.rpow_pos_of_pos hY_pos a_sift) (hYa_le.trans hX_le.le)
    have ha_pos : 0 < a_sift := by linarith
    have hdiv_le : X / Real.log X ≤ X / (a_sift * Real.log (dBar N d)) :=
      div_le_div_of_nonneg_left hX_nn (mul_pos ha_pos hlogY_pos) hlogX_ge
    rw [hsum_eq]
    calc (Qset.card : ℝ) ≤ primeCount X := hle_pi
      _ ≤ (1 + 1 / 2) * (X / Real.log X) := hpi_ub
      _ ≤ 2 * (X / (a_sift * Real.log (dBar N d))) := by
          have hnn : 0 ≤ X / (a_sift * Real.log (dBar N d)) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2)
          have h2 := mul_le_mul_of_nonneg_right (by norm_num : (1 + 1 / 2 : ℝ) ≤ 2) hnn
          exact h1.trans h2
      _ = (2 * (1 / a_sift)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * ((1 : ℝ) / (b : ℝ)) := by
          dsimp only [X]; ring

private lemma roughCount_ge_branch_le (k : ℕ) {a_sift δ_rc : ℝ}
    (ha : (1 / 5 : ℝ) ≤ a_sift) (hδ : 0 < δ_rc) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, ∀ d : ℕ,
      sigmaWeight N spec.Vs d ≠ 0 → ∀ b p : ℕ,
      1 ≤ b → 1 ≤ p → (dBar N d) ^ a_sift ≤ (maxPrimeFac b : ℝ) →
      (if (maxPrimeFac b : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))
        then roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) else 0) ≤
        (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
          (((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  obtain ⟨N_rc, hNrc4, hRc⟩ := roughCount_le_two hη hδ
  refine ⟨N_rc, hNrc4, fun N hN spec d hd b p hb1 hp1 hYa_le => ?_⟩
  have hN4 : 4 ≤ N := hNrc4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hd
  have hY_gt1 : 1 < dBar N d :=
    lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hd)
  have hY_pos : 0 < dBar N d := by linarith
  have hlogY_pos : 0 < Real.log (dBar N d) := Real.log_pos hY_gt1
  split_ifs with hyx
  · have hNη_le_y : (N : ℝ) ^ η ≤ (maxPrimeFac b : ℝ) := by
      have h1 : (N : ℝ) ^ η ≤ (N : ℝ) ^ (2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
      exact (h1.trans (Y_rpow_ge_N2eta hN2 spec hd ha)).trans hYa_le
    have hx_leN : (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) ≤ (N : ℝ) := by
      have hdbp1 : (1 : ℝ) ≤ (d : ℝ) * (b : ℝ) * (p : ℝ) := by
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1R hb1R) hp1R
      exact div_le_self (by positivity) hdbp1
    have hrc := hRc N hN ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ)
      hNη_le_y hyx hx_leN
    have hlogy_ge : a_sift * Real.log (dBar N d) ≤ Real.log (maxPrimeFac b : ℝ) := by
      calc a_sift * Real.log (dBar N d) = Real.log ((dBar N d) ^ a_sift) := (Real.log_rpow hY_pos a_sift).symm
        _ ≤ Real.log (maxPrimeFac b : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hY_pos a_sift) hYa_le
    have ha_pos : 0 < a_sift := by linarith
    have hdiv_le : ((2 + δ_rc) * ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)))) / Real.log (maxPrimeFac b : ℝ) ≤
        ((2 + δ_rc) * ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)))) / (a_sift * Real.log (dBar N d)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ha_pos hlogY_pos) hlogy_ge
    exact hrc.trans (hdiv_le.trans_eq (by ring))
  · positivity

lemma switched_high_r4_core (k : ℕ) {a_sift b_hi V_val ε : ℝ}
    (ha_sift : (1 / 5 : ℝ) ≤ a_sift) (hb_lo : (1 / 5 : ℝ) ≤ b_hi) (hb_hi : b_hi ≤ 10 / 21)
    (hV_nn : 0 ≤ V_val) (hε : 0 < ε) :
    ∃ ε_R : ℝ, 0 < ε_R ∧ ε_R ≤ 1 ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ spec : FactorSpec k N,
      let P_max := Pmax N spec.Vs b_hi
      ∀ (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ) (innerBand : ℕ → ℕ → Finset ℕ),
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∀ b ∈ B d,
            1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
            (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (ℓ : ℝ)) ∧
            (dBar N d) ^ a_sift ≤ (maxPrimeFac b : ℝ) ∧
            maxPrimeFac b ≤ loCut d b ∧
            (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (loCut d b : ℝ) ∧
            (loCut d b : ℝ) ≤ P_max ∧
            (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max)) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ((B d).card : ℝ) ≤ P_max ^ 3) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d,
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_val + ε_R) →
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b,
            siftCount N (d * b * p) (maxPrimeFac b : ℝ) ≤
        (2 * (2 * ((1 / a_sift) * V_val)) + ε) * Theta N spec.Vs := by
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  set ε_R : ℝ := min 1 (a_sift * ε / 48)
  have hε_R : 0 < ε_R := lt_min zero_lt_one (by positivity)
  set δ_rc : ℝ := min 1 (a_sift * ε / (24 * (V_val + 1)))
  have hδ_rc : 0 < δ_rc := lt_min zero_lt_one (by positivity)
  set M_const : ℝ := 2 * ((1 / a_sift) * V_val) + ε / 4
  have hM_nn : 0 ≤ M_const := by dsimp [M_const]; positivity
  obtain ⟨N_br, hNbr4, hBridge⟩ := switched_prefix_sum_upper k (b_hi := b_hi) (M_const := M_const)
    (ε := ε / 2) hb_lo hb_hi hM_nn (by positivity)
  obtain ⟨N_p4, hNp4, hP4⟩ := r4_Pmax_pow4_le k (by linarith) hb_hi (by positivity : (0 : ℝ) < ε / 12)
  obtain ⟨N_rc, hNrc4, hRc⟩ := roughCount_ge_branch_le k ha_sift hδ_rc
  set N_eta : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (η⁻¹)))
  set N₀ : ℕ := max (max N_br N_p4) (max N_rc N_eta)
  have hN₀4 : 4 ≤ N₀ := hNbr4.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨ε_R, hε_R, min_le_left _ _, N₀, hN₀4, fun N hN hEven spec B loCut innerBand hProps hBcard hBrecip hRfull => ?_⟩
  have hN_br : N_br ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_p4 : N_p4 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_rc : N_rc ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_eta : N_eta ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNη_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ η := by
    have h1 : (2 : ℝ) ^ (η⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_eta)
    calc (2 : ℝ) = ((2 : ℝ) ^ (η⁻¹)) ^ η := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
  set P_max := Pmax N spec.Vs b_hi
  have hProps_br : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ b ∈ B d,
        1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
        (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
        maxPrimeFac b ≤ loCut d b ∧
        (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
        (loCut d b : ℝ) ≤ P_max ∧
        (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
    intro d hdI hsig b hbB
    obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := hProps d hdI hsig b hbB
    exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩
  have hMass : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) ≤
        M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
    intro d hdI hsig
    have hY_gt1 : 1 < dBar N d :=
      lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
    have hlogY_pos : 0 < Real.log (dBar N d) := Real.log_pos hY_gt1
    have hP_nn : 0 ≤ P_max :=
      le_trans (Real.rpow_nonneg (by linarith : 0 ≤ dBar N d) _)
        (Pmax_bounds_of_support hN2 spec hsig (by linarith) (by linarith)).1
    have hsplit :
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ)) ≤
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)) +
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (maxPrimeFac b : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))
              then roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hbB => ?_
      rw [← Finset.sum_add_distrib]
      have hmp_ge2 : (2 : ℝ) ≤ (maxPrimeFac b : ℝ) := by
        have hYa := (hProps d hdI hsig b hbB).2.2.2.2.1
        have h1 : (N : ℝ) ^ η ≤ (N : ℝ) ^ (2 * η) :=
          Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
        exact hNη_ge2.trans ((h1.trans (Y_rpow_ge_N2eta hN2 spec hsig ha_sift)).trans hYa)
      exact Finset.sum_le_sum fun p _ => roughCount_split_one_and_ge hmp_ge2
    have hn1_le :
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)) ≤
        (ε / 12) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
      have h1 : ∀ b ∈ B d,
          (∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)) ≤ P_max := by
        intro b _
        set Pset := (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max)
        have hsub : Pset ⊆ Finset.Icc 1 ⌊P_max⌋₊ := fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpI, _, _, hpP⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, Nat.le_floor hpP.le⟩
        have hcard : Pset.card ≤ ⌊P_max⌋₊ := by
          have := Finset.card_le_card hsub
          rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
        calc (∑ p ∈ Pset, if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)
            ≤ ∑ _p ∈ Pset, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (Pset.card : ℝ) := by simp
          _ ≤ (⌊P_max⌋₊ : ℝ) := Nat.cast_le.mpr hcard
          _ ≤ P_max := Nat.floor_le hP_nn
      calc _ ≤ ∑ _b ∈ B d, P_max := Finset.sum_le_sum h1
        _ = ((B d).card : ℝ) * P_max := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ P_max ^ 3 * P_max := mul_le_mul_of_nonneg_right (hBcard d hdI hsig) hP_nn
        _ = P_max ^ 4 := by ring
        _ ≤ (ε / 12) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := hP4 N hN_p4 spec d hsig
    have hge_le :
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (maxPrimeFac b : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))
              then roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) else 0)) ≤
        ((2 + δ_rc) * (1 / a_sift) * (V_val + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
      calc _ ≤ ∑ b ∈ B d,
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
                (((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
            refine Finset.sum_le_sum fun b hbB => Finset.sum_le_sum fun p hp => ?_
            have hb1 := (hProps d hdI hsig b hbB).1
            have hYa := (hProps d hdI hsig b hbB).2.2.2.2.1
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            exact hRc N hN_rc spec d hsig b p hb1 hp1 hYa
        _ = (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
              (∑ b ∈ B d,
                ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                  p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                  ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * (V_val + ε_R) :=
            mul_le_mul_of_nonneg_left (hRfull d hdI hsig) (by positivity)
        _ = ((2 + δ_rc) * (1 / a_sift) * (V_val + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by ring
    have hcoef_le : ε / 12 + (2 + δ_rc) * (1 / a_sift) * (V_val + ε_R) ≤ M_const := by
      have ha_pos : 0 < a_sift := by linarith
      have hδ1 : δ_rc ≤ 1 := min_le_left _ _
      have hδ2 : δ_rc ≤ a_sift * ε / (24 * (V_val + 1)) := min_le_right _ _
      have hεR2 : ε_R ≤ a_sift * ε / 48 := min_le_right _ _
      have hterm1 : (2 + δ_rc) * (1 / a_sift) * ε_R ≤ ε / 16 := by
        have h1 : (2 + δ_rc) * ε_R ≤ 3 * (a_sift * ε / 48) :=
          mul_le_mul (by linarith) hεR2 hε_R.le (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / a_sift)
        have hcan : 3 * (a_sift * ε / 48) * (1 / a_sift) = ε / 16 := by field_simp [ha_pos.ne']; ring
        linarith [show (2 + δ_rc) * (1 / a_sift) * ε_R = (2 + δ_rc) * ε_R * (1 / a_sift) by ring]
      have hterm2 : δ_rc * (1 / a_sift) * V_val ≤ ε / 24 := by
        have h1 : δ_rc * V_val ≤ (a_sift * ε / (24 * (V_val + 1))) * (V_val + 1) :=
          mul_le_mul hδ2 (by linarith) hV_nn (by positivity)
        have hcan1 : (a_sift * ε / (24 * (V_val + 1))) * (V_val + 1) = a_sift * ε / 24 := by
          field_simp [show V_val + 1 ≠ 0 by linarith]
        have h2 := mul_le_mul_of_nonneg_right (h1.trans_eq hcan1) (by positivity : 0 ≤ 1 / a_sift)
        have hcan2 : (a_sift * ε / 24) * (1 / a_sift) = ε / 24 := by field_simp [ha_pos.ne']
        linarith [show δ_rc * (1 / a_sift) * V_val = (δ_rc * V_val) * (1 / a_sift) by ring]
      have hexp : (2 + δ_rc) * (1 / a_sift) * (V_val + ε_R) =
          2 * ((1 / a_sift) * V_val) + (2 + δ_rc) * (1 / a_sift) * ε_R + δ_rc * (1 / a_sift) * V_val := by ring
      dsimp only [M_const]; linarith
    have hfac_nn : 0 ≤ (N : ℝ) / ((d : ℝ) * Real.log (dBar N d)) := by positivity
    calc _ ≤ (ε / 12) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) +
            ((2 + δ_rc) * (1 / a_sift) * (V_val + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
          linarith [hsplit, hn1_le, hge_le]
      _ = (ε / 12 + (2 + δ_rc) * (1 / a_sift) * (V_val + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by ring
      _ ≤ M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) :=
          mul_le_mul_of_nonneg_right hcoef_le hfac_nn
  have hfinal := hBridge N hN_br hEven spec B loCut innerBand hProps_br hBrecip hMass
  refine hfinal.trans_eq ?_
  dsimp only [M_const]; ring

lemma switched_high_r56_core (k : ℕ) {a_sift b_hi V_full V_pref ε : ℝ}
    (ha_sift : (1 / 5 : ℝ) ≤ a_sift) (hb_lo : (1 / 5 : ℝ) ≤ b_hi) (hb_hi : b_hi ≤ 10 / 21)
    (hVf_nn : 0 ≤ V_full) (hVp_nn : 0 ≤ V_pref) (hε : 0 < ε) :
    ∃ ε_R : ℝ, 0 < ε_R ∧ ε_R ≤ 1 ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ spec : FactorSpec k N,
      let P_max := Pmax N spec.Vs b_hi
      ∀ (B : ℕ → Finset ℕ) (loCut : ℕ → ℕ → ℕ) (innerBand : ℕ → ℕ → Finset ℕ),
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∀ b ∈ B d,
            1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
            (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (ℓ : ℝ)) ∧
            (dBar N d) ^ a_sift ≤ (maxPrimeFac b : ℝ) ∧
            maxPrimeFac b ≤ loCut d b ∧
            (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ (loCut d b : ℝ) ∧
            (loCut d b : ℝ) ≤ P_max ∧
            (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max)) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 5) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d,
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ V_full + ε_R) →
        (∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
          ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) ≤ V_pref + ε_R) →
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ b ∈ B d, ∑ p ∈ innerBand d b,
            siftCount N (d * b * p) (maxPrimeFac b : ℝ) ≤
        (2 * (2 * ((1 / a_sift) * V_full) + 2 * (V_pref * (1 / a_sift))) + ε) * Theta N spec.Vs := by
  set η : ℝ := δ₀ ^ (1 + k) / 10
  have hη : 0 < η := div_pos (pow_pos δ₀_pos _) (by norm_num)
  set ε_R : ℝ := min 1 (a_sift * ε / 40)
  have hε_R : 0 < ε_R := lt_min zero_lt_one (by positivity)
  set δ_rc : ℝ := min 1 (a_sift * ε / (16 * (V_full + 1)))
  have hδ_rc : 0 < δ_rc := lt_min zero_lt_one (by positivity)
  set M_const : ℝ := 2 * ((1 / a_sift) * V_full) + 2 * (V_pref * (1 / a_sift)) + ε / 4
  have hM_nn : 0 ≤ M_const := by dsimp [M_const]; positivity
  obtain ⟨N_br, hNbr4, hBridge⟩ := switched_prefix_sum_upper k (b_hi := b_hi) (M_const := M_const)
    (ε := ε / 2) hb_lo hb_hi hM_nn (by positivity)
  obtain ⟨N_n1, hNn14, hN1_in⟩ := r56_n1_inner_le k ha_sift
  obtain ⟨N_rc, hNrc4, hRc⟩ := roughCount_ge_branch_le k ha_sift hδ_rc
  set N_eta : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (η⁻¹)))
  set N₀ : ℕ := max (max N_br N_n1) (max N_rc N_eta)
  have hN₀4 : 4 ≤ N₀ := hNbr4.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨ε_R, hε_R, min_le_left _ _, N₀, hN₀4, fun N hN hEven spec B loCut innerBand hProps hBrecip hRfull hRpref => ?_⟩
  have hN_br : N_br ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_n1 : N_n1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_rc : N_rc ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_eta : N_eta ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNη_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ η := by
    have h1 : (2 : ℝ) ^ (η⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_eta)
    calc (2 : ℝ) = ((2 : ℝ) ^ (η⁻¹)) ^ η := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
  set P_max := Pmax N spec.Vs b_hi
  have hProps_br : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∀ b ∈ B d,
        1 ≤ b ∧ b.primeFactors.Nonempty ∧ b.primeFactors.card ≤ 5 ∧
        (∀ ℓ ∈ b.primeFactors, (N : ℝ) ^ η ≤ (ℓ : ℝ)) ∧
        maxPrimeFac b ≤ loCut d b ∧
        (N : ℝ) ^ η ≤ (loCut d b : ℝ) ∧
        (loCut d b : ℝ) ≤ P_max ∧
        (∀ p ∈ innerBand d b, p.Prime ∧ loCut d b < p ∧ (p : ℝ) < P_max) := by
    intro d hdI hsig b hbB
    obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := hProps d hdI hsig b hbB
    exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩
  have hMass : ∀ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d ≠ 0 →
      ∑ b ∈ B d,
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
          roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) ≤
        M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
    intro d hdI hsig
    have hY_gt1 : 1 < dBar N d :=
      lt_of_lt_of_le (Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) (dBar_ge_W hN2 spec hsig)
    have hlogY_pos : 0 < Real.log (dBar N d) := Real.log_pos hY_gt1
    have hsplit :
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ)) ≤
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)) +
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (maxPrimeFac b : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))
              then roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hbB => ?_
      rw [← Finset.sum_add_distrib]
      have hmp_ge2 : (2 : ℝ) ≤ (maxPrimeFac b : ℝ) := by
        have hYa := (hProps d hdI hsig b hbB).2.2.2.2.1
        have h1 : (N : ℝ) ^ η ≤ (N : ℝ) ^ (2 * η) :=
          Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
        exact hNη_ge2.trans ((h1.trans (Y_rpow_ge_N2eta hN2 spec hsig ha_sift)).trans hYa)
      exact Finset.sum_le_sum fun p _ => roughCount_split_one_and_ge hmp_ge2
    have hn1_le :
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (1 : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)) ≤
        (2 * ((V_pref + ε_R) * (1 / a_sift))) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
      calc _ ≤ ∑ b ∈ B d,
            (2 * (1 / a_sift)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * ((1 : ℝ) / (b : ℝ)) := by
            refine Finset.sum_le_sum fun b hbB => ?_
            have hb1 := (hProps d hdI hsig b hbB).1
            have hYa := (hProps d hdI hsig b hbB).2.2.2.2.1
            have hmp := (hProps d hdI hsig b hbB).2.2.2.2.2.1
            exact hN1_in N hN_n1 spec d hsig b (loCut d b) P_max hb1 hmp hYa
        _ = (2 * (1 / a_sift)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
              ∑ b ∈ B d, (1 : ℝ) / (b : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (1 / a_sift)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * (V_pref + ε_R) :=
            mul_le_mul_of_nonneg_left (hRpref d hdI hsig) (by positivity)
        _ = (2 * ((V_pref + ε_R) * (1 / a_sift))) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by ring
    have hge_le :
        (∑ b ∈ B d,
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
            p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
            (if (maxPrimeFac b : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))
              then roughCount ((N : ℝ) / ((d : ℝ) * (b : ℝ) * (p : ℝ))) (maxPrimeFac b : ℝ) else 0)) ≤
        ((2 + δ_rc) * (1 / a_sift) * (V_full + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
      calc _ ≤ ∑ b ∈ B d,
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
              p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
              (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
                (((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
            refine Finset.sum_le_sum fun b hbB => Finset.sum_le_sum fun p hp => ?_
            have hb1 := (hProps d hdI hsig b hbB).1
            have hYa := (hProps d hdI hsig b hbB).2.2.2.2.1
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            exact hRc N hN_rc spec d hsig b p hb1 hp1 hYa
        _ = (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) *
              (∑ b ∈ B d,
                ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ =>
                  p.Prime ∧ (loCut d b : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max),
                  ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (2 + δ_rc) * (1 / a_sift) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) * (V_full + ε_R) :=
            mul_le_mul_of_nonneg_left (hRfull d hdI hsig) (by positivity)
        _ = ((2 + δ_rc) * (1 / a_sift) * (V_full + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by ring
    have hcoef_le : 2 * ((V_pref + ε_R) * (1 / a_sift)) +
        (2 + δ_rc) * (1 / a_sift) * (V_full + ε_R) ≤ M_const := by
      have ha_pos : 0 < a_sift := by linarith
      have hδ1 : δ_rc ≤ 1 := min_le_left _ _
      have hδ2 : δ_rc ≤ a_sift * ε / (16 * (V_full + 1)) := min_le_right _ _
      have hεR2 : ε_R ≤ a_sift * ε / 40 := min_le_right _ _
      have hterm1 : (4 + δ_rc) * (1 / a_sift) * ε_R ≤ ε / 8 := by
        have h1 : (4 + δ_rc) * ε_R ≤ 5 * (a_sift * ε / 40) :=
          mul_le_mul (by linarith) hεR2 hε_R.le (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / a_sift)
        have hcan : 5 * (a_sift * ε / 40) * (1 / a_sift) = ε / 8 := by field_simp [ha_pos.ne']; ring
        linarith [show (4 + δ_rc) * (1 / a_sift) * ε_R = (4 + δ_rc) * ε_R * (1 / a_sift) by ring]
      have hterm2 : δ_rc * (1 / a_sift) * V_full ≤ ε / 16 := by
        have h1 : δ_rc * V_full ≤ (a_sift * ε / (16 * (V_full + 1))) * (V_full + 1) :=
          mul_le_mul hδ2 (by linarith) hVf_nn (by positivity)
        have hcan1 : (a_sift * ε / (16 * (V_full + 1))) * (V_full + 1) = a_sift * ε / 16 := by
          field_simp [show V_full + 1 ≠ 0 by linarith]
        have h2 := mul_le_mul_of_nonneg_right (h1.trans_eq hcan1) (by positivity : 0 ≤ 1 / a_sift)
        have hcan2 : (a_sift * ε / 16) * (1 / a_sift) = ε / 16 := by field_simp [ha_pos.ne']
        linarith [show δ_rc * (1 / a_sift) * V_full = (δ_rc * V_full) * (1 / a_sift) by ring]
      have hexp : 2 * ((V_pref + ε_R) * (1 / a_sift)) + (2 + δ_rc) * (1 / a_sift) * (V_full + ε_R) =
          2 * ((1 / a_sift) * V_full) + 2 * (V_pref * (1 / a_sift)) +
          (4 + δ_rc) * (1 / a_sift) * ε_R + δ_rc * (1 / a_sift) * V_full := by ring
      dsimp only [M_const]; linarith
    have hfac_nn : 0 ≤ (N : ℝ) / ((d : ℝ) * Real.log (dBar N d)) := by positivity
    calc _ ≤ (2 * ((V_pref + ε_R) * (1 / a_sift))) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) +
            ((2 + δ_rc) * (1 / a_sift) * (V_full + ε_R)) * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by
          linarith [hsplit, hn1_le, hge_le]
      _ = (2 * ((V_pref + ε_R) * (1 / a_sift)) + (2 + δ_rc) * (1 / a_sift) * (V_full + ε_R)) *
            ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) := by ring
      _ ≤ M_const * ((N : ℝ) / ((d : ℝ) * Real.log (dBar N d))) :=
          mul_le_mul_of_nonneg_right hcoef_le hfac_nn
  have hfinal := hBridge N hN_br hEven spec B loCut innerBand hProps_br hBrecip hMass
  refine hfinal.trans_eq ?_
  dsimp only [M_const]; ring


end Chen1978
