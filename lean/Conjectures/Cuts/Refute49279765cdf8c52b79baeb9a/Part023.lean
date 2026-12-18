import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part006
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part007
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part019
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part021
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part022

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open scoped BigOperators

export PrimeUniformity (harmonic_sum_pow_two_le)

theorem sum_cramerBadDensity_le_dyadic (θ : PlaneIndex) (hθ : LocallyAdmissible θ)
    (Q N : ℕ) (hQ : Q ≤ (2 : ℕ) ^ N) :
    (∑ p ∈ cramerPrimeSet Q, localBadDensity θ p) ≤ 6 * ((N : ℝ) + 1) := by
  have hsub : cramerPrimeSet Q ⊆ Finset.range ((2 : ℕ) ^ N + 1) := by
    intro p hp
    have hlt : p < Q + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ ∑ p ∈ cramerPrimeSet Q, (6 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum fun p hp => localBadDensity_le_six_div hθ (Finset.mem_filter.mp hp).2
    _ ≤ ∑ j ∈ Finset.range ((2 : ℕ) ^ N + 1), (6 : ℝ) / (j : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      positivity
    _ = 6 * (∑ j ∈ Finset.range ((2 : ℕ) ^ N + 1), (1 : ℝ) / (j : ℝ)) := by
      rw [Finset.mul_sum]
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_sum_pow_two_le N) (by norm_num)

end Jsp000881

end

section
namespace Jsp000881

open Filter
open scoped BigOperators

private theorem cramerPrimeSet_prime {Q p : ℕ} (hp : p ∈ cramerPrimeSet Q) : p.Prime := by
  unfold cramerPrimeSet at hp
  exact (Finset.mem_filter.mp hp).2

theorem cramerNormalization_pos (Q : ℕ) : 0 < cramerNormalization Q := by
  unfold cramerNormalization
  apply Finset.prod_pos
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (cramerPrimeSet_prime hp).pos
  have hp1 : (1 : ℝ) < p := by
    exact_mod_cast (show 1 < p from (by decide : 1 < 2).trans_le (cramerPrimeSet_prime hp).two_le)
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by simpa using hp1)))

export PrimeUniformity (cramerNormalization_le_cutoff)

private theorem normalized_product (Q : ℕ) (θ : PlaneIndex) :
    (cramerNormalization Q) ^ 6 * (∏ p ∈ cramerPrimeSet Q, (1 - localBadDensity θ p)) =
      ∏ p ∈ cramerPrimeSet Q, residueFactor θ p := by
  unfold cramerNormalization
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  letI : Fact p.Prime := ⟨cramerPrimeSet_prime hp⟩
  rw [residueFactor_eq_of_prime, localBadDensity_eq_one_sub_good, sub_sub_cancel, inv_pow]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem cramerMass_survival (Q : ℕ) (θ : PlaneIndex) (X : Finset (ℤ × ℤ)) :
    (∑ nm ∈ X, ∏ i : Fin 6, cramerWeight Q ((sextupleOn θ nm).coord i)) =
      (cramerNormalization Q) ^ 6 * survivingWeight (cramerPrimeSet Q) X
        (fun p nm => ∃ i : Fin 6, (p : ℤ) ∣ (sextupleOn θ nm).coord i) (fun _ => 1) := by
  classical
  unfold survivingWeight
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro nm _
  by_cases h : ∀ p ∈ cramerPrimeSet Q, ¬ ∃ i : Fin 6, (p : ℤ) ∣ (sextupleOn θ nm).coord i
  · rw [if_pos h, mul_one]
    have hw (i : Fin 6) : cramerWeight Q ((sextupleOn θ nm).coord i) = cramerNormalization Q :=
      if_pos (fun p hp hd => h p hp ⟨i, hd⟩)
    simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨p, hp, i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (if_neg (fun hgood => hgood p hp hi))

noncomputable def cramerBoxBudget (Q : ℕ) (θ : PlaneIndex) (a b : ℤ) (L : ℕ) : ℝ :=
  let A := (a : ℝ) * (b : ℝ)
  (cramerNormalization Q) ^ 6 *
    (A * (∑ J ∈ (cramerPrimeSet Q).powersetCard (L + 1), ∏ p ∈ J, localBadDensity θ p) +
      boxSieveError (cramerPrimeSet Q) a b L)

noncomputable def cramerTruncationBudget (Q : ℕ) (θ : PlaneIndex) (T : ℤ) (L : ℕ) : ℝ :=
  cramerBoxBudget Q θ (rectangleFirstLength T) (rectangleSecondLength T) L

theorem cramerMass_ge_box_area_sub_budget :
    ∃ d : ℝ, 0 < d ∧ ∀ (Q : ℕ) (θ : PlaneIndex) (s a t b : ℤ) (L : ℕ),
      Odd L → 0 ≤ a → 0 ≤ b → LocallyAdmissible θ →
      d * (a : ℝ) * (b : ℝ) - cramerBoxBudget Q θ a b L ≤
        ∑ nm ∈ (interval s a).product (interval t b),
          ∏ i : Fin 6, cramerWeight Q ((sextupleOn θ nm).coord i) := by
  obtain ⟨d, hd, hprod⟩ := uniform_residueFactor_product_lower_bound
  refine ⟨d, hd, ?_⟩
  intro Q θ s a t b L hL ha hb hθ
  let P := cramerPrimeSet Q
  let A := (a : ℝ) * (b : ℝ)
  let tail := ∑ J ∈ P.powersetCard (L + 1), ∏ p ∈ J, localBadDensity θ p
  let B := cramerNormalization Q ^ 6
  have hP : ∀ p ∈ P, p.Prime := fun _ => cramerPrimeSet_prime
  have hN : 0 < B := pow_pos (cramerNormalization_pos Q) _
  have hA : 0 ≤ A := mul_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb)
  have h₁ := rectangleSieveLowerBound θ P hP s a t b ha hb L hL
  have h₂ := independentTruncation_ge_product_sub_tail P (localBadDensity θ)
    (fun p hp => localBadDensity_bounds θ (hP p hp)) L hL
  have h₃ := mul_le_mul_of_nonneg_left h₂ hA
  have hS := hprod θ P hθ hP
  rw [← normalized_product Q θ] at hS
  have hS' := mul_le_mul_of_nonneg_right hS hA
  rw [cramerMass_survival]
  change d * (a : ℝ) * (b : ℝ) - B * (A * tail + boxSieveError P a b L) ≤ _
  have h₄ := mul_le_mul_of_nonneg_left h₁ hN.le
  have h₅ := mul_le_mul_of_nonneg_left h₃ hN.le
  linarith only [hS', h₄, h₅]

theorem cramerMass_ge_area_sub_budget :
    ∃ d : ℝ, 0 < d ∧ ∀ (Q : ℕ) (θ : PlaneIndex) (T : ℤ) (L : ℕ), Odd L →
      10000000000 ≤ T → LocallyAdmissible θ →
      d * (rectangleFirstLength T : ℝ) * (rectangleSecondLength T : ℝ) -
        cramerTruncationBudget Q θ T L ≤ mixedRectangleMass Q θ T 0 := by
  obtain ⟨d, hd, hmain⟩ := cramerMass_ge_box_area_sub_budget
  refine ⟨d, hd, ?_⟩
  intro Q θ T L hL hT hθ
  have hT₀ : 0 ≤ T := by omega
  have hTr : (0 : ℝ) ≤ T := by exact_mod_cast hT₀
  obtain ⟨ha, _, hb, _⟩ := rectangle_length_bounds hT
  have ha' : 0 ≤ rectangleFirstLength T := by exact_mod_cast ((div_nonneg hTr (by norm_num)).trans ha)
  have hb' : 0 ≤ rectangleSecondLength T := by exact_mod_cast ((div_nonneg hTr (by norm_num)).trans hb)
  simp only [mixedRectangleMass, latticeRectangle_eq_intervals hT₀, Nat.not_lt_zero, if_false]
  exact hmain Q θ (rectangleFirstStart T) _ rectangleSecondStart _ L hL ha' hb' hθ

theorem cramerBoxBudget_le {Q L : ℕ} (hQ : 1 ≤ Q) (θ : PlaneIndex) {a b T : ℤ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha' : a ≤ T) (hb' : b ≤ T) :
    cramerBoxBudget Q θ a b L ≤ (Q : ℝ) ^ 6 *
      ((T : ℝ) ^ 2 * ((∑ p ∈ cramerPrimeSet Q, localBadDensity θ p) ^ (L + 1) /
        ((L + 1).factorial : ℝ)) + 2 * (T : ℝ) * ((Q ^ L : ℕ) : ℝ) ^ 2 +
        ((Q ^ L : ℕ) : ℝ) ^ 3) := by
  let P := cramerPrimeSet Q
  let F := ((∑ p ∈ P, localBadDensity θ p) ^ (L + 1)) / ((L + 1).factorial : ℝ)
  let D : ℝ := (Q ^ L : ℕ)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ Q := by
    have hp' := Finset.mem_filter.mp hp
    exact ⟨hp'.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)⟩
  have hnonneg (p : ℕ) (hp : p ∈ P) : 0 ≤ localBadDensity θ p :=
    (localBadDensity_bounds θ (hP p hp).1).1
  have hT₀ : (0 : ℝ) ≤ T := by exact_mod_cast ha₀.trans ha'
  have haR : (a : ℝ) ≤ T := by exact_mod_cast ha'
  have hbR : (b : ℝ) ≤ T := by exact_mod_cast hb'
  have hb₀R : (0 : ℝ) ≤ b := by exact_mod_cast hb₀
  have hA : (a : ℝ) * (b : ℝ) ≤ (T : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul haR hbR hb₀R hT₀
  have hF : 0 ≤ F :=
    div_nonneg (pow_nonneg (Finset.sum_nonneg hnonneg) _) (Nat.cast_nonneg _)
  have htail := sum_powersetCard_prod_le_pow_div_factorial P (localBadDensity θ) hnonneg (L + 1)
  have hfirst := mul_le_mul hA htail
    (Finset.sum_nonneg fun J hJ => Finset.prod_nonneg fun p hp =>
      hnonneg p ((Finset.mem_powersetCard.mp hJ).1 hp)) (sq_nonneg (T : ℝ))
  have hbox := boxSieveError_le hQ hP ha₀ hb₀ (L := L)
  have hsum : (a : ℝ) + (b : ℝ) ≤ 2 * (T : ℝ) := by linarith only [haR, hbR]
  have hbox' : boxSieveError P a b L ≤ 2 * (T : ℝ) * D ^ 2 + D ^ 3 :=
    hbox.trans (add_le_add (mul_le_mul_of_nonneg_right hsum (sq_nonneg D)) le_rfl)
  have hN := pow_le_pow_left₀ (cramerNormalization_pos Q).le (cramerNormalization_le_cutoff hQ) 6
  have hE : 0 ≤ (T : ℝ) ^ 2 * F + (2 * (T : ℝ) * D ^ 2 + D ^ 3) := by
    have hD : 0 ≤ D := Nat.cast_nonneg _
    positivity
  unfold cramerBoxBudget
  calc
    _ ≤ (Q : ℝ) ^ 6 * ((T : ℝ) ^ 2 * F + (2 * (T : ℝ) * D ^ 2 + D ^ 3)) :=
      (mul_le_mul_of_nonneg_left (add_le_add hfirst hbox') (pow_nonneg (cramerNormalization_pos Q).le 6)).trans
        (mul_le_mul_of_nonneg_right hN hE)
    _ = _ := by dsimp [F, D, P]; rw [add_assoc]

theorem cramerTruncationBudget_le {Q L : ℕ} (hQ : 1 ≤ Q) (θ : PlaneIndex) {T : ℤ}
    (hT : 10000000000 ≤ T) :
    cramerTruncationBudget Q θ T L ≤ (Q : ℝ) ^ 6 *
      ((T : ℝ) ^ 2 * ((∑ p ∈ cramerPrimeSet Q, localBadDensity θ p) ^ (L + 1) /
        ((L + 1).factorial : ℝ)) + 2 * (T : ℝ) * ((Q ^ L : ℕ) : ℝ) ^ 2 +
        ((Q ^ L : ℕ) : ℝ) ^ 3) := by
  obtain ⟨ha, ha', hb, hb'⟩ := rectangle_length_bounds hT
  have hT₀ : (0 : ℝ) ≤ T := by exact_mod_cast (show 0 ≤ T by omega)
  exact cramerBoxBudget_le hQ θ
    (by exact_mod_cast (div_nonneg hT₀ (by norm_num)).trans ha)
    (by exact_mod_cast (div_nonneg hT₀ (by norm_num)).trans hb)
    (by exact_mod_cast ha') (by exact_mod_cast hb')

theorem uniformCramerMassLowerBound_of_small_budget
    (cutoff order : ℕ → ℕ)
    (hodd : ∀ᶠ k in atTop, Odd (order k))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex,
      ParameterBox θ ((k : ℤ) ^ 7) → LocallyAdmissible θ →
      cramerTruncationBudget (cutoff k) θ ((2 : ℤ) ^ k) (order k) ≤ ε * (4 : ℝ) ^ k) :
    UniformCramerMassLowerBound cutoff := by
  obtain ⟨d, hd, hmain⟩ := cramerMass_ge_area_sub_budget
  let c : ℝ := d / (15240 * 3149600000)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hodd, hsmall (c / 2) (by positivity), eventually_ge_atTop (34 : ℕ)] with k hodd hk hlarge
  intro θ hθ hlocal
  have hT : (10000000000 : ℤ) ≤ (2 : ℤ) ^ k :=
    (by norm_num : (10000000000 : ℤ) ≤ (2 : ℤ) ^ 34).trans
      (pow_right_mono₀ (by norm_num) hlarge)
  obtain ⟨ha, _, hb, _⟩ := rectangle_length_bounds hT
  have hT₀ : (0 : ℝ) ≤ ↑((2 : ℤ) ^ k) := by exact_mod_cast (show (0 : ℤ) ≤ 2 ^ k by positivity)
  have ha₀ := (div_nonneg hT₀ (by norm_num : (0 : ℝ) ≤ 15240)).trans ha
  have hprod := mul_le_mul ha hb (div_nonneg hT₀ (by norm_num : (0 : ℝ) ≤ 3149600000)) ha₀
  have harea : c * (4 : ℝ) ^ k ≤ d * (rectangleFirstLength ((2 : ℤ) ^ k) : ℝ) *
      (rectangleSecondLength ((2 : ℤ) ^ k) : ℝ) := by
    have hpow : ((↑((2 : ℤ) ^ k) : ℝ)) ^ 2 = (4 : ℝ) ^ k := by
      push_cast
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    calc
      _ = d * ((↑((2 : ℤ) ^ k) : ℝ) / 15240 * ((↑((2 : ℤ) ^ k) : ℝ) / 3149600000)) := by
        rw [← hpow]
        dsimp [c]
        ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hd.le
  linarith only [harea, hmain (cutoff k) θ ((2 : ℤ) ^ k) (order k) hodd hT hlocal, hk θ hθ hlocal]

end Jsp000881

end

section
namespace Jsp000881

open Filter Asymptotics
open scoped BigOperators Topology

export PrimeUniformity (cramerDyadicOrder cramerDyadicOrder_odd cramerDyadicHalfOrder cramerDyadicHalfOrder_ge)

theorem cramerBoxBudget_le_dyadic {Q N k : ℕ} (hQ₀ : 1 ≤ Q) (hQ : Q ≤ 2 ^ N)
    (hN : 4000 ≤ N) (hk : N ^ 4 ≤ k) (θ : PlaneIndex) (hθ : LocallyAdmissible θ)
    {a b : ℤ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha' : a ≤ (2 : ℤ) ^ k) (hb' : b ≤ (2 : ℤ) ^ k) :
    cramerBoxBudget Q θ a b (cramerDyadicOrder N) ≤
      4 * (1 / 2 : ℝ) ^ N * (4 : ℝ) ^ k := by
  let L := cramerDyadicOrder N
  let m := cramerDyadicHalfOrder N
  let T : ℝ := (2 : ℝ) ^ k
  let q : ℝ := Q
  let D := q ^ L
  let S := ∑ p ∈ cramerPrimeSet Q, localBadDensity θ p
  have hL : L + 1 = 2 * m := by
    have hm : 1 ≤ m := by simp [m, cramerDyadicHalfOrder]
    dsimp only [L, cramerDyadicOrder]
    change 2 * (m - 1) + 1 + 1 = 2 * m
    have he := Nat.sub_add_cancel hm
    nlinarith only [he]
  have hS : S ≤ 6 * ((N : ℝ) + 1) := sum_cramerBadDensity_le_dyadic θ hθ Q N hQ
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun p hp =>
    (localBadDensity_bounds θ (Finset.mem_filter.mp hp).2).1
  have hS₁ := pow_le_pow_left₀ hS₀ hS 2
  have hSm : 2 * S ^ 2 ≤ (m : ℝ) + 1 := by
    dsimp only [m, cramerDyadicHalfOrder]
    push_cast
    nlinarith only [hS₁]
  have htail : S ^ (L + 1) / ((L + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
    rw [hL]
    exact PrimeUniformity.even_factorial_tail_le hSm
  have hq₀ : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hQ₀
  have hq : q ≤ (2 : ℝ) ^ N := by dsimp only [q]; exact_mod_cast hQ
  have hq6 : q ^ 6 ≤ (2 : ℝ) ^ (6 * N) := by
    rw [mul_comm 6 N, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq 6
  have hD : D ≤ (2 : ℝ) ^ (N * L) := by
    dsimp only [D]
    rw [pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hq₀) hq L
  have hD₀ : (1 : ℝ) ≤ D := by
    exact one_le_pow₀ hq₀
  have hscalar : 0 ≤ S ^ (L + 1) / ((L + 1).factorial : ℝ) :=
    div_nonneg (pow_nonneg hS₀ _) (Nat.cast_nonneg _)
  have htail' : q ^ 6 * (S ^ (L + 1) / ((L + 1).factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ N := by
    have hlow : N + 6 * N ≤ m := by
      have he : N + 6 * N = 7 * N := by ring
      rw [he]
      exact cramerDyadicHalfOrder_ge N
    calc
      _ ≤ (2 : ℝ) ^ (6 * N) * (1 / 2 : ℝ) ^ m :=
        mul_le_mul hq6 htail hscalar (by positivity)
      _ ≤ (2 : ℝ) ^ (6 * N) * (1 / 2 : ℝ) ^ (N + 6 * N) :=
        mul_le_mul_of_nonneg_left (pow_right_anti₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hlow)
          (by positivity)
      _ = _ := by
        rw [pow_add, show (1 / 2 : ℝ) ^ (6 * N) = ((2 : ℝ) ^ (6 * N))⁻¹ by
          rw [div_pow, one_pow, one_div]]
        have hc : (2 : ℝ) ^ (6 * N) ≠ 0 := by positivity
        calc
          _ = ((2 : ℝ) ^ (6 * N) * ((2 : ℝ) ^ (6 * N))⁻¹) * (1 / 2 : ℝ) ^ N := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]
  have hD3 : q ^ 6 * D ^ 3 ≤ T * (1 / 2 : ℝ) ^ N := by
    have hExp : 6 * N + 3 * (N * L) + N ≤ k := PrimeUniformity.dyadic_exponent_bound hN hk
    have hExp' : 6 * N + 3 * (N * L) ≤ k - N := Nat.le_sub_of_add_le hExp
    have hNk : N ≤ k := (Nat.le_add_left _ _).trans hExp
    calc
      _ ≤ (2 : ℝ) ^ (6 * N) * ((2 : ℝ) ^ (N * L)) ^ 3 :=
        mul_le_mul hq6 (pow_le_pow_left₀ (by positivity) hD 3) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (6 * N + 3 * (N * L)) := by
        rw [pow_add, mul_comm 3 (N * L), pow_mul _ (N * L) 3]
      _ ≤ (2 : ℝ) ^ (k - N) := pow_right_mono₀ (by norm_num) hExp'
      _ = _ := PrimeUniformity.pow_two_times_half hNk
  have hD2 : q ^ 6 * D ^ 2 ≤ T * (1 / 2 : ℝ) ^ N :=
    (mul_le_mul_of_nonneg_left (pow_right_mono₀ hD₀ (by norm_num)) (by positivity)).trans hD3
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT2 : T ^ 2 = (4 : ℝ) ^ k := by
    dsimp [T]
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  refine (cramerBoxBudget_le hQ₀ θ ha₀ hb₀ ha' hb').trans ?_
  push_cast
  change q ^ 6 * (T ^ 2 * (S ^ (L + 1) / ((L + 1).factorial : ℝ)) + 2 * T * D ^ 2 + D ^ 3) ≤ _
  calc
    _ = T ^ 2 * (q ^ 6 * (S ^ (L + 1) / ((L + 1).factorial : ℝ))) +
        2 * T * (q ^ 6 * D ^ 2) + q ^ 6 * D ^ 3 := by ring
    _ ≤ T ^ 2 * (1 / 2 : ℝ) ^ N + 2 * T * (T * (1 / 2 : ℝ) ^ N) +
        T * (1 / 2 : ℝ) ^ N :=
      (add_le_add)
        (add_le_add (mul_le_mul_of_nonneg_left htail' (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hD2 (by positivity))) hD3
    _ ≤ 4 * (1 / 2 : ℝ) ^ N * (4 : ℝ) ^ k := by
      rw [← hT2]
      have hTT : T ≤ T ^ 2 := le_self_pow₀ hT1 (by decide)
      have hp := mul_le_mul_of_nonneg_right hTT (show (0 : ℝ) ≤ (1 / 2) ^ N by positivity)
      linarith only [hp]

theorem cramerTruncationBudget_le_dyadic {Q N k : ℕ} (hQ₀ : 1 ≤ Q) (hQ : Q ≤ 2 ^ N)
    (hN : 4000 ≤ N) (hk : N ^ 4 ≤ k) (θ : PlaneIndex) (hθ : LocallyAdmissible θ) :
    cramerTruncationBudget Q θ ((2 : ℤ) ^ k) (cramerDyadicOrder N) ≤
      4 * (1 / 2 : ℝ) ^ N * (4 : ℝ) ^ k := by
  have h34 : 34 ≤ k := calc
    34 ≤ N := (by decide : 34 ≤ 4000).trans hN
    _ ≤ N ^ 4 := le_self_pow₀ ((by decide : 1 ≤ 4000).trans hN) (by decide)
    _ ≤ k := hk
  have hT : (10000000000 : ℤ) ≤ (2 : ℤ) ^ k :=
    (by norm_num : (10000000000 : ℤ) ≤ (2 : ℤ) ^ 34).trans
      (pow_right_mono₀ (by norm_num) h34)
  obtain ⟨ha, ha', hb, hb'⟩ := rectangle_length_bounds hT
  have hTr : (0 : ℝ) ≤ ↑((2 : ℤ) ^ k) := by exact_mod_cast (show (0 : ℤ) ≤ 2 ^ k by positivity)
  exact cramerBoxBudget_le_dyadic hQ₀ hQ hN hk θ hθ
    (by exact_mod_cast (div_nonneg hTr (by norm_num)).trans ha)
    (by exact_mod_cast (div_nonneg hTr (by norm_num)).trans hb)
    (by exact_mod_cast ha') (by exact_mod_cast hb')

theorem uniformCramerMassLowerBound_of_dyadic_growth (cutoff N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop)
    (hgrowth : ∀ᶠ k in atTop, 1 ≤ cutoff k ∧ cutoff k ≤ 2 ^ N k ∧ N k ^ 4 ≤ k) :
    UniformCramerMassLowerBound cutoff := by
  apply uniformCramerMassLowerBound_of_small_budget cutoff (fun k => cramerDyadicOrder (N k))
  · filter_upwards [] with k
    exact cramerDyadicOrder_odd _
  · intro ε hε
    have ht : Tendsto (fun k => 4 * (1 / 2 : ℝ) ^ N k) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      simpa only [mul_zero, Function.comp_apply] using (hp.comp hN).const_mul 4
    filter_upwards [hgrowth, hN.eventually (eventually_ge_atTop (4000 : ℕ)),
      (tendsto_order.1 ht).2 ε hε] with k hk hlarge hsmall
    intro θ _ hθ
    exact (cramerTruncationBudget_le_dyadic hk.1 hk.2.1 hlarge hk.2.2 θ hθ).trans
      (mul_le_mul_of_nonneg_right hsmall.le (by positivity))

theorem not_linear_asymptotic_of_dyadic_replacement (cutoff N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop)
    (hgrowth : ∀ᶠ k in atTop, 1 ≤ cutoff k ∧ cutoff k ≤ 2 ^ N k ∧ N k ^ 4 ≤ k)
    (herror : UniformRectangleReplacementError cutoff) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_weighted_prime_rectangle
    (weightedPrimeRectangleLowerBound_of_model (uniformCramerMassLowerBound_of_dyadic_growth cutoff N hN hgrowth) herror)

end Jsp000881

end
