import Mathlib

set_option maxHeartbeats 4000000 in
noncomputable def rootDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ℝ → E := deriv f

set_option maxHeartbeats 4000000 in
@[simp] lemma rootDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : rootDeriv f = deriv f := rfl

-- Problem: Erdős Problem 710 (it asks for a value). Answer: f(n) ~ (√2 / e) n √(log n).
-- Credit: @marcusbuffett (solver of record on Left to Solve).
--
-- PORT OF A PUBLIC PROOF, not a new result. Source: github.com/Ghuffy1/erdos710-lean, proof commit
-- 7844854432654d58bfbf6f39c4fdac3da2d736ed. formalization and manuscript by Will Howe,
-- Grant Huffman, Jensen Kohlmeyer and Liam Kruer (with OpenAI Codex assistance), licensed under
-- the Apache License, Version 2.0. The same asymptotic was announced earlier by David Turturean
-- (erdosproblems.com forum, 23 September 2026); the problem is due to Erdős and Pomerance (1980).
-- The source vendors a slice of github.com/AlexKontorovich/PrimeNumberTheoremAnd at commit
-- c39a751132c88b6e8080b74c74023fd95b3d8be0 (modules PrimeNumberTheoremAnd.*), Copyright the
-- PrimeNumberTheoremAnd contributors, Apache-2.0; the proofs of second_fourier, limiting_cor_aux
-- and hh_integrable_aux are taken from that project at commit 55270df807213fc3584523d09e0311d7dc073ff5.
-- The NOTICE of the source also credits the Formal Conjectures Authors (Apache-2.0) for the copied
-- problem definitions.
-- Licensed under the Apache License, Version 2.0; you may not use this file except in compliance
-- with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 .
-- Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
-- Changes here: all modules concatenated into one file (each in its own section), comments removed,
-- namespace Erdos710 renamed to OMA.E710, adapted to 4.33.1 and the pinned Mathlib (compatibility
-- lemmas at the top, instance goals left by convert closed by rfl, a few tactic steps rewritten,
-- attributes other than simp removed, the backward.isDefEq.respectTransparency options dropped), and
-- the result stated in the OMA.answer form.
--
-- Port to the platform toolchain (4.36.0 + Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842):
-- the FormalConjectures ErdosProblems 710 module reference was replaced by Mathlib only; the
-- Formal Conjectures definitions are the verbatim-equivalent `OMA.E710.SourceStatement` definitions
-- already contained below; the trailing `OMA.answer`/`OMA.solution` (which referenced FC names) were
-- removed; and the final theorem `erdos_710_target` states the requested platform target.

set_option maxHeartbeats 4000000 in
@[simp] theorem OMA_norm_circle_coe (z : Circle) : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
-- module OMA.E710.Basic
section
namespace OMA.E710
set_option maxHeartbeats 4000000 in
def HasMatching (n h : ℕ) : Prop :=
  ∃ a : Fin n → ℕ, Function.Injective a ∧
    ∀ i, n < a i ∧ a i < n + h ∧ (i.val + 1) ∣ a i
set_option maxHeartbeats 4000000 in
def neighbors (n h : ℕ) (i : Fin n) : Finset ℕ :=
  (Finset.Ioo n (n + h)).filter (fun m => (i.val + 1) ∣ m)
set_option maxHeartbeats 4000000 in
def HallCondition (n h : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ (S.biUnion (neighbors n h)).card
set_option maxHeartbeats 4000000 in
theorem hall_iff_hasMatching (n h : ℕ) : HallCondition n h ↔ HasMatching n h := by
  classical
  rw [HallCondition, HasMatching]
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  simp only [neighbors, Finset.mem_filter, Finset.mem_Ioo, and_assoc]
set_option maxHeartbeats 4000000 in
theorem hasMatching_mono (n : ℕ) {h H : ℕ} (hh : h ≤ H)
    (hm : HasMatching n h) : HasMatching n H := by
  obtain ⟨a, ha, hb⟩ := hm
  refine ⟨a, ha, fun i => ?_⟩
  exact ⟨(hb i).1, lt_of_lt_of_le (hb i).2.1 (Nat.add_le_add_left hh n), (hb i).2.2⟩
set_option maxHeartbeats 4000000 in
theorem hasMatching_quadratic (n : ℕ) : HasMatching n (n * n + 1) := by
  refine ⟨fun i => (i.val + 1) * (n + 1), ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have h' : i.val + 1 = j.val + 1 := Nat.eq_of_mul_eq_mul_right (by omega) h
    omega
  · intro i
    have hi : 1 ≤ i.val + 1 := by omega
    have hn : i.val + 1 ≤ n := i.isLt
    have hlo := Nat.mul_le_mul_right (n + 1) hi
    have hhi := Nat.mul_le_mul_right (n + 1) hn
    refine ⟨?_, ?_, dvd_mul_right _ _⟩ <;> nlinarith
set_option maxHeartbeats 4000000 in
theorem matching_exists (n : ℕ) : ∃ h, HasMatching n h :=
  ⟨n * n + 1, hasMatching_quadratic n⟩
set_option maxHeartbeats 4000000 in
noncomputable def f (n : ℕ) : ℕ := by
  classical
  exact Nat.find (matching_exists n)
set_option maxHeartbeats 4000000 in
theorem f_spec (n : ℕ) : HasMatching n (f n) := by
  classical
  exact Nat.find_spec (matching_exists n)
set_option maxHeartbeats 4000000 in
theorem f_le {n h : ℕ} (hh : HasMatching n h) : f n ≤ h := by
  classical
  exact Nat.find_min' (matching_exists n) hh
set_option maxHeartbeats 4000000 in
def HasEndpointMatching (n M : ℕ) : Prop :=
  ∃ a : Fin n → ℕ, Function.Injective a ∧
    ∀ i, n < a i ∧ a i ≤ M ∧ (i.val + 1) ∣ a i
set_option maxHeartbeats 4000000 in
theorem endpoint_iff_length {n M : ℕ} (hnM : n ≤ M) :
    HasEndpointMatching n M ↔ HasMatching n (M - n + 1) := by
  constructor <;> rintro ⟨a, hinj, ha⟩ <;> refine ⟨a, hinj, fun i => ?_⟩
  · obtain ⟨hl, hu, hd⟩ := ha i
    exact ⟨hl, by omega, hd⟩
  · obtain ⟨hl, hu, hd⟩ := ha i
    exact ⟨hl, by omega, hd⟩
set_option maxHeartbeats 4000000 in
theorem f_le_of_endpoint {n M : ℕ} (hnM : n ≤ M)
    (hm : HasEndpointMatching n M) : f n ≤ M - n + 1 :=
  f_le ((endpoint_iff_length hnM).mp hm)
end OMA.E710
end

-- module OMA.E710.FiniteMatching
section
open scoped BigOperators
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem hall_of_fractional_weights {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] (t : I → Finset J) (w : I → J → ℝ)
    (hpos : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, 1 ≤ ∑ j ∈ t i, w i j)
    (hcol : ∀ j, ∑ i, w i j ≤ 1) :
    ∀ S : Finset I, S.card ≤ (S.biUnion t).card := by
  intro S
  have hrow' : ∀ i ∈ S, 1 ≤ ∑ j ∈ S.biUnion t, w i j := by
    intro i hi
    exact (hrow i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_biUnion_of_mem t hi) (fun j _ _ => hpos i j))
  have hcol' : ∀ j, ∑ i ∈ S, w i j ≤ 1 := by
    intro j
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun i _ _ => hpos i j)).trans (hcol j)
  have hc : (S.card : ℝ) ≤ ((S.biUnion t).card : ℝ) := by
    calc
      (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, ∑ j ∈ S.biUnion t, w i j := Finset.sum_le_sum hrow'
      _ = ∑ j ∈ S.biUnion t, ∑ i ∈ S, w i j := Finset.sum_comm
      _ ≤ ∑ j ∈ S.biUnion t, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hcol' j)
      _ = ((S.biUnion t).card : ℝ) := by simp
  exact_mod_cast hc
set_option maxHeartbeats 4000000 in
theorem hasMatching_of_fractional_weights (n h : ℕ) (w : Fin n → ℕ → ℝ)
    (hpos : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, 1 ≤ ∑ j ∈ neighbors n h i, w i j)
    (hcol : ∀ j, ∑ i, w i j ≤ 1) : HasMatching n h := by
  classical
  exact (hall_iff_hasMatching n h).mp
    (hall_of_fractional_weights (neighbors n h) w hpos hrow hcol)
set_option maxHeartbeats 4000000 in
theorem weighted_matching_sum_le {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] (T : Finset J) (a : I → J) (ha : Function.Injective a)
    (haT : ∀ i, a i ∈ T) (u : I → ℝ) (v : J → ℝ)
    (hv : ∀ j ∈ T, 0 ≤ v j) (hdom : ∀ i, u i ≤ v (a i)) :
    ∑ i, u i ≤ ∑ j ∈ T, v j := by
  calc
    ∑ i, u i ≤ ∑ i, v (a i) := Finset.sum_le_sum (fun i _ => hdom i)
    _ = ∑ j ∈ Finset.univ.image a, v j :=
      (Finset.sum_image (fun i _ j _ h => ha h)).symm
    _ ≤ ∑ j ∈ T, v j := Finset.sum_le_sum_of_subset_of_nonneg
      (by simpa only [Finset.image_subset_iff, Finset.mem_univ, forall_true_left] using haT)
      (fun j hj _ => hv j hj)
set_option maxHeartbeats 4000000 in
theorem no_matching_of_weighted_obstruction (n h : ℕ)
    (u : Fin n → ℝ) (v : ℕ → ℝ)
    (hv : ∀ j ∈ Finset.Ioo n (n + h), 0 ≤ v j)
    (hdom : ∀ i j, n < j → j < n + h → (i.val + 1) ∣ j → u i ≤ v j)
    (hgap : (∑ j ∈ Finset.Ioo n (n + h), v j) < ∑ i, u i) :
    ¬ HasMatching n h := by
  classical
  rintro ⟨a, ha, had⟩
  have hle := weighted_matching_sum_le (Finset.Ioo n (n + h)) a ha
    (fun i => Finset.mem_Ioo.mpr ⟨(had i).1, (had i).2.1⟩) u v hv
    (fun i => hdom i (a i) (had i).1 (had i).2.1 (had i).2.2)
  exact hgap.not_ge hle
set_option maxHeartbeats 4000000 in
theorem length_lt_f_of_no_matching {n h : ℕ} (hn : ¬ HasMatching n h) : h < f n := by
  by_contra hc
  exact hn (hasMatching_mono n (by omega) (f_spec n))
end OMA.E710
end

-- module OMA.E710.AsymptoticTarget
section
open Filter Asymptotics
open scoped Topology
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def sharpConstant : ℝ := Real.sqrt 2 / Real.exp 1
set_option maxHeartbeats 4000000 in
noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
set_option maxHeartbeats 4000000 in
def AsymptoticFormula : Prop :=
  (fun n : ℕ => (f n : ℝ)) ~[atTop] (fun n => sharpConstant * scale n)
set_option maxHeartbeats 4000000 in
def LowerEstimate : Prop :=
  ∀ c : ℝ, c < sharpConstant → ∀ᶠ n : ℕ in atTop, c * scale n ≤ (f n : ℝ)
set_option maxHeartbeats 4000000 in
def UpperEstimate : Prop :=
  ∀ c : ℝ, sharpConstant < c → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ c * scale n
set_option maxHeartbeats 4000000 in
theorem sharpConstant_pos : 0 < sharpConstant := by
  unfold sharpConstant
  positivity
set_option maxHeartbeats 4000000 in
theorem scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scale n := by
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold scale
  exact mul_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos hnr))
set_option maxHeartbeats 4000000 in
theorem eventually_scale_pos : ∀ᶠ n : ℕ in atTop, 0 < scale n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact scale_pos hn
set_option maxHeartbeats 4000000 in
theorem ratio_tendsto_of_estimates (hl : LowerEstimate) (hu : UpperEstimate) :
    Tendsto (fun n : ℕ => (f n : ℝ) / scale n) atTop (𝓝 sharpConstant) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hc : (a + sharpConstant) / 2 < sharpConstant := by linarith
    filter_upwards [hl _ hc, eventually_scale_pos] with n hn hs
    have hr := (le_div_iff₀ hs).2 hn
    linarith
  · intro a ha
    have hc : sharpConstant < (a + sharpConstant) / 2 := by linarith
    filter_upwards [hu _ hc, eventually_scale_pos] with n hn hs
    have hr := (div_le_iff₀ hs).2 hn
    linarith
set_option maxHeartbeats 4000000 in
theorem asymptoticFormula_of_estimates (hl : LowerEstimate) (hu : UpperEstimate) :
    AsymptoticFormula := by
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => (f n : ℝ) / (sharpConstant * scale n)) atTop (𝓝 1)
  have hr := (ratio_tendsto_of_estimates hl hu).div_const sharpConstant
  have hK : sharpConstant ≠ 0 := ne_of_gt sharpConstant_pos
  simpa only [Pi.div_apply, div_div, mul_comm, div_self hK] using hr
end OMA.E710
end

-- module OMA.E710.CanonicalBridge
section
namespace OMA.E710
namespace SourceStatement
set_option maxHeartbeats 4000000 in
def HasDivisibleDistinctTuple (n m L : ℕ) : Prop :=
  ∃ a : Fin n → ℕ, Function.Injective a ∧
    ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i
set_option maxHeartbeats 4000000 in
noncomputable def f (n : ℕ) : ℕ :=
  sInf {L : ℕ | HasDivisibleDistinctTuple n n L}
end SourceStatement
set_option maxHeartbeats 4000000 in
theorem minimum_eq_source (n : ℕ) : f n = SourceStatement.f n := by
  apply le_antisymm
  · apply f_le
    obtain ⟨h, hh⟩ := matching_exists n
    exact Nat.sInf_mem (s := {L : ℕ | SourceStatement.HasDivisibleDistinctTuple n n L}) ⟨h, hh⟩
  · exact Nat.sInf_le (f_spec n)
set_option maxHeartbeats 4000000 in
def SourceAsymptoticFormula : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (SourceStatement.f n : ℝ))
    (fun n => Real.sqrt 2 / Real.exp 1 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
set_option maxHeartbeats 4000000 in
theorem asymptotic_iff_source : AsymptoticFormula ↔ SourceAsymptoticFormula := by
  simp only [AsymptoticFormula, SourceAsymptoticFormula, ← minimum_eq_source,
    sharpConstant, scale, mul_assoc]
end OMA.E710
end

-- module OMA.E710.ScalarProfiles
section
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def cofactorProfile (x : ℝ) : ℝ := (1 - x) / (1 + x)
set_option maxHeartbeats 4000000 in
theorem cofactorProfile_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ cofactorProfile x := div_nonneg (sub_nonneg.mpr hx1) (by linarith)
set_option maxHeartbeats 4000000 in
theorem cofactorProfile_le_one {x : ℝ} (hx : 0 ≤ x) : cofactorProfile x ≤ 1 := by
  unfold cofactorProfile
  apply (div_le_iff₀ (by linarith : 0 < 1 + x)).mpr
  linarith
set_option maxHeartbeats 4000000 in
theorem cofactorProfile_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cofactorProfile b ≤ cofactorProfile a := by
  unfold cofactorProfile
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + b) (by linarith : 0 < 1 + a)).mpr
  nlinarith
set_option maxHeartbeats 4000000 in
theorem cofactorProfile_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cofactorProfile (a + b) ≤ cofactorProfile a * cofactorProfile b := by
  unfold cofactorProfile
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + (a + b))
    (by positivity : 0 < (1 + a) * (1 + b))).mpr
  nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]
set_option maxHeartbeats 4000000 in
theorem add_le_mul_of_two_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ b - 2 by linarith)]
set_option maxHeartbeats 4000000 in
theorem one_sub_mul_exp_le_one (d : ℝ) : (1 - d) * Real.exp d ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d))
    (Real.exp_nonneg d)
  simpa only [sub_eq_add_neg, ← Real.exp_add, neg_add_cancel, add_neg_cancel, Real.exp_zero, add_comm] using h
set_option maxHeartbeats 4000000 in
theorem scalar_envelope_parametric {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    1 - x ≤ (1 + z) * cofactorProfile
      (Real.sqrt ((z * Real.exp (1 - z)) * (x * Real.exp (x - 1)))) := by
  let d := (x - z) / 2
  have hxz : 0 ≤ x * z := mul_nonneg hx hz
  have hs : 0 ≤ Real.sqrt (x * z) := Real.sqrt_nonneg _
  have he : 0 ≤ Real.exp d := Real.exp_nonneg _
  have ha : 0 ≤ Real.sqrt (x * z) * Real.exp d := mul_nonneg hs he
  have hsq : (z * Real.exp (1 - z)) * (x * Real.exp (x - 1)) =
      (Real.sqrt (x * z) * Real.exp d) ^ 2 := by
    calc
      _ = (x * z) * (Real.exp (1 - z) * Real.exp (x - 1)) := by ring
      _ = (x * z) * Real.exp (x - z) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt hxz, pow_two, ← Real.exp_add]
        congr 2
        dsimp [d]
        ring
  have haeq : Real.sqrt ((z * Real.exp (1 - z)) * (x * Real.exp (x - 1))) =
      Real.sqrt (x * z) * Real.exp d := by
    rw [hsq, Real.sqrt_sq ha]
  have hcoeff : (2 + z - x) * Real.exp d ≤ 2 := by
    have h := one_sub_mul_exp_le_one d
    dsimp [d] at h ⊢
    nlinarith
  have hmid : (2 + z - x) * (Real.sqrt (x * z) * Real.exp d) ≤
      2 * Real.sqrt (x * z) := by
    nlinarith [mul_le_mul_of_nonneg_left hcoeff hs]
  have hamgm : 2 * Real.sqrt (x * z) ≤ x + z := by
    nlinarith [sq_nonneg (x - z), Real.sq_sqrt hxz]
  rw [haeq, cofactorProfile, ← mul_div_assoc]
  apply (le_div_iff₀ (by linarith : 0 < 1 + Real.sqrt (x * z) * Real.exp d)).mpr
  nlinarith
set_option maxHeartbeats 4000000 in
theorem envelope_pointwise_bound {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    x / ((1 + 2 * x) * v) ≤
      x / 2 + (max (Real.sqrt 2 - Real.sqrt v) 0) ^ 2 / (4 * v) := by
  have hd : 0 < (1 + 2 * x) * v := by positivity
  have hv_sq : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv.le
  have h2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases h : Real.sqrt 2 ≤ Real.sqrt v
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    have hv2 : 2 ≤ v := by
      nlinarith [Real.sqrt_nonneg v, Real.sqrt_nonneg 2]
    have hd2 : 2 ≤ (1 + 2 * x) * v := by
      nlinarith [mul_nonneg hx hv.le]
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ x / 2 by positivity) (sub_nonneg.mpr hd2)]
  · rw [max_eq_left (by linarith : 0 ≤ Real.sqrt 2 - Real.sqrt v)]
    apply (div_le_iff₀ hd).mpr
    have hsq : 0 ≤ ((2 * x + 1) * Real.sqrt v - Real.sqrt 2) ^ 2 := sq_nonneg _
    have hsx : (Real.sqrt 2) ^ 2 * x = 2 * x := by rw [h2_sq]
    have hvx : (Real.sqrt v) ^ 2 * x = v * x := by rw [hv_sq]
    have hvxx : (Real.sqrt v) ^ 2 * x ^ 2 = v * x ^ 2 := by rw [hv_sq]
    field_simp
    nlinarith
end OMA.E710
end

-- module OMA.E710.MultiplicativeWeights
section
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem list_sum_le_prod_of_two_le (l : List ℝ) (hl : ∀ a ∈ l, 2 ≤ a) :
    l.sum ≤ l.prod ∧ (l ≠ [] → 2 ≤ l.prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 2 ≤ a := hl a (by simp)
    have htail : ∀ b ∈ l, 2 ≤ b := fun b hb => hl b (by simp [hb])
    have hh := ih htail
    by_cases he : l = []
    · subst l
      simp only [List.sum_cons, List.sum_nil, add_zero, List.prod_cons,
        List.prod_nil, mul_one, ne_eq, List.cons_ne_self, not_false_eq_true, true_implies]
      exact ⟨le_rfl, ha⟩
    · have hp : 2 ≤ l.prod := hh.2 he
      constructor
      · simp only [List.sum_cons, List.prod_cons]
        calc
          a + l.sum ≤ a + l.prod := by linarith [hh.1]
          _ ≤ a * l.prod := add_le_mul_of_two_le ha hp
      · intro _
        simp only [List.prod_cons]
        nlinarith
set_option maxHeartbeats 4000000 in
theorem cofactorProfile_list (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) (hs : l.sum ≤ 1) :
    cofactorProfile l.sum ≤ (l.map cofactorProfile).prod := by
  induction l with
  | nil => simp [cofactorProfile]
  | cons a l ih =>
    have ha : 0 ≤ a := hl a (by simp)
    have htail : ∀ b ∈ l, 0 ≤ b := fun b hb => hl b (by simp [hb])
    have hsum : 0 ≤ l.sum := List.sum_nonneg htail
    have hs' : a + l.sum ≤ 1 := by simpa only [List.sum_cons] using hs
    have ha1 : a ≤ 1 := by linarith
    have htail1 : l.sum ≤ 1 := by linarith
    have hh := ih htail htail1
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    exact (cofactorProfile_mul ha hsum).trans
      (mul_le_mul_of_nonneg_left hh (cofactorProfile_nonneg ha ha1))
set_option maxHeartbeats 4000000 in
def largeFactors (n : ℕ) : List ℕ := n.primeFactorsList.filter (fun p => 3 < p)
set_option maxHeartbeats 4000000 in
noncomputable def factorWeight (y : ℝ) (p : ℕ) : ℝ :=
  max 0 (cofactorProfile (Real.sqrt ((p : ℝ) / y)))
set_option maxHeartbeats 4000000 in
noncomputable def rho (y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((largeFactors n).map (factorWeight y)).prod
set_option maxHeartbeats 4000000 in
theorem factorWeight_nonneg (y : ℝ) (p : ℕ) : 0 ≤ factorWeight y p := le_max_left _ _
set_option maxHeartbeats 4000000 in
theorem factorWeight_le_one (y : ℝ) (p : ℕ) : factorWeight y p ≤ 1 :=
  max_le (by norm_num) (cofactorProfile_le_one (Real.sqrt_nonneg _))
set_option maxHeartbeats 4000000 in
theorem rho_one (y : ℝ) : rho y 1 = 1 := by simp [rho, largeFactors]
set_option maxHeartbeats 4000000 in
theorem rho_two (y : ℝ) : rho y 2 = 1 := by simp [rho, largeFactors]
set_option maxHeartbeats 4000000 in
theorem rho_three (y : ℝ) : rho y 3 = 1 := by
  simp [rho, largeFactors, Nat.primeFactorsList_prime Nat.prime_three]
set_option maxHeartbeats 4000000 in
theorem rho_mul (y : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho y (a * b) = rho y a * rho y b := by
  have hp := ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => 3 < p)).map
    (factorWeight y)
  simpa [rho, ha, hb, mul_ne_zero ha hb, largeFactors, List.filter_append,
    List.map_append, List.prod_append] using hp.prod_eq
set_option maxHeartbeats 4000000 in
theorem rho_nonneg (y : ℝ) (n : ℕ) : 0 ≤ rho y n := by
  unfold rho
  split_ifs
  · exact le_rfl
  · apply List.prod_nonneg
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact factorWeight_nonneg y p
set_option maxHeartbeats 4000000 in
theorem rho_pow (y : ℝ) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    rho y (n ^ k) = (rho y n) ^ k := by
  induction k with
  | zero => simp [rho_one]
  | succ k ih => rw [pow_succ, rho_mul y (pow_ne_zero k hn) hn, ih, pow_succ]
set_option maxHeartbeats 4000000 in
theorem rho_two_pow_three_pow (y : ℝ) (a b : ℕ) :
    rho y (2 ^ a * 3 ^ b) = 1 := by
  rw [rho_mul y (pow_ne_zero a (by decide)) (pow_ne_zero b (by decide)),
    rho_pow y (by decide), rho_pow y (by decide), rho_two, rho_three]
  simp
set_option maxHeartbeats 4000000 in
theorem rho_small_prime_part (y : ℝ) (a b : ℕ) {r : ℕ} (hr : r ≠ 0) :
    rho y ((2 ^ a * 3 ^ b) * r) = rho y r := by
  rw [rho_mul y (mul_ne_zero (pow_ne_zero a (by decide)) (pow_ne_zero b (by decide))) hr,
    rho_two_pow_three_pow, one_mul]
set_option maxHeartbeats 4000000 in
theorem list_prod_sqrt (l : List ℕ) :
    (l.map (fun p : ℕ => Real.sqrt (p : ℝ))).prod = Real.sqrt (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih,
      Real.sqrt_mul (Nat.cast_nonneg a)]
set_option maxHeartbeats 4000000 in
theorem largeFactors_prod_le {n : ℕ} (hn : n ≠ 0) : (largeFactors n).prod ≤ n := by
  have h := (show List.Sublist (largeFactors n) n.primeFactorsList from List.filter_sublist).prod_le_prod
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).one_lt.le)
  simpa only [largeFactors, Nat.prod_primeFactorsList hn] using h
set_option maxHeartbeats 4000000 in
theorem list_sum_sqrt_div (l : List ℕ) (y : ℝ) :
    (l.map (fun p : ℕ => Real.sqrt ((p : ℝ) / y))).sum =
      (l.map (fun p : ℕ => Real.sqrt (p : ℝ))).sum / Real.sqrt y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Real.sqrt_div (Nat.cast_nonneg a), add_div]
set_option maxHeartbeats 4000000 in
theorem cofactor_domination {q : ℕ} (hq : q ≠ 0) {y : ℝ}
    (hy : 0 < y) (hqy : (q : ℝ) < y) :
    cofactorProfile (Real.sqrt ((q : ℝ) / y)) ≤ rho y q := by
  let l := largeFactors q
  have htwo : ∀ a ∈ l.map (fun p : ℕ => Real.sqrt (p : ℝ)), 2 ≤ a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hp' : p ∈ q.primeFactorsList ∧ 3 < p := by simpa [l, largeFactors] using hp
    apply Real.le_sqrt_of_sq_le
    have hp4 : 4 ≤ p := by omega
    exact_mod_cast hp4
  have hsum : (l.map (fun p : ℕ => Real.sqrt ((p : ℝ) / y))).sum ≤
      Real.sqrt ((q : ℝ) / y) := by
    rw [list_sum_sqrt_div]
    calc
      _ ≤ (l.map (fun p : ℕ => Real.sqrt (p : ℝ))).prod / Real.sqrt y :=
        div_le_div_of_nonneg_right (list_sum_le_prod_of_two_le _ htwo).1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (l.prod : ℝ) / Real.sqrt y := by rw [list_prod_sqrt]
      _ ≤ Real.sqrt (q : ℝ) / Real.sqrt y := div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast largeFactors_prod_le hq)) (Real.sqrt_nonneg _)
      _ = _ := (Real.sqrt_div (Nat.cast_nonneg q) y).symm
  have ht : Real.sqrt ((q : ℝ) / y) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by simpa using (div_le_one hy).mpr hqy.le)
  have hnonneg : ∀ a ∈ l.map (fun p : ℕ => Real.sqrt ((p : ℝ) / y)), 0 ≤ a := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact Real.sqrt_nonneg _
  have hprofile := cofactorProfile_list _ hnonneg (hsum.trans ht)
  have hmono := cofactorProfile_antitone (List.sum_nonneg hnonneg) hsum
  have heq : l.map (factorWeight y) =
      l.map (fun p : ℕ => cofactorProfile (Real.sqrt ((p : ℝ) / y))) := by
    apply List.map_congr_left
    intro p hp
    have hp' : p ∈ q.primeFactorsList ∧ 3 < p := by simpa [l, largeFactors] using hp
    have hpq : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_mem_primeFactorsList hp'.1
    have hroot : Real.sqrt ((p : ℝ) / y) ≤ 1 :=
      (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
        (by simpa using (div_le_one hy).mpr (hpq.trans hqy.le))
    exact max_eq_right (cofactorProfile_nonneg (Real.sqrt_nonneg _) hroot)
  have hh := hmono.trans hprofile
  simpa only [rho, ite_eq_right hq, List.map_map, Function.comp_def, ← heq] using hh
end OMA.E710
end

-- module OMA.E710.LowerWeights
section
open Set
namespace OMA.E710
set_option maxHeartbeats 4000000 in
noncomputable def leftParameterMap (x : ℝ) : ℝ := x * Real.exp (x - 1)
set_option maxHeartbeats 4000000 in
noncomputable def rightParameterMap (x : ℝ) : ℝ := x * Real.exp (1 - x)
set_option maxHeartbeats 4000000 in
theorem leftParameterMap_continuous : Continuous leftParameterMap :=
  continuous_id.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))
set_option maxHeartbeats 4000000 in
theorem rightParameterMap_continuous : Continuous rightParameterMap :=
  continuous_id.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))
set_option maxHeartbeats 4000000 in
theorem leftParameter_exists {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, leftParameterMap x = t := by
  apply intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    leftParameterMap_continuous.continuousOn
  simpa [leftParameterMap] using ht
set_option maxHeartbeats 4000000 in
theorem rightParameter_exists {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, rightParameterMap x = t := by
  apply intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    rightParameterMap_continuous.continuousOn
  simpa [rightParameterMap] using ht
set_option maxHeartbeats 4000000 in
noncomputable def leftParameter (t : ℝ) : ℝ :=
  if ht : t ∈ Icc (0 : ℝ) 1 then (leftParameter_exists ht).choose else 0
set_option maxHeartbeats 4000000 in
noncomputable def rightParameter (t : ℝ) : ℝ :=
  if ht : t ∈ Icc (0 : ℝ) 1 then (rightParameter_exists ht).choose else 0
set_option maxHeartbeats 4000000 in
theorem leftParameter_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    leftParameter t ∈ Icc (0 : ℝ) 1 ∧ leftParameterMap (leftParameter t) = t := by
  simpa only [leftParameter, dite_eq_left ht] using (leftParameter_exists ht).choose_spec
set_option maxHeartbeats 4000000 in
theorem rightParameter_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rightParameter t ∈ Icc (0 : ℝ) 1 ∧ rightParameterMap (rightParameter t) = t := by
  simpa only [rightParameter, dite_eq_left ht] using (rightParameter_exists ht).choose_spec
set_option maxHeartbeats 4000000 in
noncomputable def Phi (t : ℝ) : ℝ := 1 - leftParameter t
set_option maxHeartbeats 4000000 in
noncomputable def H (t : ℝ) : ℝ := 1 + rightParameter t
set_option maxHeartbeats 4000000 in
theorem Phi_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Phi t ∧ Phi t ≤ 1 := by
  have hh := (leftParameter_spec ht).1
  unfold Phi
  constructor <;> linarith [hh.1, hh.2]
set_option maxHeartbeats 4000000 in
theorem H_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ H t ∧ H t ≤ 2 := by
  have hh := (rightParameter_spec ht).1
  unfold H
  constructor <;> linarith [hh.1, hh.2]
set_option maxHeartbeats 4000000 in
theorem scalar_envelope {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Phi t ≤ H r * cofactorProfile (Real.sqrt (r * t)) := by
  have hx := leftParameter_spec ht
  have hz := rightParameter_spec hr
  have hh := scalar_envelope_parametric hx.1.1 hz.1.1
  change 1 - leftParameter t ≤ (1 + rightParameter r) *
    cofactorProfile (Real.sqrt (r * t))
  change 1 - leftParameter t ≤ (1 + rightParameter r) *
    cofactorProfile (Real.sqrt
      (rightParameterMap (rightParameter r) * leftParameterMap (leftParameter t))) at hh
  simpa only [hx.2, hz.2] using hh
set_option maxHeartbeats 4000000 in
noncomputable def lowerSourceWeight (y : ℝ) (T i : ℕ) : ℝ :=
  if (T : ℝ) / y < (i : ℝ) then rho y i * Phi ((T : ℝ) / (y * (i : ℝ))) else 0
set_option maxHeartbeats 4000000 in
noncomputable def lowerTargetWeight (y : ℝ) (T m : ℕ) : ℝ :=
  rho y m * H ((m : ℝ) / (T : ℝ))
set_option maxHeartbeats 4000000 in
theorem lowerTargetWeight_nonneg {y : ℝ} {T m : ℕ} (hm : 0 < m) (hmT : m ≤ T) :
    0 ≤ lowerTargetWeight y T m := by
  have hT : (0 : ℝ) < T := by exact_mod_cast lt_of_lt_of_le hm hmT
  have hr : (m : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hT.le, (div_le_one hT).mpr (by exact_mod_cast hmT)⟩
  exact mul_nonneg (rho_nonneg y m) (by linarith [(H_bounds hr).1])
set_option maxHeartbeats 4000000 in
theorem lower_edge_domination {y : ℝ} (hy : 0 < y) {T i m : ℕ}
    (hi : 0 < i) (hm : 0 < m) (hmT : m ≤ T) (hdvd : i ∣ m) :
    lowerSourceWeight y T i ≤ lowerTargetWeight y T m := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hT : (0 : ℝ) < T := by exact_mod_cast lt_of_lt_of_le hm hmT
  have hmTR : (m : ℝ) ≤ T := by exact_mod_cast hmT
  unfold lowerSourceWeight
  split_ifs with hcut
  · obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq; omega
    have hqR : (q : ℝ) < y := by
      have heq : (m : ℝ) = (i : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hTi : (T : ℝ) < (i : ℝ) * y := (div_lt_iff₀ hy).mp hcut
      by_contra hc
      have hqq := mul_le_mul_of_nonneg_left (le_of_not_gt hc) hiR.le
      linarith
    have ht : (T : ℝ) / (y * (i : ℝ)) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · apply (div_le_one (mul_pos hy hiR)).mpr
        have hh := (div_lt_iff₀ hy).mp hcut
        nlinarith
    have hr : (m : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hmR.le hT.le, (div_le_one hT).mpr hmTR⟩
    have hrt : ((m : ℝ) / T) * ((T : ℝ) / (y * (i : ℝ))) = (q : ℝ) / y := by
      have heq : (m : ℝ) = (i : ℝ) * (q : ℝ) := by exact_mod_cast hq
      rw [heq]
      field_simp [ne_of_gt hT, ne_of_gt hiR, ne_of_gt hy]
    have he := scalar_envelope hr ht
    rw [hrt] at he
    have hc := cofactor_domination hq0 hy hqR
    have hH : 0 ≤ H ((m : ℝ) / T) := by linarith [(H_bounds hr).1]
    have hh := he.trans (mul_le_mul_of_nonneg_left hc hH)
    have hfinal := mul_le_mul_of_nonneg_left hh (rho_nonneg y i)
    simpa only [lowerTargetWeight, hq, rho_mul y (Nat.ne_of_gt hi) hq0,
      mul_assoc, mul_comm, mul_left_comm] using hfinal
  · exact lowerTargetWeight_nonneg hm hmT
set_option maxHeartbeats 4000000 in
theorem f_gt_of_lower_weight_gap (n h : ℕ) {y : ℝ} (hy : 0 < y)
    (hgap : (∑ m ∈ Finset.Ioo n (n + h), lowerTargetWeight y (n + h - 1) m) <
      ∑ i : Fin n, lowerSourceWeight y (n + h - 1) (i.val + 1)) :
    h < f n := by
  apply length_lt_f_of_no_matching
  apply no_matching_of_weighted_obstruction n h
    (fun i => lowerSourceWeight y (n + h - 1) (i.val + 1))
    (lowerTargetWeight y (n + h - 1))
  · intro m hm
    have hh := Finset.mem_Ioo.mp hm
    exact lowerTargetWeight_nonneg (by omega) (by omega)
  · intro i m hlo hhi hd
    exact lower_edge_domination hy (by omega) (by omega) (by omega) hd
  · exact hgap
end OMA.E710
end

-- module OMA.E710.ProfileRegularity
section
open Set
namespace OMA.E710
set_option maxHeartbeats 4000000 in
theorem leftParameterMap_deriv (x : ℝ) :
    HasDerivAt leftParameterMap ((1 + x) * Real.exp (x - 1)) x := by
  convert (hasDerivAt_id x).mul (((hasDerivAt_id x).sub_const 1).exp) using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · funext t
    simp only [leftParameterMap, Pi.mul_apply, id_eq]
  · dsimp
    ring
set_option maxHeartbeats 4000000 in
theorem rightParameterMap_deriv (x : ℝ) :
    HasDerivAt rightParameterMap ((1 - x) * Real.exp (1 - x)) x := by
  convert (hasDerivAt_id x).mul (((hasDerivAt_id x).const_sub 1).exp) using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · funext t
    simp only [rightParameterMap, Pi.mul_apply, id_eq]
  · dsimp
    ring
set_option maxHeartbeats 4000000 in
theorem leftParameterMap_strictMono : StrictMonoOn leftParameterMap (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) leftParameterMap_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(leftParameterMap_deriv x).deriv]
  exact mul_pos (by linarith [hx.1]) (Real.exp_pos _)
set_option maxHeartbeats 4000000 in
theorem rightParameterMap_strictMono : StrictMonoOn rightParameterMap (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) rightParameterMap_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(rightParameterMap_deriv x).deriv]
  exact mul_pos (by linarith [hx.2]) (Real.exp_pos _)
set_option maxHeartbeats 4000000 in
private theorem map_Icc {f : ℝ → ℝ} (hf : StrictMonoOn f (Icc (0 : ℝ) 1))
    (h0 : f 0 = 0) (h1 : f 1 = 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    f x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← h0]
    exact hf.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
  · rw [← h1]
    exact hf.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
private noncomputable def inverseOrderIso (f g : ℝ → ℝ)
    (hf : StrictMonoOn f (Icc (0 : ℝ) 1)) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1 ∧ f (g t) = t) :
    Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1 where
  toFun x := ⟨f x, map_Icc hf h0 h1 x.property⟩
  invFun t := ⟨g t, (hg t t.property).1⟩
  left_inv x := by
    apply Subtype.ext
    exact hf.injOn (hg (f x) (map_Icc hf h0 h1 x.property)).1 x.property
      (hg (f x) (map_Icc hf h0 h1 x.property)).2
  right_inv t := Subtype.ext (hg t t.property).2
  map_rel_iff' := by
    intro x y
    exact hf.le_iff_le x.property y.property
set_option maxHeartbeats 4000000 in
private theorem inverse_continuousOn (f g : ℝ → ℝ)
    (hf : StrictMonoOn f (Icc (0 : ℝ) 1)) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1 ∧ f (g t) = t) :
    ContinuousOn g (Icc (0 : ℝ) 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_subtype_val.comp (inverseOrderIso f g hf h0 h1 hg).symm.continuous
set_option maxHeartbeats 4000000 in
theorem leftParameter_continuousOn : ContinuousOn leftParameter (Icc (0 : ℝ) 1) :=
  inverse_continuousOn leftParameterMap leftParameter leftParameterMap_strictMono
    (by simp [leftParameterMap]) (by simp [leftParameterMap]) (fun _ ht => leftParameter_spec ht)
set_option maxHeartbeats 4000000 in
theorem rightParameter_continuousOn : ContinuousOn rightParameter (Icc (0 : ℝ) 1) :=
  inverse_continuousOn rightParameterMap rightParameter rightParameterMap_strictMono
    (by simp [rightParameterMap]) (by simp [rightParameterMap]) (fun _ ht => rightParameter_spec ht)
set_option maxHeartbeats 4000000 in
theorem Phi_continuousOn : ContinuousOn Phi (Icc (0 : ℝ) 1) :=
  continuousOn_const.sub leftParameter_continuousOn
set_option maxHeartbeats 4000000 in
theorem H_continuousOn : ContinuousOn H (Icc (0 : ℝ) 1) :=
  continuousOn_const.add rightParameter_continuousOn
end OMA.E710
end

-- module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Basic
section
open Filter Real
set_option maxHeartbeats 4000000 in
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end

-- module PrimeNumberTheoremAnd.Mathlib.Analysis.Asymptotics.Asymptotics
section
open Filter Topology
namespace Asymptotics
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']
set_option maxHeartbeats 4000000 in
theorem Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf
set_option maxHeartbeats 4000000 in
theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop
end Asymptotics
end

-- module PrimeNumberTheoremAnd.Sobolev
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
set_option maxHeartbeats 4000000 in
structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun
set_option maxHeartbeats 4000000 in
theorem CS.ext {f g : CS n E} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl
set_option maxHeartbeats 4000000 in
structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1
set_option maxHeartbeats 4000000 in
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)
set_option maxHeartbeats 4000000 in
abbrev W21 := W1 2 ℂ
section lemmas
set_option maxHeartbeats 4000000 in
noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)
set_option maxHeartbeats 4000000 in
lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const
omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)
end lemmas
namespace CS
variable {f : CS n E} {R x v : ℝ}
set_option maxHeartbeats 4000000 in
instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun
set_option maxHeartbeats 4000000 in
instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩
set_option maxHeartbeats 4000000 in
def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2
set_option maxHeartbeats 4000000 in
instance : Neg (CS n E) where neg := neg
set_option maxHeartbeats 4000000 in
@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl
def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩
set_option maxHeartbeats 4000000 in
instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul
set_option maxHeartbeats 4000000 in
@[simp] lemma smul_apply : (R • f) x = R • f x := rfl
lemma continuous (f : CS n E) : Continuous f := f.h1.continuous
set_option maxHeartbeats 4000000 in
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := rootDeriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv
set_option maxHeartbeats 4000000 in
lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
set_option maxHeartbeats 4000000 in
lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply CS.ext ; funext x ; exact (f.hasDerivAt x |>.const_smul R).deriv
set_option maxHeartbeats 4000000 in
noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)
set_option maxHeartbeats 4000000 in
lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply CS.ext ; funext v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv
set_option maxHeartbeats 4000000 in
lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]
set_option maxHeartbeats 4000000 in
lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • rootDeriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl
set_option maxHeartbeats 4000000 in
lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]
set_option maxHeartbeats 4000000 in
lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩
end CS
namespace trunc
set_option maxHeartbeats 4000000 in
instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun
set_option maxHeartbeats 4000000 in
instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS
set_option maxHeartbeats 4000000 in
lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)
set_option maxHeartbeats 4000000 in
lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x
set_option maxHeartbeats 4000000 in
lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))
set_option maxHeartbeats 4000000 in
@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds
end trunc
namespace W1
set_option maxHeartbeats 4000000 in
instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun
set_option maxHeartbeats 4000000 in
lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous
set_option maxHeartbeats 4000000 in
lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)
set_option maxHeartbeats 4000000 in
lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]
set_option maxHeartbeats 4000000 in
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := rootDeriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
set_option maxHeartbeats 4000000 in
lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt
set_option maxHeartbeats 4000000 in
def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)
set_option maxHeartbeats 4000000 in
instance : Sub (W1 n E) where sub := sub
set_option maxHeartbeats 4000000 in
lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)
set_option maxHeartbeats 4000000 in
noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz
end W1
namespace W21
variable {f : W21}
set_option maxHeartbeats 4000000 in
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)
set_option maxHeartbeats 4000000 in
lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f := add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))
set_option maxHeartbeats 4000000 in
noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun
set_option maxHeartbeats 4000000 in
noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz
set_option maxHeartbeats 4000000 in
def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
set_option maxHeartbeats 4000000 in
instance : Coe (CS 2 ℂ) W21 where coe := ofCS2
set_option maxHeartbeats 4000000 in
instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩
set_option maxHeartbeats 4000000 in
instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f
set_option maxHeartbeats 4000000 in
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two
set_option maxHeartbeats 4000000 in
lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two
set_option maxHeartbeats 4000000 in
lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl
end W21
set_option maxHeartbeats 4000000 in
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4
  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]
    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end

-- module PrimeNumberTheoremAnd.Fourier
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators
local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
section lemmas
set_option maxHeartbeats 4000000 in
@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp)
set_option maxHeartbeats 4000000 in
@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]
set_option maxHeartbeats 4000000 in
noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩
set_option maxHeartbeats 4000000 in
@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl
theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert! (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : ContinuousENorm ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  change _ = ((-u : ℝ) : ℂ) * _
  simp ; ring
set_option maxHeartbeats 4000000 in
@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]
set_option maxHeartbeats 4000000 in
@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x
set_option maxHeartbeats 4000000 in
@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x
set_option maxHeartbeats 4000000 in
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u
end lemmas
set_option maxHeartbeats 4000000 in
theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp
set_option maxHeartbeats 4000000 in
@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv
end

-- module PrimeNumberTheoremAnd.Mathlib.Algebra.Notation.Support
section
namespace Function
variable {α : Type*} [Zero α]
end Function
end

-- module PrimeNumberTheoremAnd.SmoothExistence
section
open MeasureTheory Set Real
open scoped ContDiff
set_option maxHeartbeats 4000000 in
lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]
end

-- module PrimeNumberTheoremAnd.Wiener
