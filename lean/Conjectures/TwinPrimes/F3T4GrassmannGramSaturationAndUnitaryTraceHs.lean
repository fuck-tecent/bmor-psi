import Mathlib

open Finset Module

set_option maxHeartbeats 900000 in
theorem Conjectures.TwinPrimes.F3T4GrassmannGramSaturationAndUnitaryTraceHs : ((∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
   (E1 E2 : Submodule K V) (U : V →ₗ[K] V),
  Function.Injective U →
  Module.finrank K V < Module.finrank K E1 + Module.finrank K E2 →
  ∃ x : V, x ∈ E2 ∧ x ≠ 0 ∧ U x ∈ E1) ∧
(∀ (Beta : Type) [Fintype Beta] [DecidableEq Beta]
   (S1 S2 : Finset Beta) (d1 d2 : Beta → ℂ) (U : Beta → Beta → ℂ)
   (alpha1 alpha2 : ℝ) (w y : Beta → ℂ),
  0 < alpha1 → 0 < alpha2 →
  (∀ i ∈ S1, alpha1 ≤ ‖d1 i‖) →
  (∀ j ∈ S2, alpha2 ≤ ‖d2 j‖) →
  (∀ j : Beta, j ∉ S2 → w j = 0) →
  (∀ i : Beta, i ∉ S1 → y i = 0) →
  (∀ i : Beta, (Finset.univ : Finset Beta).sum (fun j => U i j * w j) = y i) →
  (Finset.univ : Finset Beta).sum (fun i => ‖y i‖ ^ 2) =
    (Finset.univ : Finset Beta).sum (fun j => ‖w j‖ ^ 2) →
  0 < (Finset.univ : Finset Beta).sum (fun i => ‖y i‖ ^ 2) →
  ∃ z : Beta → ℂ,
    0 < (Finset.univ : Finset Beta).sum (fun j => ‖z j‖ ^ 2) ∧
    (alpha1 * alpha2) ^ 2 * (Finset.univ : Finset Beta).sum (fun j => ‖z j‖ ^ 2) ≤
      (Finset.univ : Finset Beta).sum (fun i =>
        ‖star (d1 i) * (Finset.univ : Finset Beta).sum (fun j => U i j * (d2 j * z j))‖ ^ 2)) ∧
(∀ (Theta Beta : Type) [Fintype Beta]
   (T : Finset Theta) (S : Theta → Finset Beta) (d : Theta → Beta → ℂ)
   (s_min : ℕ) (alpha : ℝ),
  0 ≤ alpha → 0 < Fintype.card Beta →
  (∀ theta ∈ T, s_min ≤ (S theta).card) →
  (∀ theta ∈ T, ∀ b ∈ S theta, alpha ≤ ‖d theta b‖) →
  (T.card : ℝ) * ((s_min : ℝ) / (Fintype.card Beta : ℝ)) * alpha ≤
    (1 / (Fintype.card Beta : ℝ)) *
      T.sum (fun theta => (Finset.univ : Finset Beta).sum (fun b => ‖d theta b‖))) ∧
(∀ (Beta : Type) [Fintype Beta] [DecidableEq Beta] (U B : Beta → Beta → ℂ),
  (∀ k1 k2 : Beta,
    (Finset.univ : Finset Beta).sum (fun i => star (U i k1) * U i k2) =
      if k1 = k2 then 1 else 0) →
  (Finset.univ : Finset Beta).sum (fun i =>
    (Finset.univ : Finset Beta).sum (fun j =>
      ‖(Finset.univ : Finset Beta).sum (fun k => U i k * B k j)‖ ^ 2)) =
    (Finset.univ : Finset Beta).sum (fun k =>
      (Finset.univ : Finset Beta).sum (fun j => ‖B k j‖ ^ 2))) ∧
(∀ (Theta : Type) (T : Finset Theta)
   (tr4 : Theta → Theta → Theta → Theta → ℝ) (F : Theta → Theta → ℝ),
  (∀ a ∈ T, ∀ b ∈ T, 0 ≤ F a b) →
  (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, tr4 a b c d ≤ F a b * F c d) →
  T.sum (fun a => T.sum (fun b => T.sum (fun c => T.sum (fun d => tr4 a b c d)))) ≤
    (T.sum (fun a => T.sum (fun b => F a b))) ^ 2) ∧
((11 : ℕ) ^ 132 < 3 ^ 49 * 10 ^ 120 ∧ (2 : ℚ) / 11 < 11 / 60)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro K V _ _ _ _ E1 E2 U hu hd
    have he : Module.finrank K E2 = Module.finrank K (E2.map U) :=
      (E2.equivMapOfInjective U hu).finrank_eq
    have hr := Submodule.finrank_sup_add_finrank_inf_eq E1 (E2.map U)
    have hb := (E1 ⊔ E2.map U).finrank_le
    have hn : E1 ⊓ E2.map U ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hr
      omega
    obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨hx,hm⟩ := Submodule.mem_inf.mp hy
    obtain ⟨x,hx',rfl⟩ := Submodule.mem_map.mp hm
    exact ⟨x,hx',fun h => hy0 (by rw [h,map_zero]),hx⟩
  · intro B _ _ S1 S2 d1 d2 U a b w y ha hb h1 h2 hw hy hu he hp
    let z : B → ℂ := fun j => w j / d2 j
    have hz (j : B) : d2 j * z j = w j := by
      by_cases hj : j ∈ S2
      · have hn : d2 j ≠ 0 := norm_pos_iff.mp (hb.trans_le (h2 j hj))
        exact mul_div_cancel₀ _ hn
      · simp [z, hw j hj]
    have hpos : 0 < ∑ j, ‖z j‖ ^ 2 := by
      by_contra! hn
      have hzero : ∀ j : B, z j = 0 := by
        intro j
        have h : ‖z j‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (z j)])
      have hw0 : ∀ j, w j = 0 := fun j => by rw [← hz, hzero, mul_zero]
      rw [he] at hp
      simp [hw0] at hp
    refine ⟨z,hpos,?_⟩
    have hlow : b ^ 2 * (∑ j, ‖z j‖ ^ 2) ≤ ∑ j, ‖w j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ S2
      · rw [← mul_pow, ← hz j, norm_mul]
        gcongr
        exact h2 j hj
      · simp [z, hw j hj]
    simp only [hz, hu]
    rw [mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hlow (sq_nonneg _)).trans ?_
    rw [← he, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S1
    · rw [← mul_pow, norm_mul, norm_star]
      gcongr
      exact h1 i hi
    · simp [hy i hi]
  · intro T B _ s S d m a ha _ hm hd
    have h : (s.card : ℝ) * ((m : ℝ) * a) ≤ ∑ t ∈ s, ∑ j, ‖d t j‖ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht => ?_
      calc
        _ ≤ ((S t).card : ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hm t ht) ha
        _ = ∑ _j ∈ S t, a := by simp
        _ ≤ ∑ j ∈ S t, ‖d t j‖ := Finset.sum_le_sum (hd t ht)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
    convert mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1 / (Fintype.card B : ℝ)) using 1
    ring
  · intro B _ _ U A hu
    have hcol (j : B) : (∑ i, ‖∑ k, U i k * A k j‖ ^ 2) = ∑ k, ‖A k j‖ ^ 2 := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
        starRingEnd_apply]
      calc
        _ = ∑ i, ∑ k, ∑ l, (star (U i k) * U i l) * (star (A k j) * A l j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [star_mul]
          ring
        _ = ∑ k, ∑ l, (∑ i, star (U i k) * U i l) * (star (A k j) * A l j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
        _ = _ := by simp only [hu]; simp
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k j => ‖A k j‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ => hcol j
  · intro T s tr F _ h
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
      Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => (h a ha b hb c hc d hd).trans_eq (mul_comm _ _)
  · norm_num
