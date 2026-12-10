import Mathlib

open scoped BigOperators
open Filter Topology

namespace Conjectures.Goldbach.Estermann1931Mirsky1949Aux
noncomputable section

/-! ### Section 1: Elementary arithmetic, telescoping bounds, and Euler products -/

lemma prod_le_one_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 := h0 x (Finset.mem_insert_self x t)
    have hx1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith only [hx0, hx1, ht0, ht1]

lemma divisors_card_le_two_sqrt (h : ℕ) (hh : 1 ≤ h) :
    (h.divisors.card : ℝ) ≤ 2 * Real.sqrt (h : ℝ) := by
  let s := Nat.sqrt h
  let A := h.divisors.filter (fun d => d ≤ s)
  let B := h.divisors.filter (fun d => s < d)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (Finset.mem_filter.mp hd1).2
    have h2 := (Finset.mem_filter.mp hd2).2
    omega
  have hunion : A ∪ B = h.divisors := by
    ext d
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      by_cases hds : d ≤ s
      · exact Or.inl ⟨hd, hds⟩
      · exact Or.inr ⟨hd, by omega⟩
  have hA : A.card ≤ s := by
    have hsub : A ⊆ Finset.Icc 1 s := by
      intro d hd
      obtain ⟨hdiv, hds⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hds⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hB : B.card ≤ s := by
    have himg : B.image (fun d => h / d) ⊆ Finset.Icc 1 s := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hdiv, hds⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ h := Nat.dvd_of_mem_divisors hdiv
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdiv
      have hqpos : 1 ≤ h / d := Nat.div_pos (Nat.le_of_dvd hh hdvd) hdpos
      have hqs : h / d ≤ s := by
        by_contra hgt
        push Not at hgt
        have h1 : (s + 1) * (s + 1) ≤ d * (h / d) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hdvd] at h1
        have h2 : h < (s + 1) * (s + 1) := Nat.lt_succ_sqrt h
        omega
      exact Finset.mem_Icc.mpr ⟨hqpos, hqs⟩
    have hinj : Set.InjOn (fun d => h / d) (↑B) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have hdiv₁ := (Finset.mem_filter.mp hd₁).1
      have hdiv₂ := (Finset.mem_filter.mp hd₂).1
      have h1 : d₁ * (h / d₁) = h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv₁)
      have h2 : d₂ * (h / d₂) = h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv₂)
      have hqpos : 0 < h / d₁ :=
        Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hdiv₁))
          (Nat.pos_of_mem_divisors hdiv₁)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (heq ▸ hqpos) (h1.trans h2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (by simp)
  have hcard : h.divisors.card ≤ 2 * s := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]; omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (h : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg h)]
    have : s * s ≤ h := Nat.sqrt_le h
    rw [sq]
    exact_mod_cast this
  have hcardR : (h.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
  linarith

lemma harmonic_le_one_add_log (D : ℕ) (hD : 1 ≤ D) :
    ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (D : ℝ) := by
  induction D with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm10 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm10.ne' hm0.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hm0 hm10)
        rw [Real.log_div hm0.ne' hm10.ne'] at h
        have hr : (1 : ℝ) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hl : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
            -(Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by ring
        rw [Real.log_div hm10.ne' hm0.ne']
        linarith only [h, hr, hl]
      linarith only [ih hm1, hstep]

lemma sum_divisors_card_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
  have hbij : ∑ d ∈ Finset.Icc 1 D, d.divisors.card = ∑ k ∈ Finset.Icc 1 D, D / k := by
    have h1 : ∑ d ∈ Finset.Icc 1 D, d.divisors.card =
        ∑ d ∈ Finset.Icc 1 D, ∑ _k ∈ d.divisors, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun d _ => by simp
    have h2 : ∑ k ∈ Finset.Icc 1 D, D / k =
        ∑ k ∈ Finset.Icc 1 D, ∑ _m ∈ Finset.Icc 1 (D / k), (1 : ℕ) := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [h1, h2]
    calc ∑ d ∈ Finset.Icc 1 D, ∑ _k ∈ d.divisors, (1 : ℕ)
        = ∑ p ∈ (Finset.Icc 1 D).sigma (fun d => d.divisors), (1 : ℕ) :=
          (Finset.sum_sigma (Finset.Icc 1 D) (fun d => d.divisors) (fun _ => 1)).symm
      _ = ∑ p ∈ (Finset.Icc 1 D).sigma (fun k => Finset.Icc 1 (D / k)), (1 : ℕ) := by
          refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨d, k⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
            obtain ⟨⟨hd1, hdD⟩, ⟨hdvd, _⟩⟩ := hp
            have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd hd1
            have hkD : k ≤ D := (Nat.le_of_dvd hd1 hdvd).trans hdD
            have hm1 : 1 ≤ d / k := Nat.div_pos (Nat.le_of_dvd hd1 hdvd) hk1
            have hmD : d / k ≤ D / k := Nat.div_le_div_right hdD
            exact ⟨⟨hk1, hkD⟩, ⟨hm1, hmD⟩⟩
          · rintro ⟨k, m⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
            obtain ⟨⟨hk1, hkD⟩, ⟨hm1, hmD⟩⟩ := hp
            have hkmD : k * m ≤ D := by
              have := (Nat.le_div_iff_mul_le hk1).mp hmD; rwa [mul_comm] at this
            exact ⟨⟨Nat.mul_pos hk1 hm1, hkmD⟩, dvd_mul_right k m, (Nat.mul_pos hk1 hm1).ne'⟩
          · rintro ⟨d, k⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
            ext
            · exact Nat.mul_div_cancel' hp.2.1
            · rfl
          · rintro ⟨k, m⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
            ext
            · rfl
            · simp [Nat.mul_div_cancel_left m hp.1.1]
          · intro _ _; rfl
      _ = ∑ k ∈ Finset.Icc 1 D, ∑ _m ∈ Finset.Icc 1 (D / k), (1 : ℕ) :=
          Finset.sum_sigma _ _ (fun _ => 1)
  have hcast : ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) = ∑ k ∈ Finset.Icc 1 D, ((D / k : ℕ) : ℝ) := by
    exact_mod_cast hbij
  rw [hcast]
  calc ∑ k ∈ Finset.Icc 1 D, ((D / k : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 D, (D : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le
    _ = (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D hD) (Nat.cast_nonneg D)

lemma sum_inv_sq_tail (D M : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Ioc D M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
  by_cases hDM : M ≤ D
  · have hemp : Finset.Ioc D M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hDM
    have hstep (d : ℕ) (hd : d ∈ Finset.Ioc D M) :
        (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd10 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have heq : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
        field_simp; rw [hcast]; ring
      rw [heq]
      apply one_div_le_one_div_of_le (by positivity)
      rw [hcast, sq]
      nlinarith only [hd0]
    have htele : ∀ n : ℕ, D ≤ n →
        ∑ d ∈ Finset.Ioc D n, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
          1 / (D : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < D
        · have hkD : k + 1 = D := by omega
          rw [hkD, Finset.Ioc_self, Finset.sum_empty, sub_self]
        · have hDk : D ≤ k := by omega
          have hsplit : Finset.Ioc D (k + 1) = insert (k + 1) (Finset.Ioc D k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Ioc D k := by simp
          rw [hsplit, Finset.sum_insert hnot, ih hDk, Nat.add_sub_cancel]
          ring
    calc ∑ d ∈ Finset.Ioc D M, (1 : ℝ) / ((d : ℝ) ^ 2)
        ≤ ∑ d ∈ Finset.Ioc D M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := Finset.sum_le_sum hstep
      _ = 1 / (D : ℝ) - 1 / (M : ℝ) := htele M hDM.le
      _ ≤ 1 / (D : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith

lemma sum_inv_mul_sqrt_tail (D M : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Ioc D M, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ 2 / Real.sqrt (D : ℝ) := by
  by_cases hDM : M ≤ D
  · have hemp : Finset.Ioc D M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hDM
    have hstep (d : ℕ) (hd : d ∈ Finset.Ioc D M) :
        (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by
      have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd10 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hs0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
      have hs10 : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd10
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hdiff_sq : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : Real.sqrt (d : ℝ) ^ 2 - Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hd0.le, Real.sq_sqrt hd10.le, hcast]; ring
        linarith [h1]
      have hs_le : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
      have hdiff_ge : 1 / (2 * Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hsum_le : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by linarith
        have hdn : 0 ≤ Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ) := sub_nonneg.mpr hs_le
        nlinarith only [hdiff_sq, hsum_le, hdn]
      have hr : 2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) =
          2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
        field_simp
      rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : 1 ≤ 2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) * Real.sqrt (d : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hdiff_ge (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (d : ℝ))
        have hl : 1 / (2 * Real.sqrt (d : ℝ)) * (2 * Real.sqrt (d : ℝ)) = 1 := by field_simp
        linarith only [hmul, hl]
      have hmul2 : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have h1 : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
          mul_le_mul_of_nonneg_right hs_le hs0.le
        rwa [Real.mul_self_sqrt hd0.le] at h1
      calc 1 * (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ))
          ≤ (d : ℝ) := by linarith
        _ = (d : ℝ) * 1 := (mul_one _).symm
        _ ≤ (d : ℝ) * (2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) * Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hnum hd0.le
        _ = 2 * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) * ((d : ℝ) * Real.sqrt (d : ℝ)) := by ring
    have htele : ∀ n : ℕ, D ≤ n →
        ∑ d ∈ Finset.Ioc D n, (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) =
          1 / Real.sqrt (D : ℝ) - 1 / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < D
        · have hkD : k + 1 = D := by omega
          rw [hkD, Finset.Ioc_self, Finset.sum_empty, sub_self]
        · have hDk : D ≤ k := by omega
          have hsplit : Finset.Ioc D (k + 1) = insert (k + 1) (Finset.Ioc D k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Ioc D k := by simp
          rw [hsplit, Finset.sum_insert hnot, ih hDk, Nat.add_sub_cancel]
          ring
    calc ∑ d ∈ Finset.Ioc D M, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))
        ≤ ∑ d ∈ Finset.Ioc D M, (2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = 2 * ∑ d ∈ Finset.Ioc D M, (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ = 2 * (1 / Real.sqrt (D : ℝ) - 1 / Real.sqrt (M : ℝ)) := by rw [htele M hDM.le]
      _ ≤ 2 / Real.sqrt (D : ℝ) := by
          have hnn : (0 : ℝ) ≤ 1 / Real.sqrt (M : ℝ) := by positivity
          have h2 : 2 * (1 / Real.sqrt (D : ℝ)) = 2 / Real.sqrt (D : ℝ) := by ring
          linarith only [hnn, h2]

lemma prod_one_sub_ge_one_sub_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have iht := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ t, a i) ≤ (1 - a x) * ∏ i ∈ t, (1 - a i) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    nlinarith only [hmul, hx0, hsum_nn]

private lemma prod_one_sub_eq_sum_powerset (S : Finset ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ S, (1 - g p) = ∑ t ∈ S.powerset, (-1 : ℝ) ^ t.card * ∏ p ∈ t, g p := by
  have h1 : ∏ p ∈ S, (1 - g p) = ∏ p ∈ S, (-g p + 1) := by
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma sqfree_prod_primeFactors {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hd.ne_zero rfl).elim
  | one => simp
  | prime_pow p k hp hk =>
    have hle : (p ^ k).factorization p ≤ 1 := hd.natFactorization_le_one p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
    have hk1 : k = 1 := by omega
    subst hk1
    simp [hp.primeFactors]
  | coprime a b ha hb hcop iha ihb =>
    have hsq := (Nat.squarefree_mul hcop).mp hd
    rw [Nat.primeFactors_mul (by omega) (by omega),
      Finset.prod_union hcop.disjoint_primeFactors, iha hsq.1, ihb hsq.2]

private lemma prod_primes_props (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (∏ p ∈ t, p) ∧
    (∏ p ∈ t, p).primeFactors = t ∧
    (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) = (-1 : ℝ) ^ t.card := by
  induction t using Finset.induction with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := ht p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsq_s, hpf_s, hmu_s⟩ := ih hs
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hs q hq
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hdvd)
    rw [Finset.prod_insert hps]
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq_s⟩
    · rw [Nat.primeFactors_mul hp.ne_zero hsq_s.ne_zero, hp.primeFactors, hpf_s]
      ext x; simp
    · have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have hcast : (ArithmeticFunction.moebius (p * ∏ q ∈ s, q) : ℝ) =
          (ArithmeticFunction.moebius p : ℝ) * (ArithmeticFunction.moebius (∏ q ∈ s, q) : ℝ) := by
        exact_mod_cast hm
      rw [hcast, ArithmeticFunction.moebius_apply_prime hp, hmu_s, Finset.card_insert_of_notMem hps,
        pow_succ']
      push_cast; ring

private lemma prod_primes_mult {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b)
    (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    f (∏ p ∈ t, p) = ∏ p ∈ t, f p := by
  induction t using Finset.induction with
  | empty => simp [hf1]
  | insert p s hps ih =>
    have hp : p.Prime := ht p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hs q hq
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hdvd)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hfmul p _ hcop, ih hs]

open Classical in
lemma sqfree_indicator (m : ℕ) (hm : 1 ≤ m) :
    (if Squarefree m then (1 : ℝ) else 0) =
      ∑ d ∈ (Finset.Icc 1 m).filter (fun d => d ^ 2 ∣ m), (ArithmeticFunction.moebius d : ℝ) := by
  let S : Finset ℕ := m.primeFactors.filter (fun p => p ^ 2 ∣ m)
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hSempty : S = ∅ ↔ Squarefree m := by
    rw [Finset.eq_empty_iff_forall_notMem, Nat.squarefree_iff_prime_squarefree]
    constructor
    · intro h p hp hdvd
      have hp_dvd : p ∣ m := dvd_trans (dvd_mul_left p p) hdvd
      have hmem : p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩, by simpa [sq] using hdvd⟩
      exact h p hmem
    · intro h p hp
      obtain ⟨hpf, hdvd⟩ := Finset.mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hpf
      exact h p hprime (by simpa [sq] using hdvd)
  have hLHS : (if Squarefree m then (1 : ℝ) else 0) = ∏ _p ∈ S, ((1 : ℝ) - 1) := by
    by_cases hsq : Squarefree m
    · simp only [hsq, ite_true, hSempty.mpr hsq, Finset.prod_empty]
    · simp only [hsq, ite_false]
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt hSempty.mp hsq)
      obtain ⟨p, hp⟩ := hne
      exact (Finset.prod_eq_zero hp (sub_self (1 : ℝ))).symm
  rw [hLHS, prod_one_sub_eq_sum_powerset]
  let T := (Finset.Icc 1 m).filter (fun d => d ^ 2 ∣ m)
  let Tsq := T.filter Squarefree
  have hdrop : ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) =
      ∑ d ∈ Tsq, (ArithmeticFunction.moebius d : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
    have hnsq : ¬ Squarefree d := fun hsq => hnot (Finset.mem_filter.mpr ⟨hd, hsq⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero]
  rw [hdrop]
  refine Finset.sum_nbij' (fun t => ∏ p ∈ t, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hts : t ⊆ S := Finset.mem_powerset.mp ht
    have htp : ∀ p ∈ t, p.Prime := fun p hp => hSp p (hts hp)
    obtain ⟨hsq, _, _⟩ := prod_primes_props t htp
    have hdvd : (∏ p ∈ t, p) ^ 2 ∣ m := by
      have hsq_prod : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime ∧ p ^ 2 ∣ m) → (∏ p ∈ u, p) ^ 2 ∣ m := by
        intro u hu
        induction u using Finset.induction with
        | empty => simp
        | insert p s hps ih =>
          have hp := hu p (Finset.mem_insert_self p s)
          have hs := ih (fun q hq => hu q (Finset.mem_insert_of_mem hq))
          have hcop : (p ^ 2).Coprime ((∏ q ∈ s, q) ^ 2) := by
            refine Nat.Coprime.pow 2 2 ?_
            refine Nat.Coprime.prod_right fun q hq => ?_
            have hq' := (hu q (Finset.mem_insert_of_mem hq)).1
            have hne : p ≠ q := fun heq => hps (heq ▸ hq)
            exact (hp.1.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp.1 hq').mp hd)
          rw [Finset.prod_insert hps, mul_pow]
          exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hs
      exact hsq_prod t (fun p hp => ⟨htp p hp, (Finset.mem_filter.mp (hts hp)).2⟩)
    have hpos : 1 ≤ ∏ p ∈ t, p := Nat.pos_of_ne_zero hsq.ne_zero
    have hle : ∏ p ∈ t, p ≤ m := by
      have h1 : (∏ p ∈ t, p) ^ 2 ≤ m := Nat.le_of_dvd hm hdvd
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hdvd⟩, hsq⟩
  · intro d hd
    obtain ⟨hdT, hsq⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hdT
    rw [Finset.mem_powerset]
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ^ 2 ∣ m := dvd_trans (pow_dvd_pow_of_dvd hpd 2) hdvd
    have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hp2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpm, by omega⟩, hp2⟩
  · intro t ht
    have htp : ∀ p ∈ t, p.Prime := fun p hp => hSp p (Finset.mem_powerset.mp ht hp)
    exact (prod_primes_props t htp).2.1
  · intro d hd
    exact sqfree_prod_primeFactors (Finset.mem_filter.mp hd).2
  · intro t ht
    have htp : ∀ p ∈ t, p.Prime := fun p hp => hSp p (Finset.mem_powerset.mp ht hp)
    rw [Finset.prod_const_one, mul_one, (prod_primes_props t htp).2.2]

private lemma euler_prod_eq_sum_sqfree (Y : ℕ) (f : ℕ → ℝ)
    (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b) :
    ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - f p) =
      ∑ d ∈ ((Finset.Icc 2 Y).filter Nat.Prime).powerset.image (fun t => ∏ p ∈ t, p),
        (ArithmeticFunction.moebius d : ℝ) * f d := by
  let P := (Finset.Icc 2 Y).filter Nat.Prime
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rw [prod_one_sub_eq_sum_powerset]
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (↑P.powerset) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have h1 := (prod_primes_props t₁ (fun p hp => hPp p (Finset.mem_powerset.mp ht₁ hp))).2.1
    have h2 := (prod_primes_props t₂ (fun p hp => hPp p (Finset.mem_powerset.mp ht₂ hp))).2.1
    rw [← h1, ← h2, heq]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htp : ∀ p ∈ t, p.Prime := fun p hp => hPp p (Finset.mem_powerset.mp ht hp)
  rw [(prod_primes_props t htp).2.2, prod_primes_mult hf1 hfmul t htp]

open Classical in
lemma euler_prod_tendsto_and_approx (f : ℕ → ℝ) (B : ℕ → ℝ) (c_lb : ℝ)
    (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b)
    (hf_nn : ∀ d : ℕ, 0 ≤ f d)
    (hf_le1 : ∀ p : ℕ, p.Prime → f p ≤ 1)
    (hlb_pos : 0 < c_lb)
    (hlb : ∀ Y : ℕ, c_lb ≤ ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - f p))
    (htail : ∀ D M : ℕ, 1 ≤ D →
      ∑ d ∈ (Finset.Ioc D M).filter Squarefree, f d ≤ B D) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun Y : ℕ => ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - f p)) atTop (𝓝 c) ∧
      ∀ D : ℕ, 1 ≤ D →
        |c - ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * f d| ≤ B D := by
  let P : ℕ → ℝ := fun Y => ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - f p)
  have hanti : Antitone P := by
    intro Y₁ Y₂ hY
    dsimp [P]
    have hsub : (Finset.Icc 2 Y₁).filter Nat.Prime ⊆ (Finset.Icc 2 Y₂).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hY⟩, hp.2⟩
    have hsplit := Finset.prod_sdiff hsub (f := fun p => 1 - f p)
    rw [← hsplit]
    have h1 : ∏ p ∈ (Finset.Icc 2 Y₂).filter Nat.Prime \ (Finset.Icc 2 Y₁).filter Nat.Prime, (1 - f p) ≤ 1 :=
      prod_le_one_of_nonneg _ _
        (fun p hp => by
          have hprime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          linarith [hf_le1 p hprime])
        (fun p _ => by linarith [hf_nn p])
    have hP1_nn : 0 ≤ ∏ p ∈ (Finset.Icc 2 Y₁).filter Nat.Prime, (1 - f p) :=
      Finset.prod_nonneg fun p hp => by linarith [hf_le1 p (Finset.mem_filter.mp hp).2]
    nlinarith only [h1, hP1_nn]
  have hbdd : BddBelow (Set.range P) := ⟨c_lb, by rintro _ ⟨Y, rfl⟩; exact hlb Y⟩
  let c : ℝ := ⨅ Y, P Y
  have hc_ge : c_lb ≤ c := le_ciInf hlb
  have htend : Tendsto P atTop (𝓝 c) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨c, lt_of_lt_of_le hlb_pos hc_ge, htend, ?_⟩
  intro D hD
  have hbound : ∀ Y : ℕ, D ≤ Y →
      |P Y - ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * f d| ≤ B D := by
    intro Y hDY
    let S := ((Finset.Icc 2 Y).filter Nat.Prime).powerset.image (fun t => ∏ p ∈ t, p)
    have hPY : P Y = ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) * f d :=
      euler_prod_eq_sum_sqfree Y f hf1 hfmul
    let A := (Finset.Icc 1 D).filter Squarefree
    have hA_eq : ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * f d =
        ∑ d ∈ A, (ArithmeticFunction.moebius d : ℝ) * f d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hnsq : ¬ Squarefree d := fun hsq => hnot (Finset.mem_filter.mpr ⟨hd, hsq⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_mul]
    have hAS : A ⊆ S := by
      intro d hd
      obtain ⟨hdIcc, hsq⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_image.mpr ⟨d.primeFactors, ?_, sqfree_prod_primeFactors hsq⟩
      rw [Finset.mem_powerset]
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ d := Nat.le_of_dvd (Finset.mem_Icc.mp hdIcc).1 (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hp_le.trans ((Finset.mem_Icc.mp hdIcc).2.trans hDY)⟩, hprime⟩
    rw [hPY, hA_eq, ← Finset.sum_sdiff hAS, add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let M : ℕ := S.sup id
    have hsub_M : S \ A ⊆ (Finset.Ioc D M).filter Squarefree := by
      intro d hd
      obtain ⟨hdS, hdnotA⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hdS
      have htp : ∀ p ∈ t, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
      obtain ⟨hsq, _, _⟩ := prod_primes_props t htp
      have hpos : 1 ≤ ∏ p ∈ t, p := Nat.pos_of_ne_zero hsq.ne_zero
      have hgt : D < ∏ p ∈ t, p := by
        by_contra hle; push Not at hle
        exact hdnotA (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsq⟩)
      have hleM : ∏ p ∈ t, p ≤ M := Finset.le_sup (f := id) hdS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hleM⟩, hsq⟩
    have hterm_le : ∀ d ∈ S \ A, |(ArithmeticFunction.moebius d : ℝ) * f d| ≤ f d := by
      intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp (hsub_M hd)).2
      rw [abs_mul, abs_of_nonneg (hf_nn d)]
      have hmu_abs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      nlinarith only [hmu_abs, hf_nn d]
    calc ∑ d ∈ S \ A, |(ArithmeticFunction.moebius d : ℝ) * f d|
        ≤ ∑ d ∈ S \ A, f d := Finset.sum_le_sum hterm_le
      _ ≤ ∑ d ∈ (Finset.Ioc D M).filter Squarefree, f d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_M (fun d _ _ => hf_nn d)
      _ ≤ B D := htail D M hD
  have htend_abs : Tendsto
      (fun Y : ℕ => |P Y - ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * f d|)
      atTop (𝓝 |c - ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * f d|) :=
    (htend.sub tendsto_const_nhds).abs
  exact le_of_tendsto htend_abs (eventually_atTop.mpr ⟨D, hbound⟩)

/-! ### Section 2: Quadratic congruence root counts for `n ^ 2 + 1 ≡ 0 [MOD m]` -/

private def rho (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun x => m ∣ x ^ 2 + 1)).card

private lemma rho_one : rho 1 = 1 := by
  unfold rho; decide

private lemma rho_four : rho 4 = 0 := by
  unfold rho; decide

private lemma rho_prime_sq_mod4_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    rho (p ^ 2) = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hdvd
  have hp_dvd : p ∣ x ^ 2 + 1 := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) p).mpr hp_dvd
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(x : ZMod p), ?_⟩
    push_cast at hz
    linear_combination -hz
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hmod

private lemma rho_prime_sq_mod4_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    rho (p ^ 2) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hodd : ¬ 2 ∣ p := by omega
  obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  let x₀ : ℕ := r.val
  have hx₀_lt : x₀ < p := ZMod.val_lt r
  have hx₀_cast : (x₀ : ZMod p) = r := ZMod.natCast_zmod_val r
  have hx₀_dvd : p ∣ x₀ ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hx₀_cast, sq, ← hr]
    ring
  have hx₀_pos : 1 ≤ x₀ := by
    by_contra h0
    have hz : x₀ = 0 := by omega
    rw [hz] at hx₀_dvd
    have := Nat.le_of_dvd (by norm_num) hx₀_dvd
    omega
  obtain ⟨q₀, hq₀⟩ := hx₀_dvd
  have h2x_ne : ((2 * x₀ : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 * x₀ := (ZMod.natCast_eq_zero_iff (2 * x₀) p).mp h0
    rcases hp.dvd_mul.mp hdvd with h2 | hx
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by omega) hx; omega
  let k_z : ZMod p := -(q₀ : ZMod p) * ((2 * x₀ : ℕ) : ZMod p)⁻¹
  let k₀ : ℕ := k_z.val
  have hk₀_lt : k₀ < p := ZMod.val_lt k_z
  have hk₀_cast : (k₀ : ZMod p) = k_z := ZMod.natCast_zmod_val k_z
  have hlift_dvd : p ∣ q₀ + 2 * x₀ * k₀ := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hk₀_cast]
    dsimp [k_z]
    have hmul : (2 : ZMod p) * (x₀ : ZMod p) = ((2 * x₀ : ℕ) : ZMod p) := by push_cast; rfl
    calc (q₀ : ZMod p) + 2 * (x₀ : ZMod p) * (-(q₀ : ZMod p) * ((2 * x₀ : ℕ) : ZMod p)⁻¹)
        = (q₀ : ZMod p) - (q₀ : ZMod p) * ((2 * (x₀ : ZMod p)) * ((2 * x₀ : ℕ) : ZMod p)⁻¹) := by ring
      _ = (q₀ : ZMod p) - (q₀ : ZMod p) * 1 := by rw [hmul, mul_inv_cancel₀ h2x_ne]
      _ = 0 := by ring
  obtain ⟨m₀, hm₀⟩ := hlift_dvd
  let y₁ : ℕ := x₀ + k₀ * p
  have hy₁_pos : 1 ≤ y₁ := by omega
  have hy₁_lt : y₁ < p ^ 2 := by
    have h1 : x₀ ≤ p - 1 := by omega
    have h2 : k₀ ≤ p - 1 := by omega
    dsimp [y₁]
    nlinarith
  have hy₁_dvd : p ^ 2 ∣ y₁ ^ 2 + 1 := by
    refine ⟨m₀ + k₀ ^ 2, ?_⟩
    dsimp [y₁]
    have hcalc : (x₀ + k₀ * p) ^ 2 + 1 = (x₀ ^ 2 + 1) + 2 * x₀ * k₀ * p + k₀ ^ 2 * p ^ 2 := by ring
    rw [hcalc, hq₀]
    have h2 : p * q₀ + 2 * x₀ * k₀ * p = p * (q₀ + 2 * x₀ * k₀) := by ring
    rw [h2, hm₀]
    ring
  let y₂ : ℕ := p ^ 2 - y₁
  have hy₂_lt : y₂ < p ^ 2 := by omega
  have hy₂_dvd : p ^ 2 ∣ y₂ ^ 2 + 1 := by
    obtain ⟨c₁, hc₁⟩ := hy₁_dvd
    have hsub : y₂ ^ 2 + 1 + 2 * p ^ 2 * y₁ = (p ^ 2) ^ 2 + (y₁ ^ 2 + 1) := by
      have hadd : y₂ + y₁ = p ^ 2 := Nat.sub_add_cancel hy₁_lt.le
      nlinarith
    have hsum_dvd : p ^ 2 ∣ y₂ ^ 2 + 1 + 2 * p ^ 2 * y₁ := by
      rw [hsub, hc₁]
      refine ⟨p ^ 2 + c₁, ?_⟩; ring
    have hterm_dvd : p ^ 2 ∣ 2 * p ^ 2 * y₁ := ⟨2 * y₁, by ring⟩
    exact (Nat.dvd_add_left hterm_dvd).mp hsum_dvd
  have hy_ne : y₁ ≠ y₂ := by
    intro heq
    have h2y : 2 * y₁ = p ^ 2 := by omega
    have h2p2 : 2 ∣ p ^ 2 := ⟨y₁, h2y.symm⟩
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p2
    exact hodd h2p
  have hset : (Finset.range (p ^ 2)).filter (fun x => p ^ 2 ∣ x ^ 2 + 1) = {y₁, y₂} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy_lt, hy_dvd⟩
      have hy_pos : 1 ≤ y := by
        by_contra h0
        have hz : y = 0 := by omega
        rw [hz] at hy_dvd
        have := Nat.le_of_dvd (by norm_num) hy_dvd
        nlinarith
      have hdiff_z : ((p ^ 2 : ℕ) : ℤ) ∣ ((y : ℤ) - (y₁ : ℤ)) * ((y : ℤ) + (y₁ : ℤ)) := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((y : ℤ) ^ 2 + 1) := by exact_mod_cast hy_dvd
        have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((y₁ : ℤ) ^ 2 + 1) := by exact_mod_cast hy₁_dvd
        have hsub := dvd_sub h1 h2
        have hid : ((y : ℤ) ^ 2 + 1) - ((y₁ : ℤ) ^ 2 + 1) =
            ((y : ℤ) - (y₁ : ℤ)) * ((y : ℤ) + (y₁ : ℤ)) := by ring
        rwa [hid] at hsub
      have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnot_both : ¬ ((p : ℤ) ∣ ((y : ℤ) - (y₁ : ℤ)) ∧ (p : ℤ) ∣ ((y : ℤ) + (y₁ : ℤ))) := by
        rintro ⟨h1, h2⟩
        have h3 : (p : ℤ) ∣ ((y : ℤ) + (y₁ : ℤ)) - ((y : ℤ) - (y₁ : ℤ)) := dvd_sub h2 h1
        have h4 : ((y : ℤ) + (y₁ : ℤ)) - ((y : ℤ) - (y₁ : ℤ)) = 2 * (y₁ : ℤ) := by ring
        rw [h4] at h3
        have hnat : p ∣ 2 * y₁ := by exact_mod_cast h3
        rcases hp.dvd_mul.mp hnat with h2d | hy1d
        · have := Nat.le_of_dvd (by norm_num) h2d; omega
        · have hp1 : p ∣ y₁ ^ 2 + 1 := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hy₁_dvd
          have hp_y2 : p ∣ y₁ ^ 2 := dvd_trans hy1d (dvd_pow_self y₁ (by omega : 2 ≠ 0))
          have hp_one : p ∣ 1 := (Nat.dvd_add_right hp_y2).mp hp1
          have := Nat.le_of_dvd (by norm_num) hp_one; omega
      have hor : ((p ^ 2 : ℕ) : ℤ) ∣ ((y : ℤ) - (y₁ : ℤ)) ∨ ((p ^ 2 : ℕ) : ℤ) ∣ ((y : ℤ) + (y₁ : ℤ)) := by
        have hp_prod : (p : ℤ) ∣ ((y : ℤ) - (y₁ : ℤ)) * ((y : ℤ) + (y₁ : ℤ)) := by
          refine dvd_trans ?_ hdiff_z
          exact ⟨(p : ℤ), by push_cast; ring⟩
        rcases hp_prime_z.dvd_or_dvd hp_prod with hA | hB
        · left
          have hnotB : ¬ (p : ℤ) ∣ ((y : ℤ) + (y₁ : ℤ)) := fun hB => hnot_both ⟨hA, hB⟩
          obtain ⟨a, ha⟩ := hA
          rw [ha] at hdiff_z
          have hcancel : (p : ℤ) ∣ a * ((y : ℤ) + (y₁ : ℤ)) := by
            obtain ⟨c, hc⟩ := hdiff_z
            refine ⟨c, ?_⟩
            have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            push_cast at hc
            have : (p : ℤ) * (a * ((y : ℤ) + (y₁ : ℤ))) = (p : ℤ) * ((p : ℤ) * c) := by linarith
            exact mul_left_cancel₀ hpne this
          rcases hp_prime_z.dvd_or_dvd hcancel with ha_p | hB
          · obtain ⟨b, hb⟩ := ha_p
            exact ⟨b, by rw [ha, hb]; push_cast; ring⟩
          · exact (hnotB hB).elim
        · right
          have hnotA : ¬ (p : ℤ) ∣ ((y : ℤ) - (y₁ : ℤ)) := fun hA => hnot_both ⟨hA, hB⟩
          obtain ⟨a, ha⟩ := hB
          rw [ha] at hdiff_z
          have hcancel : (p : ℤ) ∣ ((y : ℤ) - (y₁ : ℤ)) * a := by
            obtain ⟨c, hc⟩ := hdiff_z
            refine ⟨c, ?_⟩
            have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            push_cast at hc
            have : (p : ℤ) * (((y : ℤ) - (y₁ : ℤ)) * a) = (p : ℤ) * ((p : ℤ) * c) := by linarith
            exact mul_left_cancel₀ hpne this
          rcases hp_prime_z.dvd_or_dvd hcancel with hA | ha_p
          · exact (hnotA hA).elim
          · obtain ⟨b, hb⟩ := ha_p
            exact ⟨b, by rw [ha, hb]; push_cast; ring⟩
      rcases hor with hsub_d | hadd_d
      · left
        obtain ⟨k, hk⟩ := hsub_d
        have hlt1 : -((p ^ 2 : ℕ) : ℤ) < (y : ℤ) - (y₁ : ℤ) := by omega
        have hlt2 : (y : ℤ) - (y₁ : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      · right
        obtain ⟨k, hk⟩ := hadd_d
        have hgt0 : (0 : ℤ) < (y : ℤ) + (y₁ : ℤ) := by omega
        have hlt2 : (y : ℤ) + (y₁ : ℤ) < 2 * ((p ^ 2 : ℕ) : ℤ) := by omega
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        dsimp [y₂]
        omega
    · rintro (rfl | rfl)
      · exact ⟨hy₁_lt, hy₁_dvd⟩
      · exact ⟨hy₂_lt, hy₂_dvd⟩
  unfold rho
  rw [hset, Finset.card_pair hy_ne]

private lemma rho_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) :
    rho (a * b) = rho a * rho b := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (a * b) := ⟨by positivity⟩
  have hrho_zmod (m : ℕ) [NeZero m] :
      rho m = (Finset.univ.filter (fun z : ZMod m => z ^ 2 + 1 = 0)).card := by
    unfold rho
    refine Finset.card_bij (fun x _ => (x : ZMod m)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : ((x ^ 2 + 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) m).mpr hdvd
      simpa using hz
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
      have h2 : x₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩,
        ZMod.natCast_zmod_val z⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rwa [ZMod.natCast_zmod_val]
  rw [hrho_zmod (a * b), hrho_zmod a, hrho_zmod b, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_product]
    have hmap : e (z ^ 2 + 1) = 0 := by rw [hz, map_zero]
    rw [map_add, map_pow, map_one] at hmap
    have h1 : (e z).1 ^ 2 + 1 = 0 := congrArg Prod.fst hmap
    have h2 : (e z).2 ^ 2 + 1 = 0 := congrArg Prod.snd hmap
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  · intro z₁ _ z₂ _ heq; exact e.injective heq
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_add, map_pow, map_one, e.apply_symm_apply, map_zero]
    exact Prod.ext h1 h2

private lemma rho_sq_le_divisors_card {d : ℕ} (hd : Squarefree d) :
    rho (d ^ 2) ≤ d.divisors.card := by
  have hprod := sqfree_prod_primeFactors hd
  rw [← hprod]
  have hgen : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
      rho ((∏ p ∈ t, p) ^ 2) ≤ (∏ p ∈ t, p).divisors.card := by
    intro t ht
    induction t using Finset.induction with
    | empty => simp [rho_one]
    | insert p s hps ih =>
      have hp : p.Prime := ht p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq' := hs q hq
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hdvd)
      have hcop2 : (p ^ 2).Coprime ((∏ q ∈ s, q) ^ 2) := hcop.pow 2 2
      have hs_pos : 1 ≤ ∏ q ∈ s, q := Nat.pos_of_ne_zero (prod_primes_props s hs).1.ne_zero
      rw [Finset.prod_insert hps, mul_pow,
        rho_mul_coprime (Nat.one_le_pow 2 p hp.one_le) (Nat.one_le_pow 2 _ hs_pos) hcop2]
      have hdiv_mul : (p * ∏ q ∈ s, q).divisors.card = p.divisors.card * (∏ q ∈ s, q).divisors.card :=
        Nat.Coprime.card_divisors_mul hcop
      rw [hdiv_mul]
      have hp_card : p.divisors.card = 2 := by
        rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
      have hrho_p : rho (p ^ 2) ≤ 2 := by
        by_cases h2 : p = 2
        · subst h2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num, rho_four]; omega
        · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
            have := hp.eq_two_or_odd; omega
          rcases hmod with h1 | h3
          · rw [rho_prime_sq_mod4_one hp h1]
          · rw [rho_prime_sq_mod4_three hp h3]; omega
      rw [hp_card]
      exact Nat.mul_le_mul hrho_p (ih hs)
  exact hgen d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma count_Icc_sq_add_one_approx (N m : ℕ) (hm : 1 ≤ m) :
    |((((Finset.Icc 1 N).filter (fun n => m ∣ n ^ 2 + 1)).card : ℝ) -
      (rho m : ℝ) / (m : ℝ) * (N : ℝ))| ≤ (rho m : ℝ) := by
  let q := N / m
  let r := N % m
  have hN_eq : N = q * m + r := (Nat.div_add_mod' N m).symm
  have hr_lt : r < m := Nat.mod_lt N hm
  have hblock (a : ℕ) :
      ((Finset.Icc (a + 1) (a + m)).filter (fun n => m ∣ n ^ 2 + 1)).card = rho m := by
    unfold rho
    refine Finset.card_bij (fun n _ => n % m) ?_ ?_ ?_
    · intro n hn
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hm), ?_⟩
      have hmod : (n % m) ^ 2 + 1 ≡ n ^ 2 + 1 [MOD m] :=
        ((Nat.mod_modEq n m).pow 2).add_right 1
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl m)).mpr hdvd
    · intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1
      by_cases hlt : n₁ ≤ n₂
      · have hdiff : n₂ - n₁ < m := by omega
        have hdvd : m ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hlt).mp heq
        have hz : n₂ - n₁ = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (by omega) hdvd; omega
        omega
      · have hdiff : n₁ - n₂ < m := by omega
        have hdvd : m ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
        have hz : n₁ - n₂ = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (by omega) hdvd; omega
        omega
    · intro x hx
      obtain ⟨hx_lt, hdvd⟩ := Finset.mem_filter.mp hx
      have hx_lt' : x < m := Finset.mem_range.mp hx_lt
      let k := (a + m - x) / m
      let n := k * m + x
      have hkn : n ≤ a + m := by
        dsimp [n, k]
        have := Nat.div_mul_le_self (a + m - x) m
        omega
      have hkn_ge : a + 1 ≤ n := by
        dsimp [n, k]
        have := Nat.lt_div_mul_add (a := a + m - x) hm
        omega
      have hn_mod : n % m = x := by
        dsimp [n]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx_lt']
      have hn_dvd : m ∣ n ^ 2 + 1 := by
        have hmod : n ^ 2 + 1 ≡ x ^ 2 + 1 [MOD m] :=
          ((show n ≡ x [MOD m] from by rw [Nat.ModEq, hn_mod, Nat.mod_eq_of_lt hx_lt']).pow 2).add_right 1
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl m)).mpr hdvd
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkn_ge, hkn⟩, hn_dvd⟩, hn_mod⟩
  have hfull : ∀ k : ℕ, ((Finset.Icc 1 (k * m)).filter (fun n => m ∣ n ^ 2 + 1)).card = k * rho m := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hsplit : (Finset.Icc 1 ((j + 1) * m)).filter (fun n => m ∣ n ^ 2 + 1) =
          (Finset.Icc 1 (j * m)).filter (fun n => m ∣ n ^ 2 + 1) ∪
          (Finset.Icc (j * m + 1) (j * m + m)).filter (fun n => m ∣ n ^ 2 + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
        have hmul : (j + 1) * m = j * m + m := by ring
        rw [hmul]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          by_cases hj : n ≤ j * m
          · exact Or.inl ⟨⟨h1, hj⟩, hd⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hd⟩
        · rintro (⟨⟨h1, h2⟩, hd⟩ | ⟨⟨h1, h2⟩, hd⟩)
          · exact ⟨⟨h1, by omega⟩, hd⟩
          · exact ⟨⟨by omega, h2⟩, hd⟩
      have hdisj : Disjoint ((Finset.Icc 1 (j * m)).filter (fun n => m ∣ n ^ 2 + 1))
          ((Finset.Icc (j * m + 1) (j * m + m)).filter (fun n => m ∣ n ^ 2 + 1)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hblock (j * m)]
      ring
  have hrem_split : (Finset.Icc 1 N).filter (fun n => m ∣ n ^ 2 + 1) =
      (Finset.Icc 1 (q * m)).filter (fun n => m ∣ n ^ 2 + 1) ∪
      (Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd⟩
      by_cases hj : n ≤ q * m
      · exact Or.inl ⟨⟨h1, hj⟩, hd⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hd⟩
    · rintro (⟨⟨h1, h2⟩, hd⟩ | ⟨⟨h1, h2⟩, hd⟩)
      · exact ⟨⟨h1, by omega⟩, hd⟩
      · exact ⟨⟨by omega, h2⟩, hd⟩
  have hrem_disj : Disjoint ((Finset.Icc 1 (q * m)).filter (fun n => m ∣ n ^ 2 + 1))
      ((Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hrem_le : ((Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1)).card ≤ rho m := by
    rw [← hblock (q * m)]
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨hIcc, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hd⟩
  rw [hrem_split, Finset.card_union_of_disjoint hrem_disj, hfull q, Nat.cast_add, Nat.cast_mul]
  have hN_cast : (N : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hN_eq
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmain_eq : (rho m : ℝ) / (m : ℝ) * (N : ℝ) =
      (q : ℝ) * (rho m : ℝ) + ((r : ℝ) / (m : ℝ)) * (rho m : ℝ) := by
    rw [hN_cast]; field_simp
  rw [hmain_eq]
  have hdiff : ((q : ℝ) * (rho m : ℝ) +
      (((Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1)).card : ℝ)) -
      ((q : ℝ) * (rho m : ℝ) + (r : ℝ) / (m : ℝ) * (rho m : ℝ)) =
      (((Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1)).card : ℝ) -
      (r : ℝ) / (m : ℝ) * (rho m : ℝ) := by ring
  rw [hdiff, abs_le]
  have hc_nn : (0 : ℝ) ≤ (((Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1)).card : ℝ) :=
    Nat.cast_nonneg _
  have hc_le : (((Finset.Icc (q * m + 1) N).filter (fun n => m ∣ n ^ 2 + 1)).card : ℝ) ≤ (rho m : ℝ) := by
    exact_mod_cast hrem_le
  have hr_le : (r : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm0]; exact_mod_cast hr_lt.le
  have hrm_nn : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) * (rho m : ℝ) := by positivity
  have hrm_le : (r : ℝ) / (m : ℝ) * (rho m : ℝ) ≤ (rho m : ℝ) := by
    nlinarith only [hr_le, Nat.cast_nonneg (α := ℝ) (rho m)]
  constructor <;> linarith only [hc_nn, hc_le, hrm_nn, hrm_le]

/-! ### Section 3: Pell spacing and Estermann (1931) for squarefree `n ^ 2 + 1` -/

open Classical in
private lemma pell_neg_one_card_le (N m : ℕ) (hN : 1 ≤ N) :
    ((Finset.Icc 1 N).filter (fun n => ∃ d : ℕ, 1 ≤ d ∧ n ^ 2 + 1 = m * d ^ 2)).card ≤
      Nat.log 2 (3 * N) + 1 := by
  let T := (Finset.Icc 1 N).filter (fun n => ∃ d : ℕ, 1 ≤ d ∧ n ^ 2 + 1 = m * d ^ 2)
  change T.card ≤ Nat.log 2 (3 * N) + 1
  by_cases hemp : T.card = 0
  · omega
  have hpos_card : 1 ≤ T.card := by omega
  have hm2 : 2 ≤ m := by
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos_card
    obtain ⟨hnIcc, d, _, heq⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    by_contra hm_lt
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simp at heq
    · rw [one_mul] at heq
      have hgt : n < d := by nlinarith
      have : (n + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hgt 2
      nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hgap : ∀ n₁ d₁ n₂ d₂ : ℕ, 1 ≤ n₁ → 1 ≤ d₁ → 1 ≤ d₂ → n₁ < n₂ →
      n₁ ^ 2 + 1 = m * d₁ ^ 2 → n₂ ^ 2 + 1 = m * d₂ ^ 2 →
      2 * ((n₁ : ℝ) + (d₁ : ℝ) * Real.sqrt (m : ℝ)) ≤
        (n₂ : ℝ) + (d₂ : ℝ) * Real.sqrt (m : ℝ) := by
    intro n₁ d₁ n₂ d₂ hn₁ hd₁ hd₂ hlt heq₁ heq₂
    have heq₁_z : (m : ℤ) * (d₁ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2 = 1 := by
      have : (n₁ : ℤ) ^ 2 + 1 = (m : ℤ) * (d₁ : ℤ) ^ 2 := by exact_mod_cast heq₁
      linarith
    have heq₂_z : (m : ℤ) * (d₂ : ℤ) ^ 2 - (n₂ : ℤ) ^ 2 = 1 := by
      have : (n₂ : ℤ) ^ 2 + 1 = (m : ℤ) * (d₂ : ℤ) ^ 2 := by exact_mod_cast heq₂
      linarith
    let u : ℤ := (m : ℤ) * (d₁ : ℤ) * (d₂ : ℤ) - (n₁ : ℤ) * (n₂ : ℤ)
    let v : ℤ := (n₂ : ℤ) * (d₁ : ℤ) - (n₁ : ℤ) * (d₂ : ℤ)
    have hv_ge1 : 1 ≤ v := by
      have hsq : (m : ℤ) * ((n₂ : ℤ) * (d₁ : ℤ)) ^ 2 - (m : ℤ) * ((n₁ : ℤ) * (d₂ : ℤ)) ^ 2 =
          (n₂ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2 := by
        have h1 : (m : ℤ) * (d₁ : ℤ) ^ 2 = (n₁ : ℤ) ^ 2 + 1 := by linarith
        have h2 : (m : ℤ) * (d₂ : ℤ) ^ 2 = (n₂ : ℤ) ^ 2 + 1 := by linarith
        calc (m : ℤ) * ((n₂ : ℤ) * (d₁ : ℤ)) ^ 2 - (m : ℤ) * ((n₁ : ℤ) * (d₂ : ℤ)) ^ 2
            = (n₂ : ℤ) ^ 2 * ((m : ℤ) * (d₁ : ℤ) ^ 2) - (n₁ : ℤ) ^ 2 * ((m : ℤ) * (d₂ : ℤ) ^ 2) := by ring
          _ = (n₂ : ℤ) ^ 2 * ((n₁ : ℤ) ^ 2 + 1) - (n₁ : ℤ) ^ 2 * ((n₂ : ℤ) ^ 2 + 1) := by rw [h1, h2]
          _ = (n₂ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2 := by ring
      have hpos : (0 : ℤ) < (n₂ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2 := by nlinarith
      have hlt_sq : ((n₁ : ℤ) * (d₂ : ℤ)) ^ 2 < ((n₂ : ℤ) * (d₁ : ℤ)) ^ 2 := by nlinarith
      have hnn1 : (0 : ℤ) ≤ (n₁ : ℤ) * (d₂ : ℤ) := by positivity
      have hnn2 : (0 : ℤ) ≤ (n₂ : ℤ) * (d₁ : ℤ) := by positivity
      have hlt_lin : (n₁ : ℤ) * (d₂ : ℤ) < (n₂ : ℤ) * (d₁ : ℤ) := by nlinarith only [hlt_sq, hnn1, hnn2]
      dsimp [v]; omega
    have hu_ge1 : 1 ≤ u := by
      have hsq : ((m : ℤ) * (d₁ : ℤ) * (d₂ : ℤ)) ^ 2 =
          ((n₁ : ℤ) ^ 2 + 1) * ((n₂ : ℤ) ^ 2 + 1) := by
        have h1 : (m : ℤ) * (d₁ : ℤ) ^ 2 = (n₁ : ℤ) ^ 2 + 1 := by linarith
        have h2 : (m : ℤ) * (d₂ : ℤ) ^ 2 = (n₂ : ℤ) ^ 2 + 1 := by linarith
        calc ((m : ℤ) * (d₁ : ℤ) * (d₂ : ℤ)) ^ 2
            = ((m : ℤ) * (d₁ : ℤ) ^ 2) * ((m : ℤ) * (d₂ : ℤ) ^ 2) := by ring
          _ = ((n₁ : ℤ) ^ 2 + 1) * ((n₂ : ℤ) ^ 2 + 1) := by rw [h1, h2]
      have hlt_sq : ((n₁ : ℤ) * (n₂ : ℤ)) ^ 2 < ((m : ℤ) * (d₁ : ℤ) * (d₂ : ℤ)) ^ 2 := by nlinarith
      have hnn1 : (0 : ℤ) ≤ (n₁ : ℤ) * (n₂ : ℤ) := by positivity
      have hnn2 : (0 : ℤ) ≤ (m : ℤ) * (d₁ : ℤ) * (d₂ : ℤ) := by positivity
      have hlt_lin : (n₁ : ℤ) * (n₂ : ℤ) < (m : ℤ) * (d₁ : ℤ) * (d₂ : ℤ) := by nlinarith only [hlt_sq, hnn1, hnn2]
      dsimp [u]; omega
    have hid : (n₂ : ℝ) + (d₂ : ℝ) * Real.sqrt (m : ℝ) =
        ((u : ℝ) + (v : ℝ) * Real.sqrt (m : ℝ)) * ((n₁ : ℝ) + (d₁ : ℝ) * Real.sqrt (m : ℝ)) := by
      have h1 : (m : ℝ) * (d₁ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2 = 1 := by exact_mod_cast heq₁_z
      have hu_r : (u : ℝ) = (m : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ) := by
        dsimp [u]; push_cast; ring
      have hv_r : (v : ℝ) = (n₂ : ℝ) * (d₁ : ℝ) - (n₁ : ℝ) * (d₂ : ℝ) := by
        dsimp [v]; push_cast; ring
      have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      rw [hu_r, hv_r]
      have hpart1 : ((m : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)) * (n₁ : ℝ) +
          ((n₂ : ℝ) * (d₁ : ℝ) - (n₁ : ℝ) * (d₂ : ℝ)) * (d₁ : ℝ) * (m : ℝ) = (n₂ : ℝ) := by
        calc _ = (n₂ : ℝ) * ((m : ℝ) * (d₁ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) := by ring
          _ = (n₂ : ℝ) * 1 := by rw [h1]
          _ = (n₂ : ℝ) := mul_one _
      have hpart2 : ((m : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)) * (d₁ : ℝ) +
          ((n₂ : ℝ) * (d₁ : ℝ) - (n₁ : ℝ) * (d₂ : ℝ)) * (n₁ : ℝ) = (d₂ : ℝ) := by
        calc _ = (d₂ : ℝ) * ((m : ℝ) * (d₁ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) := by ring
          _ = (d₂ : ℝ) * 1 := by rw [h1]
          _ = (d₂ : ℝ) := mul_one _
      have hexp : (((m : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)) +
            ((n₂ : ℝ) * (d₁ : ℝ) - (n₁ : ℝ) * (d₂ : ℝ)) * Real.sqrt (m : ℝ)) *
            ((n₁ : ℝ) + (d₁ : ℝ) * Real.sqrt (m : ℝ)) =
          (((m : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)) * (n₁ : ℝ) +
            ((n₂ : ℝ) * (d₁ : ℝ) - (n₁ : ℝ) * (d₂ : ℝ)) * (d₁ : ℝ) * (Real.sqrt (m : ℝ) ^ 2)) +
          (((m : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) - (n₁ : ℝ) * (n₂ : ℝ)) * (d₁ : ℝ) +
            ((n₂ : ℝ) * (d₁ : ℝ) - (n₁ : ℝ) * (d₂ : ℝ)) * (n₁ : ℝ)) * Real.sqrt (m : ℝ) := by ring
      rw [hexp, hsq_m, hpart1, hpart2]
    have hfactor : (2 : ℝ) ≤ (u : ℝ) + (v : ℝ) * Real.sqrt (m : ℝ) := by
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge1
      have hsm : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hm_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ m)
      nlinarith only [hu1, hv1, hsm]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hfactor (by positivity)
  let e := T.orderEmbOfFin rfl
  let dOf : Fin T.card → ℕ := fun i =>
    Nat.sqrt ((e i ^ 2 + 1) / m)
  have hdOf_spec (i : Fin T.card) : 1 ≤ dOf i ∧ (e i) ^ 2 + 1 = m * (dOf i) ^ 2 := by
    have hmem : e i ∈ T := T.orderEmbOfFin_mem rfl i
    obtain ⟨_, d, hd1, heq⟩ := Finset.mem_filter.mp hmem
    have hdiv : (e i ^ 2 + 1) / m = d ^ 2 := by
      rw [heq, Nat.mul_div_cancel_left _ (by omega : 0 < m)]
    have hdeq : dOf i = d := by
      dsimp [dOf]; rw [hdiv, sq, Nat.sqrt_eq]
    rw [hdeq]
    exact ⟨hd1, heq⟩
  have hgrow : ∀ j : ℕ, (hj : j < T.card) →
      (2 : ℝ) ^ j ≤ (e ⟨j, hj⟩ : ℝ) + (dOf ⟨j, hj⟩ : ℝ) * Real.sqrt (m : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [pow_zero]
      have hmem : e ⟨0, hj⟩ ∈ T := T.orderEmbOfFin_mem rfl ⟨0, hj⟩
      have h1 : (1 : ℝ) ≤ (e ⟨0, hj⟩ : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
      have h2 : (0 : ℝ) ≤ (dOf ⟨0, hj⟩ : ℝ) * Real.sqrt (m : ℝ) := by positivity
      linarith
    | succ k ih =>
      intro hkj
      have hk : k < T.card := by omega
      have hmemk : e ⟨k, hk⟩ ∈ T := T.orderEmbOfFin_mem rfl ⟨k, hk⟩
      have hk1 : 1 ≤ e ⟨k, hk⟩ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemk).1).1
      have hlt : e ⟨k, hk⟩ < e ⟨k + 1, hkj⟩ := e.strictMono (by simp [Fin.lt_def])
      have hstep := hgap (e ⟨k, hk⟩) (dOf ⟨k, hk⟩) (e ⟨k + 1, hkj⟩) (dOf ⟨k + 1, hkj⟩)
        hk1 (hdOf_spec ⟨k, hk⟩).1 (hdOf_spec ⟨k + 1, hkj⟩).1 hlt
        (hdOf_spec ⟨k, hk⟩).2 (hdOf_spec ⟨k + 1, hkj⟩).2
      rw [pow_succ']
      linarith only [ih hk, hstep]
  let last : Fin T.card := ⟨T.card - 1, by omega⟩
  have hlo : (2 : ℝ) ^ (T.card - 1) ≤ (e last : ℝ) + (dOf last : ℝ) * Real.sqrt (m : ℝ) :=
    hgrow (T.card - 1) (by omega)
  have hhi : (e last : ℝ) + (dOf last : ℝ) * Real.sqrt (m : ℝ) ≤ 3 * (N : ℝ) := by
    have hmem : e last ∈ T := T.orderEmbOfFin_mem rfl last
    have heN : (e last : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    have hsq_eq : ((dOf last : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = (e last : ℝ) ^ 2 + 1 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le, mul_comm]
      exact_mod_cast (hdOf_spec last).2.symm
    have hdm_le : (dOf last : ℝ) * Real.sqrt (m : ℝ) ≤ (e last : ℝ) + 1 := by
      have hsq_le : ((dOf last : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ ((e last : ℝ) + 1) ^ 2 := by
        rw [hsq_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) (e last)]
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith only [heN, hdm_le, hN1]
  have hpow_nat : 2 ^ (T.card - 1) ≤ 3 * N := by
    have h : ((2 ^ (T.card - 1) : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
      push_cast; linarith only [hlo, hhi]
    exact_mod_cast h
  have hlog_le : T.card - 1 ≤ Nat.log 2 (3 * N) :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow_nat
  omega

open Classical in
lemma estermann_1931 :
    ∃ cQ C1 : ℝ, 0 < cQ ∧ 0 < C1 ∧
      Tendsto
        (fun Y : ℕ =>
          Finset.prod
            ((Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1))
            (fun p : ℕ => (1 : ℝ) - 2 / ((p : ℝ) ^ 2)))
        atTop (𝓝 cQ) ∧
      ∀ N : ℕ, 2 ≤ N →
        |((((Finset.Icc 1 N).filter (fun n : ℕ => Squarefree (n ^ 2 + 1))).card : ℝ) -
          cQ * (N : ℝ))| ≤ C1 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
  let fQ : ℕ → ℝ := fun d => if d = 0 then 0 else (rho (d ^ 2) : ℝ) / ((d : ℝ) ^ 2)
  have hfQ1 : fQ 1 = 1 := by simp [fQ, rho_one]
  have hfQ_nn : ∀ d : ℕ, 0 ≤ fQ d := fun d => by dsimp [fQ]; split_ifs <;> positivity
  have hfQ_mul : ∀ a b : ℕ, a.Coprime b → fQ (a * b) = fQ a * fQ b := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp [fQ]
    by_cases hb : b = 0
    · subst hb; simp [fQ]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [fQ, ha, hb, hab, ite_false]
    have hcop2 : (a ^ 2).Coprime (b ^ 2) := hcop.pow 2 2
    rw [mul_pow, rho_mul_coprime (Nat.one_le_pow 2 a (by omega)) (Nat.one_le_pow 2 b (by omega)) hcop2,
      Nat.cast_mul, Nat.cast_mul, mul_pow]
    ring
  have hfQ_prime : ∀ p : ℕ, p.Prime →
      fQ p = if p % 4 = 1 then 2 / ((p : ℝ) ^ 2) else 0 := by
    intro p hp
    have hp0 : p ≠ 0 := hp.ne_zero
    simp only [fQ, hp0, ite_false]
    by_cases h1 : p % 4 = 1
    · simp only [h1, ite_true, rho_prime_sq_mod4_one hp h1]; norm_num
    · simp only [h1, ite_false]
      by_cases h2 : p = 2
      · subst h2; rw [show (2 : ℕ) ^ 2 = 4 by norm_num, rho_four]; simp
      · have h3 : p % 4 = 3 := by have := hp.eq_two_or_odd; omega
        rw [rho_prime_sq_mod4_three hp h3]; simp
  have hfQ_le1 : ∀ p : ℕ, p.Prime → fQ p ≤ 1 := by
    intro p hp
    rw [hfQ_prime p hp]
    split_ifs with h1
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
      rw [div_le_one (by positivity)]; nlinarith
    · norm_num
  have hprod_eq (Y : ℕ) :
      ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - fQ p) =
      ∏ p ∈ (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1),
        ((1 : ℝ) - 2 / ((p : ℝ) ^ 2)) := by
    have hsub : (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1) ⊆
        (Finset.Icc 2 Y).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      rw [hfQ_prime p hpr.1]; simp only [hpr.2, ite_true]
    · intro p hp hnot
      have hpr := (Finset.mem_filter.mp hp).2
      have hne1 : p % 4 ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpr, h1⟩)
      rw [hfQ_prime p hpr]; simp only [hne1, ite_false, sub_zero]
  have hlb : ∀ Y : ℕ, (1 / 2 : ℝ) ≤ ∏ p ∈ (Finset.Icc 2 Y).filter Nat.Prime, (1 - fQ p) := by
    intro Y
    rw [hprod_eq Y]
    have h1 := prod_one_sub_ge_one_sub_sum
      ((Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1))
      (fun p => 2 / ((p : ℝ) ^ 2))
      (fun p _ => by positivity)
      (fun p hp => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have h := (Finset.mem_filter.mp hp).2
          have := h.1.two_le
          exact_mod_cast (by omega : 5 ≤ p)
        rw [div_le_one (by positivity)]; nlinarith)
    have hsum_le : ∑ p ∈ (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1),
        (2 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
      have hsub : (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1) ⊆ Finset.Ioc 4 Y := by
        intro p hp
        obtain ⟨hIcc, hpr, hmod⟩ := Finset.mem_filter.mp hp
        have := hpr.two_le
        have := (Finset.mem_Icc.mp hIcc).2
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      calc ∑ p ∈ (Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ p ∈ Finset.Ioc 4 Y, (2 : ℝ) / ((p : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 2 * ∑ p ∈ Finset.Ioc 4 Y, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * (1 / (4 : ℝ)) := by
            have := sum_inv_sq_tail 4 Y (by norm_num)
            have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
            rw [h4] at this
            linarith
        _ = 1 / 2 := by norm_num
    linarith only [h1, hsum_le]
  have htail : ∀ D M : ℕ, 1 ≤ D →
      ∑ d ∈ (Finset.Ioc D M).filter Squarefree, fQ d ≤ 4 / Real.sqrt (D : ℝ) := by
    intro D M hD
    calc ∑ d ∈ (Finset.Ioc D M).filter Squarefree, fQ d
        ≤ ∑ d ∈ (Finset.Ioc D M).filter Squarefree, 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdIoc, hsq⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hdIoc).1; omega
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          dsimp only [fQ]
          split_ifs with hz
          · omega
          · have hrho : (rho (d ^ 2) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) :=
              (by exact_mod_cast rho_sq_le_divisors_card hsq : (rho (d ^ 2) : ℝ) ≤ (d.divisors.card : ℝ)).trans
                (divisors_card_le_two_sqrt d hd1)
            calc (rho (d ^ 2) : ℝ) / (d : ℝ) ^ 2
                ≤ (2 * Real.sqrt (d : ℝ)) / (d : ℝ) ^ 2 := div_le_div_of_nonneg_right hrho (sq_nonneg _)
              _ = 2 * (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
                  have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
                  rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
                  calc 2 * Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))
                      = 2 * (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by ring
                    _ = 2 * (d : ℝ) * (d : ℝ) := by rw [hsqd]
                    _ = 2 * (d : ℝ) ^ 2 := by ring
      _ ≤ ∑ d ∈ Finset.Ioc D M, 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 2 * ∑ d ∈ Finset.Ioc D M, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ 2 * (2 / Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail D M hD) (by norm_num)
      _ = 4 / Real.sqrt (D : ℝ) := by ring
  obtain ⟨cQ, hcQ_pos, htend_raw, happrox_cQ⟩ :=
    euler_prod_tendsto_and_approx fQ (fun D => 4 / Real.sqrt (D : ℝ)) (1 / 2)
      hfQ1 hfQ_mul hfQ_nn hfQ_le1 (by norm_num) hlb htail
  have htend : Tendsto
      (fun Y : ℕ =>
        Finset.prod
          ((Finset.Icc 2 Y).filter (fun p : ℕ => Nat.Prime p ∧ p % 4 = 1))
          (fun p : ℕ => (1 : ℝ) - 2 / ((p : ℝ) ^ 2)))
      atTop (𝓝 cQ) := by
    simpa only [← hprod_eq] using htend_raw
  refine ⟨cQ, 40, hcQ_pos, by norm_num, htend, ?_⟩
  intro N hN2
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    linarith [Real.log_two_gt_d9]
  let D : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hN23_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hD_pos : 1 ≤ D := Nat.le_floor (by simpa using hN23_ge1)
  have hD_le : (D : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hD_gt : (N : ℝ) ^ ((2 : ℝ) / 3) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hD_ge_half : (N : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ (D : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    linarith only [hD_gt, hD1]
  have hcard_eq : ((((Finset.Icc 1 N).filter (fun n : ℕ => Squarefree (n ^ 2 + 1))).card : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 (N ^ 2 + 1)).filter (fun d => d ^ 2 ∣ n ^ 2 + 1),
        (ArithmeticFunction.moebius d : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hcast : ((if Squarefree (n ^ 2 + 1) then (1 : ℕ) else 0 : ℕ) : ℝ) =
        if Squarefree (n ^ 2 + 1) then (1 : ℝ) else 0 := by split_ifs <;> simp
    rw [hcast, sqfree_indicator (n ^ 2 + 1) (by omega)]
    have hsub : (Finset.Icc 1 (n ^ 2 + 1)).filter (fun d => d ^ 2 ∣ n ^ 2 + 1) ⊆
        (Finset.Icc 1 (N ^ 2 + 1)).filter (fun d => d ^ 2 ∣ n ^ 2 + 1) := by
      intro d hd
      obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hd
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hsq_le : n ^ 2 + 1 ≤ N ^ 2 + 1 := by nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1,
        (Finset.mem_Icc.mp hIcc).2.trans hsq_le⟩, hdvd⟩
    refine Finset.sum_subset hsub fun d hd hnot => ?_
    obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hd
    have hd_le : d ≤ n ^ 2 + 1 := (Nat.le_self_pow (by omega : 2 ≠ 0) d).trans (Nat.le_of_dvd (by omega) hdvd)
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hd_le⟩, hdvd⟩)).elim
  have hD_le_N2 : D ≤ N ^ 2 + 1 := by
    have h1 : (D : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := hD_le
    have h2 : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
    rw [Real.rpow_two] at h2
    have h3 : (D : ℝ) ≤ ((N ^ 2 + 1 : ℕ) : ℝ) := by push_cast; linarith only [h1, h2]
    exact_mod_cast h3
  have hswap : (∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 (N ^ 2 + 1)).filter (fun d => d ^ 2 ∣ n ^ 2 + 1),
          (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (N ^ 2 + 1),
        (ArithmeticFunction.moebius d : ℝ) *
          ((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ)) := by
    calc _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N ^ 2 + 1),
              if d ^ 2 ∣ n ^ 2 + 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_filter _ _
      _ = ∑ d ∈ Finset.Icc 1 (N ^ 2 + 1), ∑ n ∈ Finset.Icc 1 N,
              if d ^ 2 ∣ n ^ 2 + 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit_D : Finset.Icc 1 D ∪ Finset.Ioc D (N ^ 2 + 1) = Finset.Icc 1 (N ^ 2 + 1) := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj_D : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (N ^ 2 + 1)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  let S_small : ℝ := ∑ d ∈ Finset.Icc 1 D,
    (ArithmeticFunction.moebius d : ℝ) *
      ((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ))
  let S_large : ℝ := ∑ d ∈ Finset.Ioc D (N ^ 2 + 1),
    (ArithmeticFunction.moebius d : ℝ) *
      ((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ))
  have htotal : ((((Finset.Icc 1 N).filter (fun n : ℕ => Squarefree (n ^ 2 + 1))).card : ℝ)) =
      S_small + S_large := by
    rw [hcard_eq, hswap, ← hsplit_D, Finset.sum_union hdisj_D]
  let M_D : ℝ := ∑ d ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * fQ d
  have hTerm1 : |S_small - M_D * (N : ℝ)| ≤ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
    have hdiff : S_small - M_D * (N : ℝ) = ∑ d ∈ Finset.Icc 1 D,
        (ArithmeticFunction.moebius d : ℝ) *
          (((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ)) -
            fQ d * (N : ℝ)) := by
      dsimp [S_small, M_D]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ d ∈ Finset.Icc 1 D,
        |(ArithmeticFunction.moebius d : ℝ) *
          (((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ)) - fQ d * (N : ℝ))| ≤
          (d.divisors.card : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      by_cases hsq : Squarefree d
      · rw [abs_mul]
        have hmu1 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
          rw [abs_pow, abs_neg, abs_one, one_pow]
        rw [hmu1, one_mul]
        have hfQ_eq : fQ d = (rho (d ^ 2) : ℝ) / ((d ^ 2 : ℕ) : ℝ) := by
          dsimp only [fQ]
          split_ifs with hz
          · omega
          · rw [Nat.cast_pow]
        rw [hfQ_eq]
        exact (count_Icc_sq_add_one_approx N (d ^ 2) (Nat.one_le_pow 2 d hd1)).trans
          (by exact_mod_cast rho_sq_le_divisors_card hsq)
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_mul, abs_zero]
        exact Nat.cast_nonneg _
    calc ∑ d ∈ Finset.Icc 1 D, _
        ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) := Finset.sum_le_sum hterm_le
      _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := sum_divisors_card_le D hD_pos
      _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) := by
          have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
            refine Real.log_le_log (by exact_mod_cast hD_pos) ?_
            exact hD_le.trans (by
              have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1 : (1 : ℝ) ≤ (N : ℝ))
                (by norm_num : (2 : ℝ) / 3 ≤ 1)
              rwa [Real.rpow_one] at h)
          exact mul_le_mul hD_le (by linarith) (by linarith [Real.log_nonneg (by exact_mod_cast hD_pos : (1 : ℝ) ≤ (D : ℝ))]) (by positivity)
      _ ≤ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
          have h13 : 1 + Real.log (N : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith only [hlog2]
          nlinarith only [h13, Real.rpow_pos_of_pos hN0 ((2 : ℝ) / 3)]
  have hTerm2 : |(M_D - cQ) * (N : ℝ)| ≤ 12 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hN0.le]
    have hc := happrox_cQ D hD_pos
    have hsqrtD : Real.sqrt ((N : ℝ) ^ ((2 : ℝ) / 3) / 2) ≤ Real.sqrt (D : ℝ) :=
      Real.sqrt_le_sqrt hD_ge_half
    have hsqrt_eq : Real.sqrt ((N : ℝ) ^ ((2 : ℝ) / 3) / 2) =
        (N : ℝ) ^ ((1 : ℝ) / 3) / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
      norm_num
    rw [hsqrt_eq] at hsqrtD
    have h4D : 4 / Real.sqrt (D : ℝ) ≤ 6 / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      calc 4 / Real.sqrt (D : ℝ)
          ≤ 4 / ((N : ℝ) ^ ((1 : ℝ) / 3) / Real.sqrt 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtD
        _ = (4 * Real.sqrt 2) / (N : ℝ) ^ ((1 : ℝ) / 3) := by field_simp
        _ ≤ 6 / (N : ℝ) ^ ((1 : ℝ) / 3) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
              rw [Real.sqrt_le_iff]; norm_num
            linarith
    have hNmul : (6 / (N : ℝ) ^ ((1 : ℝ) / 3)) * (N : ℝ) = 6 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hN0 _).ne',
        mul_assoc, ← Real.rpow_add hN0]
      norm_num
    calc |cQ - M_D| * (N : ℝ)
        ≤ (4 / Real.sqrt (D : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right hc hN0.le
      _ ≤ (6 / (N : ℝ) ^ ((1 : ℝ) / 3)) * (N : ℝ) := mul_le_mul_of_nonneg_right h4D hN0.le
      _ = 6 * (N : ℝ) ^ ((2 : ℝ) / 3) := hNmul
      _ ≤ 12 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
          nlinarith only [hlog2, Real.rpow_pos_of_pos hN0 ((2 : ℝ) / 3)]
  have hTerm3 : |S_large| ≤ 25 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
    dsimp [S_large]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdrop : ∑ d ∈ Finset.Ioc D (N ^ 2 + 1),
          |(ArithmeticFunction.moebius d : ℝ) *
            ((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ))| ≤
        ∑ d ∈ Finset.Ioc D (N ^ 2 + 1),
          ((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ)) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hc_nn : (0 : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hc_nn]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
          rw [abs_pow, abs_neg, abs_one, one_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      nlinarith only [hmu, hc_nn]
    refine hdrop.trans ?_
    let M : ℕ := ⌊2 * (N : ℝ) ^ ((2 : ℝ) / 3)⌋₊
    let P_set := (Finset.Ioc D (N ^ 2 + 1)).sigma (fun d => (Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1))
    let Q_set := (Finset.Icc 1 M).sigma (fun m =>
      (Finset.Icc 1 N).filter (fun n => ∃ d : ℕ, 1 ≤ d ∧ n ^ 2 + 1 = m * d ^ 2))
    have hnat_le : ∑ d ∈ Finset.Ioc D (N ^ 2 + 1),
          ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card ≤
        M * (Nat.log 2 (3 * N) + 1) := by
      have hP : ∑ d ∈ Finset.Ioc D (N ^ 2 + 1),
            ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card = P_set.card :=
        (Finset.card_sigma ..).symm
      have hQ : Q_set.card ≤ M * (Nat.log 2 (3 * N) + 1) := by
        rw [Finset.card_sigma]
        calc ∑ m ∈ Finset.Icc 1 M,
              ((Finset.Icc 1 N).filter (fun n => ∃ d : ℕ, 1 ≤ d ∧ n ^ 2 + 1 = m * d ^ 2)).card
            ≤ ∑ _m ∈ Finset.Icc 1 M, (Nat.log 2 (3 * N) + 1) :=
              Finset.sum_le_sum fun m _ => pell_neg_one_card_le N m hN1
          _ = M * (Nat.log 2 (3 * N) + 1) := by simp
      rw [hP]
      refine le_trans ?_ hQ
      refine Finset.card_le_card_of_injOn (fun p => ⟨(p.2 ^ 2 + 1) / p.1 ^ 2, p.2⟩) ?_ ?_
      · rintro ⟨d, n⟩ hp
        simp only [P_set, Q_set, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc,
          Finset.mem_filter] at hp ⊢
        obtain ⟨⟨hDd, _⟩, ⟨hn1, hnN⟩, hdvd⟩ := hp
        have hd1 : 1 ≤ d := by omega
        let m := (n ^ 2 + 1) / d ^ 2
        have hmul : m * d ^ 2 = n ^ 2 + 1 := Nat.div_mul_cancel hdvd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
        have hmM : m ≤ M := by
          have hmR : (m : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
            have hd_gt : (N : ℝ) ^ ((2 : ℝ) / 3) < (d : ℝ) := by
              have : (D : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : D + 1 ≤ d)
              linarith only [hD_gt, this]
            have hd2_gt : (N : ℝ) ^ ((4 : ℝ) / 3) < (d : ℝ) ^ 2 := by
              have h := pow_lt_pow_left₀ hd_gt (by positivity) (by norm_num : 2 ≠ 0)
              have hr : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((4 : ℝ) / 3) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
              rwa [hr] at h
            have hmulR : (m : ℝ) * (d : ℝ) ^ 2 = (n : ℝ) ^ 2 + 1 := by exact_mod_cast hmul
            have hnum : (n : ℝ) ^ 2 + 1 ≤ 2 * (N : ℝ) ^ 2 := by
              have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
              have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
              nlinarith only [hnN', hN1', Nat.cast_nonneg (α := ℝ) n]
            have hprod : (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) * (N : ℝ) ^ ((4 : ℝ) / 3) = 2 * (N : ℝ) ^ 2 := by
              rw [mul_assoc, ← Real.rpow_add hN0]; norm_num
            have h1 : (m : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hd2_gt.le (Nat.cast_nonneg (α := ℝ) m)
              linarith only [this, hmulR, hnum]
            rw [← hprod] at h1
            exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hN0 _)
          exact Nat.le_floor hmR
        exact ⟨⟨hm1, hmM⟩, ⟨hn1, hnN⟩, d, hd1, hmul.symm⟩
      · rintro ⟨d₁, n₁⟩ hp₁ ⟨d₂, n₂⟩ hp₂ heq
        simp only [P_set, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter] at hp₁ hp₂
        have hn_eq : n₁ = n₂ := by
          have := congrArg Sigma.snd heq; simpa using this
        have hm_eq : (n₁ ^ 2 + 1) / d₁ ^ 2 = (n₂ ^ 2 + 1) / d₂ ^ 2 := congrArg Sigma.fst heq
        have h1 := Nat.div_mul_cancel hp₁.2.2
        have h2 := Nat.div_mul_cancel hp₂.2.2
        rw [hn_eq] at h1 hm_eq
        rw [hm_eq] at h1
        have hm_pos : 0 < (n₂ ^ 2 + 1) / d₂ ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hp₂.2.2)
            (by have hd2 : 0 < d₂ := Nat.zero_lt_of_lt hp₂.1.1; positivity)
        have hsq_eq : d₁ ^ 2 = d₂ ^ 2 := Nat.eq_of_mul_eq_mul_left hm_pos (h1.trans h2.symm)
        have hd_eq : d₁ = d₂ := by nlinarith
        exact Sigma.ext hd_eq (heq_of_eq hn_eq)
    have hcast : ∑ d ∈ Finset.Ioc D (N ^ 2 + 1),
          ((((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n ^ 2 + 1)).card : ℝ)) ≤
        (M : ℝ) * ((Nat.log 2 (3 * N) : ℝ) + 1) := by
      exact_mod_cast hnat_le
    have hM_le : (M : ℝ) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hlog2_le : (Nat.log 2 (3 * N) : ℝ) + 1 ≤ 12 * Real.log (N : ℝ) := by
      have hpow : 2 ^ Nat.log 2 (3 * N) ≤ 3 * N :=
        Nat.pow_log_le_self 2 (by omega : 3 * N ≠ 0)
      have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hpow :
        ((2 ^ Nat.log 2 (3 * N) : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ))
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by norm_num) hN0.ne'] at hlog
      push_cast at hlog
      have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog3_ub : Real.log (3 : ℝ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      have hL_le : (Nat.log 2 (3 * N) : ℝ) ≤ 2 * (Real.log 3 + Real.log (N : ℝ)) := by
        nlinarith only [hlog, hlog2_lb, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (3 * N))]
      have hN_log3 : Real.log 3 ≤ 4 * Real.log (N : ℝ) := by linarith only [hlog3_ub, hlog2]
      linarith only [hL_le, hN_log3, hlog2]
    calc ∑ d ∈ Finset.Ioc D (N ^ 2 + 1), _
        ≤ (M : ℝ) * ((Nat.log 2 (3 * N) : ℝ) + 1) := hcast
      _ ≤ (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) * (12 * Real.log (N : ℝ)) :=
          mul_le_mul hM_le hlog2_le (by positivity) (by positivity)
      _ ≤ 25 * (N : ℝ) ^ ((2 : ℝ) / 3) * Real.log (N : ℝ) := by
          nlinarith only [Real.rpow_pos_of_pos hN0 ((2 : ℝ) / 3), hlog2]
  rw [htotal]
  have hid : S_small + S_large - cQ * (N : ℝ) =
      (S_small - M_D * (N : ℝ)) + (M_D - cQ) * (N : ℝ) + S_large := by ring
  rw [hid]
  have ht1 := abs_add_le ((S_small - M_D * (N : ℝ)) + (M_D - cQ) * (N : ℝ)) S_large
  have ht2 := abs_add_le (S_small - M_D * (N : ℝ)) ((M_D - cQ) * (N : ℝ))
  linarith only [ht1, ht2, hTerm1, hTerm2, hTerm3]

end
end Conjectures.Goldbach.Estermann1931Mirsky1949Aux
