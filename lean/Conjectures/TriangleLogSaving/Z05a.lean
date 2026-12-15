import Mathlib

open Finset Filter Topology

theorem Conjectures.TriangleLogSaving.Z05a : (∀ (m : ℕ) (t : ℝ) (φ : Fin m → ℝ → ℝ),
  0 < t →
  (∀ j : Fin m, Differentiable ℝ (φ j)) →
  (∀ j : Fin m, ∀ x ∈ Set.Icc t (2 * t), 0 ≤ φ j x ∧ φ j x ≤ 1) →
  (∀ x ∈ Set.Icc t (2 * t),
    (Finset.univ.filter (fun j : Fin m => φ j x ≠ 0)).card ≤ 2) →
  (∀ j : Fin m, ∀ x ∈ Set.Icc t (2 * t),
    |deriv (φ j) x| ≤ 8 / Real.sqrt t) →
  (∀ x ∈ Set.Icc t (2 * t), ∑ j : Fin m, (φ j x) ^ 2 = 1) →
  ∀ γ γ' : ℝ, γ ∈ Set.Icc t (2 * t) → γ' ∈ Set.Icc t (2 * t) →
    |1 - ∑ j : Fin m, φ j γ * φ j γ'| ≤
      128 * min (1 : ℝ) (|γ - γ'| ^ 2 / γ)) := by
  intro m t φ ht hd hp hs hb hn a b ha hB
  let d := fun j => φ j a - φ j b
  let D := ∑ j, d j ^ 2
  let g := fun x => ∑ j, d j * φ j x
  have pos : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have gap : g a - g b = D := by
    unfold g D
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold d
    ring
  have iden : D = 2 * (1 - ∑ j, φ j a * φ j b) := by
    have he : D = ∑ j, (φ j a ^ 2 + φ j b ^ 2 - 2 * (φ j a * φ j b)) := by
      apply sum_congr rfl
      intro j _
      unfold d
      ring
    rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, hn _ ha, hn _ hB]
    ring
  have gd : ∀ x : ℝ, HasDerivAt g (∑ j, d j * deriv (φ j) x) x := by
    intro x
    exact HasDerivAt.fun_sum (A := fun j y => d j * φ j y)
      (fun j _ => ((hd j x).hasDerivAt).const_mul _)
  have gc : Differentiable ℝ g := fun x => (gd x).differentiableAt
  have gbound (x : ℝ) (hx : x ∈ Set.Ioo t (2*t)) : (deriv g x)^2 ≤ D * (128/t) := by
    have hx' : x ∈ Set.Icc t (2*t) := ⟨hx.1.le,hx.2.le⟩
    let S := univ.filter (fun j => φ j x ≠ 0)
    have hsum : (∑ j, (deriv (φ j) x)^2) = ∑ j ∈ S, (deriv (φ j) x)^2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      have he : φ j x = 0 := by simpa [S] using hj
      have hm : IsLocalMin (φ j) x := by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
        exact he.trans_le (hp j y hy).1
      rw [hm.deriv_eq_zero]
      norm_num
    have hd2 : (∑ j, (deriv (φ j) x)^2) ≤ 128/t := by
      rw [hsum]
      calc
        _ ≤ ∑ _j ∈ S, 64/t := by
          apply sum_le_sum
          intro j _
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hb j x hx') 2
          rw [sq_abs, div_pow, Real.sq_sqrt ht.le] at hsq
          norm_num at hsq
          exact hsq
        _ = (S.card:ℝ) * (64/t) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * (64/t) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show S.card ≤ 2 from hs x hx')) (by positivity)
        _ = _ := by ring
    rw [(gd x).deriv]
    exact (sum_mul_sq_le_sq_mul_sq univ d (fun j => deriv (φ j) x)).trans
      (mul_le_mul_of_nonneg_left hd2 pos)
  have mvt : ∀ u v : ℝ, u ∈ Set.Icc t (2*t) → v ∈ Set.Icc t (2*t) → u < v →
      (g v - g u)^2 ≤ D * (128/t) * (v-u)^2 := by
    intro u v hu hv huv
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope g huv gc.continuous.continuousOn gc.differentiableOn
    have h := gbound x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
    rw [he, div_pow] at h
    exact (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr huv))).mp h
  have hsq : D^2 ≤ D * (128/t) * (a-b)^2 := by
    rcases lt_trichotomy a b with h|h|h
    · rw [show D^2 = (g b - g a)^2 by rw [← gap]; ring, show (a-b)^2 = (b-a)^2 by ring]
      exact mvt a b ha hB h
    · have hz : D = 0 := by rw [← gap, h, sub_self]
      simp [hz]
    · have := mvt b a hB ha h
      rwa [gap] at this
  have hsml : D ≤ 128/t * (a-b)^2 := by
    rcases pos.eq_or_lt with h|h
    · rw [← h]; positivity
    · rw [sq, mul_assoc] at hsq
      exact le_of_mul_le_mul_left hsq h
  have hnon : 0 ≤ 1 - ∑ j, φ j a * φ j b := by linarith
  rw [abs_of_nonneg hnon, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 128), le_min_iff, sq_abs]
  constructor
  · have hz : 0 ≤ ∑ j, φ j a * φ j b := sum_nonneg fun j _ =>
      mul_nonneg (hp j _ ha).1 (hp j _ hB).1
    linarith
  · have ha0 : 0 < a := ht.trans_le ha.1
    have hc : 128/t ≤ 2 * (128/a) := by
      field_simp
      linarith [ha.2]
    rw [show 128 * ((a-b)^2 / a) = (128/a) * (a-b)^2 by ring]
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (a-b))]
