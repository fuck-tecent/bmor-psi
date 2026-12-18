import Mathlib

namespace LC3
open Finset Filter

namespace HarmAux

noncomputable def Y (N : ℕ) := (N:ℝ)^((23:ℝ)/1000)
noncomputable def D (N : ℕ) := (Icc 1 (2*N)).filter (fun d => d = 1 ∨ Y N < (d.minFac:ℝ))
noncomputable def small (N : ℕ) := Icc 1 ⌊Y N⌋₊

lemma Y_le {N : ℕ} (hn : 1 ≤ N) : Y N ≤ (N:ℝ) := by
  simpa only [Y,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (N:ℝ) by exact_mod_cast hn) (by norm_num : (23:ℝ)/1000 ≤ 1)

lemma D_pos {N d : ℕ} (h : d ∈ D N) : 0 < d :=
  (mem_Icc.mp (mem_filter.mp h).1).1

lemma sm_pos {N s : ℕ} (h : s ∈ small N) : 0 < s :=
  (mem_Icc.mp h).1

lemma coprime {N d s : ℕ} (hd : d ∈ D N) (hs : s ∈ small N) : d.Coprime s := by
  rcases (mem_filter.mp hd).2 with he|ht
  · simp [he]
  · apply Nat.coprime_of_dvd
    intro p hp hpd hps
    have hle := ((Nat.minFac_le_of_dvd hp.two_le hpd).trans
      (Nat.le_of_dvd (sm_pos hs) hps)).trans (mem_Icc.mp hs).2
    exact (not_le_of_gt ht) ((Nat.cast_le.mpr hle).trans
      (Nat.floor_le (by unfold Y; positivity)))

lemma prod_inj (N : ℕ) :
    Set.InjOn (fun a : ℕ × ℕ => a.1 * a.2) ↑(D N ×ˢ small N) := by
  rintro ⟨d,s⟩ h ⟨d',s'⟩ h' he
  obtain ⟨hd,hs⟩ := mem_product.mp h
  obtain ⟨hd',hs'⟩ := mem_product.mp h'
  change d*s = d'*s' at he
  have hdv : d ∣ d' := (coprime hd hs').dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right d s : d ∣ d'*s')
  have hdv' : d' ∣ d := (coprime hd' hs).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right d' s' : d' ∣ d*s)
  have heq : d = d' := Nat.dvd_antisymm hdv hdv'
  subst d'
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (D_pos hd) he)

lemma prod_subset {N : ℕ} (hN : 1 ≤ N) :
    (D N ×ˢ small N).image (fun a => a.1 * a.2) ⊆ Icc 1 (2*N*N) := by
  intro m hm
  obtain ⟨⟨d,s⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hd,hs⟩ := mem_product.mp h
  have hs' : s ≤ N := (mem_Icc.mp hs).2.trans (Nat.floor_le_of_le (Y_le hN))
  exact mem_Icc.mpr ⟨Nat.mul_pos (D_pos hd) (sm_pos hs),
    Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hd).1).2 hs'⟩

lemma reciprocal (n : ℕ) : (∑ i ∈ Icc 1 n, (1:ℝ)/(i:ℝ)) = (harmonic n:ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp

lemma prod_bound {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ D N, (1:ℝ)/(d:ℝ)) * (harmonic ⌊Y N⌋₊:ℝ) ≤ (harmonic (2*N*N):ℝ) := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (1:ℝ)/(i:ℝ))
    (prod_subset hN) (fun _ _ _ => by positivity)
  rw [sum_image (prod_inj N), sum_product, reciprocal] at h
  rw [← reciprocal, sum_mul]
  simp_rw [mul_sum]
  simpa only [small,Nat.cast_mul,one_div,mul_inv] using h

lemma harm_small {N : ℕ} (hN : 1 ≤ N) :
    (23:ℝ)/1000 * Real.log N ≤ (harmonic ⌊Y N⌋₊:ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [← Real.log_rpow hp]
  apply le_trans _ (log_add_one_le_harmonic ⌊Y N⌋₊)
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one (Y N)).le

lemma harm_large {N : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    (harmonic (2*N*N):ℝ) ≤ 4 * Real.log N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (harmonic_le_one_add_log (2*N*N)).trans
  push_cast
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul (by norm_num) hp.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma bound {N : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    (∑ d ∈ D N, (1:ℝ)/(d:ℝ)) ≤ 200 := by
  have hh := harm_small hN
  have hx : 0 < (harmonic ⌊Y N⌋₊:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ hx
  exact ((prod_bound hN).trans (harm_large hN hl)).trans (by linarith)

end HarmAux

theorem badHarm : ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ (Finset.Icc 1 (2*N)).filter
      (fun d => d = 1 ∨ (N:ℝ)^((23:ℝ)/1000) < (d.minFac:ℝ)), (1:ℝ)/(d:ℝ)) ≤ 200 := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 1)] with N hN hl
  exact HarmAux.bound hN hl

end LC3
