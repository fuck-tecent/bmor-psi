import Conjectures.Goldbach.AlpogeSmallOddCenterNonvanishing

open Filter Topology

namespace ComplexTable64

def residues (d : ℕ) : Finset ℕ := (Finset.Ico 1 d).filter (fun a => 2*a < d)

noncomputable def root (d k a : ℕ) : ℝ := Real.sqrt ((k*d+a : ℕ) : ℝ)
noncomputable def delta (d k a : ℕ) : ℝ := (root d k a)⁻¹ - (root d k (d-a))⁻¹
noncomputable def correction (d k a : ℕ) : ℝ := (2/(d:ℝ)) * (root d k (d-a) - root d k a)
noncomputable def approx (d k : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ a ∈ residues d, χ (a : ZMod d) * (((∑ n ∈ Finset.range k, delta d n a) + correction d k a : ℝ) : ℂ)
noncomputable def radius (d k : ℕ) : ℝ := ∑ a ∈ residues d, delta d k a

theorem root_top {d : ℕ} (hd : 0 < d) (a : ℕ) :
    Tendsto (fun k => root d k a) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  simp only [Nat.cast_add, Nat.cast_mul]
  exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right (Nat.cast_nonneg a))
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hd))

theorem root_diff_zero {d : ℕ} (hd : 0 < d) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    Tendsto (fun k => root d k b - root d k a) atTop (𝓝 0) := by
  have top : Tendsto (fun k => root d k b + root d k a) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right (Real.sqrt_nonneg _)) (root_top hd b)
  have h := (tendsto_inv_atTop_zero.comp top).const_mul ((b:ℝ) - a)
  rw [mul_zero] at h
  convert h using 1
  funext k
  have hpos : 0 < root d k a := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k*d+a))
  have hden : 0 < root d k b + root d k a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hpos
  have hb2 := Real.sq_sqrt (x := ((k*d+b : ℕ):ℝ)) (by positivity)
  have ha2 := Real.sq_sqrt (x := ((k*d+a : ℕ):ℝ)) (by positivity)
  change root d k b ^ 2 = _ at hb2
  change root d k a ^ 2 = _ at ha2
  push_cast at hb2 ha2
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [← div_eq_mul_inv, eq_div_iff hden.ne']
  nlinarith only [hb2,ha2]

theorem correction_zero {d a : ℕ} (hd : 0 < d) (ha : 0 < a) :
    Tendsto (fun k => correction d k a) atTop (𝓝 0) := by
  simpa only [correction, mul_zero] using (root_diff_zero hd ha (d-a)).const_mul (2/(d:ℝ))

theorem radius_zero {d : ℕ} (hd : 0 < d) : Tendsto (radius d) atTop (𝓝 0) := by
  have h (a : ℕ) : Tendsto (fun k => delta d k a) atTop (𝓝 0) := by
    simpa only [delta, sub_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (root_top hd a)).sub (tendsto_inv_atTop_zero.comp (root_top hd (d-a)))
  change Tendsto (fun k => ∑ a ∈ residues d, delta d k a) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (residues d) (fun a _ => h a)

end ComplexTable64

open Filter Topology

namespace ComplexTable64

theorem approx_tendsto {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ho : χ.Odd) :
    Tendsto (fun K => approx d K χ) atTop (𝓝 (χ.LFunction (1/2))) := by
  classical
  rw [OddCenter.central_eq_half χ ho]
  unfold approx
  apply tendsto_finsetSum
  intro a ha
  obtain ⟨haI, hsmall⟩ := Finset.mem_filter.mp ha
  have ha0 : 0 < a := (Finset.mem_Ico.mp haI).1
  have hsum : Tendsto (fun K => ∑ n ∈ Finset.range K, (delta d n a : ℂ)) atTop
      (𝓝 (2 * OddCenter.weight d (a : ZMod d))) :=
    (OddCenter.delta_HasSum ha0 hsmall.le).tendsto_sum_nat
  have hcorr : Tendsto (fun K => (correction d K a : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (correction_zero (NeZero.pos d) ha0)
  simpa only [Complex.ofReal_add, Complex.ofReal_sum, add_zero] using
    (hsum.add hcorr).const_mul (χ (a : ZMod d))

theorem exists_cutoff {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ho : χ.Odd)
    (hne : χ.LFunction (1/2) ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ radius d K < ‖approx d K χ‖ := by
  have hlt := (radius_zero (NeZero.pos d)).eventually_lt (approx_tendsto χ ho).norm
    (norm_pos_iff.mpr hne)
  exact ((eventually_gt_atTop (0 : ℕ)).and hlt).exists

end ComplexTable64

namespace ComplexTable64

theorem im_zero_at_mod_zero (χ : DirichletCharacter ℂ 0) (ho : χ (-1) = -1) (a : ZMod 0) :
    (χ a).im = 0 := by
  by_cases h : IsUnit a
  · obtain ha | ha := (Int.isUnit_iff.mp (show IsUnit (a : ℤ) from h))
    · change a = (1 : ZMod 0) at ha
      simp [ha]
    · change a = (-1 : ZMod 0) at ha
      simp [ha, ho]
  · simp [χ.map_nonunit h]

theorem small_mod_odd_impossible {d : ℕ} (hd : d = 1 ∨ d = 2)
    (χ : DirichletCharacter ℂ d) (ho : χ (-1) = -1) : False := by
  have h : (-1 : ZMod d) = 1 := by
    rcases hd with rfl | rfl
    · exact Subsingleton.elim _ _
    · decide
  rw [h, map_one] at ho
  norm_num at ho

end ComplexTable64

theorem Conjectures.Goldbach.AlpogeOddCenterComplexTable64 : (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d : ℕ, d ≤ 64 → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 → (∃ a : ZMod d, (χ a).im ≠ 0) →
      ∃ K : ℕ, 0 < K ∧ radius d K < ‖approximation d K χ‖) := by
  classical
  dsimp only
  intro d hd χ hprim ho hnr
  change ∃ K : ℕ, 0 < K ∧ ComplexTable64.radius d K < ‖ComplexTable64.approx d K χ‖
  by_cases hz : d = 0
  · subst d
    obtain ⟨a, ha⟩ := hnr
    exact (ha (ComplexTable64.im_zero_at_mod_zero χ ho a)).elim
  · let : NeZero d := ⟨hz⟩
    exact ComplexTable64.exists_cutoff χ ho
      (Conjectures.Goldbach.AlpogeSmallOddCenterNonvanishing d hd inferInstance χ hprim ho)
