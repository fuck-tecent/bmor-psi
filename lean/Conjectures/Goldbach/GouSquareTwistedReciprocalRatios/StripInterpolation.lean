import Mathlib

namespace SquareStrip

open Complex.HadamardThreeLines

noncomputable def gaussian (η : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - (η : ℂ)) ^ 2)

noncomputable def stripLoss (l u B : ℝ) : ℝ :=
  Real.exp ((u - l) ^ 2 + B ^ 2 / 4)

theorem stripLoss_pos (l u B : ℝ) : 0 < stripLoss l u B :=
  Real.exp_pos _

theorem polynomial_gaussian_le {l u η B : ℝ} {z : ℂ}
    (hη : l ≤ η ∧ η ≤ u) (hz : l ≤ z.re ∧ z.re ≤ u) (hB : 0 ≤ B) :
    (1 + |z.im|) ^ B * ‖gaussian η z‖ ≤ stripLoss l u B := by
  have hbase : 0 < 1 + |z.im| := by positivity
  have hlog : Real.log (1 + |z.im|) ≤ |z.im| := by
    simpa using Real.log_le_sub_one_of_pos hbase
  have hreal : ((z - (η : ℂ)) ^ 2).re = (z.re - η) ^ 2 - z.im ^ 2 := by
    simp [pow_two, Complex.mul_re]
  have hsq : (z.re - η) ^ 2 ≤ (u - l) ^ 2 := by
    have h₁ : 0 ≤ (u - l) - (z.re - η) := by linarith [hz.2, hη.1]
    have h₂ : 0 ≤ (u - l) + (z.re - η) := by linarith [hz.1, hη.2]
    nlinarith [mul_nonneg h₁ h₂]
  rw [gaussian, stripLoss, Complex.norm_exp, hreal,
    Real.rpow_def_of_pos hbase, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hlog hB, sq_nonneg (|z.im| - B / 2),
    sq_abs z.im]

theorem gaussian_whitened_bound {l u η B M : ℝ} {E : ℂ → ℂ} {z : ℂ}
    (hη : l ≤ η ∧ η ≤ u) (hz : l ≤ z.re ∧ z.re ≤ u)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hf : ‖E z‖ ≤ M * (1 + |z.im|) ^ B) :
    ‖E z * gaussian η z‖ ≤ M * stripLoss l u B := by
  rw [norm_mul]
  calc
    ‖E z‖ * ‖gaussian η z‖ ≤ (M * (1 + |z.im|) ^ B) * ‖gaussian η z‖ :=
      mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = M * ((1 + |z.im|) ^ B * ‖gaussian η z‖) := mul_assoc _ _ _
    _ ≤ M * stripLoss l u B := mul_le_mul_of_nonneg_left (polynomial_gaussian_le hη hz hB) hM

theorem polynomial_three_lines_of_bdd {E : ℂ → ℂ} {l u η B L R : ℝ}
    (hlu : l < u) (hη : l ≤ η ∧ η ≤ u) (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE : DiffContOnCl ℂ E (verticalStrip l u))
    (hbounded : BddAbove ((norm ∘ (fun z => E z * gaussian η z)) '' verticalClosedStrip l u))
    (hleft : ∀ z : ℂ, z.re = l → ‖E z‖ ≤ L * (1 + |z.im|) ^ B)
    (hright : ∀ z : ℂ, z.re = u → ‖E z‖ ≤ R * (1 + |z.im|) ^ B) :
    ‖E (η : ℂ)‖ ≤ stripLoss l u B * L ^ (1 - (η - l) / (u - l)) * R ^ ((η - l) / (u - l)) := by
  let F := fun z : ℂ => E z * gaussian η z
  have hg : Differentiable ℂ (gaussian η) := by
    unfold gaussian
    fun_prop
  have hd : DiffContOnCl ℂ F (verticalStrip l u) :=
    ⟨hE.1.mul hg.differentiableOn, hE.2.mul hg.continuous.continuousOn⟩
  have hl : ∀ z : ℂ, z ∈ Complex.re ⁻¹' ({l} : Set ℝ) → ‖F z‖ ≤ L * stripLoss l u B := by
    intro z hz
    have hr : z.re = l := hz
    exact gaussian_whitened_bound hη ⟨hr.ge, hr.le.trans hlu.le⟩ hB hL (hleft z hr)
  have hu : ∀ z : ℂ, z ∈ Complex.re ⁻¹' ({u} : Set ℝ) → ‖F z‖ ≤ R * stripLoss l u B := by
    intro z hz
    have hr : z.re = u := hz
    exact gaussian_whitened_bound hη ⟨hlu.le.trans hr.ge, hr.le⟩ hB hR (hright z hr)
  have hh := norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := (η : ℂ))
    hlu (show (η : ℂ) ∈ verticalClosedStrip l u from hη) hd hbounded hl hu
  let t := (η - l) / (u - l)
  have hp := stripLoss_pos l u B
  have hw : stripLoss l u B ^ (1 - t) * stripLoss l u B ^ t = stripLoss l u B := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have heq : (L * stripLoss l u B) ^ (1 - t) * (R * stripLoss l u B) ^ t =
      stripLoss l u B * L ^ (1 - t) * R ^ t := by
    rw [Real.mul_rpow hL hp.le, Real.mul_rpow hR hp.le]
    calc
      _ = (stripLoss l u B ^ (1 - t) * stripLoss l u B ^ t) * L ^ (1 - t) * R ^ t := by ring
      _ = _ := by rw [hw]
  change ‖E (η : ℂ)‖ ≤ stripLoss l u B * L ^ (1 - t) * R ^ t
  rw [← heq]
  simpa [F, gaussian, t] using hh

theorem polynomial_three_lines {E : ℂ → ℂ} {l u η B L R : ℝ}
    (hlu : l < u) (hη : l ≤ η ∧ η ≤ u) (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE : DiffContOnCl ℂ E (verticalStrip l u))
    (hgrowth : ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ z : ℂ, l ≤ z.re → z.re ≤ u →
      ‖E z‖ ≤ M * (1 + |z.im|) ^ D)
    (hleft : ∀ z : ℂ, z.re = l → ‖E z‖ ≤ L * (1 + |z.im|) ^ B)
    (hright : ∀ z : ℂ, z.re = u → ‖E z‖ ≤ R * (1 + |z.im|) ^ B) :
    ‖E (η : ℂ)‖ ≤ stripLoss l u B * L ^ (1 - (η - l) / (u - l)) * R ^ ((η - l) / (u - l)) := by
  apply polynomial_three_lines_of_bdd hlu hη hB hL hR hE _ hleft hright
  obtain ⟨M, D, hM, hD, hg⟩ := hgrowth
  refine ⟨M * stripLoss l u D, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact gaussian_whitened_bound hη hz hD hM (hg z hz.1 hz.2)

end SquareStrip
