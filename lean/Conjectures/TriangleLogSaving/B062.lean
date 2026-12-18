import Mathlib

open Set

theorem Conjectures.TriangleLogSaving.B062 : (∀ (θ : ℝ) (T : ℕ → ℝ),
  0 < θ → θ < 1 / 4 → (∀ j : ℕ, 1 ≤ j → (j : ℝ) < T j ∧ T j < (j : ℝ) + 1) →
  let K : ℕ → Set ℂ := fun j =>
    {s : ℂ | θ + (1 / 2 - θ) / ((j : ℝ) + 1) ≤ s.re ∧ s.re ≤ 2 ∧
      |s.im| ≤ T j ∧ 1 / (j : ℝ) ≤ |s.re - 1 / 2|}
  (∀ s : ℂ, (θ < s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2) ↔ ∃ j : ℕ, 1 ≤ j ∧ s ∈ K j) ∧
  (∀ F : ℂ → ℂ, Continuous F →
    ((∀ s : ℂ, θ < s.re → s.re ≤ 2 → s.re ≠ 1 / 2 → F s ≠ 0) ↔
      ∀ j : ℕ, 1 ≤ j → ∃ r : ℝ, 0 < r ∧ ∀ s ∈ K j, r ≤ ‖F s‖)) ∧
  (∀ (F FM : ℂ → ℂ) (j : ℕ) (r : ℝ), 1 ≤ j → 0 < r →
    (∀ s ∈ K j, ‖F s - FM s‖ ≤ r ∧ 2 * r ≤ ‖FM s‖) →
    ∀ s ∈ K j, r ≤ ‖F s‖)) := by

  intro θ T hp hq hT K
  have he (s : ℂ) : (θ < s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2) ↔ ∃ j : ℕ, 1 ≤ j ∧ s ∈ K j := by
    constructor
    · rintro ⟨h,h',hn⟩
      have ds : 0 < |s.re - 1/2| := abs_pos.mpr (sub_ne_zero.mpr hn)
      have dp : 0 < s.re - θ := by linarith
      obtain ⟨j,hj⟩ := exists_nat_gt (max (max (1:ℝ) |s.im|)
        (max ((1/2-θ)/(s.re-θ)) (1/|s.re-1/2|)))
      simp only [max_lt_iff] at hj
      have jp : 0 < (j:ℝ) := by linarith [hj.1.1]
      have jl : 1 ≤ j := by exact_mod_cast hj.1.1.le
      refine ⟨j,jl,?_,h',hj.1.2.le.trans (hT j jl).1.le,?_⟩
      · rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ dp).mp hj.2.1]
      · rw [div_le_iff₀ jp]
        linarith [(div_lt_iff₀ ds).mp hj.2.2]
    · rintro ⟨j,hj,h,h',_,hd⟩
      have jp : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
      have d := div_pos (by linarith : 0 < 1/2-θ) (by positivity : 0 < (j:ℝ)+1)
      refine ⟨by linarith,h',?_⟩
      exact sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) hd))
  refine ⟨he,?_,?_⟩
  · intro F hf
    constructor
    · intro h j hj
      have ck : IsClosed (K j) := by
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            ((isClosed_le Complex.continuous_im.abs continuous_const).inter
              (isClosed_le continuous_const (Complex.continuous_re.sub continuous_const).abs)))
      have cp : IsCompact (K j) := by
        apply (isCompact_closedBall (0:ℂ) (2+T j)).of_isClosed_subset ck
        intro s hs
        have e := (he s).mpr ⟨j,hj,hs⟩
        rw [Metric.mem_closedBall,dist_zero_right]
        apply (Complex.norm_le_abs_re_add_abs_im _).trans
        rw [abs_of_pos (hp.trans e.1)]
        exact add_le_add e.2.1 hs.2.2.1
      by_cases ne : (K j).Nonempty
      · obtain ⟨x,hx,hm⟩ := cp.exists_isMinOn ne hf.norm.continuousOn
        have e := (he x).mpr ⟨j,hj,hx⟩
        exact ⟨‖F x‖,norm_pos_iff.mpr (h x e.1 e.2.1 e.2.2),fun _ hs => hm hs⟩
      · exact ⟨1,one_pos,fun s hs => (ne ⟨s,hs⟩).elim⟩
    · intro h s h₁ h₂ h₃
      obtain ⟨j,hj,hs⟩ := (he s).mp ⟨h₁,h₂,h₃⟩
      obtain ⟨r,hr,hl⟩ := h j hj
      exact norm_pos_iff.mp (hr.trans_le (hl s hs))
  · intro F G j r _ _ h s hs
    obtain ⟨p,q⟩ := h s hs
    rw [norm_sub_rev] at p
    linarith [norm_sub_norm_le (G s) (F s)]