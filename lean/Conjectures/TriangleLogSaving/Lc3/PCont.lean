import Conjectures.TriangleLogSaving.Lc3.PKernel
import Conjectures.TriangleLogSaving.Lc3.PRect

noncomputable section
namespace TwP
open Complex MeasureTheory Set Filter Goldbach GoldbachSmoothing
open scoped Topology

lemma vertical_formula (hg : GRH) :
    ∃ K J : ℝ, 0<K ∧ 0≤J ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (N : ℕ) (B t : ℝ), 0<N → (N:ℝ)+1≤B → 4≤B → q≤B → |t|≤B →
      let L := Real.log B
      ‖∫ u : ℝ, ff χ N t (((3/2:ℝ):ℂ) + u*I)‖ ≤
        2*((2*Real.exp 1*K*L^3)*Real.log (1+B^3)) +
          2*(2*K*L^2*(3/2-L⁻¹)) + 2*(2*J) := by
  obtain ⟨K,hK,hk⟩ := ld_est hg
  obtain ⟨J,hJ,hj⟩ := ld_right
  refine ⟨K,J,hK,hJ,?_⟩
  intro q inst χ hχ N B t hN hb hB hq ht L
  have h0 : 0<B := by linarith
  have hL : 1≤L := logB hB
  have hl : 0 < L := by linarith
  have hli : 0 < L⁻¹ := by positivity
  have hle : L⁻¹ ≤ 3/2 :=
    (inv_le_one_of_one_le₀ hL).trans (by norm_num)
  have ht3 : 0<B^3 := by positivity
  refine rectangle _ _ _ _ _ _ _ hle ht3 (by positivity) ?_ (ff_int χ hχ N hN t) ?_ ?_ ?_
  · intro z hz _
    exact (ff_ana χ N hN t hg z (hli.trans_le hz)).differentiableAt
  · intro u hu
    let s := ((L⁻¹:ℝ):ℂ) + u * I
    have ha : s.re = L⁻¹ := by simp [s]
    have hi : s.im = u := by simp [s]
    have hd := hk q χ B t s hB hq ht ha.ge (ha.le.trans hle) (by rw [hi]; exact hu)
    have hw := kernel_left N hN B hB hb s ha
    rw [hi] at hw
    unfold ff
    rw [norm_mul,norm_neg]
    apply (mul_le_mul hd hw (norm_nonneg _) (by positivity)).trans
    change K * L ^ 2 * (2 * Real.exp 1 * L / (1 + |u|)) ≤ _
    rw [← mul_div_assoc]
    exact le_of_eq (by ring)
  · intro x u hx hx' hu
    let s := (x:ℂ) + u*I
    have ha : s.re=x := by simp [s]
    have hi : s.im=u := by simp [s]
    have hd := hk q χ B t s hB hq ht (hx.trans ha.ge) (ha.le.trans hx')
      (by rw [hi]; exact hu.le)
    have hw := kernel_tail N hN B hb s (ha.le.trans hx') (by rw [hi,hu];exact ht3)
    have hw' : ‖kernel N 1 s‖ ≤ 2 := by
      apply hw.trans
      rw [hi,← sq_abs,hu]
      apply (div_le_iff₀ (by positivity)).mpr
      have ht' : 1≤B^3 := one_le_pow₀ (by linarith)
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ ht' (by decide)) (by norm_num)
    unfold ff
    rw [norm_mul,norm_neg]
    apply (mul_le_mul hd hw' (norm_nonneg _) (by positivity)).trans
    change K * L ^ 2 * 2 ≤ _
    exact le_of_eq (by ring)
  · intro u hu
    let s := ((3/2:ℝ):ℂ) + u*I
    have ha : s.re=3/2 := by simp [s]
    have hi : s.im=u := by simp [s]
    have hd := hj q χ hχ (twist t+s) (by rw [add_re,re_twist,ha]; norm_num)
    have hw := kernel_tail N hN B hb s ha.le (by rw [hi]; exact ht3.trans_le hu)
    rw [hi] at hw
    unfold ff
    rw [norm_mul,norm_neg]
    apply (mul_le_mul hd hw (norm_nonneg _) hJ).trans
    exact le_of_eq (by ring)

end TwP
end
