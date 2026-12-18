import Conjectures.TriangleLogSaving.Lc3.PCont

noncomputable section
namespace TwP
open Complex MeasureTheory Set Filter Goldbach GoldbachSmoothing
open scoped Topology

lemma scalar_bound (B K J : ℝ) (hB : 4 ≤ B) (hK : 0<K) (hJ : 0≤J) :
    let L := Real.log B
    2*((2*Real.exp 1*K*L^3)*Real.log (1+B^3)) +
      2*(2*K*L^2*(3/2-L⁻¹)) + 2*(2*J) ≤ (16*Real.exp 1*K + 6*K + 4*J)*L^4 := by
  intro L
  have hb : 0<B := by linarith
  have hl : 1 ≤ L := logB hB
  have hl0 : 0<L := by linarith
  have ht : Real.log (1+B^3) ≤ 4 * L := by
    have hh : 1 ≤ B^3 := one_le_pow₀ (by linarith)
    have h := Real.log_le_log (by positivity : 0<1+B^3) (show 1+B^3 ≤ B^4 by
      nlinarith only [mul_le_mul_of_nonneg_right hB (by positivity : 0≤B^3),hh])
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have ha := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*Real.exp 1*K*L^3)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 2 ≤ 4 by decide))
    (show 0 ≤ K*6 by positivity)
  have hd := le_mul_of_one_le_right hJ (one_le_pow₀ (n:=4) hl)
  have he : 0 ≤ K*L^2*L⁻¹ := by positivity
  linarith only [ha,hc,hd,he]

theorem mangoldt_bound (hg : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (N : ℕ) (B t : ℝ), 0<N → (N:ℝ)+1≤B → 4≤B → q≤B → |t|≤B →
        ‖∑ n ∈ Finset.range (N+1), a χ t n‖ ≤ C * Real.log B ^ 4 := by
  obtain ⟨K,J,hK,hJ,h⟩ := vertical_formula hg
  refine ⟨16*Real.exp 1*K + 6*K + 4*J,by positivity,?_⟩
  intro q inst χ hχ N B t hN hb hB hq ht
  have hπ : ‖1 / (2 * Real.pi)‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  rw [exact_cut χ hχ N hN t, norm_smul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hπ)
  exact (h q χ hχ N B t hN hb hB hq ht).trans (scalar_bound B K J hB hK hJ)

end TwP
end
