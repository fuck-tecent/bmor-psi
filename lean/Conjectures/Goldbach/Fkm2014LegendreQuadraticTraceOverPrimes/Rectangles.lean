import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Blocks
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Long
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Middle

namespace Fkm2014
open Finset

private lemma box_bound_triv (p A B M N : ℕ) [Fact p.Prime] (a : ℤ)
    (α β : ℕ → ℂ) (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ Ioc A (A+M), ∑ n ∈ Ioc B (B+N), α m*β n*weight p a (m*n)‖ ≤
      (M:ℝ)*N := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Ioc A (A+M), ∑ _n ∈ Ioc B (B+N), (1:ℝ) := by
      apply sum_le_sum
      intro m _
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n _
      simp only [norm_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_weight a (m*n))).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hβ n)).trans (hα m))
    _ = _ := by simp [Nat.card_Ioc]

lemma rectangles (δ : ℝ) (hδ : 0 < δ) : ∃ W : ℝ, 0 < W ∧ RectangleBound W δ := by
  obtain ⟨D,hD,mid⟩ := middle_rect δ hδ
  let W := max 11 D
  have hW : 11 ≤ W := le_max_left ..
  have hWD : D ≤ W := le_max_right ..
  refine ⟨W,lt_of_lt_of_le (by norm_num : (0:ℝ)<11) hW,?_⟩
  intro p X K L A B hp hp3 hx hxp hK hL haK hbL hKL hk hl a ha α β hα hβ
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : 0 < (p:ℝ) := by positivity
  have hpδ : 1 ≤ (p:ℝ)^δ := Real.one_le_rpow hp1 hδ.le
  have hcoef : 11 ≤ W*(p:ℝ)^δ := hW.trans (le_mul_of_one_le_right (by linarith) hpδ)
  have hcoef1 : 1 ≤ W*(p:ℝ)^δ := by linarith
  have ordered (A B M N : ℕ) (hm : 0<M) (hn : 0<N) (ham : A+M<p) (hbn : B+N<p)
      (hNM : N ≤ M) (hMN : M*N ≤ X) (hnmin : (p:ℝ)^(1/8:ℝ) ≤ 4*N)
      (f g : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1) :
      ‖∑ m ∈ Ioc A (A+M), ∑ n ∈ Ioc B (B+N), f m*g n*weight p a (m*n)‖ ≤
      W*(p:ℝ)^δ*scale p X := by
    have hmr : 0 < (M:ℝ) := by exact_mod_cast hm
    have hnr : 0 < (N:ℝ) := by exact_mod_cast hn
    have hY : 0 < (M:ℝ)*N := mul_pos hmr hnr
    have hYp : (M:ℝ)*N ≤ p := by exact_mod_cast hMN.trans hxp
    have ht := scale_nonneg hp0.le hY.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (scale_mono hp0.le hY.le (show (M:ℝ)*N ≤ X by exact_mod_cast hMN)) (by linarith : 0≤W*(p:ℝ)^δ))
    by_cases hbig : (p:ℝ)^(3/4:ℝ) ≤ (M:ℝ)*N
    · by_cases hnbig : (p:ℝ)^(1/4:ℝ) ≤ N
      · exact (mid p A B M N hp3 hm hn ham hbn hNM (hMN.trans hxp) hbig hnbig a ha f g hf hg).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWD (by positivity)) ht)
      · have hh := long_scale hp1 hmr hnr hbig hYp hnmin (le_of_not_ge hnbig)
            (weight_long_gram hp3 a ha A B M N ham hbn f g hf hg)
        exact hh.trans (mul_le_mul_of_nonneg_right hcoef ht)
    · exact (box_bound_triv p A B M N a f g hf hg).trans
          ((small_scale hp0 hY (le_of_not_ge hbig)).trans (le_mul_of_one_le_left ht hcoef1))
  by_cases h : L ≤ K
  · exact ordered A B K L hK hL haK hbL h hKL hl α β hα hβ
  · rw [sum_comm]
    have eqn (i j : ℕ) : α i*β j*weight p a (i*j) = β j*α i*weight p a (j*i) := by
      rw [mul_comm (α i), Nat.mul_comm]
    simp_rw [eqn]
    exact ordered B A L K hL hK hbL haK (le_of_not_ge h) (Nat.mul_comm K L ▸ hKL)
      hk β α hβ hα

end Fkm2014
