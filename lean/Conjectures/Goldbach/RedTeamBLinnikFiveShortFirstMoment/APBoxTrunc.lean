import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APProgression
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APBoxDecay

/-! Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSumTrunc), retaining the fixed progression in both frequencies. -/

noncomputable section
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
namespace Five.AP

private theorem scale_region {X Q V U g c d b : ℕ}
    (hX : 1 ≤ X) (hg : 1 ≤ g)
    (hvol : (g:ℝ)*Q*V*U ≤ 8*(X:ℝ)^2)
    (hc : c ∈ Ioc (Q/2) Q) (hd : d ∈ Ioc (V/2) V)
    (hb : b ∈ Ioc (U/2) U) :
    0 < scale X g c d b ∧ 1 ≤ 8*(X:ℝ)*scale X g c d b ∧
    (X:ℝ)^(0.000001:ℝ) < ((truncation X g Q V U:ℝ)+1)*scale X g c d b ∧
    scale X g c d b / X ≤ 8 / (Q*V*U:ℝ) := by
  obtain ⟨hc₁,hc₂⟩ := mem_Ioc.mp hc
  obtain ⟨hd₁,hd₂⟩ := mem_Ioc.mp hd
  obtain ⟨hb₁,hb₂⟩ := mem_Ioc.mp hb
  have cp : 0 < c := by omega
  have dp : 0 < d := by omega
  have bp : 0 < b := by omega
  have qp : 0 < Q := by omega
  have vp : 0 < V := by omega
  have up : 0 < U := by omega
  have ha : (g:ℝ)*c*d*b ≤ (g:ℝ)*Q*V*U := by gcongr
  unfold scale
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    convert ha.trans hvol using 1
    ring
  · rw [← mul_div_assoc, lt_div_iff₀ (by positivity), ← div_lt_iff₀ (by positivity)]
    have hlt : (X:ℝ)^(0.000001:ℝ) * Q * V * U * g / X <
        (truncation X g Q V U:ℝ) + 1 := Nat.lt_floor_add_one _
    refine lt_of_le_of_lt ?_ hlt
    calc
      _ ≤ (X:ℝ)^(0.000001:ℝ) * (g*Q*V*U) / X := by gcongr
      _ = _ := by ring
  · have h1 : (Q:ℝ) ≤ 2*c := by exact_mod_cast (show Q ≤ 2*c by omega)
    have h2 : (V:ℝ) ≤ 2*d := by exact_mod_cast (show V ≤ 2*d by omega)
    have h3 : (U:ℝ) ≤ 2*b := by exact_mod_cast (show U ≤ 2*b by omega)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (X:ℝ) * ((2*c)*(2*d)*(2*b)) := by gcongr
      _ = 8 * ((1:ℝ)*c*d*b*X) := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hg

private theorem shell_small {Q V U : ℕ} (hQ : 1 ≤ Q) (hV : 1 ≤ V) (hU : 1 ≤ U)
    (α β γ : ℕ → ℂ) (hα : ∀ c, ‖α c‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1)
    (hγ : ∀ b, ‖γ b‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (P : ℕ → ℕ → ℕ → ℂ)
    (hP : ∀ c ∈ Ioc (Q/2) Q, ∀ d ∈ Recip.units c (V/2) V,
      ∀ b ∈ Recip.units c (U/2) U, ‖P c d b‖ ≤ C/(Q*V*U:ℝ)) :
    ‖shell Q V U α β γ P‖ ≤ C := by
  unfold shell
  have hcount (c : ℕ) (hc : c ∈ Ioc (Q/2) Q) (d : ℕ) (hd : d ∈ Recip.units c (V/2) V) :
      ‖∑ b ∈ Recip.units c (U/2) U, α c * β d * γ b * P c d b‖ ≤
        U * (C/(Q*V*U:ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Recip.units c (U/2) U, C/(Q*V*U:ℝ) := by
        refine sum_le_sum fun b hb => ?_
        rw [norm_mul, norm_mul, norm_mul]
        apply le_trans _ (hP c hc d hd b hb)
        apply mul_le_of_le_one_left (norm_nonneg _)
        calc
          _ ≤ (1:ℝ)*1*1 := by gcongr; exact hα _; exact hβ _; exact hγ _
          _ = _ := by norm_num
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact Recip.units_card_le _ _ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ Ioc (Q/2) Q, ∑ _ ∈ Recip.units c (V/2) V,
        U * (C/(Q*V*U:ℝ)) := sum_le_sum fun c hc =>
      (norm_sum_le _ _).trans (sum_le_sum (hcount c hc))
    _ ≤ (Q*V:ℝ) * (U * (C/(Q*V*U:ℝ))) := by
      simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum]
      gcongr
      exact_mod_cast card_outer Q V
    _ = _ := by field_simp

theorem block_compare (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X g Q V U : ℕ} {h : ℤ},
      1 ≤ X → 1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U →
      (g:ℤ) ∣ h → (g:ℝ)*(M*Q:ℕ)*V*U ≤ 8*(X:ℝ)^2 →
      ∀ α β γ : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      let H := truncation X g (M*Q) V U
      let F := amp w ((h:ℝ)/X)
      ‖block (err M s w X h) g Q V U α β γ -
        shell Q V U α β γ (tone M s (h/g) X g H F) -
        shell Q V U α β γ (tone M (-(s:ℤ)) (-(h/g)) X g H (fun t => F (-t)))‖ ≤ 8*C := by
  obtain ⟨C,hC,ht⟩ := tail_bound w
  refine ⟨C,hC,?_⟩
  intro X g Q V U h hX hg hQ hV hU hgh hv α β γ hα hβ hγ H F
  let P (c d b : ℕ) := err M s w X h (g*c) (g*(d*b)) -
    tone M s (h/g) X g H F c d b - tone M (-(s:ℤ)) (-(h/g)) X g H (fun t => F (-t)) c d b
  have hCP : 0 ≤ 8*C := by linarith
  have hP : ∀ c ∈ Ioc (Q/2) Q, ∀ d ∈ Recip.units c (V/2) V,
      ∀ b ∈ Recip.units c (U/2) U, ‖P c d b‖ ≤ 8*C/(Q*V*U:ℝ) := by
    intro c hc d hd b hb
    by_cases hgood : (g*c).Coprime M ∧ (g*(d*b)).Coprime M
    swap
    · simp only [P,err,tone,ite_eq_right hgood,sub_self,norm_zero]
      positivity
    have hm : M*c ∈ Ioc (M*Q/2) (M*Q) := by
      obtain ⟨hcl,hcu⟩ := mem_Ioc.mp hc
      have hr := Nat.mul_lt_mul_of_pos_left (show Q < 2*c by omega) hM
      rw [mul_left_comm M 2] at hr
      exact mem_Ioc.mpr ⟨by omega, Nat.mul_le_mul_left M hcu⟩
    obtain ⟨hz,h1,h2,h3⟩ := scale_region hX hg hv hm
      (mem_Ioc.mpr (Recip.mem_units.mp hd).1) (mem_Ioc.mpr (Recip.mem_units.mp hb).1)
    have cp : 1 ≤ c := (Nat.zero_le _).trans_lt (mem_Ioc.mp hc).1
    have dp : 1 ≤ d := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hd).1.1
    have bp : 1 ≤ b := (Nat.zero_le _).trans_lt (Recip.mem_units.mp hb).1.1
    have hh := ht hX hz h1 h2 (progression M s hM w hX hg cp dp bp hgh
      (Recip.mem_units.mp hd).2 (Recip.mem_units.mp hb).2 hgood.1 hgood.2)
    simp only [both, sum_add_distrib, mul_add, sub_add_eq_sub_sub] at hh
    simp only [P,tone,ite_eq_left hgood]
    calc
      _ ≤ C * scale X g (M*c) d b / X := hh
      _ = C * (scale X g (M*c) d b / X) := mul_div_assoc _ _ _
      _ ≤ C * (8/(Q*V*U:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine h3.trans ?_
        have : Q ≤ M*Q := Nat.le_mul_of_pos_left _ hM
        gcongr
      _ = _ := by ring
  have ht' := shell_small hQ hV hU α β γ hα hβ hγ hCP P hP
  simpa only [block,shell,P,mul_sub,sum_sub_distrib] using ht'

end Five.AP
