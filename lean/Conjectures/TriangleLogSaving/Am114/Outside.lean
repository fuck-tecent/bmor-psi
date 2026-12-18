import Conjectures.TriangleLogSaving.Am114.Expansion
namespace MEdge
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped ComplexConjugate
noncomputable section

def gate (T s : ℝ) := (Icc (0:ℝ) T).indicator (fun _ => (1:ℝ)) s

def localPrime (x T s : ℝ) := (Icc (0:ℝ) T).indicator (fun r => primes x (-r)) s

def tailMass (a s : ℝ) := 1/(4+(s-a)^2)

def tax (x T s : ℝ) := gate T s + 4*x*(tailMass 0 s+tailMass T s)

theorem gate_nn (T s : ℝ) : 0 ≤ gate T s := by
  unfold gate; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem tail_nn (a s : ℝ) : 0 ≤ tailMass a s := by unfold tailMass; positivity

theorem tail_l2 (a s : ℝ) : (1/(1+|s-a|))^2 ≤ 4*tailMass a s := by
  unfold tailMass
  rw [div_pow, one_pow,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+|s-a|)^2) (by positivity : 0 < 4+(s-a)^2)).mpr
  nlinarith [abs_nonneg (s-a), sq_abs (s-a)]

theorem tax_bound {x : ℝ} (hx : 0 ≤ x) (T s : ℝ) :
    (gate T s+Real.sqrt x*capAt T s)^2 ≤ 3*tax x T s := by
  have hg : gate T s ^2 = gate T s := by
    unfold gate; by_cases h : s ∈ Icc (0:ℝ) T <;> simp [h]
  have h3 (a b c : ℝ) : (a+(b+c))^2 ≤ 3*(a^2+(b^2+c^2)) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  rw [capAt,mul_add,tax]
  apply (h3 _ _ _).trans
  rw [hg,mul_pow,mul_pow,Real.sq_sqrt hx,←mul_add,mul_comm 4 x,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ hx
  rw [mul_add]
  exact add_le_add (by simpa using tail_l2 0 s) (tail_l2 T s)

theorem gate_int (T : ℝ) : Integrable (gate T) := by
  exact (continuous_const.integrableOn_Icc (a:=(0:ℝ)) (b:=T)).integrable_indicator
    measurableSet_Icc

theorem tax_int (x T : ℝ) : Integrable (tax x T) :=
  (gate_int T).add (((integrable_cauchy_shift 0).add (integrable_cauchy_shift T)).const_mul _)

theorem tax_integral {T x : ℝ} (ht : 0 ≤ T) (hx : T ≤ x) :
    (∫ s, tax x T s) ≤ (1+4*Real.pi)*x := by
  have hi : ∀ a : ℝ, Integrable (tailMass a) := fun a => integrable_cauchy_shift a
  have hg : (∫ s, gate T s) = T := by
    exact (integral_indicator measurableSet_Icc).trans (by
      simp [Real.volume_real_Icc_of_le ht])
  unfold tax
  have hh : Integrable (fun s => 4*x*(tailMass 0 s+tailMass T s)) := ((hi 0).add (hi T)).const_mul _
  rw [integral_add (gate_int T) hh,hg,
    integral_const_mul,integral_add (hi 0) (hi T)]
  unfold tailMass
  rw [integral_four_add_sq, integral_four_add_sq]
  linarith

theorem prime_symm (x s : ℝ) : primes x (-s) = conj (primes x s) := by
  unfold primes
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,wave,wave,←Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast;congr 2;ring

theorem local_eq (x T : ℝ) :
    (fun s => ‖localPrime x T s‖^2) =
    (Icc (0:ℝ) T).indicator (fun s => ‖primes x s‖^2) := by
  ext s
  by_cases h : s ∈ Icc (0:ℝ) T <;> simp [localPrime,h,prime_symm]

theorem local_int (x T : ℝ) : Integrable (fun s => ‖localPrime x T s‖^2) := by
  rw [local_eq]
  exact ((primes_cont x).norm.pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem local_integral (x T : ℝ) : (∫ s, ‖localPrime x T s‖^2) = mean x T := by
  rw [local_eq, integral_indicator measurableSet_Icc, mean]

theorem outer_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s ∉ Icc (0:ℝ) T,
    ‖cut Z (Real.log x) T s‖ ≤ K*(Real.sqrt x*capAt T s) := by
  obtain ⟨C,hC,ho⟩ := in_cauchy_outside_pointwise Z rh
  refine ⟨12*C,by positivity,?_⟩
  intro T x ht hx s hs
  have hx1 : 1 ≤ x := by linarith
  have hl : Real.log (T+3) ≤ 6*Real.sqrt x :=
    (Real.log_le_log (by linarith : 0 < T+3) (by linarith : T+3 ≤ x+3)).trans (scalar_aux hx1).2.2
  have hT : 2 ≤ T := by linarith
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun n _ => core_bound (Real.log x) s (Z.zero n).im)).trans
  rw [←Finset.mul_sum]
  rcases (not_and_or.mp (show ¬ (0 ≤ s ∧ s ≤ T) from hs)) with h|h
  · have hneg := lt_of_not_ge h
    apply (mul_le_mul_of_nonneg_left ((ho T hT).1 s hneg) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [capAt,abs_of_neg hneg]
    calc
      _ ≤ 2*(C*(6*Real.sqrt x)/(1+ -s)) := by
        have : 0 < -s := neg_pos.mpr hneg
        gcongr
      _ = 12*C*(Real.sqrt x*(1/(1+ -s))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hpos := lt_of_not_ge h
    apply (mul_le_mul_of_nonneg_left ((ho T hT).2 s hpos) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [capAt,abs_of_pos (sub_pos.mpr hpos)]
    calc
      _ ≤ 2*(C*(6*Real.sqrt x)/(1+(s-T))) := by
        have : 0 < s-T := sub_pos.mpr hpos
        gcongr
      _ = 12*C*(Real.sqrt x*(1/(1+(s-T)))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

theorem all_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s : ℝ,
    ‖localPrime x T s + cut Z (Real.log x) T s‖^2 ≤ K * tax x T s := by
  obtain ⟨C,hC,hc⟩ := inner_estimate Z rh
  obtain ⟨D,hD,hd⟩ := outer_estimate Z rh
  refine ⟨3*(C+D)^2,by positivity,?_⟩
  intro T x ht hx s
  have hx0 : 0 ≤ x := by linarith
  have hn := capAt_nn T s
  have hg := gate_nn T s
  have h : ‖localPrime x T s + cut Z (Real.log x) T s‖ ≤
      (C+D)*(gate T s+Real.sqrt x*capAt T s) := by
    by_cases hs : s ∈ Icc (0:ℝ) T
    · simp only [localPrime,gate,indicator_of_mem hs]
      exact (hc T x ht hx s hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity))
    · simp only [localPrime,gate,indicator_of_notMem hs,zero_add]
      exact (hd T x ht hx s hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow,mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left (tax_bound hx0 T s) (by positivity)

end
end MEdge
