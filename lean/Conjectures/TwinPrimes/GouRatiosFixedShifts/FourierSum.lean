import Conjectures.TwinPrimes.GouRatiosFixedShifts.Detector

open scoped FourierTransform ComplexConjugate
open Complex Finset MeasureTheory Real
namespace GouFixed
noncomputable section

def character (t y : ℝ) : ℂ := Complex.exp ((-2*(Real.pi:ℂ)*I)*t*y)

theorem character_norm (t y : ℝ) : ‖character t y‖=1 := by
  simp [character, Complex.norm_exp, Complex.mul_re,Complex.mul_im]

theorem character_diff (t a b : ℝ) : character t a * conj (character t b) = character t (a-b) := by
  unfold character
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

def polynomial (s : Finset ℕ) (w : ℕ → ℝ) (X t : ℝ) : ℂ :=
  ∑ n ∈ s, (w n:ℂ)*character t (X*Real.log n)

private lemma polynomial_expand (s : Finset ℕ) (w : ℕ → ℝ) (X t : ℝ) :
    (‖polynomial s w X t‖:ℂ)^2 =
    ∑ n ∈ s, ∑ m ∈ s, ((w n:ℂ)*w m)*character t (X*(Real.log n-Real.log m)) := by
  rw [← Complex.mul_conj',polynomial,map_sum,Finset.sum_mul_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [map_mul,Complex.conj_ofReal,show X*(Real.log n-Real.log m) = X*Real.log n-X*Real.log m by ring,←character_diff]
  ring

theorem weighted_polynomial (s : Finset ℕ) (w : ℕ → ℝ) (X : ℝ) (g : ℝ → ℂ) (hg : Integrable g) :
    (∫ t : ℝ, g t*(‖polynomial s w X t‖:ℂ)^2) =
      ∑ n ∈ s, ∑ m ∈ s, ((w n:ℂ)*w m) * 𝓕 g (X*(Real.log n-Real.log m)) := by
  have hi (y : ℝ) : Integrable (fun t => g t*character t y) := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul
      (show Measurable (fun t => character t y) by unfold character; fun_prop).aestronglyMeasurable) ?_
    exact .of_forall fun t => by simp [character_norm]
  have hFour (y:ℝ) : (∫ t : ℝ, g t*character t y) = 𝓕 g y := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp [character]
    rw [mul_comm (g t)]
    congr 2
    push_cast
    ring
  have heq (t:ℝ) : g t*(‖polynomial s w X t‖:ℂ)^2 =
      ∑ n ∈ s, ∑ m ∈ s, ((w n:ℂ)*w m)*(g t*character t (X*(Real.log n-Real.log m))) := by
    rw [polynomial_expand, Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun m _ => by ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => (hi _).const_mul _)]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun m _ => (hi _).const_mul _)]
  exact sum_congr rfl fun m _ => by rw [integral_const_mul,hFour]

theorem weighted_lobe (s : Finset ℕ) (w : ℕ → ℝ) {X : ℝ} {h m : ℕ}
    (hh : 0 < h) (hX : 0<X)
    (hs : ∀ n ∈ s, X ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+1/(8*((h:ℝ)+1))))
    (g : ℝ → ℂ) (hg : Integrable g) (ht : ∀ v : ℝ, 𝓕 g v=Detector.lobe h m v) :
    (∫ t : ℝ, g t*(‖polynomial s w X t‖:ℂ)^2) =
      ∑ n ∈ s, if n+h∈s then ((w (n+h):ℂ)*w n) else 0 := by
  rw [weighted_polynomial s w X g hg, Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : 0<(n:ℝ) := hX.trans_le (hs n hn).1
  have heq (k : ℕ) (hk : k∈s) :
      𝓕 g (X*(Real.log k-Real.log n))=(if k=n+h then 1 else 0) := by
    rw [ht]
    by_cases hnk : n ≤ k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [← Real.log_div (hX.trans_le (hs _ hk).1).ne' hn0.ne',
        Detector.lobe_on_pairs hX (hs n hn).1 (hs _ hk).2]
      by_cases he : j=h <;> simp [he]
    · have hk0 := hX.trans_le (hs k hk).1
      have hlog := Real.log_le_log hk0 (show (k:ℝ) ≤ n by exact_mod_cast (by omega : k≤n))
      rw [ite_eq_right (by omega : k≠n+h),Detector.lobe,Detector.deriv_vanish]
      · norm_num
      · apply lt_abs.mpr
        right
        have hhh : (1:ℝ)≤h := by exact_mod_cast hh
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hX.le (sub_nonpos.mpr hlog)]
  calc _ = ∑ k ∈ s, if k=n+h then ((w (n+h):ℂ)*w n) else 0 := by
         refine sum_congr rfl fun k hk => ?_
         rw [heq k hk]; split_ifs with h
         · subst k; exact mul_one _
         · exact mul_zero _
       _ = _ := by simp

end
end GouFixed
