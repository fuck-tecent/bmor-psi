import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- Summing the square of the quartic denominator weight up to Q costs
at most an arbitrarily small power of Q, including repeated prime factors. -/
theorem sum_weight_sq {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 0<Q → (∑ q ∈ Ico 1 Q,(w4 q)^2) ≤ C*(Q:ℝ)^ε := by
  let W := weightMoment 0 (2+2*ε)
  have hs : Summable W := weight_moment_summable le_rfl (by linarith) (by linarith)
  have hn (q : ℕ) : 0 ≤ W q := by
    simp only [W,weightMoment,Real.rpow_zero,one_mul]
    exact Real.rpow_nonneg (w4_nonneg _) _
  refine ⟨∑' q,W q,tsum_nonneg hn,?_⟩
  intro Q hQ
  have hQ0 : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hi (q : ℕ) (hq : q ∈ Ico 1 Q) : (w4 q)^2 ≤ W q*(Q:ℝ)^ε := by
    have hq0 : 0<q := (mem_Ico.mp hq).1
    have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq0
    have hw := (w4_bounds hq0).1
    have hw0 : 0<w4 q := lt_of_lt_of_le (Real.rpow_pos_of_pos hqr _) hw
    have hx := Real.rpow_le_rpow (Real.rpow_nonneg hqr.le _) hw (by positivity : 0≤2*ε)
    rw [←Real.rpow_mul hqr.le,show -(1/2:ℝ)*(2*ε) = -ε by ring,Real.rpow_neg hqr.le] at hx
    have hq' : (q:ℝ)^ε≤(Q:ℝ)^ε :=
      Real.rpow_le_rpow hqr.le (by exact_mod_cast (mem_Ico.mp hq).2.le) hε.le
    have hh : 1≤w4 q^(2*ε)*(Q:ℝ)^ε :=
      calc
        _ = ((q:ℝ)^ε)⁻¹*(q:ℝ)^ε := by rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hqr ε).ne']
        _ ≤ _ := mul_le_mul hx hq' (by positivity) (Real.rpow_nonneg hw0.le _)
    calc
      _ = (w4 q)^2*1 := by ring
      _ ≤ (w4 q)^2*(w4 q^(2*ε)*(Q:ℝ)^ε) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by simp [W,weightMoment,Real.rpow_add hw0]; ring
  calc
    _ ≤ ∑ q ∈ Ico 1 Q,W q*(Q:ℝ)^ε := sum_le_sum hi
    _ = (∑ q ∈ Ico 1 Q,W q)*(Q:ℝ)^ε := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun q _ => hn q)) (by positivity)

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter MeasureTheory QuarticWeight
noncomputable section

def height (P x : ℝ) (a q : ℕ) := (q:ℝ)*(1+P^4*|x-(a:ℝ)/q|)

def pruneWeight (q : ℕ) := (q:ℝ)^(3/10:ℝ)*w4 q^7+(q:ℝ)^(-(9/4):ℝ)

theorem weight_nonneg (q : ℕ) : 0≤pruneWeight q := by
  unfold pruneWeight
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (w4_nonneg q) 7)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weight_summable : Summable (fun q : ℕ => (q:ℝ)*pruneWeight q) := by
  have hw := weight_moment_summable (η := 13/10) (ξ := 7) (by norm_num) (by norm_num) (by norm_num)
  have hz := Real.summable_nat_rpow.mpr (by norm_num : (-(5/4):ℝ)< -1)
  apply (hw.add hz).congr
  intro q
  rcases eq_or_ne q 0 with h|h
  · simp [h,weightMoment,pruneWeight]
  · have hq : 0<(q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    change (q:ℝ)^(13/10:ℝ)*w4 q^(7:ℝ)+(q:ℝ)^(-(5/4):ℝ)=_
    rw [pruneWeight,mul_add,←mul_assoc,show (13/10:ℝ)=1+3/10 by norm_num,
      Real.rpow_add hq,Real.rpow_one,show (-(5/4):ℝ)=1+(-(9/4)) by norm_num,Real.rpow_add hq,Real.rpow_one]
    norm_cast

def damping (P c x : ℝ) := (1+|P^4*(x-c)|)^(-(7/4):ℝ)

def pruneEnvelope (P : ℝ) (K : ℕ) (x : ℝ) :=
  ∑ q ∈ Icc 1 K, ∑ a ∈ range (2*q+1), pruneWeight q*damping P ((a:ℝ)/q) x

theorem env_nonneg (P : ℝ) (K : ℕ) (x : ℝ) : 0≤pruneEnvelope P K x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _)
    (Real.rpow_nonneg (by positivity) _)

theorem env_cont (P : ℝ) (K : ℕ) : Continuous (pruneEnvelope P K) := by
  apply continuous_finsetSum
  intro q _
  apply continuous_finsetSum
  intro a _
  apply Continuous.const_mul
  exact ((continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).abs)).rpow_const
    (fun x => Or.inl (by positivity : (1+|P^4*(x-(a:ℝ)/q)|:ℝ)≠0)))

theorem env_term {a q K : ℕ} (hq : q ∈ Icc 1 K) (ha : a≤2*q) (P x : ℝ) :
    pruneWeight q*damping P ((a:ℝ)/q) x ≤ pruneEnvelope P K x := by
  have h (b r : ℕ) : 0≤pruneWeight r*damping P ((b:ℝ)/r) x :=
    mul_nonneg (weight_nonneg _) (Real.rpow_nonneg (by positivity) _)
  exact (single_le_sum (f := fun b : ℕ => pruneWeight q*damping P ((b:ℝ)/q) x)
    (fun b _ => h b q) (mem_range.mpr (by omega : a<2*q+1))).trans
    (single_le_sum (s := Icc 1 K) (fun r _ => sum_nonneg (fun b _ => h b r)) hq)

/-- A common summable rational-arc envelope for the small and intermediate height estimates. -/
theorem env_integral : ∃ D : ℝ, 0<D ∧ ∀ P : ℝ, 0<P → ∀ K : ℕ,
    (∫ x in (0:ℝ)..1,pruneEnvelope P K x) ≤ D/P^4 := by
  let f (x : ℝ) := (1+|x|)^(-(7/4):ℝ)
  let J := ∫ x : ℝ, f x
  let T := ∑' q : ℕ, (q:ℝ)*pruneWeight q
  have hJ : 0≤J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hT : 0≤T := tsum_nonneg (fun q => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg q))
  have hf : Integrable f := by
    simpa only [f,Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 7/4) (by norm_num))
  refine ⟨3*(1+T)*(1+J),by positivity,?_⟩
  intro P hp K
  have hker (c : ℝ) : (∫ x in (0:ℝ)..1,damping P c x) ≤ J/P^4 := by
    let g := fun x : ℝ => f (P^4*x)
    have hg : Integrable g := hf.comp_mul_left' (by positivity : P^4≠0)
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    apply (setIntegral_le_integral ((hg.comp_sub_right c)) (Filter.Eventually.of_forall
      (fun _ => Real.rpow_nonneg (by positivity) _))).trans_eq
    change (∫ x : ℝ, g (x-c))=_
    rw [integral_sub_right_eq_self]
    change (∫ x : ℝ, f (P^4*x))=_
    rw [MeasureTheory.Measure.integral_comp_mul_left,abs_of_nonneg (by positivity),smul_eq_mul]
    dsimp [J]
    ring
  have hcont (q a : ℕ) : Continuous (fun x => pruneWeight q*damping P ((a:ℝ)/q) x) := by
    apply Continuous.const_mul
    exact ((continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).abs)).rpow_const
      (fun x => Or.inl (by positivity : (1+|P^4*(x-(a:ℝ)/q)|:ℝ)≠0)))
  unfold pruneEnvelope
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ ≤ ∑ q ∈ Icc 1 K, (3*(q:ℝ))*pruneWeight q*(J/P^4) := by
        apply sum_le_sum
        intro q hq
        rw [intervalIntegral.integral_finsetSum (fun a _ => (hcont q a).intervalIntegrable ..)]
        calc _ ≤ ∑ a ∈ range (2*q+1),pruneWeight q*(J/P^4) := by
                   apply sum_le_sum; intro a _
                   rw [intervalIntegral.integral_const_mul]
                   exact mul_le_mul_of_nonneg_left (hker _) (weight_nonneg _)
             _ = ((2*q+1:ℕ):ℝ)*(pruneWeight q*(J/P^4)) := by simp
             _ ≤ _ := by
                 have hqpos : (1:ℝ)≤q := by exact_mod_cast (mem_Icc.mp hq).1
                 push_cast
                 rw [mul_assoc (3*(q:ℝ))]
                 exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (weight_nonneg _) (by positivity))
      _ = (3*(∑ q ∈ Icc 1 K, (q:ℝ)*pruneWeight q))*(J/P^4) := by rw [←sum_mul,mul_sum]; congr 1; apply sum_congr rfl; intros; ring
      _ ≤ (3*T)*(J/P^4) := by gcongr; exact weight_summable.sum_le_tsum _ (fun q _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _))
      _ ≤ _ := by rw [←mul_div_assoc]; gcongr <;> linarith
  · intro q _
    exact (continuous_finsetSum _ (fun a _ => hcont q a)).intervalIntegrable ..

end
end KawadaWooley.QuarticKumchev
end
