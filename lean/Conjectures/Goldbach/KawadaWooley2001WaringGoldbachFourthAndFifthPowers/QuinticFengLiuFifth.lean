import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorMean
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrimeFibers
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeightSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticAugmentedValues
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuCloseIntegral
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDavenportCount
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticSeparated
import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticIntegratedScale
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticOuterClosure
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorBudget

section
namespace KawadaWooley.QuinticFengLiu
open Filter KawadaWooley.QuinticPruning KawadaQuinticIntegral
noncomputable section

/-- The loss at the eighth scale after the two short-range differences. -/
theorem loss_eighth : rangeExponent 8/36 < (1/125:ℝ) := by
  norm_num [rangeExponent]

/-- Power gaps in the rational, far-kernel, and near-kernel terms of the
Feng--Liu double mean. The last term only needs a 1/64 prime saving. -/
theorem budget_exponents :
    let m := massExponent
    let b := m+1/125
    let a := 2*m-4-1/2000
    4-4*(1/32:ℝ)+1/500+4*b ≤ 4*a ∧
      4-(1/8:ℝ)+1/500+4*b ≤ 4*a ∧
      4*m-6-2*(1/64:ℝ)*(1+rangeExponent 2)+1/500+2*b ≤ 4*a := by
  norm_num [mass_exponent_exact,rangeExponent]

private theorem absorb {P x y z : ℝ} (hP : 1 ≤ P) (n : ℕ)
    (h : x+y*n ≤ z*4) : P^x*(P^y)^n ≤ (P^z)^4 := by
  have hpos : 0<P := zero_lt_one.trans_le hP
  rw [←Real.rpow_mul_natCast hpos.le,←Real.rpow_add hpos,←Real.rpow_mul_natCast hpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hP
  simpa only [Nat.cast_ofNat] using h

/-- The unconditional algebra in the 21-prime application. I is the bare
ten-factor mean. The three terms are obtained by Cauchy from the moderately
close rational arcs, the small unweighted kernel, and its rational peaks.
Each contribution allows an additional factor of P to the power 1/500. -/
theorem minor_budget {P I J K : ℝ} (hP : 1 ≤ P) (hI : 0 ≤ I)
    (hK : 1 ≤ K) (hfirst : I ≤ P^(massExponent+1/125))
    (hm : J^4 ≤ K*(P^(4-4*(1/32:ℝ)+1/500)*I^4+P^(4-(1/8:ℝ)+1/500)*I^4+
      P^(4*massExponent-6-2*(1/64:ℝ)*(1+rangeExponent 2)+1/500)*I^2)) :
    J ≤ 3*K*P^(2*massExponent-4-1/2000) := by
  let A := P^(2*massExponent-4-1/2000)
  have hK0 : 0≤K := by linarith
  have hA : 0≤A := Real.rpow_nonneg (zero_le_one.trans hP) _
  obtain ⟨h₁,h₂,h₃⟩ := budget_exponents
  have h4 := pow_le_pow_left₀ hI hfirst 4
  have h2 := pow_le_pow_left₀ hI hfirst 2
  have h₁' : P^(4-4*(1/32:ℝ)+1/500)*I^4 ≤ A^4 :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (absorb hP 4 (by linarith only [h₁]))
  have h₂' : P^(4-(1/8:ℝ)+1/500)*I^4 ≤ A^4 :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (absorb hP 4 (by linarith only [h₂]))
  have h₃' : P^(4*massExponent-6-2*(1/64:ℝ)*(1+rangeExponent 2)+1/500)*I^2 ≤ A^4 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (absorb hP 2 (by linarith only [h₃]))
  have hc : 3*K ≤ (3*K)^4 := le_self_pow₀ (by linarith) (by decide)
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg (by linarith) hA)
  apply hm.trans
  calc _ ≤ K*(A^4+A^4+A^4) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁' h₂') h₃') hK0
       _ = (3*K)*A^4 := by ring
       _ ≤ (3*K)^4*A^4 := mul_le_mul_of_nonneg_right hc (pow_nonneg hA _)
       _ = _ := (mul_pow ..).symm

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory QuinticWeight QuinticRationalMean KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def squareArc (Q η X t : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (b : ℝ) : ℝ :=
  (((q:ℝ)^η*w5 q)/(1+X*|b|))^2 * ‖fifth (primeDyadic Q) ((a.val:ℝ)/q+(b+t))‖^2

private theorem one_denominator {q : ℕ} [NeZero q] (Q η X E t : ℝ) (hX : 0<X)
    (hE : ∀ b : ℝ, (∑ a : ZMod q, ‖fifth (primeDyadic Q) ((a.val:ℝ)/q+(b+t))‖^2) ≤ E)
    (J : ZMod q → Set ℝ) :
    (∑ a : ZMod q, ∫ b in J a, squareArc Q η X t a b) ≤
      (((q:ℝ)^η*w5 q)^2*E)*(Real.pi/X) := by
  let A := ((q:ℝ)^η*w5 q)^2
  let K (b : ℝ) := (1+(X*b)^2)⁻¹
  have hA : 0 ≤ A := pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg q)) _
  have hK (b : ℝ) : 0 ≤ K b := by dsimp [K]; positivity
  have hpos (a : ZMod q) (b : ℝ) : 0 ≤ squareArc Q η X t a b := by
    unfold squareArc
    exact mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg q)) (by positivity)) _) (sq_nonneg _)
  have hker (b : ℝ) : (1+X*|b|)^2 ≥ 1+(X*b)^2 := by
    have hh : (X*b)^2 = (X*|b|)^2 := by rw [mul_pow,mul_pow,sq_abs]
    rw [hh]
    nlinarith only [show 0 ≤ X*|b| by positivity,sq_nonneg (X*|b|),show 0 ≤ (X*|b|)^2 by positivity]
  have hsum (b : ℝ) : (∑ a : ZMod q, squareArc Q η X t a b) ≤ (A*E)*K b := by
    simp only [squareArc,div_pow,← mul_sum]
    change A/(1+X*|b|)^2*_ ≤ _
    rw [div_eq_mul_inv,mul_assoc]
    calc
      _ ≤ A * (K b * E) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul (inv_anti₀ (by positivity : 0 < 1+(X*b)^2) (hker b)) (hE b)
          (sum_nonneg fun _ _ => sq_nonneg _) (hK b)
      _ = _ := by ring
  have hgp : Integrable (fun b : ℝ => A*E*K b) := (integrable_inv_one_add_mul_sq hX.ne').const_mul (A*E)
  have hi (a : ZMod q) : Integrable (squareArc Q η X t a) := by
    apply hgp.mono'
    · have hprime : Continuous (fifth (primeDyadic Q)) := continuous_genExpSum _ _ _
      unfold squareArc
      exact ((continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
        (fun b : ℝ => (show 0 < 1+X*|b| by positivity).ne')).pow 2 |>.mul ((hprime.comp (continuous_const.add (continuous_id.add_const t))).norm.pow 2)).aestronglyMeasurable
    · filter_upwards with b
      rw [Real.norm_of_nonneg (hpos _ _)]
      exact (single_le_sum (fun i _ => hpos i b) (mem_univ a)).trans (hsum b)
  calc
    _ ≤ ∑ a : ZMod q, ∫ b, squareArc Q η X t a b :=
      sum_le_sum fun a _ => setIntegral_le_integral (hi a) (Filter.Eventually.of_forall (hpos a))
    _ = ∫ b, ∑ a : ZMod q, squareArc Q η X t a b := (integral_finsetSum _ (fun a _ => hi a)).symm
    _ ≤ ∫ b, A*E*K b := integral_mono (integrable_finsetSum _ (fun a _ => hi a)) hgp hsum
    _ = _ := by rw [integral_const_mul]; simp only [K,integral_univ_inv_one_add_mul_sq,abs_of_pos hX]; rfl


private theorem square_weight {q : ℕ} {K ε : ℝ} (hq : 0<q) (hqK : (q:ℝ)≤K) (hε : 0<ε) :
    w5 q^2*(q:ℝ)^(ε/2) ≤ K^ε*weightMoment 0 (2+ε) q := by
  have hqpos : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hw := QuinticAugmented.weight_lower hq
  have hwpos := lt_of_lt_of_le (Real.rpow_pos_of_pos hqpos _) hw
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hqpos.le _) hw hε.le
  rw [←Real.rpow_mul hqpos.le] at he
  have hp : (q:ℝ)^ε * (q:ℝ)^(-(1/2:ℝ)*ε)=(q:ℝ)^(ε/2) := by
    rw [←Real.rpow_add hqpos];congr 1;ring
  rw [←hp]
  unfold weightMoment
  rw [Real.rpow_zero,one_mul,Real.rpow_add hwpos,Real.rpow_two]
  calc _ = (q:ℝ)^ε*(w5 q^2*(q:ℝ)^(-(1/2:ℝ)*ε)) := by ring
       _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hqpos.le hqK hε.le)
                  (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity) (Real.rpow_nonneg (hqpos.le.trans hqK) _)

/-- The shifted square-kernel estimate used for the fourth scale in (5),
in its finite rational-arc coordinates. The sum over denominators costs K^ε. -/
theorem translated_square_pruning {ε : ℝ} (hε : 0<ε) :
    ∃ D : ℝ, 0<D ∧ ∀ (Q X t : ℝ) (K : ℕ), 0<X → (K:ℝ)≤Q →
      ∀ (J : (k : ℕ)→ZMod (k+1)→Set ℝ),
      (∑ k∈range K, ∑ a : ZMod (k+1), ∫ b in J k a, squareArc Q 0 X t a b)
      ≤ D*(K:ℝ)^ε*Q^2/X := by
  obtain ⟨C,hC,hR⟩ := translated_prime_mean (show 0<ε/2 by linarith)
  let W := weightMoment 0 (2+ε)
  have hs : Summable (fun k : ℕ => W (k+1)) := (summable_nat_add_iff 1).mpr
    (weight_moment_summable (by norm_num) (by linarith) (by linarith))
  have hn (k : ℕ) : 0 ≤ W k :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w5_nonneg _) _)
  let S := ∑' k : ℕ, W (k+1)
  have hS : 0 ≤ S := tsum_nonneg fun _ => hn _
  refine ⟨(S+1)*C*Real.pi,by positivity,?_⟩
  intro Q X t K hX hK J
  have hr := Real.rpow_nonneg (Nat.cast_nonneg K) ε
  have hK' : 0≤Q := (Nat.cast_nonneg K).trans hK
  have hz : 0 ≤ (K:ℝ)^ε*(C*Q^2*(Real.pi/X)) := by positivity
  calc _ ≤ ∑ k∈range K, W (k+1)*((K:ℝ)^ε*(C*Q^2*(Real.pi/X))) := by
          apply sum_le_sum fun k hk => ?_
          have hkk : ((k+1:ℕ):ℝ) ≤ K := by exact_mod_cast (mem_range.mp hk : k<K)
          apply (one_denominator Q 0 X _ t hX (fun b => hR (k+1) Q (b+t) (hkk.trans hK)) (J k)).trans
          simp only [Real.rpow_zero,one_mul]
          have hh := mul_le_mul_of_nonneg_right (square_weight (by omega : 0<k+1) hkk hε)
            (show 0≤C*Q^2*(Real.pi/X) by positivity)
          dsimp only [W]
          linarith only [hh]
       _ = (∑ k∈range K,W (k+1))*((K:ℝ)^ε*(C*Q^2*(Real.pi/X))) := (sum_mul ..).symm
       _ ≤ S*((K:ℝ)^ε*(C*Q^2*(Real.pi/X))) := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => hn _)) hz
       _ ≤ (S+1)*((K:ℝ)^ε*(C*Q^2*(Real.pi/X))) := mul_le_mul_of_nonneg_right (by linarith) hz
       _ = _ := by ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory QuinticWeight QuinticRationalMean KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def translateSquare (η X : ℝ) (q : ℕ) (a : ZMod q) (j : ℤ) (x : ℝ) :=
  (((q:ℝ)^η*w5 q)/(1+X*|x-((a.val:ℝ)/q+j)|))^2

/-- Sum of the major-arc weight squares, allowing arbitrary distinct integral translates.
It dominates the weight square of each constituent arc, including at the shifted endpoints. -/
def circleWeightSquare (η X : ℝ) (K : ℕ) (I : Finset ℤ) (x : ℝ) :=
  ∑ j ∈ I, ∑ k ∈ range K, ∑ a : ZMod (k+1), translateSquare η X (k+1) a j x

private theorem term_nonneg (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (a : ZMod q) (j : ℤ) (x : ℝ) :
    0 ≤ translateSquare η X q a j x := by
  unfold translateSquare
  exact pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg _)) (by positivity)) _

theorem circleWeightSquare_nonneg (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (K : ℕ) (I : Finset ℤ) (x : ℝ) :
    0 ≤ circleWeightSquare η X K I x := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => term_nonneg η hX _ _ _ x

private theorem translate_continuous (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (a : ZMod q) (j : ℤ) :
    Continuous (translateSquare η X q a j) := by
  unfold translateSquare
  exact (continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
    (fun x : ℝ => (show 0 < 1+X*|x-((a.val:ℝ)/q+j)| by positivity).ne')).pow 2

theorem circleWeightSquare_continuous (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (K : ℕ) (I : Finset ℤ) :
    Continuous (circleWeightSquare η X K I) := continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun a _ => translate_continuous η hX _ a j

theorem translate_le_circle {η X : ℝ} (hX : 0 ≤ X) {k K : ℕ} (hk : k<K)
    {I : Finset ℤ} {j : ℤ} (hj : j∈I) (a : ZMod (k+1)) (x : ℝ) :
    translateSquare η X (k+1) a j x ≤ circleWeightSquare η X K I x := by
  have h k' j' := fun a' : ZMod (k'+1) => term_nonneg η hX (k'+1) a' j' x
  unfold circleWeightSquare
  exact ((single_le_sum (fun a' _ => h k j a') (mem_univ a)).trans
    (single_le_sum (fun k' _ => sum_nonneg fun a' _ => h k' j a') (mem_range.mpr hk))).trans
    (single_le_sum (fun j' _ => sum_nonneg fun k' _ => sum_nonneg fun a' _ => h k' j' a') hj)

/-- Every integral numerator with center in [-1,2] is covered by the five
integer translates, uniformly across the endpoints of the fundamental interval. -/
theorem rational_le_circle {η X x : ℝ} (hX : 0 ≤ X) {q K : ℕ} (hq : 0 < q) (hqK : q ≤ K)
    (a : ℤ) (ha : -1 ≤ (a:ℝ)/q) (ha' : (a:ℝ)/q ≤ 2) :
    (((q:ℝ)^η*w5 q)/(1+X*|x-(a:ℝ)/q|))^2 ≤ circleWeightSquare η X K (Icc (-2) 2) x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let q := k+1
  let t : ZMod q := a
  let j := a/(q:ℤ)
  have hqR : 0 < (q:ℝ) := by dsimp [q]; positivity
  have heI : (t.val:ℤ)+(q:ℤ)*j=a := by
    rw [show (t.val:ℤ)=a % (q:ℤ) from ZMod.val_intCast a]
    exact Int.emod_add_mul_ediv a q
  have heR : (t.val:ℝ)+(q:ℝ)*j=a := by exact_mod_cast heI
  have he : (t.val:ℝ)/q+j=(a:ℝ)/q := by
    apply (eq_div_iff hqR.ne').mpr
    calc _ = (t.val:ℝ)+(q:ℝ)*j := by field_simp
         _ = _ := heR
  have hz : 0 ≤ (t.val:ℝ)/q := by positivity
  have ht : (t.val:ℝ)/q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast t.val_lt)
  have hj : j ∈ Icc (-2) 2 := by
    apply mem_Icc.mpr
    change -1 ≤ (a:ℝ)/q at ha
    change (a:ℝ)/q ≤ 2 at ha'
    exact ⟨by exact_mod_cast (show (-2:ℝ) ≤ j by linarith), by exact_mod_cast (show (j:ℝ) ≤ 2 by linarith)⟩
  have hh := translate_le_circle (η := η) hX (by omega : k<K) hj t x
  change (((q:ℝ)^η*w5 q)/(1+X*|x-((t.val:ℝ)/q+j)|))^2 ≤ _ at hh
  rw [he] at hh
  exact hh

private theorem translated_integral (η X Q t : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (j : ℤ) {l r : ℝ} (hlr : l ≤ r) :
    (∫ x in l..r, translateSquare η X q a j x*‖fifth (primeDyadic Q) (x+t)‖^2) =
      ∫ b in Set.Ioc (l-((a.val:ℝ)/q+j)) (r-((a.val:ℝ)/q+j)), squareArc Q η X t a b := by
  let d := (a.val:ℝ)/q+j
  have hp : Function.Periodic (fifth (primeDyadic Q)) 1 := periodic_genExpSum _ _ _
  have he (x : ℝ) : translateSquare η X q a j x*‖fifth (primeDyadic Q) (x+t)‖^2 =
      squareArc Q η X t a (x-d) := by
    simp only [translateSquare,squareArc,d]
    rw [show (a.val:ℝ)/q+(x-((a.val:ℝ)/q+j)+t) = x+t-j by ring,
      show fifth (primeDyadic Q) (x+t-j) = fifth (primeDyadic Q) (x+t) by simpa using hp.sub_int_mul_eq (x := x+t) j]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le (sub_le_sub_right hlr d)]

/-- The translated square-kernel bound on any real interval, for a weight dominating every local
quintic arc. The five translates from -2 to 2 cover every center in [-1,2]. -/
theorem circle_square_pruning {ε : ℝ} (hε : 0<ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (X Q t : ℝ) (K : ℕ) (I : Finset ℤ) {l r : ℝ}, 0 < X → (K:ℝ)≤Q → l≤r →
      (∫ x in l..r, circleWeightSquare 0 X K I x * ‖fifth (primeDyadic Q) (x+t)‖^2) ≤
        (I.card:ℝ)*(D*(K:ℝ)^ε*Q^2/X) := by
  obtain ⟨D,hD,hh⟩ := translated_square_pruning hε
  refine ⟨D,hD,?_⟩
  intro X Q t K I l r hX hK hlr
  let F (j : ℤ) (k : ℕ) (a : ZMod (k+1)) (x : ℝ) := translateSquare 0 X (k+1) a j x * ‖fifth (primeDyadic Q) (x+t)‖^2
  have hc j k a : Continuous (F j k a) := by
    have hc' : Continuous (fifth (primeDyadic Q)) := continuous_genExpSum _ _ _
    exact (translate_continuous 0 hX.le (k+1) a j).mul ((hc'.comp (continuous_id.add continuous_const)).norm.pow 2)
  have hc₁ j k : Continuous (fun x => ∑ a, F j k a x) := continuous_finsetSum _ (fun a _ => hc j k a)
  have hc₂ j : Continuous (fun x => ∑ k ∈ range K, ∑ a, F j k a x) := continuous_finsetSum _ (fun k _ => hc₁ j k)
  simp only [circleWeightSquare,sum_mul]
  change (∫ x in l..r, ∑ j ∈ I, ∑ k ∈ range K, ∑ a, F j k a x) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc₂ j).intervalIntegrable ..)]
  calc
    _ ≤ ∑ _j ∈ I, D*(K:ℝ)^ε*Q^2/X := by
      refine sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun k _ => (hc₁ j k).intervalIntegrable ..)]
      simp_rw [intervalIntegral.integral_finsetSum (fun a _ => (hc j _ a).intervalIntegrable ..)]
      dsimp only [F]
      simp_rw [translated_integral 0 X Q t _ j hlr]
      exact hh Q X t K hX hK (fun k a => Set.Ioc (l-((a.val:ℝ)/(k+1:ℕ)+j)) (r-((a.val:ℝ)/(k+1:ℕ)+j)))
    _ = _ := by simp

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory QuarticRanges QuinticMonomial QuinticAugmented QuinticWeight
open KawadaQuinticMoments AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- The two orientations of an integer rational center give a symmetric
majorant for the real difference of two points of the circle. -/
def differencePeaks (P : ℝ) (K : ℕ) (x : ℝ) :=
  circleWeightSquare 0 (P^5) K (Icc (-2) 2) x+
    circleWeightSquare 0 (P^5) K (Icc (-2) 2) (-x)

theorem differencePeaks_neg (P : ℝ) (K : ℕ) (x : ℝ) :
    differencePeaks P K (-x)=differencePeaks P K x := by simp [differencePeaks,add_comm]

theorem differencePeaks_nonneg {P : ℝ} (hp : 0≤P) (K : ℕ) (x : ℝ) :
    0≤differencePeaks P K x := add_nonneg (circleWeightSquare_nonneg 0 (pow_nonneg hp _) ..)
      (circleWeightSquare_nonneg 0 (pow_nonneg hp _) ..)

theorem fifth_neg_norm (A : Finset ℕ) (x : ℝ) : ‖fifth A (-x)‖=‖fifth A x‖ := by
  have he : fifth A (-x)=star (fifth A x) := by
    simp only [fifth,genExpSum,one_mul,star_sum,star_e,neg_mul]
  rw [he,norm_star]

private theorem kernel_on_positive {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P x : ℝ} {K : ℕ}, 1≤P → 0≤x → x≤1 → P^(5/16:ℝ) ≤ K →
      ‖block P x‖^2 ≤ C*(P^(15/16+ε))^2+C*P^2*differencePeaks P K x := by
  obtain ⟨D,hD,hd⟩ := quintic_dichotomy hε
  refine ⟨D^2,sq_pos_of_pos hD,?_⟩
  intro P x K hP hx hx1 hK
  have hp : 0<P := zero_lt_one.trans_le hP
  have h := hd (A := ⌊P⌋₊) (L := QuarticFirstRepeated.L P) hP hx (Nat.lt_floor_add_one P).le
    (by rw [QuarticFirstRepeated.ends hp.le];exact Nat.floor_le (by linarith))
  rw [←eq_sum hp.le] at h
  have hk := differencePeaks_nonneg hp.le K x
  rcases h with h | ⟨a,q,hq,hcop,harc,hl⟩
  · have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [hh,mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg P)) hk]
  · have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
    have hqr1 : 1≤(q:ℝ) := by exact_mod_cast hq
    let β := x-(a:ℝ)/q
    have hpos : 0≤|β| *P^5 := by positivity
    have hqK : q≤K := by
      have hh : (q:ℝ)≤(q:ℝ)*(1+|β| *P^5) := by nlinarith only [mul_nonneg hqr.le hpos]
      exact_mod_cast (hh.trans (harc.le.trans hK))
    have hpQ : P^(5/16:ℝ) ≤ P^5 := by
      rw [←Real.rpow_natCast P 5]; exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hclose : |β|≤1 := by
      apply le_of_mul_le_mul_right (a := P^5) _ (pow_pos hp _)
      have hh := mul_le_mul_of_nonneg_right hqr1 (show 0≤1+|β| *P^5 by positivity)
      change (q:ℝ)*(1+|β| *P^5)<_ at harc
      nlinarith only [hh,harc,hpQ]
    have hahi : (a:ℝ)/q≤2 := by dsimp [β] at hclose;linarith only [(abs_le.mp hclose).1,hx1]
    have ha := rational_le_circle (η:=0) (x:=x) (pow_nonneg hp.le 5) hq hqK (a:ℤ)
      (by push_cast;linarith [show 0≤(a:ℝ)/q by positivity]) (by simpa using hahi)
    simp only [Int.cast_natCast,Real.rpow_zero,one_mul] at ha
    have hpeak : (w5 q/(1+|β| *P^5))^2 ≤ differencePeaks P K x := by
      apply LE.le.trans (by simpa [β,mul_comm (P^5)] using ha) ?_
      exact le_add_of_nonneg_right (circleWeightSquare_nonneg 0 (pow_nonneg hp.le _) ..)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
    have he : (D*w5 q*P/(1+|β| *P^5))^2 = D^2*P^2*(w5 q/(1+|β| *P^5))^2 := by ring
    change ‖block P x‖^2 ≤ (D*w5 q*P/(1+|β| *P^5))^2 at hs
    rw [he] at hs
    exact (hs.trans (mul_le_mul_of_nonneg_left hpeak (by positivity))).trans
      (le_add_of_nonneg_left (by positivity))

/-- The unweighted small-kernel and rational-peak dichotomy for every real
difference of points in the unit interval, including both signs. -/
theorem difference_kernel {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P x y : ℝ} {K : ℕ}, 1≤P → x∈Set.Icc 0 1 → y∈Set.Icc 0 1 →
      P^(5/16:ℝ)≤K → ‖block P (x-y)‖^2 ≤ C*(P^(15/16+ε))^2+C*P^2*differencePeaks P K (x-y) := by
  obtain ⟨C,hC,H⟩ := kernel_on_positive hε
  refine ⟨C,hC,?_⟩
  intro P x y K hp hx hy hK
  by_cases h : y≤x
  · exact H hp (by linarith) (by linarith only [hx.2,hy.1]) hK
  · have hh := H hp (show 0≤ -(x-y) by linarith) (show -(x-y)≤1 by linarith only [hy.2,hx.1]) hK
    rw [differencePeaks_neg,show ‖block P (-(x-y))‖=‖block P (x-y)‖ from fifth_neg_norm _ _] at hh
    exact hh

/-- The cutoff for the difference dichotomy lies below the fourth prime scale. -/
theorem fourth_cutoff :
    ∀ᶠ P : ℝ in Filter.atTop, (⌈P^(5/16:ℝ)⌉₊:ℝ)≤KawadaQuinticIntegral.rangeSize P 4 := by
  let d := KawadaQuinticIntegral.rangeExponent 4-5/16
  have hd : 0<d := by norm_num [d,KawadaQuinticIntegral.rangeExponent]
  filter_upwards [(tendsto_rpow_atTop hd).eventually (Filter.eventually_ge_atTop (2:ℝ)),
    Filter.eventually_ge_atTop (1:ℝ)] with P hbig hp
  have h0 := zero_lt_one.trans_le hp
  have hsmall : 1≤P^(5/16:ℝ) := Real.one_le_rpow hp (by norm_num)
  apply (Nat.ceil_lt_add_one (Real.rpow_nonneg h0.le (5/16:ℝ))).le.trans
  calc _ ≤ P^(5/16:ℝ)*P^d := by nlinarith only [mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg h0.le (5/16:ℝ)),hsmall]
       _ = _ := by rw [←Real.rpow_add h0];congr 1;dsimp [d];ring

/-- The translation-uniform integrated square majorant for both orientations
of the difference on the actual unit circle. -/
theorem difference_mean {ε : ℝ} (hε : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ (P Q t : ℝ) (K : ℕ), 0<P → (K:ℝ)≤Q →
      (∫ x in (0:ℝ)..1, differencePeaks P K (x-t)*‖fifth (primeDyadic Q) x‖^2) ≤
        D*(K:ℝ)^ε*Q^2/P^5 := by
  obtain ⟨C,hC,H⟩ := circle_square_pruning hε
  let I := Icc (-2:ℤ) 2
  refine ⟨2*((I.card:ℝ)+1)*C,by positivity,?_⟩
  intro P Q t K hP hK
  let W := circleWeightSquare 0 (P^5) K I
  let B := fifth (primeDyadic Q)
  have hW : Continuous W := circleWeightSquare_continuous 0 (pow_nonneg hP.le _) K I
  have hB : Continuous B := continuous_genExpSum _ _ _
  let V (t x : ℝ) := W x*‖B (x+t)‖^2
  have hleft (x : ℝ) : W (x-t)*‖B x‖^2=V t (x-t) := by simp [V]
  have hright (x : ℝ) : W (-(x-t))*‖B x‖^2=V (-t) (t-x) := by
    simp only [V,neg_sub]
    rw [show t-x+-t= -x by ring,show ‖B (-x)‖=‖B x‖ from fifth_neg_norm _ _]
  have hli : IntervalIntegrable (fun x => W (x-t)*‖B x‖^2) volume 0 1 :=
    ((hW.comp (continuous_id.sub (continuous_const (y:=t)))).mul (hB.norm.pow 2)).intervalIntegrable ..
  have hri : IntervalIntegrable (fun x => W (-(x-t))*‖B x‖^2) volume 0 1 :=
    ((hW.comp (continuous_id.sub (continuous_const (y:=t))).neg).mul (hB.norm.pow 2)).intervalIntegrable ..
  simp only [differencePeaks,add_mul]
  change (∫ x in (0:ℝ)..1, W (x-t)*‖B x‖^2+W (-(x-t))*‖B x‖^2)≤_
  rw [intervalIntegral.integral_add hli hri]
  simp_rw [hleft,hright]
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_left]
  have hl := H (P^5) Q t K I (l:=0-t) (r:=1-t) (pow_pos hP _) hK (by linarith)
  have hr := H (P^5) Q (-t) K I (l:=t-1) (r:=t-0) (pow_pos hP _) hK (by linarith)
  apply (add_le_add hl hr).trans
  have hx : 0≤C*(K:ℝ)^ε*Q^2/P^5 := by positivity
  calc _ ≤ (2*((I.card:ℝ)+1))*(C*(K:ℝ)^ε*Q^2/P^5) := by nlinarith only [hx]
       _ = _ := by ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory Filter
noncomputable section

/-- The symmetrization of the third dyadic block in Feng--Liu (4).
Here B is its norm and C is the product of the nine remaining norms. -/
theorem peak_symmetrization (μ : Measure ℝ) [SFinite μ] (K : ℝ × ℝ → ℝ)
    (B C : ℝ → ℝ) (hK : ∀ p,0≤K p) (hs : ∀ p,K p.swap=K p)
    (hF : Integrable (fun p : ℝ × ℝ => K p*((B p.1*C p.1)*(B p.2*C p.2))^2) (μ.prod μ))
    (hA : Integrable (fun p : ℝ × ℝ => K p*(B p.1^2*C p.1*C p.2)^2) (μ.prod μ)) :
    (∫ p, K p*((B p.1*C p.1)*(B p.2*C p.2))^2 ∂μ.prod μ) ≤
      ∫ p, K p*(B p.1^2*C p.1*C p.2)^2 ∂μ.prod μ := by
  let F (p : ℝ × ℝ) := K p*((B p.1*C p.1)*(B p.2*C p.2))^2
  let A (p : ℝ × ℝ) := K p*(B p.1^2*C p.1*C p.2)^2
  have hpt (p : ℝ × ℝ) : 2*F p ≤ A p+A p.swap := by
    dsimp only [F,A,Prod.fst_swap,Prod.snd_swap]
    rw [hs]
    nlinarith only [mul_nonneg (hK p) (sq_nonneg (B p.1^2*C p.1*C p.2-B p.2^2*C p.2*C p.1))]
  have hi := integral_mono (hF.const_mul 2) (hA.add hA.swap) hpt
  change (∫ p, 2*F p ∂μ.prod μ) ≤ ∫ p, A p+A p.swap ∂μ.prod μ at hi
  have hA' : Integrable A (μ.prod μ) := hA
  have hAs : Integrable (fun p => A p.swap) (μ.prod μ) := hA'.swap
  rw [integral_const_mul,integral_add hA' hAs,integral_prod_swap] at hi
  change (∫ p,F p ∂μ.prod μ) ≤ ∫ p,A p ∂μ.prod μ
  linarith only [hi]

/-- The translated square-kernel estimate for the fourth block and the
augmented third-block mean imply the near-kernel term of (5). -/
theorem peak_estimate (μ : Measure ℝ) [SFinite μ] (K : ℝ × ℝ → ℝ) (B C D : ℝ → ℝ)
    {U V : ℝ} (hK : ∀ p,0≤K p) (hs : ∀ p,K p.swap=K p)
    (hF : Integrable (fun p : ℝ × ℝ => K p*((B p.1*C p.1)*(B p.2*C p.2))^2) (μ.prod μ))
    (hA : Integrable (fun p : ℝ × ℝ => K p*(B p.1^2*C p.1*C p.2)^2) (μ.prod μ))
    (hD : ∀ x, Integrable (fun y => K (x,y)*D y^2) μ)
    (hC : ∀ y,C y^2≤U^2*D y^2) (hB : Integrable (fun x => (B x^2*C x)^2) μ)
    (hrow : ∀ x,(∫ y,K (x,y)*D y^2 ∂μ)≤V) :
    (∫ p,K p*((B p.1*C p.1)*(B p.2*C p.2))^2 ∂μ.prod μ) ≤
      ((∫ x,(B x^2*C x)^2 ∂μ)*U^2)*V := by
  let A (p : ℝ × ℝ) := K p*(B p.1^2*C p.1*C p.2)^2
  let w (x : ℝ) := (B x^2*C x)^2
  apply (peak_symmetrization μ K B C hK hs hF hA).trans
  change (∫ p,A p ∂μ.prod μ) ≤ _
  rw [integral_prod A hA]
  have hdom : ∀ᵐ x ∂μ, (∫ y,A (x,y) ∂μ) ≤ w x*(U^2*V) := by
    filter_upwards [hA.prod_right_ae] with x hx
    calc _ ≤ ∫ y,(w x*U^2)*(K (x,y)*D y^2) ∂μ := by
                apply integral_mono hx ((hD x).const_mul _)
                intro y
                have h := mul_le_mul_of_nonneg_left (hC y) (mul_nonneg (hK (x,y)) (sq_nonneg (B x^2*C x)))
                dsimp only [A,w]
                nlinarith only [h]
         _ = (w x*U^2)*(∫ y,K (x,y)*D y^2 ∂μ) := integral_const_mul ..
         _ ≤ (w x*U^2)*V := mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
         _ = _ := by ring
  calc _ ≤ ∫ x,w x*(U^2*V) ∂μ := integral_mono_ae hA.integral_prod_left (hB.mul_const _) hdom
       _ = _ := by rw [integral_mul_const];ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter MeasureTheory KawadaQuinticMoments
noncomputable section
open scoped Classical

private theorem peak_ae (μ : Measure ℝ) [SFinite μ] (K : ℝ × ℝ → ℝ) (B C D : ℝ → ℝ)
    {U V : ℝ} (hK : ∀ p,0≤K p) (hs : ∀ p,K p.swap=K p)
    (hF : Integrable (fun p : ℝ × ℝ => K p*((B p.1*C p.1)*(B p.2*C p.2))^2) (μ.prod μ))
    (hA : Integrable (fun p : ℝ × ℝ => K p*(B p.1^2*C p.1*C p.2)^2) (μ.prod μ))
    (hD : ∀ x, Integrable (fun y => K (x,y)*D y^2) μ)
    (hC : ∀ᵐ y ∂μ,C y^2≤U^2*D y^2) (hB : Integrable (fun x => (B x^2*C x)^2) μ)
    (hrow : ∀ x,(∫ y,K (x,y)*D y^2 ∂μ)≤V) :
    (∫ p,K p*((B p.1*C p.1)*(B p.2*C p.2))^2 ∂μ.prod μ) ≤
      ((∫ x,(B x^2*C x)^2 ∂μ)*U^2)*V := by
  let A (p : ℝ × ℝ) := K p*(B p.1^2*C p.1*C p.2)^2
  let w (x : ℝ) := (B x^2*C x)^2
  apply (peak_symmetrization μ K B C hK hs hF hA).trans
  change (∫ p,A p ∂μ.prod μ) ≤ _
  rw [integral_prod A hA]
  have hdom : ∀ᵐ x ∂μ, (∫ y,A (x,y) ∂μ) ≤ w x*(U^2*V) := by
    filter_upwards [hA.prod_right_ae] with x hx
    calc _ ≤ ∫ y,(w x*U^2)*(K (x,y)*D y^2) ∂μ := by
                apply integral_mono_ae hx ((hD x).const_mul _)
                filter_upwards [hC] with y hy
                have h := mul_le_mul_of_nonneg_left hy (mul_nonneg (hK (x,y)) (sq_nonneg (B x^2*C x)))
                dsimp only [A,w]
                nlinarith only [h]
         _ = (w x*U^2)*(∫ y,K (x,y)*D y^2 ∂μ) := integral_const_mul ..
         _ ≤ (w x*U^2)*V := mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
         _ = _ := by ring
  calc _ ≤ ∫ x,w x*(U^2*V) ∂μ := integral_mono_ae hA.integral_prod_left (hB.mul_const _) hdom
       _ = _ := by rw [integral_mul_const];ring

/-- Continuous integrands on two copies of a bounded arc set are integrable
for the product of the restricted circle measures. -/
theorem square_integrable {S : Set ℝ} (hs : S⊆Set.Icc 0 1) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict S).prod (volume.restrict S)) := by
  rw [Measure.prod_restrict]
  apply (hf.continuousOn.integrableOn_compact ((isCompact_Icc (α:=ℝ)).prod (isCompact_Icc (α:=ℝ)))).mono_set
  exact Set.prod_mono hs hs

/-- Symmetric peak bound on a measurable subset of the unit circle. The
pointwise savings on the second factor are needed only inside that subset. -/
theorem peak_on_set {S : Set ℝ} (hs : S⊆Set.Icc 0 1) (hm : MeasurableSet S)
    (P : ℝ) (K : ℕ) (hp : 0≤P) (B C D : ℝ→ℝ) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    {U V : ℝ} (hdom : ∀ y∈S,C y^2≤U^2*D y^2)
    (hrow : ∀ x : ℝ,(∫ y in S,differencePeaks P K (x-y)*D y^2)≤V) :
    (∫ p,differencePeaks P K (p.1-p.2)*((B p.1*C p.1)*(B p.2*C p.2))^2
      ∂(volume.restrict S).prod (volume.restrict S))≤((∫ x in S,(B x^2*C x)^2)*U^2)*V := by
  let W (x : ℝ) := differencePeaks P K x
  have hcW : Continuous W := by
    have h := circleWeightSquare_continuous 0 (pow_nonneg hp 5) K (Icc (-2:ℤ) 2)
    exact h.add (h.comp continuous_neg)
  let F (p : ℝ×ℝ) := W (p.1-p.2)
  have hF : Continuous F := hcW.comp (continuous_fst.sub continuous_snd)
  apply peak_ae (volume.restrict S) F B C D (fun p => differencePeaks_nonneg hp _ _)
    (fun p=>by change W (p.2-p.1)=W (p.1-p.2);rw [←neg_sub];exact differencePeaks_neg ..)
    (square_integrable hs (hF.mul (((hB.comp continuous_fst).mul (hC.comp continuous_fst) |>.mul
      ((hB.comp continuous_snd).mul (hC.comp continuous_snd))).pow 2)))
    (square_integrable hs (hF.mul ((((hB.comp continuous_fst).pow 2 |>.mul (hC.comp continuous_fst)).mul
      (hC.comp continuous_snd)).pow 2)))
    (fun x=>((hcW.comp (continuous_const.sub continuous_id)).mul (hD.pow 2)).integrableOn_Icc.mono_set hs)
    ((ae_restrict_mem hm).mono hdom) (((hB.pow 2 |>.mul hC).pow 2).integrableOn_Icc.mono_set hs) hrow

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter MeasureTheory KawadaQuinticMoments KawadaQuinticIntegral QuinticPruning
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def primeNorm (P : ℝ) (j : ℕ) (x : ℝ) := ‖fifth (primeRanges P j) x‖

def restTen (P x : ℝ) := primeNorm P 1 x*primeNorm P 2 x*primeNorm P 4 x*
    ∏ i : Fin 6,primeNorm P (min (i.val+5) 9) x

def restExponent (ε : ℝ) := massExponent-rangeExponent 3-rangeExponent 4-(1/64-ε)*(1+rangeExponent 2)

theorem primeNorm_cont (P : ℝ) (j : ℕ) : Continuous (primeNorm P j) :=
  (continuous_genExpSum _ _ _).norm

theorem restTen_cont (P : ℝ) : Continuous (restTen P) :=
  (((primeNorm_cont P 1).mul (primeNorm_cont P 2)).mul (primeNorm_cont P 4)).mul
    (continuous_finsetProd _ (fun _ _=>primeNorm_cont P _))

theorem primeTen_norm (P x : ℝ) : ‖primeTen P x‖=primeNorm P 3 x*restTen P x := by
  unfold primeTen full
  rw [box_cons]
  unfold KawadaQuinticMoments.box tailRanges restTen
  simp only [norm_mul,norm_prod,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,Fin.prod_univ_zero]
  norm_num [primeNorm,Nat.min_def]
  ring

theorem prime_card_le {Q : ℝ} (hq : 0≤Q) : ((primeDyadic Q).card:ℝ)≤2*Q := by
  have h : (primeDyadic Q).card ≤ (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).card := card_filter_le ..
  rw [Nat.card_Ioc] at h
  exact (Nat.cast_le.mpr (h.trans (Nat.sub_le ..))).trans (Nat.floor_le (by positivity))

theorem primeNorm_le {P : ℝ} (hp : 0≤P) (j : ℕ) (x : ℝ) : primeNorm P j x≤2*rangeSize P j := by
  have h : primeNorm P j x≤((primeRanges P j).card:ℝ) := by
    unfold primeNorm fifth genExpSum
    exact (norm_sum_le ..).trans_eq (by simp [norm_e])
  exact h.trans (prime_card_le (Real.rpow_nonneg hp _))

/-- The six unexceptional shorter blocks contribute their exact combined
length. The two genuine prime savings are at ranges one and two. -/
theorem restTen_deep {P x ε C : ℝ} (hp : 0<P) (hC : 0≤C)
    (h1 : ‖fifth (primeDyadic P) x‖≤C*P^(63/64+ε))
    (h2 : ‖fifth (primeDyadic (P^(33/40:ℝ))) x‖≤C*(P^(33/40:ℝ))^(63/64+ε)) :
    (restTen P x)^2≤(64*C^2*P^(restExponent ε))^2*(primeNorm P 4 x)^2 := by
  have hN (i : ℕ) : 0≤primeNorm P i x := norm_nonneg _
  have hc : 0≤restTen P x := by unfold restTen;exact mul_nonneg (mul_nonneg (mul_nonneg (hN 1) (hN 2)) (hN 4)) (prod_nonneg fun _ _=>hN _)
  have h1' : primeNorm P 1 x≤C*P^(63/64+ε) := by simpa [primeNorm,primeRanges,rangeSize,rangeExponent] using h1
  have h2' : primeNorm P 2 x≤C*(P^(33/40:ℝ))^(63/64+ε) := by simpa [primeNorm,primeRanges,rangeSize,rangeExponent] using h2
  have hpr := prod_le_prod₀ (s:=univ) (fun i _=>hN (min ((i:Fin 6).val+5) 9)) (fun i _=>primeNorm_le hp.le (min (i.val+5) 9) x)
  have hprod : (∏ i : Fin 6,2*rangeSize P (min (i.val+5) 9)) = 64*P^(∑ i : Fin 6,rangeExponent (min (i.val+5) 9)) := by
    rw [prod_mul_distrib,Real.rpow_sum_of_pos hp]
    simp [rangeSize]
    norm_num
  rw [hprod] at hpr
  have he : (63/64+ε)+(33/40:ℝ)*(63/64+ε)+(∑ i : Fin 6,rangeExponent (min (i.val+5) 9))=restExponent ε := by
    norm_num [restExponent,mass_exponent_exact,rangeExponent,Fin.sum_univ_succ]
    ring
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h1' h2' (hN 2) (by positivity)) (hN 4)) hpr
    (prod_nonneg (fun i _=>hN (min (i.val+5) 9))) (by positivity [hN 4])
  rw [←mul_pow]
  apply pow_le_pow_left₀ hc (hh.trans_eq _) 2
  rw [←Real.rpow_mul hp.le]
  calc _ = 64*C^2*primeNorm P 4 x*(P^(63/64+ε)*P^((33/40:ℝ)*(63/64+ε))*P^(∑ i : Fin 6,rangeExponent (min (i.val+5) 9))) := by ring
       _ = _ := by rw [←Real.rpow_add hp,←Real.rpow_add hp,he];ring

theorem moment_three_prime (P : ℝ) :
    moment (fun x=>fifth (primeRanges P 3) x*primeTen P x) ≤
      moment (fun x=>fifth (integerRanges P 3) x*full (integerRanges P 1) (integerRanges P) x) := by
  have hs (j : ℕ) : primeRanges P j⊆integerRanges P j := filter_subset _ _
  simpa only [primeTen,show 3≤5 by decide,if_true] using J_le_I (j:=3) (by decide) (by decide) (hs 1) (fun j _ _=>hs j)

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open KawadaQuinticIntegral QuinticPruning
noncomputable section

def peakExponent (ε : ℝ) := 4*massExponent-10-2*(1/64:ℝ)*(1+rangeExponent 2)+6*ε

/-- Combine the far and symmetric peaks. The relaxed bare mean loses 1/125;
both contributions still save 1/2000 over the main power. -/
theorem deep_budget {P ε C D E I J N card : ℝ} (hp : 1≤P) (he : ε≤1/100000)
    (hC : 0≤C) (hD : 0≤D) (hE : 0≤E) (hI : 0≤I) (hn : 0≤card)
    (hcard : card≤2*P) (hNp : 0≤N) (hfirst : I≤D*P^(massExponent+1/125))
    (hpeak : N≤E*P^(peakExponent ε))
    (h : J^4≤I^2*card^2*(C*(P^(15/16+ε))^2*I^2+C*P^2*N)) :
    J≤3*(1+4*C*D^4+4*C*D^2*E)*P^(2*massExponent-4-1/2000) := by
  let b := P^(massExponent+1/125:ℝ)
  let K := 1+4*C*D^4+4*C*D^2*E
  have hp0 := zero_lt_one.trans_le hp
  have hb : 0≤b := by dsimp [b];positivity
  have hK : 1≤K := by dsimp [K]; nlinarith only [mul_nonneg hC (pow_nonneg hD 4),mul_nonneg (mul_nonneg hC (sq_nonneg D)) hE]
  have h₁ : 4*C*D^4≤K := by dsimp [K];nlinarith only [mul_nonneg (mul_nonneg hC (sq_nonneg D)) hE]
  have h₂ : 4*C*D^2*E≤K := by dsimp [K];nlinarith only [mul_nonneg hC (pow_nonneg hD 4)]
  have hi := pow_le_pow_left₀ hI hfirst 2
  have hc := pow_le_pow_left₀ hn hcard 2
  have hN := mul_le_mul_of_nonneg_left hpeak (show 0≤C*P^2 by positivity)
  have hB := add_le_add (mul_le_mul_of_nonneg_left hi (show 0≤C*(P^(15/16+ε))^2 by positivity)) hN
  have hraw := h.trans (mul_le_mul (mul_le_mul hi hc (sq_nonneg _) (sq_nonneg _)) hB
    (add_nonneg (by positivity) (mul_nonneg (by positivity) hNp)) (by positivity))
  have hefar : (P^2)*(P^(15/16+ε))^2≤P^(4-(1/8:ℝ)+1/500) := by
    rw [←Real.rpow_mul_natCast hp0.le,←Real.rpow_natCast P 2,←Real.rpow_add hp0]
    apply Real.rpow_le_rpow_of_exponent_le hp
    push_cast
    linarith
  have henear : P^2*P^2*P^(peakExponent ε)≤P^(4*massExponent-6-2*(1/64:ℝ)*(1+rangeExponent 2)+1/500) := by
    rw [←Real.rpow_natCast P 2,←Real.rpow_add hp0,←Real.rpow_add hp0]
    apply Real.rpow_le_rpow_of_exponent_le hp
    dsimp [peakExponent]
    push_cast
    linarith
  apply minor_budget (I:=b) hp hb hK le_rfl
  apply hraw.trans
  change (D*b)^2*(2*P)^2*(C*(P^(15/16+ε))^2*(D*b)^2+C*P^2*(E*P^(peakExponent ε)))≤_
  calc _ = (4*C*D^4)*(P^2*(P^(15/16+ε))^2)*b^4+(4*C*D^2*E)*(P^2*P^2*P^(peakExponent ε))*b^2 := by ring
       _ ≤ K*(P^(4-(1/8:ℝ)+1/500))*b^4+K*(P^(4*massExponent-6-2*(1/64:ℝ)*(1+rangeExponent 2)+1/500))*b^2 := by
         exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul h₁ hefar (by positivity) (zero_le_one.trans hK)) (pow_nonneg hb _))
           (mul_le_mul_of_nonneg_right (mul_le_mul h₂ henear (by positivity) (zero_le_one.trans hK)) (sq_nonneg _))
       _ ≤ _ := by
         rw [mul_add,mul_add]
         nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hp0.le (4-4*(1/32:ℝ)+1/500))) (pow_nonneg hb 4)]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset MeasureTheory KawadaQuinticMoments KawadaQuinticIntegral QuinticPruning
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000 in
theorem deep_peak_bound {ε D C : ℝ} (he : 0<ε) (hD : 0<D) (hC : 0<C)
    (hj : ∀ᶠ P : ℝ in atTop,moment (fun x=>fifth (integerRanges P 3) x*
      full (integerRanges P 1) (integerRanges P) x)≤D/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P 3)^2) :
    ∃ Z : ℝ,0<Z ∧ ∀ᶠ P : ℝ in atTop,∀ S : Set ℝ,MeasurableSet S → S⊆Set.Icc 0 1 →
      (∀ x∈S, ‖fifth (primeDyadic P) x‖≤C*P^(63/64+ε) ∧
        ‖fifth (primeDyadic (P^(33/40:ℝ))) x‖≤C*(P^(33/40:ℝ))^(63/64+ε)) →
      let K := ⌈P^(5/16:ℝ)⌉₊
      (∫ p,differencePeaks P K (p.1-p.2)*(‖primeTen P p.1‖*‖primeTen P p.2‖)^2
        ∂(volume.restrict S).prod (volume.restrict S))≤Z*P^(peakExponent ε) := by
  obtain ⟨B,hB,hrow⟩ := difference_mean he
  obtain ⟨L,hL,hlog⟩ := ren_power_loss 0 2 he
  refine ⟨D*L*(64*C^2)^2*B,by positivity,?_⟩
  filter_upwards [hj,fourth_cutoff,hlog,eventually_ge_atTop (2:ℝ)] with P hJ hK hlog hP
  intro S hm hs hpoint K
  have hp : 0<P := by linarith
  have hp' : 1≤P := by linarith
  let Q (i : ℕ) := rangeSize P i
  let U := 64*C^2*P^(restExponent ε)
  let V := B*(K:ℝ)^ε*(Q 4)^2/P^5
  have hV : 0≤V := by dsimp [V];positivity
  have hq4 : Q 4≤P := Real.rpow_le_self_of_one_le hp' (by norm_num [rangeExponent])
  have hsmall : (K:ℝ)^ε≤P^ε := Real.rpow_le_rpow (Nat.cast_nonneg _) (hK.trans hq4) he.le
  have hl : (Real.log P)^2≤L*P^ε := by
    have hi := hlog 1 (by decide) (by simpa using hp')
    simp only [pow_zero,one_mul] at hi
    apply le_trans _ hi
    apply pow_le_pow_left₀ (Real.log_nonneg hp')
    linarith only [Real.log_le_log hp (show P≤2*P by linarith)]
  have hWc : Continuous (differencePeaks P K) := by
    have hh := circleWeightSquare_continuous 0 (pow_nonneg hp.le 5) K (Icc (-2:ℤ) 2)
    exact hh.add (hh.comp continuous_neg)
  have htest (x : ℝ) : (∫ y in S,differencePeaks P K (x-y)*primeNorm P 4 y^2)≤V := by
    have hc := (hWc.comp ((continuous_const (y:=x)).sub continuous_id)).mul ((primeNorm_cont P 4).pow 2)
    apply (setIntegral_mono_set (f:=fun y=>differencePeaks P K (x-y)*(primeNorm P 4 y)^2) (hc.integrableOn_Icc (a:=0) (b:=1))
      (.of_forall fun y=>mul_nonneg (differencePeaks_nonneg hp.le K (x-y)) (sq_nonneg _)) (.of_forall hs)).trans
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have hh (y : ℝ) : differencePeaks P K (x-y)=differencePeaks P K (y-x) := by rw [←neg_sub];exact differencePeaks_neg ..
    change (∫ y in (0:ℝ)..1,differencePeaks P K (x-y)*(primeNorm P 4 y)^2)≤V
    simp_rw [hh]
    exact hrow P _ x K hp hK
  have hraw := peak_on_set hs hm P K hp.le (primeNorm P 3) (restTen P) (primeNorm P 4)
    (primeNorm_cont ..) (restTen_cont _) (primeNorm_cont ..)
    (fun y hy=>restTen_deep hp hC.le (hpoint y hy).1 (hpoint y hy).2) htest
  simp_rw [←primeTen_norm] at hraw
  apply hraw.trans
  have heq (x : ℝ) : (primeNorm P 3 x^2*restTen P x)^2=‖fifth (primeRanges P 3) x*primeTen P x‖^2 := by
    rw [norm_mul,primeTen_norm]
    change _=(primeNorm P 3 x*(primeNorm P 3 x*restTen P x))^2
    ring
  simp_rw [heq]
  have hcont := ((primeNorm_cont P 3).pow 2 |>.mul (restTen_cont P)).pow 2
  have hJ' : (∫ x in S,‖fifth (primeRanges P 3) x*primeTen P x‖^2)≤
      D/P^5*(Real.log P)^2*(realMass P)^2*(Q 3)^2 := by
    have hi : IntegrableOn (fun x=>‖fifth (primeRanges P 3) x*primeTen P x‖^2) (Set.Icc 0 1) := by
      simp_rw [←heq]
      exact hcont.integrableOn_Icc
    apply (setIntegral_mono_set hi (.of_forall fun _=>sq_nonneg _) (.of_forall hs)).trans
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    exact (moment_three_prime P).trans hJ
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' (sq_nonneg _)) hV).trans
  change _*(64*C^2*P^(restExponent ε))^2*(B*(K:ℝ)^ε*(Q 4)^2/P^5)≤_
  rw [mass_eq_rpow hp]
  have hlogmul := mul_le_mul_of_nonneg_left hl (show 0≤D/P^5 by positivity)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogmul (sq_nonneg (P^massExponent))) (sq_nonneg (Q 3))
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hB.le)
    (sq_nonneg (Q 4))) (pow_nonneg hp.le 5)
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) hv hV (by positivity)).trans
  dsimp only [Q,rangeSize]
  have hprod (a b c d : ℝ) :
      D/P^5*(L*P^ε)*(P^a)^2*(P^b)^2*(64*C^2*P^c)^2*(B*P^ε*(P^d)^2/P^5) =
      D*L*(64*C^2)^2*B*P^((ε+a*2+b*2+c*2)+(ε+d*2)-10) := by
    rw [Real.rpow_sub hp,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp]
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num]
    simp only [Real.rpow_mul_natCast hp.le,show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    ring
  rw [hprod _ _ _ _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hp'
  dsimp [restExponent,peakExponent]
  norm_num [rangeExponent]
  linarith

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
open Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory KawadaQuinticMoments
open AnalyticNumberTheory.ExponentialSums (hlWaring_vmv_norm_sq_eq_mul_star)
namespace KawadaWooley.QuinticFengLiu

private def atom (p : ℕ × ℕ) (x : ℝ) := e (x*((p.1:ℝ)^5-(p.2:ℝ)^5))

private theorem atom_int (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℕ × ℕ) :
    Integrable (atom p) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · exact (continuous_e.comp (continuous_id.mul_const _)).aestronglyMeasurable
  · exact .of_forall fun x => le_of_eq (norm_e _)

private theorem square_expansion (A : Finset ℕ) (x : ℝ) :
    ((‖fifth A x‖^2:ℝ):ℂ) = ∑ p ∈ A ×ˢ A, atom p x := by
  rw [hlWaring_vmv_norm_sq_eq_mul_star]
  simp only [fifth,genExpSum,one_mul,star_sum,mul_sum,sum_mul,star_e,sum_product]
  rw [sum_comm]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [atom,←e_add]
  push_cast
  congr 1
  ring

private theorem subtract_atom (p : ℕ × ℕ) (x y : ℝ) :
    atom p (x-y)=atom p x*star (atom p y) := by
  simp only [atom,star_e,←e_add]
  congr 1
  ring

private def coefficient (μ : Measure ℝ) (p : ℕ × ℕ) := ∫ x,atom p x ∂μ

private theorem integrated_square (μ : Measure ℝ) [IsFiniteMeasure μ] (A : Finset ℕ) :
    ((∫ x,‖fifth A x‖^2 ∂μ : ℝ):ℂ) = ∑ p ∈ A ×ˢ A, coefficient μ p := by
  rw [← integral_complex_ofReal]
  simp_rw [square_expansion]
  exact integral_finsetSum _ fun p _ => atom_int μ p

private theorem kernel_expansion (μ : Measure ℝ) [IsFiniteMeasure μ] (A : Finset ℕ) :
    (∫ x, ∫ y, ‖fifth A (x-y)‖^2 ∂μ ∂μ) = ∑ p ∈ A ×ˢ A, ‖coefficient μ p‖^2 := by
  have hi (p : ℕ × ℕ) : Integrable (fun y => star (atom p y)) μ :=
    (atom_int μ (p.2,p.1)).congr (.of_forall fun y => by
      simp only [atom,star_e]
      congr 1
      ring)
  have he (x : ℝ) : ((∫ y, ‖fifth A (x-y)‖^2 ∂μ : ℝ):ℂ) =
      ∑ p ∈ A ×ˢ A, atom p x*star (coefficient μ p) := by
    rw [←integral_complex_ofReal]
    simp_rw [square_expansion,subtract_atom]
    rw [integral_finsetSum _ (fun p _ => (hi p).const_mul _)]
    apply sum_congr rfl fun p _ => ?_
    rw [integral_const_mul]
    exact congrArg (atom p x * ·) (integral_conj (f:=atom p))
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun p _ => (atom_int μ p).mul_const _),Complex.ofReal_sum]
  apply sum_congr rfl fun p _ => ?_
  rw [integral_mul_const,hlWaring_vmv_norm_sq_eq_mul_star]
  rfl

/-- Cauchy's first step in Feng--Liu (3). A finite positive measure may encode
both the minor arc set and the squared ten-factor product. The distinguished
subset can be any subset of the full dyadic block. -/
theorem double_mean (μ : Measure ℝ) [IsFiniteMeasure μ] {A X : Finset ℕ} (hs : A ⊆ X) :
    (∫ x, ‖fifth A x‖^2 ∂μ)^2 ≤ (A.card:ℝ)^2*
      (∫ x, ∫ y, ‖fifth X (x-y)‖^2 ∂μ ∂μ) := by
  let V := A ×ˢ A
  have hz : 0 ≤ ∫ x, ‖fifth A x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h := congrArg norm (integrated_square μ A)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz] at h
  have h₁ : (∫ x, ‖fifth A x‖^2 ∂μ)^2 ≤ (∑ p ∈ V, ‖coefficient μ p‖)^2 :=
    pow_le_pow_left₀ hz (h.trans_le (norm_sum_le ..)) 2
  have h₂ := sq_sum_le_card_mul_sum_sq (s:=V) (f:=fun p => ‖coefficient μ p‖)
  rw [kernel_expansion]
  have hsub : V ⊆ X ×ˢ X := product_subset_product hs hs
  have hc : (V.card:ℝ)=(A.card:ℝ)^2 := by dsimp only [V];rw [card_product,Nat.cast_mul,sq]
  rw [hc] at h₂
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) (sq_nonneg _))

end KawadaWooley.QuinticFengLiu
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter MeasureTheory KawadaQuinticMoments AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

/-- Two applications of Cauchy's inequality to a weighted subset of the
circle give the full dyadic difference kernel on its double integral. -/
theorem weighted_double_mean {S : Set ℝ} (hS : S⊆Set.Icc 0 1) (G : ℝ→ℝ)
    (hc : Continuous G) (hn : ∀ x,0≤G x) {A X : Finset ℕ} (hAX : A⊆X) :
    (∫ x in S,‖fifth A x‖*(G x)^2)^4 ≤
      (∫ x in S,(G x)^2)^2*(A.card:ℝ)^2*
      (∫ x in S,(G x)^2*(∫ y in S,(G y)^2*‖fifth X (x-y)‖^2)) := by
  let μ := (volume : Measure ℝ).restrict S
  let f (x : ℝ) := ‖fifth A x‖
  have hf : Continuous f := (continuous_genExpSum _ _ _).norm
  have hLp (g : ℝ→ℝ) (hg : Continuous g) : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ((hg.pow 2).integrableOn_Icc.mono_set hS)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) (p:=2) (q:=2)
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (f:=G) (g:=fun x=>f x*G x) (.of_forall hn) (.of_forall fun x=>mul_nonneg (norm_nonneg _) (hn x))
    (by simpa using hLp G hc) (by simpa only [ENNReal.ofReal_ofNat] using hLp (fun x=>f x*G x) (hf.mul hc))
  let I := ∫ x,(G x)^2 ∂μ
  let J := ∫ x,f x*(G x)^2 ∂μ
  let K := ∫ x,(G x)^2*(f x)^2 ∂μ
  have hI : 0≤I := integral_nonneg fun _=>sq_nonneg _
  have hJ : 0≤J := integral_nonneg fun _=>mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hK : 0≤K := integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hj : J≤Real.sqrt I*Real.sqrt K := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
    simpa only [I,J,K,Real.rpow_two,mul_pow,show ∀ x,G x*(f x*G x)=f x*(G x)^2 from fun _=>by ring,
      show ∀ x,(f x)^2*(G x)^2=(G x)^2*(f x)^2 from fun _=>mul_comm ..] using hh
  have hjs := pow_le_pow_left₀ hJ hj 2
  rw [mul_pow,Real.sq_sqrt hI,Real.sq_sqrt hK] at hjs
  let ν := μ.withDensity (fun x=>ENNReal.ofReal ((G x)^2))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (((hc.pow 2).integrableOn_Icc.mono_set hS).2)
  have hchange (g : ℝ→ℝ) : (∫ x,g x ∂ν) = ∫ x,(G x)^2*g x ∂μ := by
    rw [show ν=μ.withDensity (fun x=>ENNReal.ofReal ((G x)^2)) from rfl,
      integral_withDensity_eq_integral_toReal_smul (f:=fun x=>ENNReal.ofReal ((G x)^2)) ((hc.pow 2).measurable.ennreal_ofReal)
        (.of_forall fun _=>ENNReal.ofReal_lt_top) g]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  have h := double_mean ν hAX
  rw [hchange,hchange] at h
  simp_rw [hchange] at h
  change J^4≤_
  calc J^4 = (J^2)^2 := by ring
       _ ≤ (I*K)^2 := pow_le_pow_left₀ (sq_nonneg _) hjs 2
       _ = I^2*K^2 := mul_pow ..
       _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg I)).trans_eq (by dsimp [I,μ];ring)

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset MeasureTheory KawadaQuinticMoments KawadaQuinticIntegral QuinticPruning
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section
open scoped Classical

def rationalSet (P t : ℝ) := {x : ℝ | ∃ a q : ℕ,0<q ∧ a.Coprime q ∧ height P q |x-(a:ℝ)/q|≤t}

theorem rationalSet_measurable (P t : ℝ) : MeasurableSet (rationalSet P t) := by
  rw [show rationalSet P t=⋃ a : ℕ,⋃ q : ℕ,if 0<q ∧ a.Coprime q then {x : ℝ | height P q |x-(a:ℝ)/q|≤t} else ∅ by
    ext x
    simp only [rationalSet,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨a,q,hq,ha,hx⟩
      exact ⟨a,q,by simpa only [if_pos (show 0<q ∧ a.Coprime q from ⟨hq,ha⟩),Set.mem_setOf_eq] using hx⟩
    · rintro ⟨a,q,hx⟩
      split_ifs at hx with h
      · exact ⟨a,q,h.1,h.2,hx⟩
      · exact hx.elim]
  apply MeasurableSet.iUnion fun a=>MeasurableSet.iUnion fun q=>?_
  split_ifs
  · apply measurableSet_le _ measurable_const
    unfold height
    fun_prop
  · exact MeasurableSet.empty

def outerSet (P : ℝ) (k : ℕ) := minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k) ∩ rationalSet P (P^(15/16:ℝ))
def moderateSet (P : ℝ) (k : ℕ) := outerSet P k \ closeSet P k
def deepSet (P : ℝ) (k : ℕ) := minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k) \ outerSet P k

theorem outer_measurable (P : ℝ) (k : ℕ) : MeasurableSet (outerSet P k) :=
  (measurableSet_minorArcsFixed ..).inter (rationalSet_measurable ..)
theorem moderate_measurable (P : ℝ) (k : ℕ) : MeasurableSet (moderateSet P k) :=
  (outer_measurable ..).diff (measurableSet_closeSet ..)
theorem deep_measurable (P : ℝ) (k : ℕ) : MeasurableSet (deepSet P k) :=
  (measurableSet_minorArcsFixed ..).diff (outer_measurable ..)

theorem minor_in_circle {P : ℝ} (hp : 0<P) (hl : 1≤Real.log P) (k : ℕ) :
    minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k)⊆Set.Icc 0 1 := by
  have h := one_le_pow₀ hl (n:=k)
  have hQ : 0<P^5/(Real.log P)^k := by positivity
  intro x hx
  have h' := QuarticPrimeMinor.fixed_minor_interval h hQ hx
  exact ⟨h'.1.le,h'.2.trans (sub_le_self _ (one_div_nonneg.mpr hQ.le))⟩

theorem deep_heights {P x : ℝ} {k : ℕ} (hx : x∈deepSet P k) :
    ∀ a q : ℕ,0<q → a.Coprime q → P^(15/16:ℝ)<height P q |x-(a:ℝ)/q| :=
  fun a q hq ha=>lt_of_not_ge (fun h=>hx.2 ⟨hx.1,a,q,hq,ha,h⟩)

theorem moderate_heights {P x : ℝ} {k : ℕ} (hx : x∈moderateSet P k) :
    ∃ a q : ℕ,0<q ∧ a.Coprime q ∧ P^(1/16:ℝ)≤height P q |x-(a:ℝ)/q| ∧ height P q |x-(a:ℝ)/q|≤P^(15/16:ℝ) := by
  obtain ⟨a,q,hq,ha,hH⟩ := hx.1.2
  exact ⟨a,q,hq,ha,le_of_not_ge (fun h=>hx.2 ⟨hx.1.1,a,q,hq,ha,h⟩),hH⟩

set_option maxHeartbeats 1400000 in
theorem ten_on_circle (P : ℝ) {S : Set ℝ} (hs : S⊆Set.Icc 0 1) :
    (∫ x in S,‖primeTen P x‖^2)≤ moment (full (integerRanges P 1) (integerRanges P)) := by
  have hc : Continuous (primeTen P) := by
    unfold primeTen full KawadaQuinticMoments.box
    apply continuous_finsetProd;intro i _;exact continuous_genExpSum ..
  apply (setIntegral_mono_set (f:=fun x=>‖primeTen P x‖^2) ((hc.norm.pow 2).integrableOn_Icc (a:=0) (b:=1)) (.of_forall fun _=>sq_nonneg _) (.of_forall hs)).trans
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have he (x : ℝ) : ‖primeTen P x‖^2=‖fifth (primeRanges P 1) x*fifth (primeRanges P 1) x*(box (tailRanges (primeRanges P)) x)^2‖ := by
    rw [←primeTen_sq,norm_pow]
  change (∫ x in (0:ℝ)..1,‖primeTen P x‖^2)≤_
  simp_rw [he]
  have h (i : ℕ) : primeRanges P i⊆integerRanges P i := filter_subset _ _
  exact K1_integral_le (h 1) (fun j _ _=>h j)

theorem minor_norm_decomposition {P : ℝ} (hp : 1≤P) (hl : 1≤Real.log P) (k n : ℕ) :
    let f := KawadaQuinticRows.circleProduct P (primeDyadic P) n
    let T := minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k)
    (∫ x in T,‖f x‖)= (∫ x in deepSet P k,‖f x‖)+(∫ x in moderateSet P k,‖f x‖)+(∫ x in closeSet P k,‖f x‖) := by
  intro f T
  have hc : Continuous (fun x=>‖f x‖) := by
    simp only [f,circle_norm]
    have h : Continuous (primeTen P) := by
      unfold primeTen full KawadaQuinticMoments.box
      apply continuous_finsetProd;intro i _;exact continuous_genExpSum ..
    exact (continuous_genExpSum _ _ _).norm.mul (h.norm.pow 2)
  have hi : IntegrableOn (fun x=>‖f x‖) T := hc.integrableOn_Icc.mono_set (minor_in_circle (zero_lt_one.trans_le hp) hl k)
  have ho : outerSet P k⊆T := fun _ hx=>hx.1
  have hco : closeSet P k⊆outerSet P k := by
    rintro x ⟨hx,a,q,hq,ha,hH⟩
    exact ⟨hx,a,q,hq,ha,hH.trans (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))⟩
  have split {S U : Set ℝ} (hu : U⊆S) (hm : MeasurableSet U) (hS : IntegrableOn (fun x=>‖f x‖) S) :
      (∫ x in S,‖f x‖)=(∫ x in S\U,‖f x‖)+(∫ x in U,‖f x‖) := by
    rw [←setIntegral_union disjoint_sdiff_self_left hm (hS.mono_set Set.sdiff_subset) (hS.mono_set hu),Set.sdiff_union_of_subset hu]
  rw [split ho (outer_measurable ..) hi,split hco (measurableSet_closeSet ..) (hi.mono_set ho)]
  exact (add_assoc ..).symm

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter MeasureTheory KawadaQuinticMoments AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

private theorem collapse_square {S : Set ℝ} (hs : S⊆Set.Icc 0 1) (G : ℝ→ℝ) (hG : Continuous G) (F : ℝ×ℝ→ℝ) (hF : Continuous F) :
    (∫ p,F p*((G p.1)*(G p.2))^2 ∂(volume.restrict S).prod (volume.restrict S))=
      ∫ x in S,G x^2*(∫ y in S,G y^2*F (x,y)) := by
  have hc := hF.mul (((hG.comp continuous_fst).mul (hG.comp continuous_snd)).pow 2)
  rw [integral_prod (fun p=>F p*(G p.1*G p.2)^2) (square_integrable hs hc)]
  apply integral_congr_ae
  exact .of_forall fun x=>by
    change (∫ y in S,F (x,y)*(G x*G y)^2)=G x^2*∫ y in S,G y^2*F (x,y)
    rw [←integral_const_mul]
    exact integral_congr_ae (.of_forall fun y=>by ring)

private theorem weight_product {S : Set ℝ} (hs : S⊆Set.Icc 0 1) (G : ℝ→ℝ) (hG : Continuous G) :
    (∫ p,((G p.1)*(G p.2))^2 ∂(volume.restrict S).prod (volume.restrict S))=(∫ x in S,G x^2)^2 := by
  have h := collapse_square hs G hG (fun _=>1) continuous_const
  simpa only [one_mul,mul_one,integral_mul_const,sq] using h

/-- The full far and peak terms after the unweighted quintic kernel is
inserted into the double mean. The pointwise dichotomy is used only on S². -/
theorem kernel_on_set {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P : ℝ} {S : Set ℝ} {K : ℕ}, 1≤P → MeasurableSet S → S⊆Set.Icc 0 1 → P^(5/16:ℝ)≤K →
    ∀ (G : ℝ→ℝ),Continuous G → (∀ x,0≤G x) →
    let I := ∫ x in S,(G x)^2
    let N := ∫ p,differencePeaks P K (p.1-p.2)*(G p.1*G p.2)^2 ∂(volume.restrict S).prod (volume.restrict S)
    (∫ x in S,‖fifth (primeDyadic P) x‖*(G x)^2)^4 ≤ I^2*((primeDyadic P).card:ℝ)^2*
      (C*(P^(15/16+ε))^2*I^2+C*P^2*N) := by
  obtain ⟨C,hC,hker⟩ := difference_kernel he
  refine ⟨C,hC,?_⟩
  intro P S K hP hS hsub hK G hG hn I N
  let μ := (volume : Measure ℝ).restrict S
  let U (p : ℝ×ℝ) := ‖QuinticAugmented.block P (p.1-p.2)‖^2
  let W (p : ℝ×ℝ) := differencePeaks P K (p.1-p.2)
  let V (p : ℝ×ℝ) := (G p.1*G p.2)^2
  have hu : Continuous U := ((continuous_genExpSum _ _ _).comp (continuous_fst.sub continuous_snd)).norm.pow 2
  have hw : Continuous W := by
    have hh := circleWeightSquare_continuous 0 (pow_nonneg (zero_le_one.trans hP) 5) K (Icc (-2:ℤ) 2)
    exact (hh.add (hh.comp continuous_neg)).comp (continuous_fst.sub continuous_snd)
  have hv : Continuous V := ((hG.comp continuous_fst).mul (hG.comp continuous_snd)).pow 2
  have hraw := weighted_double_mean hsub G hG hn (X:=QuarticRanges.dyadic P) (A:=primeDyadic P) (filter_subset ..)
  apply hraw.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ x in S,G x^2*∫ y in S,G y^2*U (x,y))≤_
  rw [←collapse_square hsub G hG U hu]
  have hpos : ∀ᵐ p ∂μ.prod μ,p.1∈S ∧ p.2∈S := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hS.prod hS)
  have hbound : (∫ p,U p*V p ∂μ.prod μ)≤∫ p,C*(P^(15/16+ε))^2*V p+(C*P^2)*(W p*V p) ∂μ.prod μ := by
    apply integral_mono_ae (square_integrable hsub (hu.mul hv))
      (square_integrable hsub ((hv.const_mul _).add ((hw.mul hv).const_mul _)))
    filter_upwards [hpos] with p hp
    exact (mul_le_mul_of_nonneg_right (hker hP (hsub hp.1) (hsub hp.2) hK) (sq_nonneg _)).trans_eq (by dsimp [U,V,W];ring)
  apply hbound.trans_eq
  rw [integral_add (f:=fun p=>C*(P^(15/16+ε))^2*V p) (g:=fun p=>C*P^2*(W p*V p)) ((square_integrable hsub hv).const_mul _) ((square_integrable hsub (hw.mul hv)).const_mul _),
    integral_const_mul,integral_const_mul]
  change _*(∫ p,(G p.1*G p.2)^2 ∂(volume.restrict S).prod (volume.restrict S))+_=_
  rw [weight_product hsub G hG]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter MeasureTheory KawadaQuinticMoments KawadaQuinticIntegral QuinticPruning
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

private theorem ten_cont (P : ℝ) : Continuous (primeTen P) := by
  unfold primeTen full KawadaQuinticMoments.box
  apply continuous_finsetProd;intro i _;exact continuous_genExpSum ..

theorem moderate_integral {d j : ℕ} (hb : balancedInput d j) {D : ℝ} (hD : 0<D)
    (hfirst : ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P))≤D*P^(1/125:ℝ)*realMass P) (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,∀ n : ℕ,
    (∫ x in moderateSet P k,‖KawadaQuinticRows.circleProduct P (primeDyadic P) n x‖)≤
      C*P^(2*massExponent-4-1/2000) := by
  let ε : ℝ := 1/100000
  obtain ⟨C,hC,h⟩ := prime_moderate hb (show 0<ε by norm_num [ε])
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [h,hfirst,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with P hh hfirst hP hlog n
  have hp : 0<P := by linarith
  have hs : moderateSet P k⊆Set.Icc 0 1 := fun _ hx=>minor_in_circle hp hlog k hx.1.1
  have hc : Continuous (fun x=>‖fifth (primeDyadic P) x‖*‖primeTen P x‖^2) :=
    (continuous_genExpSum _ _ _).norm.mul ((ten_cont P).norm.pow _)
  simp only [circle_norm]
  have hbound : (∫ x in moderateSet P k,‖fifth (primeDyadic P) x‖*‖primeTen P x‖^2)≤
      ∫ x in moderateSet P k,(C*P^(31/32+ε))*‖primeTen P x‖^2 := by
    apply setIntegral_mono_on (hc.integrableOn_Icc.mono_set hs)
      ((((ten_cont P).norm.pow 2).const_mul _).integrableOn_Icc.mono_set hs) (moderate_measurable ..)
    intro x hx
    obtain ⟨a,q,hq,ha,hl,hu⟩ := moderate_heights hx
    exact mul_le_mul_of_nonneg_right (hh (hs hx).1 hq ha hl hu) (sq_nonneg _)
  apply hbound.trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left ((ten_on_circle P hs).trans hfirst) (by positivity)).trans
  rw [mass_eq_rpow hp]
  calc _ = C*D*P^((31/32+ε)+1/125+massExponent) := by rw [Real.rpow_add hp ((31/32+ε)+1/125) massExponent,Real.rpow_add hp (31/32+ε) (1/125)];ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤P)
         (by norm_num [mass_exponent_exact,ε])) (mul_nonneg hC.le hD.le)

theorem deep_integral {d j : ℕ} (hb : balancedInput d j) {D : ℝ} (hD : 0<D)
    (hfirst : ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P))≤D*P^(1/125:ℝ)*realMass P) (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,∀ n : ℕ,
    (∫ x in deepSet P k,‖KawadaQuinticRows.circleProduct P (primeDyadic P) n x‖)≤
      C*P^(2*massExponent-4-1/2000) := by
  let ε : ℝ := 1/100000
  have he : 0<ε := by norm_num [ε]
  obtain ⟨C,hC,hprime⟩ := prime_deep_pair hb he
  obtain ⟨B,hB,hbox⟩ := QuinticAugmented.all_of_first_enlarged (by norm_num [mass_exponent_exact]) hD hfirst
  have hthree := hbox.mono fun _ h=>h (2:Fin 9)
  obtain ⟨E,hE,hpeak⟩ := deep_peak_bound he hB hC hthree
  obtain ⟨F,hF,hker⟩ := kernel_on_set he
  refine ⟨3*(1+4*F*D^4+4*F*D^2*E),by positivity,?_⟩
  filter_upwards [hprime,hpeak,hfirst,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with P hprime hpeak hfirst hP hlog n
  have hp : 0<P := by linarith
  have hp' : 1≤P := by linarith
  let S := deepSet P k
  have hm : MeasurableSet S := deep_measurable ..
  have hs : S⊆Set.Icc 0 1 := fun _ hx=>minor_in_circle hp hlog k hx.1
  let K := ⌈P^(5/16:ℝ)⌉₊
  let G (x : ℝ) := ‖primeTen P x‖
  let N := ∫ p,differencePeaks P K (p.1-p.2)*(G p.1*G p.2)^2 ∂(volume.restrict S).prod (volume.restrict S)
  have hN : 0≤N := integral_nonneg fun p=>mul_nonneg (differencePeaks_nonneg hp.le K (p.1-p.2)) (sq_nonneg _)
  have hraw := hker hp' hm hs (Nat.le_ceil (P^(5/16:ℝ))) G (ten_cont P).norm (fun _=>norm_nonneg _)
  have hN' : N≤E*P^(peakExponent ε) := hpeak S hm hs (fun x hx=>hprime (hs hx).1 (deep_heights hx))
  have hI := (ten_on_circle P hs).trans hfirst
  rw [mass_eq_rpow hp,show D*P^(1/125:ℝ)*P^massExponent=D*(P^massExponent*P^(1/125:ℝ)) by ring,
    ←Real.rpow_add hp] at hI
  simp only [circle_norm]
  exact deep_budget hp' le_rfl hF.le hD.le hE.le (integral_nonneg fun _=>sq_nonneg _) (Nat.cast_nonneg _)
    (prime_card_le hp.le) hN hI hN' hraw

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset QuarticRanges
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)
open scoped Classical

def sum₂ (p : ℕ × ℕ) := p.1^5+p.2^5
def sums₂ (Y : ℝ) := (dyadic Y ×ˢ dyadic Y).image sum₂

private theorem dyadic_mem {P : ℝ} (hp : 1 ≤ P) {x : ℕ} (hx : x ∈ dyadic P) :
    P ≤ (x:ℝ) ∧ (x:ℝ) ≤ 2*P := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
  exact ⟨(Nat.lt_of_floor_lt hl).le,(Nat.le_floor_iff (by linarith : 0 ≤ 2*P)).mp hr⟩

private theorem support_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ((sums₂ Y).card:ℝ) ≤ 4*Y^2 := by
  have hc : (sums₂ Y).card ≤ (dyadic Y).card*(dyadic Y).card := by
    simpa only [sums₂,card_product] using (card_image_le (s := dyadic Y ×ˢ dyadic Y) (f := sum₂))
  calc
    ((sums₂ Y).card:ℝ) ≤ ((dyadic Y).card:ℝ)^2 := by exact_mod_cast hc.trans_eq (sq _).symm
    _ ≤ (2*Y)^2 := pow_le_pow_left₀ (by positivity : 0 ≤ ((dyadic Y).card:ℝ)) (dyadic_card_bounds hY).2 _
    _ = _ := by ring

theorem sum_bound {Y : ℝ} (hY : 1 ≤ Y) {a : ℕ} (ha : a ∈ sums₂ Y) :
    (a:ℝ) ≤ 64*Y^5 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.1:ℝ)) (dyadic_mem hY hx).2 5
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (p.2:ℝ)) (dyadic_mem hY hy).2 5
  unfold sum₂
  push_cast
  linarith

private theorem spacing_pos {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : x ≤ y) :
    5*X^4*(y-x) ≤ y^5-x^5 := by
  have hx0 := hX.trans hx
  have hy0 := hx0.trans hy
  have h1 : X^4 ≤ x^4 := by gcongr
  have h2 : X^4 ≤ y*x^3 := by
    calc X^4 = X*X^3 := by ring
         _ ≤ _ := by gcongr; linarith
  have h3 : X^4 ≤ y^2*x^2 := by
    calc X^4 = X^2*X^2 := by ring
         _ ≤ _ := by gcongr; linarith
  have h4 : X^4 ≤ y^3*x := by
    calc X^4 = X^3*X := by ring
         _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hX (hx.trans hy) 3) hx hX (pow_nonneg hy0 _)
  have h5 : X^4 ≤ y^4 := by gcongr; linarith
  have h := mul_le_mul_of_nonneg_right (show 5*X^4 ≤ y^4+y^3*x+y^2*x^2+y*x^3+x^4 by linarith) (sub_nonneg.mpr hy)
  linarith only [show (y^4+y^3*x+y^2*x^2+y*x^3+x^4)*(y-x) = y^5-x^5 by ring,h]


/-- Double differencing at the exact quintic 8/9 range gives a support
loss of 1/36 above the diagonal exponent 25/9. -/
theorem terminal_support {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      ((energyPairs (dyadic P) (sums₂ (P^(8/9:ℝ)))).card:ℝ) ≤ C*P^(101/36+ε) := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow (show 0 < ε/5 by positivity)
  let K := max 1 (C*64^(ε/5))
  refine ⟨1152*K,by dsimp [K];positivity,?_⟩
  intro P hP
  have hp : 0 < P := by linarith
  let Y := P^(8/9:ℝ)
  let A := sums₂ Y
  let H := ⌊16*P^(4/9:ℝ)⌋₊
  let N := ⌊2*P⌋₊
  let D := K*P^ε
  have hY : 1 ≤ Y := Real.one_le_rpow hP (by norm_num)
  have hYP : Y ≤ P := by
    dsimp [Y];simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP (show (8/9:ℝ) ≤ 1 by norm_num)
  have hK : 1 ≤ K := le_max_left ..
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hP hε.le)
  have hH : (H:ℝ) ≤ 16*P^(4/9:ℝ) := Nat.floor_le (by positivity)
  have hN : (N:ℝ) ≤ 2*P := Nat.floor_le (by positivity)
  have hA : (A.card:ℝ) ≤ 4*Y^2 := support_bound hY
  have hHpow (n : ℕ) : (P^(4/9:ℝ))^n = P^(4/9*(n:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have hYpow (n : ℕ) : Y^n=P^(8/9*(n:ℝ)) := by
    dsimp [Y];rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have hpXY : P^4*P^(4/9:ℝ)=Y^5 := by
    rw [hYpow,←Real.rpow_natCast P 4,←Real.rpow_add hp];norm_num
  have hgap : ∀ x ∈ dyadic P, ∀ y ∈ dyadic P, ∀ a ∈ A, ∀ b ∈ A,
      x<y → x^5+a=y^5+b → y-x≤H := by
    intro x hx y hy a ha b hb hxy he
    have hxr := (dyadic_mem hP hx).1
    have hyr := (dyadic_mem hP hy).1
    have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy.le
    have hsp := spacing_pos hp.le hxr hxy'
    have ha' : (a:ℝ) ≤ 64*Y^5 := sum_bound hY ha
    have he' : (x:ℝ)^5+a=(y:ℝ)^5+b := by exact_mod_cast he
    apply Nat.le_floor
    rw [Nat.cast_sub hxy.le]
    apply le_of_mul_le_mul_left (a := 5*P^4) _ (by positivity)
    nlinarith [hpXY,show 0 ≤ (b:ℝ) by positivity]
  have hτ : ∀ a ∈ A, ∀ b ∈ A, ((b-a).divisors.card:ℝ) ≤ D := by
    intro a ha b hb
    by_cases he : b-a=0
    · simp [he];linarith
    have ht := hdiv (b-a) (Nat.pos_of_ne_zero he)
    have hba : ((b-a:ℕ):ℝ) ≤ 64*P^5 := by
      calc
        _ ≤ (b:ℝ) := by exact_mod_cast Nat.sub_le b a
        _ ≤ 64*Y^5 := sum_bound hY hb
        _ ≤ 64*P^5 := by gcongr
    calc
      ((b-a).divisors.card:ℝ) ≤ C*((b-a:ℕ):ℝ)^(ε/5) := ht
      _ ≤ C*(64*P^5)^(ε/5) := by gcongr
      _ = (C*64^(ε/5))*P^ε := by
        rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast P 5,←Real.rpow_mul hp.le]
        norm_num only [Nat.cast_ofNat]
        rw [show (5:ℝ)*(ε/5)=ε by ring]
        ring
      _ ≤ D := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  let Z := P^(37/36:ℝ)
  have hPZ : P≤Z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP (show (1:ℝ)≤37/36 by norm_num)
  have hZ : 1≤Z := hP.trans hPZ
  have hZpow (n : ℕ) : Z^n=P^(37/36*(n:ℝ)) := by
    dsimp [Z]; rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
  have hlim₂ : (H:ℝ)^2*N ≤ (32*Z)^2 := by
    calc
      _ ≤ (16*P^(4/9:ℝ))^2*(2*P) := by gcongr
      _ = 512*P^(17/9:ℝ) := by
        rw [show (17/9:ℝ)=(4/9*2)+1 by norm_num,Real.rpow_add hp,Real.rpow_one,mul_pow,hHpow]
        norm_num <;> ring
      _ ≤ 512*Z^2 := by rw [hZpow]; gcongr; norm_num
      _ ≤ _ := by rw [mul_pow]; nlinarith [sq_nonneg Z]
  have hlim₃ : (H:ℝ)^3*N*A.card ≤ (32*Z)^4 := by
    calc
      _ ≤ (16*P^(4/9:ℝ))^3*(2*P)*(4*Y^2) := by gcongr
      _ = 32768*((P^(4/9*(3:ℝ))*P^(8/9*(2:ℝ)))*P^(1:ℝ)) := by
        rw [mul_pow,hHpow,hYpow,Real.rpow_one]; norm_num; ring
      _ = 32768*Z^4 := by rw [←Real.rpow_add hp,←Real.rpow_add hp,hZpow]; norm_num
      _ ≤ _ := by rw [mul_pow]; nlinarith [show 0≤Z^4 by positivity]
  have hcard : ((dyadic P).card:ℝ) ≤ 32*Z := by
    have h := (dyadic_card_bounds hP).2
    change ((dyadic P).card:ℝ) ≤ 2*P at h
    linarith
  have hh : (H:ℝ) ≤ 32*Z := by
    have hh' : P^(4/9:ℝ) ≤ P :=
      (Real.rpow_le_rpow_of_exponent_le hP (show (4/9:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)
    linarith
  have hm := support_energy (dyadic P) A H N D (32*Z) hD (by linarith) hgap
    (fun x hx => (mem_Ioc.mp hx).2) hcard hh hlim₂ hlim₃ hτ
  calc
    _ ≤ 9*(32*Z)*A.card*D := hm
    _ ≤ 9*(32*Z)*(4*Y^2)*D := by gcongr
    _ = 1152*K*P^(101/36+ε) := by
      dsimp only [D,Z]
      rw [hYpow,show 101/36+ε = (37/36+8/9*((2:ℕ):ℝ))+ε by ring,
        Real.rpow_add hp,Real.rpow_add hp]
      ring

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory QuarticRanges KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private def phase (p : ℕ × (ℕ × ℕ)) : ℤ := (p.1^5+sum₂ p.2 : ℕ)
private def sendPair (p : ℕ × (ℕ × ℕ)) := (p.1,sum₂ p.2)

private theorem polynomial (P Y x : ℝ) :
    genExpSum (fun _ => 1) phase (dyadic P ×ˢ (dyadic Y ×ˢ dyadic Y)) x =
      fifth (dyadic P) x*(fifth (dyadic Y) x)^2 := by
  simp only [phase,genExpSum,fifth,sum₂,sum_product,one_mul,Nat.cast_add,
    Nat.cast_pow,Int.cast_add,Int.cast_pow,Int.cast_natCast,mul_add,e_add,sq,sum_mul_sum]
  simp only [mul_sum]

private theorem parseval {ι : Type*} (S : Finset ι) (φ : ι → ℤ) :
    (∫ x in (0:ℝ)..1, ‖genExpSum (fun _ => 1) φ S x‖^2) =
      (((S ×ˢ S).filter (fun p => φ p.1=φ p.2)).card:ℝ) := by
  classical
  rw [show 2=2*1 by decide,KawadaWooley.evenMoment_eq_collisions]
  unfold KawadaWooley.phaseCollisions
  congr 1
  apply card_bij (fun x _ => x 0)
  · intro x hx
    obtain ⟨hx,hφ⟩ := mem_filter.mp hx
    have h := Fintype.mem_piFinset.mp hx 0
    simp only [Fin.sum_univ_one,sub_eq_zero] at hφ
    exact mem_filter.mpr ⟨h,hφ⟩
  · intro x hx y hy he;funext i;simpa only [Fin.eq_zero i] using he
  · intro p hp
    obtain ⟨hS,hφ⟩ := mem_filter.mp hp
    refine ⟨fun _ => p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hS),?_⟩,rfl⟩
    simp [hφ]

/-- Parseval for the ordered terminal collision tuples with natural exponents. -/
theorem moment_eq_tuple_count (P Y : ℝ) :
    moment (fun x => fifth (dyadic P) x*(fifth (dyadic Y) x)^2)=
      let S := dyadic P ×ˢ (dyadic Y ×ˢ dyadic Y)
      (((S ×ˢ S).filter (fun p => p.1.1^5+sum₂ p.1.2=p.2.1^5+sum₂ p.2.2)).card:ℝ) := by
  unfold moment
  simp_rw [←polynomial,parseval]
  simp only [phase,Int.natCast_inj]

private theorem weighted_energy (P Y L : ℝ) (hL : 0 ≤ L)
    (hm : ∀ a : ℕ, (((dyadic Y ×ˢ dyadic Y).filter (fun p => sum₂ p=a)).card:ℝ) ≤ L) :
    (∫ x in (0:ℝ)..1, ‖fifth (dyadic P) x*(fifth (dyadic Y) x)^2‖^2) ≤
      (energyPairs (dyadic P) (sums₂ Y)).card*L^2 := by
  let B := dyadic Y ×ˢ dyadic Y
  let S := dyadic P ×ˢ B
  let Z := (S ×ˢ S).filter (fun p => phase p.1=phase p.2)
  let E := energyPairs (dyadic P) (sums₂ Y)
  let F (p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) := (sendPair p.1,sendPair p.2)
  have hmem (z : ℕ × (ℕ × ℕ)) (hz : z ∈ S) : sendPair z ∈ dyadic P ×ˢ sums₂ Y := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨hx,mem_image.mpr ⟨_,hy,rfl⟩⟩
  have hmaps : Set.MapsTo F Z E := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hmem _ hx,hmem _ hy⟩,?_⟩
    change ((p.1.1^5+sum₂ p.1.2:ℕ):ℤ)=((p.2.1^5+sum₂ p.2.2:ℕ):ℤ) at he
    exact Int.ofNat_inj.mp he
  have hf (t : (ℕ × ℕ) × (ℕ × ℕ)) :
      ((Z.filter (fun p => F p=t)).card:ℝ) ≤ L^2 := by
    let A := B.filter (fun p => sum₂ p=t.1.2)
    let A' := B.filter (fun p => sum₂ p=t.2.2)
    have hc : (Z.filter (fun p => F p=t)).card ≤ (A ×ˢ A').card := by
      apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
      · intro p hp
        obtain ⟨hz,hz'⟩ := mem_filter.mp hp
        obtain ⟨hp,_⟩ := mem_filter.mp hz
        obtain ⟨hx,hy⟩ := mem_product.mp hp
        exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hx).2,congrArg (fun u => u.1.2) hz'⟩,
          mem_filter.mpr ⟨(mem_product.mp hy).2,congrArg (fun u => u.2.2) hz'⟩⟩
      · intro p hp q hq he
        have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        have h₁ : p.1.1=q.1.1 := congrArg (fun z => z.1.1) h
        have h₂ : p.2.1=q.2.1 := congrArg (fun z => z.2.1) h
        have he' : (p.1.2,p.2.2)=(q.1.2,q.2.2) := he
        obtain ⟨h₃,h₄⟩ := Prod.mk.inj he'
        exact Prod.ext (Prod.ext h₁ h₃) (Prod.ext h₂ h₄)
    calc
      _ ≤ ((A ×ˢ A').card:ℝ) := by exact_mod_cast hc
      _ = (A.card:ℝ)*A'.card := by simp only [card_product,Nat.cast_mul]
      _ ≤ L*L := mul_le_mul (hm _) (hm _) (by positivity) hL
      _ = _ := (sq _).symm
  simp_rw [←polynomial,parseval]
  change (Z.card:ℝ) ≤ E.card*L^2
  rw [card_eq_sum_card_fiberwise hmaps,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ E,L^2 := sum_le_sum (fun t _ => hf t)
    _ = _ := by simp

/-- At the actual terminal ranges of (6.4), the third-difference divisor
estimate improves 53/18 to 101/36. The target is 25/9. -/
theorem terminal_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0<C ∧ ∀ P : ℝ, 1≤P →
      moment (fun x => fifth (dyadic P) x*(fifth (dyadic (P^(8/9:ℝ))) x)^2) ≤
        C*P^(101/36+ε) := by
  obtain ⟨C,hC,hS⟩ := terminal_support (show 0<ε/2 by positivity)
  obtain ⟨K,hK,hf⟩ := fifth_sum_fiber_rpow (show 0<ε/20 by positivity)
  let D := K*2^(ε/4)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨C*D^2,by positivity,?_⟩
  intro P hP
  have hp : 0<P := by linarith
  let Y := P^(8/9:ℝ)
  have hY : 1≤Y := Real.one_le_rpow hP (by norm_num)
  have hYP : Y≤P := (Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (8/9:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hB : dyadic Y ⊆ Icc 1 ⌊2*P⌋₊ := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega,hr.trans (Nat.floor_mono (by linarith))⟩
  have hmax : (⌊2*P⌋₊:ℝ)≤2*P := Nat.floor_le (by positivity)
  have hF (a : ℕ) :
      (((dyadic Y ×ˢ dyadic Y).filter (fun p => sum₂ p=a)).card:ℝ) ≤ D*P^(ε/4) := by
    have h := hf _ _ hB (a:ℤ)
    have he : (dyadic Y ×ˢ dyadic Y).filter (fun p => sum₂ p=a) = sumFiber (dyadic Y) (a:ℤ) := by
      unfold sumFiber
      apply filter_congr
      intro p _
      change sum₂ p=a ↔ ((sum₂ p:ℕ):ℤ)=(a:ℤ)
      exact Int.natCast_inj.symm
    rw [he]
    apply h.trans
    calc
      _ ≤ K*((2*P)^5)^(ε/20) := by push_cast; gcongr
      _ = D*P^(ε/4) := by
        rw [←Real.rpow_natCast (2*P) 5,←Real.rpow_mul (by positivity)]
        norm_num only [Nat.cast_ofNat]
        rw [show (5:ℝ)*(ε/20)=ε/4 by ring,Real.mul_rpow (by norm_num) hp.le]
        dsimp only [D]
        ring
  calc
    _ ≤ (energyPairs (dyadic P) (sums₂ Y)).card*(D*P^(ε/4))^2 :=
      weighted_energy _ _ _ (by positivity) hF
    _ ≤ (C*P^(101/36+ε/2))*(D*P^(ε/4))^2 := by gcongr; exact hS P hP
    _ = C*D^2*P^(101/36+ε) := by
      rw [mul_pow,←Real.rpow_natCast (P^(ε/4)) 2,←Real.rpow_mul hp.le]
      calc
        _ = C*D^2*(P^(101/36+ε/2)*P^((ε/4)*((2:ℕ):ℝ))) := by ring
        _ = _ := by
          rw [←Real.rpow_add hp]
          congr 2
          push_cast
          ring

end KawadaWooley.QuinticDavenport
end
end

section
namespace KawadaQuinticSieve

open Finset

/-- An integer below the cube of the sifting threshold has at most two prime
factors, counted with multiplicity, if it has no prime factor below the threshold. -/
theorem prime_cofactor_of_rough {x z : ℕ} (hx : 1 < x) (hrough : z ≤ x.minFac)
    (hsize : x < z^3) (hxcomp : ¬x.Prime) : (x / x.minFac).Prime := by
  let m := x / x.minFac
  have hmx : x.minFac * m = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hmdiv : m ∣ x := ⟨x.minFac, by rw [mul_comm]; exact hmx.symm⟩
  have hpm := Nat.minFac_le_div (by omega : 0 < x) hxcomp
  have hprime := Nat.minFac_prime (by omega : x ≠ 1)
  have htwo : 2 ≤ m := hprime.two_le.trans hpm
  change m.Prime
  by_contra hm
  have hpq : x.minFac ≤ m.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le ((Nat.minFac_dvd m).trans hmdiv)
  have hsquare : z^2 ≤ m := (Nat.pow_le_pow_left (hrough.trans hpq) 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < m) hm)
  have hcube : z^3 ≤ x := by
    rw [← hmx, show z^3 = z*z^2 by ring]
    exact Nat.mul_le_mul hrough hsquare
  omega

def survivors (A : Finset ℕ) (z : ℕ) : Finset ℕ :=
  A.filter (fun x => z ≤ x.minFac)

/-- The semiprime bands are indexed by their smaller prime factor. -/
def smallSemiprimes (A : Finset ℕ) (z cut : ℕ) : Finset ℕ :=
  A.filter (fun x => z ≤ x.minFac ∧ x.minFac < cut ∧ (x / x.minFac).Prime)

def largeSemiprimes (A : Finset ℕ) (z cut : ℕ) : Finset ℕ :=
  A.filter (fun x => z ≤ x.minFac ∧ cut ≤ x.minFac ∧ (x / x.minFac).Prime)

/-- The finite sieve partition behind Kawada–Wooley (7.4), valid for any weights. -/
theorem weighted_sieve_partition {M : Type*} [AddCommMonoid M] (w : ℕ → M)
    (A : Finset ℕ) (z cut : ℕ) (hA : ∀ x ∈ A, 1 < x ∧ z ≤ x ∧ x < z^3) :
    (∑ x ∈ survivors A z, w x) =
      (∑ x ∈ A.filter Nat.Prime, w x) +
      (∑ x ∈ smallSemiprimes A z cut, w x) +
      (∑ x ∈ largeSemiprimes A z cut, w x) := by
  classical
  simp only [survivors, smallSemiprimes, largeSemiprimes, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hlarge, hz, hsize⟩ := hA x hx
  by_cases hp : x.Prime
  · simp [hp, hz, Nat.div_self (by omega : 0 < x), Nat.not_prime_one]
  · by_cases hrough : z ≤ x.minFac
    · have hc := prime_cofactor_of_rough hlarge hrough hsize hp
      by_cases hcut : x.minFac < cut
      · simp [hp, hrough, hc, hcut, Nat.not_le.mpr hcut]
      · simp [hp, hrough, hc, hcut, Nat.le_of_not_gt hcut]
    · simp [hp, hrough]

/-- The weight of a distinguished summand is the number of completions by the
twenty ordered fifth powers in their individual prime ranges. -/
def quinticCompletions (N : ℕ) (Y : Fin 20 → Finset ℕ) (x : ℕ) : ℕ :=
  ((Fintype.piFinset Y).filter (fun y => x^5 + ∑ i, (y i)^5 = N)).card

def representationCount (N : ℕ) (A : Finset ℕ) (Y : Fin 20 → Finset ℕ) : ℕ :=
  ∑ x ∈ A, quinticCompletions N Y x

/-- Exact subtraction of the two disjoint semiprime bands with multiplicities. -/
theorem prime_representation_count (N : ℕ) (A : Finset ℕ) (Y : Fin 20 → Finset ℕ)
    (z cut : ℕ) (hA : ∀ x ∈ A, 1 < x ∧ z ≤ x ∧ x < z^3) :
    representationCount N (A.filter Nat.Prime) Y =
      representationCount N (survivors A z) Y -
      representationCount N (smallSemiprimes A z cut) Y -
      representationCount N (largeSemiprimes A z cut) Y := by
  have h := weighted_sieve_partition (quinticCompletions N Y) A z cut hA
  change representationCount N (survivors A z) Y =
    representationCount N (A.filter Nat.Prime) Y + representationCount N (smallSemiprimes A z cut) Y +
    representationCount N (largeSemiprimes A z cut) Y at h
  omega

/-- A strict sifted excess directly produces the twenty-one primes, with their bounds. -/
theorem prime_tuple_of_sieve_excess (N : ℕ) (A : Finset ℕ) (Y : Fin 20 → Finset ℕ)
    (z cut : ℕ) (hA : ∀ x ∈ A, 1 < x ∧ z ≤ x ∧ x < z^3)
    (hwindow : A ⊆ Icc 3 N) (hY : ∀ i, ∀ y ∈ Y i, y ∈ Icc 3 N ∧ y.Prime)
    (hexcess : representationCount N (smallSemiprimes A z cut) Y +
      representationCount N (largeSemiprimes A z cut) Y < representationCount N (survivors A z) Y) :
    ∃ p : Fin 21 → ℕ, (∀ i, p i ∈ Icc 3 N ∧ (p i).Prime) ∧ (∑ i, (p i)^5) = N := by
  have hpos : 0 < representationCount N (A.filter Nat.Prime) Y := by
    rw [prime_representation_count N A Y z cut hA]
    omega
  obtain ⟨x, hx, hw⟩ := exists_ne_zero_of_sum_ne_zero (f := quinticCompletions N Y) hpos.ne'
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  obtain ⟨hyY, hsum⟩ := mem_filter.mp hy
  refine ⟨Fin.cons x y, ?_, ?_⟩
  · exact Fin.cases ⟨hwindow (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
      (fun i => hY i _ ((Fintype.mem_piFinset.mp hyY) i))
  · rw [Fin.sum_univ_succ]
    exact hsum

/-- The explicit coefficient left after subtracting the semiprime contributions
in Lemmas 7.2 and 7.3 of Kawada–Wooley is greater than 0.049. -/
theorem sieve_margin :
    let c : ℝ := 183 / 10000
    (49 : ℝ)/1000 < 4/(3-66*c) * Real.log (((7-198*c)*(1-32*c))/(64*c))
      - Real.log ((1-32*c)/(16*c)) := by
  dsimp
  have hL := Real.sum_range_le_log_div (x := (712697 : ℝ)/8032697) (by norm_num) (by norm_num) 2
  have hU := Real.log_div_le_sum_range_add (x := (38 : ℝ)/221) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hL hU ⊢
  linarith only [hL, hU]

/-- One-sided versions of the three estimates in Lemmas 7.2 and 7.3 suffice
once each normalized error is below one third of the certified margin. -/
theorem excess_of_sieve_estimates {R₁ R₂ R₃ M ε : ℝ} (hM : 0 < M) (hε : ε < 49/3000) :
    let c : ℝ := 183/10000
    M * (4/(3-66*c)*Real.log (7/2-99*c) - ε) ≤ R₁ →
    R₂ ≤ M * (Real.log ((1-32*c)/(16*c)) + ε) →
    R₃ ≤ M * (4/(3-66*c)*Real.log ((32*c)/(1-32*c)) + ε) →
    R₂ + R₃ < R₁ := by
  dsimp
  intro h₁ h₂ h₃
  let c : ℝ := 183/10000
  have hlog : Real.log (((7-198*c)*(1-32*c))/(64*c)) =
      Real.log (7/2-99*c) - Real.log ((32*c)/(1-32*c)) := by
    rw [← Real.log_div (by norm_num [c] : (7/2-99*c) ≠ 0)
      (by norm_num [c] : (32*c)/(1-32*c) ≠ 0)]
    norm_num [c]
  have hmargin := sieve_margin
  change 49/1000 < 4/(3-66*c)*Real.log (((7-198*c)*(1-32*c))/(64*c))
    - Real.log ((1-32*c)/(16*c)) at hmargin
  rw [hlog] at hmargin
  have hgap : Real.log ((1-32*c)/(16*c)) + ε +
      (4/(3-66*c)*Real.log ((32*c)/(1-32*c)) + ε) <
      4/(3-66*c)*Real.log (7/2-99*c) - ε := by
    norm_num [c] at hmargin ⊢
    linarith only [hmargin, hε]
  have hscale := mul_lt_mul_of_pos_left hgap hM
  rw [mul_add] at hscale
  exact (add_le_add h₂ h₃).trans_lt (hscale.trans_le h₁)

end KawadaQuinticSieve
end

section
namespace KawadaQuinticSieve
open Finset Filter
noncomputable section

def quinticScale (N : ℕ) : ℝ := (N:ℝ)^(1/5:ℝ)/2
def sieveThreshold (P : ℝ) : ℕ := ⌈(2*P)^(1/3:ℝ)⌉₊
def semiprimeCut (P : ℝ) : ℕ := ⌈(2*P)^(1-32*(183/10000:ℝ))⌉₊
def distinguishedRange (P : ℝ) := (Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter fun (x : ℕ) => (x:ℝ)<2*P
def primeRange (Q : ℝ) := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime

theorem quinticScale_pow (N : ℕ) : (2*quinticScale N)^5=(N:ℝ) := by
  rw [quinticScale,show 2*((N:ℝ)^(1/5:ℝ)/2)=(N:ℝ)^(1/5:ℝ) by ring,
    ←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg N),show (1/5:ℝ)*(5:ℕ)=1 by norm_num,Real.rpow_one]

theorem distinguished_bounds {P : ℝ} (hP : 2 ≤ P) {x : ℕ} (hx : x ∈ distinguishedRange P) :
    1 < x ∧ sieveThreshold P ≤ x ∧ x < (sieveThreshold P)^3 := by
  obtain ⟨hm,hxhi⟩ := mem_filter.mp hx
  obtain ⟨hlo,_⟩ := mem_Ioc.mp hm
  have hp : 0 < P := by linarith
  have hxlo : P < x := lt_of_lt_of_le (Nat.lt_floor_add_one P) (by exact_mod_cast hlo)
  have hcube : 2*P ≤ P^3 := by nlinarith only [mul_nonneg hp.le (show 0 ≤ P^2-2 by nlinarith only [hP,sq_nonneg (P-2)])]
  have he : (2*P)^(1/3:ℝ) ≤ P := by
    apply (Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
    rw [←Real.rpow_natCast P 3,←Real.rpow_mul hp.le,show (3:ℕ)*(1/3:ℝ)=1 by norm_num,Real.rpow_one]
  have hz : (2*P)^(1/3:ℝ) ≤ (sieveThreshold P:ℝ) := Nat.le_ceil _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (show 0 ≤ 2*P by positivity) _) hz 3
  have heq : ((2*P)^(1/3:ℝ))^3=2*P := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity : 0 ≤ 2*P),
      show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one]
  rw [heq] at hpow
  have hx1 : (1:ℝ) < x := by linarith
  exact ⟨by exact_mod_cast hx1,Nat.ceil_le.mpr (he.trans hxlo.le),by exact_mod_cast hxhi.trans_le hpow⟩

theorem quintic_windows {P : ℝ} {N : ℕ} (hP : 2 ≤ P) (hN : (2*P)^5=(N:ℝ))
    (Q : Fin 20 → ℝ) (hQ : ∀ i, 2 ≤ Q i ∧ Q i ≤ P) :
    distinguishedRange P ⊆ Icc 3 N ∧
      ∀ i, ∀ p ∈ primeRange (Q i), p ∈ Icc 3 N ∧ p.Prime := by
  have hp : 0 < P := by linarith
  have hle : 2*P ≤ (N:ℝ) := by
    rw [←hN]
    simpa using pow_le_pow_right₀ (show 1 ≤ 2*P by linarith) (show 1 ≤ 5 by decide)
  constructor
  · intro p h
    obtain ⟨hmem,hlt⟩ := mem_filter.mp h
    have hpmin := (mem_Ioc.mp hmem).1
    have htwo : 2 ≤ ⌊P⌋₊ := Nat.le_floor (by exact_mod_cast hP)
    exact mem_Icc.mpr ⟨by omega,by exact_mod_cast hlt.le.trans hle⟩
  · intro i p h
    obtain ⟨hmem,hprime⟩ := mem_filter.mp h
    obtain ⟨hmin,hmax⟩ := mem_Ioc.mp hmem
    have htwo : 2 ≤ ⌊Q i⌋₊ := Nat.le_floor (by exact_mod_cast (hQ i).1)
    have hu : (p:ℝ) ≤ 2*(Q i) := (Nat.cast_le.mpr hmax).trans
      (Nat.floor_le (by linarith only [(hQ i).1]))
    have hn : (p:ℝ) ≤ N := (hu.trans (by linarith only [(hQ i).2] : 2*Q i ≤ 2*P)).trans hle
    exact ⟨mem_Icc.mpr ⟨by omega,by exact_mod_cast hn⟩,hprime⟩


/-- Uniform one-sided numerical form of Lemmas 7.2 and 7.3 with 1/100 allowed error.
The reference mass is the common positive singular-series/singular-integral product. -/
def sieveEstimates (N : ℕ) (P : ℝ) (Q : Fin 20 → ℝ) : Prop :=
  let A := distinguishedRange P
  let Y := fun i => primeRange (Q i)
  let z := sieveThreshold P
  let cut := semiprimeCut P
  let c : ℝ := 183/10000
  ∃ M : ℝ, 0 < M ∧
    M*(4/(3-66*c)*Real.log (7/2-99*c)-1/100) ≤ (representationCount N (survivors A z) Y:ℝ) ∧
    (representationCount N (smallSemiprimes A z cut) Y:ℝ) ≤ M*(Real.log ((1-32*c)/(16*c))+1/100) ∧
    (representationCount N (largeSemiprimes A z cut) Y:ℝ) ≤ M*(4/(3-66*c)*Real.log ((32*c)/(1-32*c))+1/100)

theorem tuple_of_paper_estimates {N : ℕ} {P : ℝ} (hP : 2 ≤ P) (hN : (2*P)^5=(N:ℝ))
    (Q : Fin 20 → ℝ) (hQ : ∀ i, 2 ≤ Q i ∧ Q i ≤ P) (he : sieveEstimates N P Q) :
    ∃ p : Fin 21 → ℕ, (∀ i, p i ∈ Icc 3 N ∧ (p i).Prime) ∧ ∑ i, (p i)^5=N := by
  obtain ⟨M,hM,h₁,h₂,h₃⟩ := he
  have h := excess_of_sieve_estimates hM (by norm_num : (1:ℝ)/100 < 49/3000) h₁ h₂ h₃
  obtain ⟨hA,hY⟩ := quintic_windows hP hN Q hQ
  apply prime_tuple_of_sieve_excess N (distinguishedRange P) (fun i => primeRange (Q i))
    (sieveThreshold P) (semiprimeCut P) (fun _ hx => distinguished_bounds hP hx) hA hY
  exact_mod_cast h

/-- At the paper's scale P=N^(1/5)/2, the three count estimates give the exact frozen
fifth-power conclusion for all sufficiently large odd integers. -/
theorem quintic_of_sieve_estimates (Q : ℝ → Fin 20 → ℝ)
    (hQ : ∀ᶠ P : ℝ in atTop, ∀ i, 2 ≤ Q P i ∧ Q P i ≤ P)
    (hest : ∀ᶠ N : ℕ in atTop, N % 2 = 1 → sieveEstimates N (quinticScale N) (Q (quinticScale N))) :
    ∃ N₅ : ℕ, 63 ≤ N₅ ∧ ∀ N : ℕ, N₅ ≤ N → N % 2 = 1 →
      ∃ p : Fin 21 → ℕ, (∀ i, p i ∈ Icc 3 N ∧ (p i).Prime) ∧ ∑ i, (p i)^5=N := by
  have hs : Tendsto quinticScale atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)^(1/5:ℝ)/2) atTop atTop
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0:ℝ)<2)
  have hev := (hs.eventually hQ).and ((hs.eventually (eventually_ge_atTop 2)).and hest)
  obtain ⟨N₀,h⟩ := eventually_atTop.mp hev
  refine ⟨max 63 N₀,le_max_left ..,?_⟩
  intro N hN hodd
  obtain ⟨h₁,h₂,h₃⟩ := h N ((le_max_right ..).trans hN)
  exact tuple_of_paper_estimates h₂ (quinticScale_pow N) _ h₁ (h₃ hodd)

end
end KawadaQuinticSieve
end

section
namespace KawadaQuinticSieve
open Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- The exact generating function for the restricted 21-term quintic count. -/
def sieveIntegrand (N : ℕ) (A : Finset ℕ) (Y : Fin 20 → Finset ℕ) (x : ℝ) : ℂ :=
  genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) A x *
  (∏ i, genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) (Y i) x)*e (-x*(N:ℝ))

private theorem fixed_coefficient (N p : ℕ) (Y : Fin 20 → Finset ℕ) (t : ℝ) :
    (∫ x in t..t+1, (∏ i, genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) (Y i) x)*
      e (-x*((N:ℝ)-(p:ℝ)^5))) = (quinticCompletions N Y p:ℂ) := by
  classical
  have h := integral_prod_genExpSum_mul_e_neg_shift 20 (fun _ _ => 1)
    (fun _ (n : ℕ) => (n:ℤ)^5) Y ((N:ℤ)-(p:ℤ)^5) t
  push_cast at h
  have hfin : (Fintype.piFinset Y).filter (fun y => (∑ i, (y i:ℤ)^5)=(N:ℤ)-(p:ℤ)^5) =
      (Fintype.piFinset Y).filter (fun y => p^5+∑ i, (y i)^5=N) := by
    ext y
    simp only [mem_filter]
    apply and_congr_right
    intro _
    have he : (∑ i, (y i:ℤ)^5) = ((∑ i, (y i)^5:ℕ):ℤ) := by push_cast; rfl
    rw [he,eq_sub_iff_add_eq,add_comm]
    exact_mod_cast Iff.rfl
  rw [h,repCountGen,quinticCompletions,hfin]
  simp

/-- Orthogonality (7.5), with arbitrary sifting bands and arbitrary period endpoints. -/
theorem representation_integral (N : ℕ) (A : Finset ℕ) (Y : Fin 20 → Finset ℕ) (t : ℝ) :
    (∫ x in t..t+1, sieveIntegrand N A Y x) = (representationCount N A Y:ℂ) := by
  classical
  let G := fun x : ℝ => ∏ i, genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^5) (Y i) x
  let f := fun (p : ℕ) (x : ℝ) => G x * e (-x*((N:ℝ)-(p:ℝ)^5))
  have hG : Continuous G := continuous_finsetProd _ fun i _ => continuous_genExpSum _ _ _
  have hterm p : Continuous (f p) := hG.mul (continuous_e.comp (continuous_id.neg.mul continuous_const))
  have he x : sieveIntegrand N A Y x = ∑ p ∈ A, f p x := by
    unfold sieveIntegrand
    change (∑ p ∈ A, (1:ℂ)*e (x*((((p:ℤ)^5):ℤ):ℝ)))*G x*e (-x*(N:ℝ)) = _
    rw [sum_mul,sum_mul]
    apply sum_congr rfl
    intro p _
    dsimp [f]
    push_cast
    rw [one_mul,mul_comm (e _) (G x),mul_assoc,←e_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s := A) (fun p _ => (hterm p).intervalIntegrable _ _),
    representationCount,Nat.cast_sum]
  exact sum_congr rfl fun p _ => fixed_coefficient N p Y t

end
end KawadaQuinticSieve
end

section
namespace KawadaQuinticRows
open Filter Finset MeasureTheory KawadaQuinticSieve KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- The fixed major and minor arc integrals recover the exact count for any
choice of distinguished set and the twenty actual dyadic prime ranges. -/
theorem count_arcs (P : ℝ) (T : Finset ℕ) (n : ℕ) {L H : ℝ} (hL : 1≤L) (hsep : 2*L^2<H) :
    (representationCount n T (primeRanges P):ℂ) =
      majorArcIntegralFixed (circleProduct P T n) L H+minorArcIntegralFixed (circleProduct P T n) L H := by
  let F := circleProduct P T n
  have hco : (representationCount n T (primeRanges P):ℂ)=representationIntegral F := by
    have h := representation_integral n T (primeRanges P) 0
    simpa only [zero_add,representationIntegral,F,circleProduct,KawadaQuinticMoments.box,fifth,sieveIntegrand] using h.symm
  have hcont (A : Finset ℕ) : Continuous (fifth A) := continuous_genExpSum _ _ _
  have hF : Continuous F := by
    have hb : Continuous (box (primeRanges P)) := continuous_finsetProd _ fun i _ => hcont _
    exact ((hcont T).mul hb).mul (continuous_e.comp (by fun_prop))
  have hper : Function.Periodic F 1 := by
    intro x
    have h (A : Finset ℕ) : fifth A (x+1)=fifth A x := periodic_genExpSum _ _ _ x
    have hh := e_periodic_mul_int (-(n:ℤ)) x
    simp only [Int.cast_neg,Int.cast_natCast,mul_neg,←neg_mul] at hh
    simp only [F,circleProduct,KawadaQuinticMoments.box,h,hh]
  exact hco.trans (representationIntegral_eq_majorArcIntegralFixed_add_minorArcIntegralFixed
    hper hL hsep hF.integrableOn_Icc)

end
end KawadaQuinticRows
end

section
namespace KawadaQuinticRows
open Filter Finset KawadaWooley KawadaQuinticIntegral KawadaQuinticInversion
open KawadaQuinticTail KawadaQuinticMajor KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- The twenty-one prime blocks on the existing logarithmic major arcs.
The first diminishing range is the full size P and therefore also supplies
the estimate for the distinguished prime block. -/
theorem pure_major_error (k : ℕ) (hk : 22≤k) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ n : ℕ,
      let L := (Real.log P)^k
      ‖majorArcIntegralFixed (circleProduct P (primeDyadic P) n) L (P^5/L)-
        seriesCut L n*truncated P n L‖ ≤ C*mainScale P/Real.log P := by
  obtain ⟨D,hD,hd⟩ := prime_blocks k (k*5)
  have ht : Tendsto (fun P : ℝ => (Real.log P)^(k*5)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k*5≠0)).comp Real.tendsto_log_atTop
  refine ⟨(42*3^21)*D,by positivity,?_⟩
  filter_upwards [hd,arcs_separated_exp k,eventually_ge_atTop (32:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop D)] with P H hsep hP hlog hlarge n
  let L := (Real.log P)^k
  have hp : 1<P := by linarith
  have hp0 := zero_lt_one.trans hp
  have hL : 1≤ L := one_le_pow₀ hlog
  have hL0 := zero_lt_one.trans_le hL
  have hpow : L^5=(Real.log P)^(k*5) := (pow_mul ..).symm
  have hb (i : Fin 20) q (hq : q∈majorArcDenoms L) a (_ : a∈coprimeResidues q) β (he : |β|≤L/P^5) :
      ‖fifth (primeRanges P i) ((a:ℝ)/q+β)-gauss q a*dyadicIntegral (scales P i) β‖ ≤
        D/L^5*scales P i := by
    have h := H i q a (mem_Icc.mp hq).1 ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hL0.le)) β he
    simpa only [primeRanges,hpow,div_mul_eq_mul_div] using h
  have hb₀ q (hq : q∈majorArcDenoms L) a (ha : a∈coprimeResidues q) β (he : |β|≤L/P^5) :
      ‖fifth (primeDyadic P) ((a:ℝ)/q+β)-gauss q a*dyadicIntegral P β‖≤D/L^5*P := by
    simpa only [primeRanges,(first_scales P).1] using hb 0 q hq a ha β he
  have hcard : ((primeDyadic P).card:ℝ) ≤ 2*P := by
    have hh : (primeDyadic P).card ≤ (Finset.Ioc ⌊P⌋₊ ⌊2*P⌋₊).card := card_filter_le ..
    exact (Nat.cast_le.mpr (hh.trans (by rw [Nat.card_Ioc];omega))).trans (Nat.floor_le (by positivity))
  have hδ : D/L^5≤1 := (div_le_one (pow_pos hL0 _)).mpr (hpow ▸ hlarge)
  have hm := integrate_product hp hL hsep (div_nonneg hD.le (pow_nonneg hL0.le _)) hδ
    (primeDyadic P) (dyadicIntegral P) n hcard (dyadic_cont hp) hb₀ hb
  rw [ordinary_model_integral] at hm
  apply hm.trans
  apply integrated_scale hP hlog hL0 _ hD.le
  dsimp [L]
  rw [←pow_mul]
  exact pow_le_pow_right₀ hlog (by omega)

private theorem finite_lower (k : ℕ) (hk : 22≤k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, (n:ℝ)=(2*P)^5 →
      (n:ℤ) ≡ 1 [ZMOD 2] →
      let L := (Real.log P)^k
      let S := ∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 5 21 q n
      c*mainScale P ≤ (S*truncated P n L).re := by
  obtain ⟨d,hd,h⟩ := KawadaGauss.PowerCase.quintic.truncated_series_uniform_lower
  have hL : Tendsto (fun P : ℝ => (Real.log P)^k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp Real.tendsto_log_atTop
  refine ⟨d/(2*160^21),by positivity,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop.comp hL).eventually h,eventually_ge_atTop (32:ℝ),
    hL.eventually (eventually_ge_atTop (160^11:ℝ))] with P hS hp hl n hn hmod
  have hJ := truncated_lower hp hl
  dsimp only
  rw [Complex.mul_re,truncated_real,mul_zero,sub_zero,hn]
  apply (le_of_eq (by ring : (d/(2*160^21))*mainScale P=d*(mainScale P/(2*160^21)))).trans
  exact mul_le_mul (hS n hmod) hJ.2 (by have := hJ.1; positivity) (hd.trans_le (hS n hmod)).le

/-- Uniform positive major-arc contribution with all twenty-one variables prime. -/
theorem pure_major_lower (k : ℕ) (hk : 22≤k) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, (n:ℝ)=(2*P)^5 → (n:ℤ) ≡ 1 [ZMOD 2] →
      let L := (Real.log P)^k
      c*mainScale P ≤ (majorArcIntegralFixed (circleProduct P (primeDyadic P) n) L (P^5/L)).re := by
  obtain ⟨c,hc,hcP⟩ := finite_lower k hk
  obtain ⟨C,hC,hCP⟩ := pure_major_error k hk
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hcP,hCP,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/c))] with P hmain herr hp hlog n hn hodd
  let L := (Real.log P)^k
  let S := seriesCut L n*truncated P n L
  let J := majorArcIntegralFixed (circleProduct P (primeDyadic P) n) L (P^5/L)
  have hM := main_pos hp
  have hCL : C ≤ c/2*Real.log P := by
    have := (div_le_iff₀ hc).mp hlog
    linarith
  have he : C*mainScale P/Real.log P≤c/2*mainScale P := by
    apply (div_le_iff₀ (Real.log_pos hp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hCL hM.le]
  have hS : c*mainScale P ≤ S.re := hmain n hn hodd
  have hJ : ‖J-S‖ ≤ C*mainScale P/Real.log P := herr n
  have hsub := (Complex.abs_re_le_norm (J-S)).trans (hJ.trans he)
  rw [Complex.sub_re] at hsub
  change c/2*mainScale P≤J.re
  linarith only [hS,(abs_le.mp hsub).1]

end
end KawadaQuinticRows
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset Filter KawadaQuinticIntegral
open scoped Classical

private theorem iterate_product (A F : ℕ→ℝ) (hA : ∀ j,0 ≤ A j) (k : ℕ)
    (hstep : ∀ j < k,F j ≤ A j*F (j+1)) : F 0 ≤ (∏ j ∈ range k,A j)*F k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,mul_assoc]
    exact (ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))).trans
      (mul_le_mul_of_nonneg_left (hstep k (Nat.lt_succ_self k)) (prod_nonneg (fun i _ => hA i)))

/-- All seven true fifth-power recurrences multiply the terminal mean only by its
seven outer lengths and an arbitrarily small power of the original parameter.
Any exponent loss in the terminal estimate consequently transfers additively. -/
theorem seven_terminal_transfer {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ P : ℝ in atTop,
      tailMean P 1 10 ≤ C*P^ε*(∏ i ∈ range 7,rangeSize P (i+1))*tailMean P 8 3 := by
  let δ := ε/7
  have hδ : 0 < δ := by dsimp [δ];positivity
  obtain ⟨D,hD,ho⟩ := five_unconditional_recurrences hδ
  obtain ⟨K,hK,hi⟩ := two_inner_recurrences hδ
  let C := D+K
  have hC : 0 < C := add_pos hD hK
  refine ⟨C^7,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ho 1 (by decide) (by decide),ho 2 (by decide) (by decide),
    ho 3 (by decide) (by decide),ho 4 (by decide) (by decide),ho 5 (by decide) (by decide),
    hi 6 4 (by decide),hi 7 3 (by decide)] with P hp h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let A := fun i : ℕ => C*rangeSize P (i+1)*P^δ
  let F := fun i : ℕ => tailMean P (i+1) (10-i)
  have hp0 : 0 < P := zero_lt_one.trans_le hp
  have hA (i) : 0 ≤ A i := by dsimp [A,rangeSize];positivity
  have hstep (j n : ℕ) {k : ℝ} (hk : k ≤ C) (he : KawadaQuinticIntegral.rangeExponent j ≤ 1) :
      k*(rangeSize P j)^(1+δ)*tailMean P (j+1) n ≤ C*rangeSize P j*P^δ*tailMean P (j+1) n := by
    have hr : 0 < rangeSize P j := Real.rpow_pos_of_pos hp0 _
    have hr' : rangeSize P j ≤ P := (Real.rpow_le_rpow_of_exponent_le hp he).trans_eq (Real.rpow_one _)
    rw [Real.rpow_add hr,Real.rpow_one]
    apply mul_le_mul_of_nonneg_right _ (tailMean_nonneg ..)
    rw [mul_assoc C]
    exact mul_le_mul hk (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hr' hδ.le) hr.le)
      (by positivity) hC.le
  have d : D ≤ C := le_add_of_nonneg_right hK.le
  have k : K ≤ C := le_add_of_nonneg_left hD.le
  have hs (i : ℕ) (hi : i < 7) : F i ≤ A i*F (i+1) := by
    interval_cases i
    · exact h₁.trans (hstep 1 9 d (by norm_num [KawadaQuinticIntegral.rangeExponent]))
    · exact h₂.trans (hstep 2 8 d (by norm_num [KawadaQuinticIntegral.rangeExponent]))
    · exact h₃.trans (hstep 3 7 d (by norm_num [KawadaQuinticIntegral.rangeExponent]))
    · exact h₄.trans (hstep 4 6 d (by norm_num [KawadaQuinticIntegral.rangeExponent]))
    · exact h₅.trans (hstep 5 5 d (by norm_num [KawadaQuinticIntegral.rangeExponent]))
    · exact h₆.trans (hstep 6 4 k (by norm_num [KawadaQuinticIntegral.rangeExponent]))
    · exact h₇.trans (hstep 7 3 k (by norm_num [KawadaQuinticIntegral.rangeExponent]))
  have h := iterate_product A F hA 7 hs
  have hprod : (∏ i ∈ range 7,A i)=C^7*P^ε*(∏ i ∈ range 7,rangeSize P (i+1)) := by
    dsimp [A];rw [prod_mul_distrib,prod_mul_distrib]
    simp only [prod_const,card_range]
    rw [←Real.rpow_mul_natCast hp0.le,show δ*((7:ℕ):ℝ)=ε by dsimp [δ];push_cast;ring];ring
  rw [hprod] at h
  exact h

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset Filter KawadaQuinticIntegral KawadaQuinticMoments QuinticPruning
open scoped Classical

theorem outer_times_terminal_volume (P : ℝ) :
    (∏ j ∈ range 7,rangeSize P (j+1))*(rangeSize P 8*(rangeSize P 9)^2)=realMass P := by
  norm_num [realMass,Fin.prod_univ_succ,Finset.prod_range_succ] <;> ring

/-- The exact first-mean interface used by the fifth-power minor arcs, including
any residual power in a terminal three-variable estimate. -/
theorem full_from_terminal_loss {T δ ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hterminal : ∀ᶠ P : ℝ in atTop,tailMean P 8 3 ≤
      T*P^δ*(rangeSize P 8*(rangeSize P 9)^2)) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ P : ℝ in atTop,
      moment (full (integerRanges P 1) (integerRanges P)) ≤ C*P^(δ+ε)*realMass P := by
  obtain ⟨C,hC,hs⟩ := seven_terminal_transfer hε
  refine ⟨C*T,mul_pos hC hT,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hterminal,hs] with P hp ht h
  rw [←first_ten]
  apply h.trans
  have hP : 0 ≤ ∏ j ∈ range 7,rangeSize P (j+1) := prod_nonneg (fun _ _ => Real.rpow_nonneg hp.le _)
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hp.le _)) hP)).trans_eq
  rw [←outer_times_terminal_volume,Real.rpow_add hp];ring

/-- A terminal estimate stated in its own longest length Y, with its two shorter
lengths Y^(8/9), transfers with loss precisely rangeExponent 8 times its local loss. -/
theorem full_from_local_terminal {T η ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hterminal : ∀ᶠ Y : ℝ in atTop,moment (fun x => fifth (QuarticRanges.dyadic Y) x*
      (fifth (QuarticRanges.dyadic (Y^(8/9:ℝ))) x)^2) ≤ T*Y^η*(Y*(Y^(8/9:ℝ))^2)) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P)) ≤
      C*P^(KawadaQuinticIntegral.rangeExponent 8*η+ε)*realMass P := by
  apply full_from_terminal_loss hT hε
  have he : 0 < KawadaQuinticIntegral.rangeExponent 8 := by norm_num [KawadaQuinticIntegral.rangeExponent]
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop he).eventually hterminal] with P hp h
  rw [terminal_three]
  change moment (fun x => fifth (QuarticRanges.dyadic (rangeSize P 8)) x*
    (fifth (QuarticRanges.dyadic (rangeSize P 9)) x)^2) ≤ _
  rw [terminal_scale hp.le,Real.rpow_mul hp.le]
  exact h

end KawadaWooley.QuinticDavenport
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset QuinticPruning KawadaQuinticRows KawadaQuinticSieve KawadaQuinticIntegral
open KawadaQuinticTail AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

theorem power_below_main :
    ∀ᶠ P : ℝ in atTop, P^(2*massExponent-4-1/2000) ≤ mainScale P/(Real.log P)^100 := by
  let e := massExponent-5+183/10000-1/2000
  have he : 5-183/10000+e < massExponent := by dsimp [e];linarith
  filter_upwards [first_mean_budget he,eventually_gt_atTop (0:ℝ)] with P h hp
  rw [mass_eq_rpow hp,←Real.rpow_add hp] at h
  convert h using 2
  dsimp [e]
  ring

private theorem positive_count_tuple {P : ℝ} {n : ℕ} (hP : 32≤P) (hn : (2*P)^5=(n:ℝ))
    (h : 0<representationCount n (primeDyadic P) (primeRanges P)) :
    ∃ p : Fin 21 → ℕ,(∀ i,p i∈Icc 3 n ∧ (p i).Prime) ∧ ∑ i,(p i)^5=n := by
  have hY := (quintic_windows (by linarith : 2≤P) hn (scales P) (sieve_scale_bounds hP)).2
  obtain ⟨x,hx,hw⟩ := exists_ne_zero_of_sum_ne_zero (f:=quinticCompletions n (primeRanges P)) h.ne'
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  obtain ⟨hyY,hsum⟩ := mem_filter.mp hy
  have he (Q : ℝ) : primeDyadic Q=primeRange Q := by ext z;simp [primeDyadic,primeRange]
  have hx' : x∈primeRange (scales P 0) := by simpa only [(first_scales P).1,he] using hx
  refine ⟨Fin.cons x y,Fin.cases (hY 0 _ hx') (fun i => hY i _ (by simpa only [KawadaQuinticRows.primeRanges,he,Fin.cons_succ] using Fintype.mem_piFinset.mp hyY i)),?_⟩
  rw [Fin.sum_univ_succ]
  exact hsum

set_option maxRecDepth 32768 in
/-- The power saving of 1/2000 on deep arcs, together with a logarithmic
saving on the close rational arcs, implies the stated uniform representation by twenty-one prime fifth powers. -/
theorem quintic_of_prime_minor (k : ℕ) (hk : 22≤k) {D : ℝ} (hD : 0<D)
    (hminor : ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, (n:ℝ)=(2*P)^5 → (n:ℤ) ≡ 1 [ZMOD 2] →
      let L := (Real.log P)^k
      ‖minorArcIntegralFixed (circleProduct P (primeDyadic P) n) L (P^5/L)‖ ≤
        D*(P^(2*massExponent-4-1/2000)+mainScale P/(Real.log P)^100)) :
    ∃ N₅ : ℕ,63≤N₅ ∧ ∀ n : ℕ,N₅≤n → n % 2=1 →
      ∃ p : Fin 21 → ℕ,(∀ i,p i∈Icc 3 n ∧ (p i).Prime) ∧ ∑ i,(p i)^5=n := by
  obtain ⟨c,hc,hmajor⟩ := pure_major_lower k hk
  have hl : Tendsto (fun P : ℝ => (Real.log P)^100) atTop atTop :=
    (tendsto_pow_atTop (by decide : (100:ℕ)≠0)).comp Real.tendsto_log_atTop
  have hscale : Tendsto quinticScale atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)^(1/5:ℝ)/2) atTop atTop
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hA : ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, (n:ℝ)=(2*P)^5 → (n:ℤ) ≡ 1 [ZMOD 2] →
      0<representationCount n (primeDyadic P) (primeRanges P) := by
    filter_upwards [hminor,hmajor,power_below_main,hl.eventually (eventually_gt_atTop (2*D/c)),
      arcs_separated_exp k,eventually_ge_atTop (32:ℝ), Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with P hmin hmaj hpow hcoef hsep hP hlog n hn hodd
    let L := (Real.log P)^k
    let J := minorArcIntegralFixed (circleProduct P (primeDyadic P) n) L (P^5/L)
    let I := majorArcIntegralFixed (circleProduct P (primeDyadic P) n) L (P^5/L)
    have hI : c*mainScale P≤I.re := hmaj n hn hodd
    have hJ : ‖J‖≤ (2*D)*(mainScale P/(Real.log P)^100) := by
      apply (hmin n hn hodd).trans
      nlinarith only [mul_le_mul_of_nonneg_left hpow hD.le]
    have hm := main_pos (by linarith : 1<P)
    have hpL : 0<(Real.log P)^100 := pow_pos (zero_lt_one.trans_le hlog) _
    have hlt : (2*D)*(mainScale P/(Real.log P)^100)<c*mainScale P := by
      rw [mul_div_assoc',div_lt_iff₀ hpL]
      have hh := (div_lt_iff₀ hc).mp hcoef
      nlinarith only [mul_lt_mul_of_pos_right hh hm]
    have hj := (Complex.abs_re_le_norm J).trans_lt (hJ.trans_lt hlt)
    have hv := congrArg Complex.re (@count_arcs P (primeDyadic P) n L (P^5/L) (one_le_pow₀ hlog) hsep)
    change ((representationCount n (primeDyadic P) (primeRanges P):ℕ):ℂ).re=(I+J).re at hv
    simp only [Complex.natCast_re,Complex.add_re] at hv
    exact_mod_cast (show 0<(representationCount n (primeDyadic P) (primeRanges P):ℝ) by linarith only [hv,hI,(abs_lt.mp hj).1])
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hscale.eventually hA).and (hscale.eventually (eventually_ge_atTop (32:ℝ))))
  refine ⟨max 63 N,le_max_left ..,?_⟩
  intro n hn hodd
  obtain ⟨H,hP⟩ := hN n ((le_max_right ..).trans hn)
  have ho := Int.natCast_modEq_iff.mpr (show n ≡ 1 [MOD 2] from hodd)
  exact positive_count_tuple hP (quinticScale_pow n) (H n (quinticScale_pow n).symm (by simpa using ho))

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset Filter KawadaQuinticIntegral KawadaQuinticMoments QuinticPruning
open scoped Classical

/-- The support bound 101/36 at the terminal stage loses 1/36 relative to its
three lengths. Its effect on the full ten-factor mean is rangeExponent 8 / 36. -/
theorem first_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ P : ℝ in atTop,
      moment (full (integerRanges P 1) (integerRanges P)) ≤
        C*P^(KawadaQuinticIntegral.rangeExponent 8/36+ε)*realMass P := by
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ];positivity
  obtain ⟨T,hT,hterm⟩ := terminal_mean hδ
  have ht : ∀ᶠ Y : ℝ in atTop,moment (fun x => fifth (QuarticRanges.dyadic Y) x*
      (fifth (QuarticRanges.dyadic (Y^(8/9:ℝ))) x)^2) ≤ T*Y^(1/36+δ)*(Y*(Y^(8/9:ℝ))^2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with Y hY
    have hy := zero_lt_one.trans_le hY
    apply (hterm Y hY).trans_eq
    rw [←Real.rpow_mul_natCast hy.le]
    have he : Y^(1/36+δ)*(Y*Y^((8/9:ℝ)*((2:ℕ):ℝ)))=Y^(101/36+δ) := by
      conv_lhs => arg 2;arg 1;rw [←Real.rpow_one Y]
      rw [←Real.rpow_add hy,←Real.rpow_add hy];congr 1;push_cast;ring
    rw [←he];ring
  obtain ⟨C,hC,h⟩ := full_from_local_terminal hT hδ ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with P hP hp
  have hm : 0 ≤ realMass P := by rw [mass_eq_rpow (zero_lt_one.trans_le hp)];positivity
  have hr : KawadaQuinticIntegral.rangeExponent 8 ≤ 1 := by norm_num [KawadaQuinticIntegral.rangeExponent]
  apply hP.trans
  apply mul_le_mul_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le hp
  have hδ' := mul_le_mul_of_nonneg_right hr hδ.le
  dsimp [δ] at hδ' ⊢
  linarith only [hδ']

/-- Unconditional integer first mean at the exponent required by the Feng–Liu
pruning estimates. -/
theorem first_mean_one_over_125 :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ P : ℝ in atTop,
      moment (full (integerRanges P 1) (integerRanges P)) ≤ C*P^(1/125:ℝ)*realMass P := by
  have he : 0 < 1/125-KawadaQuinticIntegral.rangeExponent 8/36 := by
    norm_num [KawadaQuinticIntegral.rangeExponent]
  have h := first_mean he
  rwa [show KawadaQuinticIntegral.rangeExponent 8/36+(1/125-KawadaQuinticIntegral.rangeExponent 8/36)=(1/125:ℝ) by ring] at h

/-- The corresponding prime moment follows by orthogonality on the filtered
dyadic blocks, including the repeated shortest block. -/
theorem first_prime_mean_one_over_125 :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ P : ℝ in atTop,
      moment (full (primeRanges P 1) (primeRanges P)) ≤ C*P^(1/125:ℝ)*realMass P := by
  obtain ⟨C,hC,h⟩ := first_mean_one_over_125
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with P hp
  apply le_trans _ hp
  apply box_mono
  exact Fin.cases (show primeRanges P 1 ⊆ integerRanges P 1 from filter_subset ..)
    (fun i => (show primeRanges P (min (i.val+2) 9) ⊆ integerRanges P (min (i.val+2) 9) from filter_subset ..))

end KawadaWooley.QuinticDavenport
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset MeasureTheory KawadaQuinticMoments KawadaQuinticIntegral QuinticPruning KawadaQuinticRows
open KawadaQuinticTail AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- The weak balanced prime estimate and the relaxed integer mean imply the
frozen twenty-one-prime fifth-power representation for all sufficiently large odd integers. -/
theorem fifth_of_balanced_and_mean {d j : ℕ} (hb : balancedInput d j) {C : ℝ} (hC : 0<C)
    (hfirst : ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P))≤C*P^(1/125:ℝ)*realMass P) :
    ∃ N₅ : ℕ,63≤N₅ ∧ ∀ n : ℕ,N₅≤n → n % 2=1 →
      ∃ p : Fin 21 → ℕ,(∀ i,p i∈Icc 3 n ∧ (p i).Prime) ∧ ∑ i,(p i)^5=n := by
  let k := ((j+3)+1)*10000
  obtain ⟨B,hB,hclose⟩ := close_integral hb hC hfirst
  obtain ⟨D,hD,hdeep⟩ := deep_integral hb hC hfirst k
  obtain ⟨E,hE,hmedium⟩ := moderate_integral hb hC hfirst k
  apply quintic_of_prime_minor k (by dsimp [k];omega) (D:=B+D+E) (by positivity)
  filter_upwards [hclose,hdeep,hmedium,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with P hc hd hm hP hl n _ _
  let U := P^(2*massExponent-4-1/2000:ℝ)
  let V := mainScale P/(Real.log P)^100
  have hU : 0≤U := by dsimp [U];positivity
  have hV : 0≤V := div_nonneg (main_pos (by linarith : 1<P)).le (pow_nonneg (zero_le_one.trans hl) _)
  apply (norm_integral_le_integral_norm _).trans
  rw [minor_norm_decomposition (by linarith : 1≤P) hl k n]
  have hc' : _≤B*V := (hc n).trans_eq (by dsimp [V];ring)
  change _≤(B+D+E)*(U+V)
  apply (add_le_add (add_le_add (hd n) (hm n)) hc').trans
  change D*U+E*U+B*V≤_
  nlinarith only [mul_nonneg hD.le hV,mul_nonneg hB.le hU,mul_nonneg hE.le hV]

/-- The established ten-factor mean specializes the fifth-power conclusion to
the single local balanced-rectangle estimate. -/
theorem fifth_of_balanced {d j : ℕ} (hb : balancedInput d j) :
    ∃ N₅ : ℕ,63≤N₅ ∧ ∀ n : ℕ,N₅≤n → n % 2=1 →
      ∃ p : Fin 21 → ℕ,(∀ i,p i∈Icc 3 n ∧ (p i).Prime) ∧ ∑ i,(p i)^5=n := by
  obtain ⟨C,hC,hfirst⟩ := QuinticDavenport.first_mean_one_over_125
  exact fifth_of_balanced_and_mean hb hC hfirst

end
end KawadaWooley.QuinticFengLiu
end
