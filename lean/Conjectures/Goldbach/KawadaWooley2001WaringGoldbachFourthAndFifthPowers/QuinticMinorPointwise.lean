import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrimeFibers
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeightSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMinorPointwise

section
namespace KawadaWooley.QuinticRationalMean
open Finset MeasureTheory QuinticWeight KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def primeArcIntegrand (Q η X : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (b : ℝ) : ℝ :=
  (((q:ℝ)^η*w5 q)/(1+X*|b|))^3 * ‖fifth (primeDyadic Q) ((a.val:ℝ)/q+b)‖^2

private theorem one_denominator {q : ℕ} [NeZero q] (Q η X E : ℝ) (hX : 0<X)
    (hE : ∀ b : ℝ, (∑ a : ZMod q, ‖fifth (primeDyadic Q) ((a.val:ℝ)/q+b)‖^2) ≤ E)
    (J : ZMod q → Set ℝ) :
    (∑ a : ZMod q, ∫ b in J a, primeArcIntegrand Q η X a b) ≤
      (((q:ℝ)^η*w5 q)^3*E)*(Real.pi/X) := by
  let A := ((q:ℝ)^η*w5 q)^3
  let K (b : ℝ) := (1+(X*b)^2)⁻¹
  have hA : 0 ≤ A := pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg q)) _
  have hK (b : ℝ) : 0 ≤ K b := by dsimp [K]; positivity
  have hpos (a : ZMod q) (b : ℝ) : 0 ≤ primeArcIntegrand Q η X a b := by
    unfold primeArcIntegrand
    exact mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg q)) (by positivity)) _) (sq_nonneg _)
  have hker (b : ℝ) : (1+X*|b|)^3 ≥ 1+(X*b)^2 := by
    have hh : (X*b)^2 = (X*|b|)^2 := by rw [mul_pow,mul_pow,sq_abs]
    rw [hh]
    nlinarith only [show 0 ≤ X*|b| by positivity,sq_nonneg (X*|b|),show 0 ≤ (X*|b|)^3 by positivity]
  have hsum (b : ℝ) : (∑ a : ZMod q, primeArcIntegrand Q η X a b) ≤ (A*E)*K b := by
    simp only [primeArcIntegrand,div_pow,← mul_sum]
    change A/(1+X*|b|)^3*_ ≤ _
    rw [div_eq_mul_inv,mul_assoc]
    calc
      _ ≤ A * (K b * E) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul (inv_anti₀ (by positivity : 0 < 1+(X*b)^2) (hker b)) (hE b)
          (sum_nonneg fun _ _ => sq_nonneg _) (hK b)
      _ = _ := by ring
  have hgp : Integrable (fun b : ℝ => A*E*K b) := (integrable_inv_one_add_mul_sq hX.ne').const_mul (A*E)
  have hi (a : ZMod q) : Integrable (primeArcIntegrand Q η X a) := by
    apply hgp.mono'
    · have hprime : Continuous (fifth (primeDyadic Q)) := continuous_genExpSum _ _ _
      unfold primeArcIntegrand
      exact ((continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
        (fun b : ℝ => (show 0 < 1+X*|b| by positivity).ne')).pow 3 |>.mul ((hprime.comp (continuous_const.add continuous_id)).norm.pow 2)).aestronglyMeasurable
    · filter_upwards with b
      rw [Real.norm_of_nonneg (hpos _ _)]
      exact (single_le_sum (fun i _ => hpos i b) (mem_univ a)).trans (hsum b)
  calc
    _ ≤ ∑ a : ZMod q, ∫ b, primeArcIntegrand Q η X a b :=
      sum_le_sum fun a _ => setIntegral_le_integral (hi a) (Filter.Eventually.of_forall (hpos a))
    _ = ∫ b, ∑ a : ZMod q, primeArcIntegrand Q η X a b := (integral_finsetSum _ (fun a _ => hi a)).symm
    _ ≤ ∫ b, A*E*K b := integral_mono (integrable_finsetSum _ (fun a _ => hi a)) hgp hsum
    _ = _ := by rw [integral_const_mul]; simp only [K,integral_univ_inv_one_add_mul_sq,abs_of_pos hX]; rfl

/-- Quintic Lemma 2.5 on arbitrary subarcs in rational coordinates. The variable
`k` indexes the positive denominator `k+1`, and the sets `J` can omit unreduced numerators. -/
theorem prime_pruning (η : ℝ) (hη : η ≤ 1/16) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P Q : ℝ) (K : ℕ), 0 < P → (K:ℝ)≤Q →
      ∀ (J : (k : ℕ) → ZMod (k+1) → Set ℝ),
      (∑ k ∈ range K, ∑ a : ZMod (k+1), ∫ b in J k a, primeArcIntegrand Q η (P^5) a b) ≤
        D*Q^2/P^5 := by
  obtain ⟨C,hC,he⟩ := translated_prime_mean (show (0:ℝ)<1/16 by norm_num)
  let W := weightMoment (1/4) 3
  have hs : Summable (fun k : ℕ => W (k+1)) := (summable_nat_add_iff 1).mpr
    (weight_moment_summable (by norm_num : (0:ℝ)≤1/4) (by norm_num) (by norm_num))
  have hW (k : ℕ) : 0 ≤ W k := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w5_nonneg _) _)
  let S := ∑' k : ℕ, W (k+1)
  have hS : 0 ≤ S := tsum_nonneg fun _ => hW _
  refine ⟨(S+1)*C*Real.pi,by positivity,?_⟩
  intro P Q K hP hK J
  have hh (q : ℕ) (hq : 1≤q) : (((q:ℝ)^η*w5 q)^3)*(q:ℝ)^(1/16:ℝ) ≤ W q := by
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h0 : (0:ℝ) < q := by linarith
    rw [mul_pow,← Real.rpow_mul_natCast h0.le]
    dsimp only [W,weightMoment]
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    calc
      _ = (q:ℝ)^(η*(3:ℕ)+(1/16:ℝ))*(w5 q)^3 := by rw [Real.rpow_add h0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)) (pow_nonneg (w5_nonneg _) _)
  have hx : 0<P^5 := by positivity
  calc
    _ ≤ ∑ k ∈ range K, W (k+1) * (C*Q^2*(Real.pi/P^5)) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : ((k+1:ℕ):ℝ) ≤ Q := (show ((k+1:ℕ):ℝ) ≤ K by exact_mod_cast mem_range.mp hk).trans hK
      apply (one_denominator Q η (P^5) _ hx (fun b => he (k+1) Q b hk') (J k)).trans
      have h := mul_le_mul_of_nonneg_right (hh (k+1) (by omega)) (show 0 ≤ C*Q^2*(Real.pi/P^5) by positivity)
      exact (le_of_eq (by ring)).trans h
    _ = (∑ k ∈ range K, W (k+1)) * (C*Q^2*(Real.pi/P^5)) := (sum_mul ..).symm
    _ ≤ S * (C*Q^2*(Real.pi/P^5)) := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun k _ => hW _)) (by positivity)
    _ ≤ _ := by
      have ht : 0 ≤ C*Q^2*(Real.pi/P^5) := by positivity
      exact (mul_le_mul_of_nonneg_right (show S ≤ S+1 by linarith) ht).trans_eq (by ring)

end
end KawadaWooley.QuinticRationalMean
end

section
namespace KawadaWooley.QuinticRationalMean
open Finset MeasureTheory QuinticWeight KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def translateCube (η X : ℝ) (q : ℕ) (a : ZMod q) (j : ℤ) (x : ℝ) :=
  (((q:ℝ)^η*w5 q)/(1+X*|x-((a.val:ℝ)/q+j)|))^3

/-- Sum of the major-arc weight cubes, allowing arbitrary distinct integral translates.
It dominates the weight cube of each constituent arc, including at the shifted endpoints. -/
def circleWeightCube (η X : ℝ) (K : ℕ) (I : Finset ℤ) (x : ℝ) :=
  ∑ j ∈ I, ∑ k ∈ range K, ∑ a : ZMod (k+1), translateCube η X (k+1) a j x

private theorem term_nonneg (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (a : ZMod q) (j : ℤ) (x : ℝ) :
    0 ≤ translateCube η X q a j x := by
  unfold translateCube
  exact pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg _)) (by positivity)) _

theorem circleWeightCube_nonneg (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (K : ℕ) (I : Finset ℤ) (x : ℝ) :
    0 ≤ circleWeightCube η X K I x := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => term_nonneg η hX _ _ _ x

private theorem translate_continuous (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (a : ZMod q) (j : ℤ) :
    Continuous (translateCube η X q a j) := by
  unfold translateCube
  exact (continuous_const.div
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs))
    (fun x : ℝ => (show 0 < 1+X*|x-((a.val:ℝ)/q+j)| by positivity).ne')).pow 3

theorem circleWeightCube_continuous (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (K : ℕ) (I : Finset ℤ) :
    Continuous (circleWeightCube η X K I) := continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun a _ => translate_continuous η hX _ a j

theorem translate_le_circle {η X : ℝ} (hX : 0 ≤ X) {k K : ℕ} (hk : k<K)
    {I : Finset ℤ} {j : ℤ} (hj : j∈I) (a : ZMod (k+1)) (x : ℝ) :
    translateCube η X (k+1) a j x ≤ circleWeightCube η X K I x := by
  have h k' j' := fun a' : ZMod (k'+1) => term_nonneg η hX (k'+1) a' j' x
  unfold circleWeightCube
  exact ((single_le_sum (fun a' _ => h k j a') (mem_univ a)).trans
    (single_le_sum (fun k' _ => sum_nonneg fun a' _ => h k' j a') (mem_range.mpr hk))).trans
    (single_le_sum (fun j' _ => sum_nonneg fun k' _ => sum_nonneg fun a' _ => h k' j' a') hj)

/-- Every integral numerator with center in [-1,2] is covered by the five
integer translates, uniformly across the endpoints of the fundamental interval. -/
theorem rational_le_circle {η X x : ℝ} (hX : 0 ≤ X) {q K : ℕ} (hq : 0 < q) (hqK : q ≤ K)
    (a : ℤ) (ha : -1 ≤ (a:ℝ)/q) (ha' : (a:ℝ)/q ≤ 2) :
    (((q:ℝ)^η*w5 q)/(1+X*|x-(a:ℝ)/q|))^3 ≤ circleWeightCube η X K (Icc (-2) 2) x := by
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
  change (((q:ℝ)^η*w5 q)/(1+X*|x-((t.val:ℝ)/q+j)|))^3 ≤ _ at hh
  rw [he] at hh
  exact hh

private theorem translated_integral (η X Q : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (j : ℤ) {l r : ℝ} (hlr : l ≤ r) :
    (∫ x in l..r, translateCube η X q a j x*‖fifth (primeDyadic Q) x‖^2) =
      ∫ b in Set.Ioc (l-((a.val:ℝ)/q+j)) (r-((a.val:ℝ)/q+j)), primeArcIntegrand Q η X a b := by
  let d := (a.val:ℝ)/q+j
  have hp : Function.Periodic (fifth (primeDyadic Q)) 1 := periodic_genExpSum _ _ _
  have he (x : ℝ) : translateCube η X q a j x*‖fifth (primeDyadic Q) x‖^2 =
      primeArcIntegrand Q η X a (x-d) := by
    simp only [translateCube,primeArcIntegrand,d]
    rw [show (a.val:ℝ)/q+(x-((a.val:ℝ)/q+j)) = x-j by ring,
      show fifth (primeDyadic Q) (x-j) = fifth (primeDyadic Q) x by simpa using hp.sub_int_mul_eq (x := x) j]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le (sub_le_sub_right hlr d)]

/-- The Lemma 2.5 bound on any real interval, for the weight dominating every local
quintic arc. The five translates from -2 to 2 cover every center in [-1,2]. -/
theorem circle_pruning (η : ℝ) (hη : η ≤ 1/16) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P Q : ℝ) (K : ℕ) (I : Finset ℤ) {l r : ℝ}, 0 < P → (K:ℝ)≤Q → l≤r →
      (∫ x in l..r, circleWeightCube η (P^5) K I x * ‖fifth (primeDyadic Q) x‖^2) ≤
        (I.card:ℝ)*(D*Q^2/P^5) := by
  obtain ⟨D,hD,hh⟩ := prime_pruning η hη
  refine ⟨D,hD,?_⟩
  intro P Q K I l r hP hK hlr
  let F (j : ℤ) (k : ℕ) (a : ZMod (k+1)) (x : ℝ) := translateCube η (P^5) (k+1) a j x * ‖fifth (primeDyadic Q) x‖^2
  have hc j k a : Continuous (F j k a) := by
    have hc' : Continuous (fifth (primeDyadic Q)) := continuous_genExpSum _ _ _
    exact (translate_continuous η (by positivity : 0 ≤ P^5) (k+1) a j).mul (hc'.norm.pow 2)
  have hc₁ j k : Continuous (fun x => ∑ a, F j k a x) := continuous_finsetSum _ (fun a _ => hc j k a)
  have hc₂ j : Continuous (fun x => ∑ k ∈ range K, ∑ a, F j k a x) := continuous_finsetSum _ (fun k _ => hc₁ j k)
  simp only [circleWeightCube,sum_mul]
  change (∫ x in l..r, ∑ j ∈ I, ∑ k ∈ range K, ∑ a, F j k a x) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc₂ j).intervalIntegrable ..)]
  calc
    _ ≤ ∑ _j ∈ I, D*Q^2/P^5 := by
      refine sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun k _ => (hc₁ j k).intervalIntegrable ..)]
      simp_rw [intervalIntegral.integral_finsetSum (fun a _ => (hc j _ a).intervalIntegrable ..)]
      dsimp only [F]
      simp_rw [translated_integral η (P^5) Q _ j hlr]
      exact hh P Q K hP hK (fun k a => Set.Ioc (l-((a.val:ℝ)/(k+1:ℕ)+j)) (r-((a.val:ℝ)/(k+1:ℕ)+j)))
    _ = _ := by simp

end
end KawadaWooley.QuinticRationalMean
end

section
namespace KawadaWooley.QuinticPruning
open Finset Filter QuinticWeight QuinticRationalMean AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def saving : ℝ := 183/10000

def minorWeight (P x : ℝ) := circleWeightCube (1/100) (P^5) ⌊P^(10*saving)⌋₊ (Finset.Icc (-2) 2) x

set_option maxRecDepth 32768 in
/-- The factor Ψ^{1/5} in (6.27) pays for 200 powers of log P. -/
theorem intermediate_gain {z W t : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z) (hW : z^3 ≤ W)
    (hlog : z ≤ 5^3125*(t^10000)^(-(1/10):ℝ)) :
    t^5*Real.sqrt z ≤ (5^3125:ℝ)^(1/5:ℝ)*W^(1/10:ℝ)/t^195 := by
  have ht0 := zero_lt_one.trans_le ht
  have hW0 := (pow_nonneg hz 3).trans hW
  have h₁ := Real.rpow_le_rpow (pow_nonneg hz 3) hW (by norm_num : (0:ℝ) ≤ 1/10)
  rw [←Real.rpow_natCast z 3,←Real.rpow_mul hz,show (3:ℕ)*(1/10:ℝ)=(3/10:ℝ) by norm_num] at h₁
  have h₂ := Real.rpow_le_rpow hz hlog (by norm_num : (0:ℝ) ≤ 1/5)
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast t 10000,
    ←Real.rpow_mul ht0.le,←Real.rpow_mul ht0.le,
    show ((10000:ℕ)*(-(1/10):ℝ))*(1/5:ℝ)=(-200:ℝ) by norm_num] at h₂
  by_cases hzero : z=0
  · rw [hzero,Real.sqrt_zero,mul_zero]
    positivity
  have hz' := lt_of_le_of_ne hz (Ne.symm hzero)
  have he : Real.sqrt z=z^(3/10:ℝ)*z^(1/5:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hz']; norm_num
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.rpow_nonneg hz _) (Real.rpow_nonneg hW0 _))
    (pow_nonneg ht0.le 5)).trans_eq
  have hh : t^5*t^(-200:ℝ)=(t^195)⁻¹ := by
    rw [←Real.rpow_natCast t 5,←Real.rpow_add ht0,show ((5:ℕ):ℝ)+(-200) = -((195:ℕ):ℝ) by norm_num,
      Real.rpow_neg ht0.le,Real.rpow_natCast]
  calc _ = ((5^3125:ℝ)^(1/5:ℝ)*W^(1/10:ℝ))*(t^5*t^(-200:ℝ)) := by ring
       _ = _ := by rw [hh]; exact (div_eq_mul_inv _ _).symm

set_option maxRecDepth 32768 in
private theorem weight_near {P x σ : ℝ} {a q : ℕ} (hP : 1 < P) (hlog : 1 ≤ Real.log P) (hσ : σ ≤ 1/200)
    (hx : x ∈ minorArcsFixed ((Real.log P)^10000) (P^5/(Real.log P)^10000))
    (hq : 0 < q) (hc : a.Coprime q) (hsmall : (q:ℝ) ≤ P^(10*saving)) (ha : (a:ℝ)/q ≤ 2) :
    (Real.log P)^5*Real.sqrt ((q:ℝ)^(2*σ)*w5 q/(1+P^5*|x-(a:ℝ)/q|)) ≤
      (5^3125:ℝ)^(1/5:ℝ)*(minorWeight P x)^(1/10:ℝ)/(Real.log P)^195 := by
  let t := Real.log P
  let u := P^5*|x-(a:ℝ)/q|
  let z := (q:ℝ)^(1/100:ℝ)*w5 q/(1+u)
  have hr := zero_lt_one.trans hP
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hden : 0 < 1+u := by linarith
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg q)) hden.le
  have hheight := QuarticPrimeMinor.fixed_minor_height (L:=t^10000) (X:=P^5) (a:=a) (q:=q)
    (pow_pos (Real.log_pos hP) _) (pow_pos hr _) hx hq hc
  have hd := height_decay (L:=t^10000) (u:=u) (η:=1/100) (ν:=1/10)
    (pow_pos (Real.log_pos hP) _) hu hq (by norm_num) (by norm_num) (by norm_num) hheight
  have hcover : z^3 ≤ minorWeight P x := by
    simpa only [z,u,minorWeight,Int.cast_natCast] using
      (rational_le_circle (η := (1/100:ℝ)) (X := P^5) (x := x) (a := (a:ℤ))
        (K := ⌊P^(10*saving)⌋₊) (by positivity) hq (Nat.le_floor hsmall)
        (by push_cast; linarith [show 0 ≤ (a:ℝ)/q by positivity]) (by simpa using ha))
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1
      (show 2*σ ≤ 1/100 by linarith)) (w5_nonneg q)) hden.le)) (pow_nonneg (Real.log_pos hP).le 5)).trans
  exact intermediate_gain hlog hz hcover hd

set_option maxRecDepth 32768 in
private theorem weight_far {P x σ : ℝ} {a q : ℕ} (hP : 1 < P) (hσ : 0 ≤ σ)
    (hq : 0 < q) (hqP : (q:ℝ) ≤ P^(5/2:ℝ))
    (hlarge : P^(10*saving) ≤ (q:ℝ)*(1+P^5*|x-(a:ℝ)/q|)) :
    Real.sqrt ((q:ℝ)^(2*σ)*w5 q/(1+P^5*|x-(a:ℝ)/q|)) ≤
      Real.sqrt (5^3125:ℝ)*P^((5/2:ℝ)*σ-saving) := by
  let u := P^5*|x-(a:ℝ)/q|
  have hp := zero_lt_one.trans hP
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv := height_decay (u:=u) (η:=0) (ν:=1/5) (Real.rpow_pos_of_pos hp _) hu hq
    (by norm_num) (by norm_num) (by norm_num) hlarge
  simp only [Real.rpow_zero,one_mul] at hv
  have hx : w5 q/(1+u) ≤ 5^3125*P^(-2*saving) := by
    rw [←Real.rpow_mul hp.le] at hv
    exact hv.trans_eq (by congr 2; ring)
  have hq0 := Nat.cast_nonneg (α:=ℝ) q
  have hq' : (q:ℝ)^(2*σ) ≤ P^(5*σ) := by
    have h := Real.rpow_le_rpow hq0 hqP (show 0≤2*σ by positivity)
    rw [←Real.rpow_mul hp.le] at h
    exact h.trans_eq (by congr 1; ring)
  rw [mul_div_assoc]
  apply (Real.sqrt_le_sqrt (mul_le_mul hq' hx (div_nonneg (w5_nonneg _) (by linarith)) (Real.rpow_nonneg hp.le _))).trans_eq
  have hγ : P^(5*σ)*(5^3125*P^(-2*saving))=5^3125*P^(5*σ-2*saving) := by
    rw [show 5*σ-2*saving = 5*σ + (-2*saving) by ring, Real.rpow_add hp]
    ring
  rw [hγ,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (P^(5*σ-2*saving)),←Real.rpow_mul hp.le]
  apply congrArg (Real.sqrt (5^3125:ℝ) * ·)
  congr 1
  ring

theorem minor_interval_at {P x : ℝ} (hP : 0<P) (hl : 1≤Real.log P)
    (hx : x ∈ minorArcsFixed ((Real.log P)^10000) (P^5/(Real.log P)^10000)) : 0 ≤ x ∧ x ≤ 1 := by
  generalize hk : (10000:ℕ) = k at hx
  let L := (Real.log P)^k
  have hL : 1≤L := one_le_pow₀ hl
  have hh : 0<P^5/L := div_pos (pow_pos hP _) (pow_pos (zero_lt_one.trans_le hl) _)
  have h := QuarticPrimeMinor.fixed_minor_interval hL hh hx
  exact ⟨h.1.le,h.2.trans (sub_le_self _ (one_div_nonneg.mpr hh.le))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
/-- A rational approximation estimate for any of the fifth-power sums in (6.27)
implies the common logarithmically pruned minor-arc majorant (6.28). -/
theorem minor_bounds_of_rational_estimate {ι : Type*} {σ C : ℝ} (H : ι → ℝ → ℝ → ℂ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/200) (hC : 0 < C)
    (hraw : ∀ᶠ P : ℝ in atTop, ∀ (i : ι) (x : ℝ) (q a : ℕ), 0 ≤ x → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*x-a| ≤ 1/P^(5/2:ℝ) →
      ‖H i P x‖ ≤ C*(P^(1-saving+σ) +
        P*(Real.log P)^5*Real.sqrt ((q:ℝ)^(2*σ)*w5 q/(1+P^5*|x-(a:ℝ)/q|)))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ P : ℝ in atTop, ∀ (i : ι), ∀ x ∈ minorArcsFixed ((Real.log P)^10000) (P^5/(Real.log P)^10000),
      ‖H i P x‖ ≤ K*(P^(1-saving+4*σ)+P/(Real.log P)^195*(minorWeight P x)^(1/10:ℝ)) := by
  let A := Real.sqrt (5^3125:ℝ)
  let B := (5^3125:ℝ)^(1/5:ℝ)
  let K := C*(1+A+B)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hK : 0 < K := mul_pos hC (by linarith)
  have hCK : C ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hC.le hA,mul_nonneg hC.le hB]
  have hBK : C*B ≤ K := by dsimp [K]; nlinarith only [hC,mul_nonneg hC.le hA]
  refine ⟨K,hK,?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 5 hσ).bound (c := 1) (by norm_num)
  filter_upwards [hraw,hlog,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with P hw hlog hP hlogP i x hx
  have hp : 0 < P := by linarith
  have hp1 : 1 < P := by linarith
  have hlg := zero_lt_one.trans_le hlogP
  have hlgp : (Real.log P)^5 ≤ P^σ := by
    have he : (Real.log P)^(5:ℝ) ≤ P^σ := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlg.le _),
        abs_of_nonneg (Real.rpow_nonneg hp.le _),one_mul] using hlog
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
    exact he
  let Y := P^(1-saving+4*σ)
  let Z := P/(Real.log P)^195*(minorWeight P x)^(1/10:ℝ)
  have hY : 0 ≤ Y := Real.rpow_nonneg hp.le _
  have hZ : 0 ≤ Z := mul_nonneg (div_nonneg hp.le (pow_nonneg hlg.le _))
    (Real.rpow_nonneg (circleWeightCube_nonneg _ (pow_nonneg hp.le 5) _ _ _) _)
  have hy : P^(1-saving+σ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  obtain ⟨hx0,hx1⟩ := minor_interval_at hp hlogP hx
  have hJ := Real.one_le_rpow hp1.le (by norm_num : (0:ℝ) ≤ 5/2)
  obtain ⟨a,q,hq,hc,hden,he⟩ := QuarticShift.approximant hx0 hJ
  have h := hw i x q a hx0 hq hc hden he
  have hq0 := Nat.cast_pos (α:=ℝ).mpr hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q from hq)
  by_cases hnear : (q:ℝ)*(1+P^5*|x-(a:ℝ)/q|) ≤ P^(10*saving)
  · have hu : 0 ≤ P^5*|x-(a:ℝ)/q| := mul_nonneg (pow_nonneg hp.le 5) (abs_nonneg _)
    have hone : 1 ≤ 1 + P^5*|x-(a:ℝ)/q| := by linarith only [hu]
    have hsmall := (le_mul_of_one_le_right hq0.le hone).trans hnear
    have ha : (a:ℝ)/q ≤ 2 := by
      apply (div_le_iff₀ hq0).mpr
      have hh := (abs_le.mp he).1
      have hJ' := (one_div_le_one_div_of_le zero_lt_one hJ)
      nlinarith only [hh,hJ',mul_le_mul_of_nonneg_left hx1 hq0.le,hq1]
    have hi := mul_le_mul_of_nonneg_left (weight_near hp1 hlogP hσ' hx hq hc hsmall ha) hp.le
    rw [←mul_assoc] at hi
    apply h.trans
    calc _ ≤ C*(Y+P*(B*(minorWeight P x)^(1/10:ℝ)/(Real.log P)^195)) :=
               mul_le_mul_of_nonneg_left (add_le_add hy hi) hC.le
         _ = C*Y+C*B*Z := by dsimp only [Z]; ring
         _ ≤ K*Y+K*Z := add_le_add (mul_le_mul_of_nonneg_right hCK hY) (mul_le_mul_of_nonneg_right hBK hZ)
         _ = _ := by ring
  · have hf := weight_far hp1 hσ.le hq hden (le_of_not_ge hnear)
    have heq : (P*P^σ)*(A*P^((5/2:ℝ)*σ-saving)) = A*P^(1-saving+7/2*σ) := by
      nth_rw 1 [←Real.rpow_one P]
      rw [show 1-saving+7/2*σ=(1+σ)+(5/2*σ-saving) by ring,Real.rpow_add hp,Real.rpow_add hp]
      ring
    have hi := (mul_le_mul (mul_le_mul_of_nonneg_left hlgp hp.le) hf (Real.sqrt_nonneg _)
      (mul_nonneg hp.le (Real.rpow_nonneg hp.le _))).trans_eq heq
    have hh := hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1.le
      (show 1-saving+7/2*σ ≤ 1-saving+4*σ by linarith)) hA)
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add hy hh) hC.le).trans
    change C*(Y+A*Y) ≤ K*(Y+Z)
    have hcoef : C*(1+A) ≤ K := by dsimp only [K]; nlinarith only [mul_nonneg hC.le hB]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef hY,mul_nonneg hK.le hZ]

end
end KawadaWooley.QuinticPruning
end
