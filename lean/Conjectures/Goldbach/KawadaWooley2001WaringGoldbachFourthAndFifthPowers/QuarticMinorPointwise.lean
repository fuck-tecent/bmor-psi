import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFactorCut
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticRationalMean
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPrimeMinor
import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorPositivity
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftApprox

section
namespace KawadaWooley.QuarticRationalMean
open Finset QuarticRootFiber
open scoped Classical
noncomputable section

private theorem prime_unit {q p : ℕ} [NeZero q] {Q : ℝ} (hq : (q:ℝ)≤Q)
    (hp : p∈primeDyadic Q) : p.Coprime q := by
  obtain ⟨hi,hp'⟩ := mem_filter.mp hp
  have hlt := (Nat.floor_lt ((Nat.cast_nonneg q).trans hq)).mp (mem_Ioc.mp hi).1
  have hl : q < p := by exact_mod_cast hq.trans_lt hlt
  exact hp'.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h).not_gt hl

private def residue (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

private theorem residue_val {q n : ℕ} (hn : n.Coprime q) : (residue q n : ZMod q)=n := by
  unfold residue
  split
  · exact ZMod.coe_unitOfCoprime _ _
  · contradiction

/-- Record the residue and the quotient separately on a dyadic prime block. -/
theorem prime_fiber_card {q p : ℕ} [NeZero q] {Q : ℝ} (hq : (q:ℝ)≤Q) (hp : p∈primeDyadic Q) :
    ((primeDyadic Q).filter fun r : ℕ => (r : ZMod q)^4=(p : ZMod q)^4).card ≤
      (⌊2*Q⌋₊/q+1)*(univ.filter (fun r : (ZMod q)ˣ => r^4=(residue q p)^4)).card := by
  let B := primeDyadic Q
  let F := B.filter fun r : ℕ => (r : ZMod q)^4=(p : ZMod q)^4
  let S := univ.filter fun r : (ZMod q)ˣ => r^4=(residue q p)^4
  change F.card ≤ _*S.card
  rw [← card_range (⌊2*Q⌋₊/q+1),← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n/q,residue q n))
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Ioc.mp (mem_filter.mp hx).1).2)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,residue_val (prime_unit hq hx),residue_val (prime_unit hq hp)] using he
  · intro x hx y hy he
    have hd : x/q=y/q := congrArg Prod.fst he
    have hr := congrArg (fun z : ℕ×(ZMod q)ˣ => (z.2:ZMod q)) he
    change (residue q x : ZMod q)=(residue q y : ZMod q) at hr
    rw [residue_val (prime_unit hq (mem_filter.mp hx).1),residue_val (prime_unit hq (mem_filter.mp hy).1)] at hr
    have hh := (ZMod.natCast_eq_natCast_iff' x y q).mp hr
    change Nat.mod x q = Nat.mod y q at hh
    calc
      x = x % q + q * (x/q) := (Nat.mod_add_div x q).symm
      _ = y % q + q * (y/q) := congrArg₂ Nat.add hh (congrArg (fun n => q*n) hd)
      _ = y := Nat.mod_add_div y q

/-- The translated rational-point estimate in Lemma 2.5, uniform in the translate. -/
theorem translated_prime_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Q β : ℝ), (q:ℝ)≤Q →
      (∑ a : ZMod q, ‖KawadaQuarticMajorArcs.primeBlock Q ((a.val:ℝ)/q+β)‖^2) ≤
        C*(q:ℝ)^ε*Q^2 := by
  obtain ⟨C,hC,h⟩ := unit_fiber_bound hε
  refine ⟨6*C,by positivity,?_⟩
  intro q hq Q β hqQ
  have hQ : 0 ≤ Q := (Nat.cast_nonneg q).trans hqQ
  have hsize : ((primeDyadic Q).card:ℝ) ≤ 2*Q := by
    apply le_trans (b := (⌊2*Q⌋₊:ℝ)) _ (Nat.floor_le (by positivity))
    exact_mod_cast (card_filter_le (p := Nat.Prime) _).trans (show (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).card ≤ ⌊2*Q⌋₊ by rw [Nat.card_Ioc]; omega)
  have hquot : (q:ℝ)*(⌊2*Q⌋₊/q+1:ℕ) ≤ 3*Q := by
    have hq' : q*(⌊2*Q⌋₊/q+1) ≤ ⌊2*Q⌋₊+q := by
      rw [Nat.mul_add,Nat.mul_one,mul_comm q]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have hr : (q:ℝ)*(⌊2*Q⌋₊/q+1:ℕ) ≤ (⌊2*Q⌋₊:ℝ)+q := by exact_mod_cast hq'
    linarith only [hr,Nat.floor_le (show 0 ≤ 2*Q by positivity),hqQ]
  apply (prime_orthogonality Q β).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _p ∈ primeDyadic Q, 3*Q*(C*(q:ℝ)^ε) := by
      refine sum_le_sum fun p hp => ?_
      have hb := prime_fiber_card hqQ hp
      have hb' : (((primeDyadic Q).filter fun r : ℕ => (r:ZMod q)^4=(p:ZMod q)^4).card:ℝ) ≤
        (⌊2*Q⌋₊/q+1:ℕ)*((univ.filter fun r : (ZMod q)ˣ => r^4=(residue q p)^4).card:ℝ) := by exact_mod_cast hb
      apply (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg q)).trans
      rw [← mul_assoc]
      exact mul_le_mul hquot (h q (residue q p)) (Nat.cast_nonneg _) (by positivity)
    _ = (primeDyadic Q).card*(3*Q*(C*(q:ℝ)^ε)) := by simp
    _ ≤ (2*Q)*(3*Q*(C*(q:ℝ)^ε)) := by gcongr
    _ = _ := by ring

end
end KawadaWooley.QuarticRationalMean
end

section
namespace KawadaWooley.QuarticRationalMean
open Finset MeasureTheory QuarticWeight KawadaQuarticMajorArcs
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def primeArcIntegrand (Q η X : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (b : ℝ) : ℝ :=
  (((q:ℝ)^η*w4 q)/(1+X*|b|))^3 * ‖primeBlock Q ((a.val:ℝ)/q+b)‖^2

private theorem one_denominator {q : ℕ} [NeZero q] (Q η X E : ℝ) (hX : 0<X)
    (hE : ∀ b : ℝ, (∑ a : ZMod q, ‖primeBlock Q ((a.val:ℝ)/q+b)‖^2) ≤ E)
    (J : ZMod q → Set ℝ) :
    (∑ a : ZMod q, ∫ b in J a, primeArcIntegrand Q η X a b) ≤
      (((q:ℝ)^η*w4 q)^3*E)*(Real.pi/X) := by
  let A := ((q:ℝ)^η*w4 q)^3
  let K (b : ℝ) := (1+(X*b)^2)⁻¹
  have hA : 0 ≤ A := pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg q)) _
  have hK (b : ℝ) : 0 ≤ K b := by dsimp [K]; positivity
  have hpos (a : ZMod q) (b : ℝ) : 0 ≤ primeArcIntegrand Q η X a b := by
    unfold primeArcIntegrand
    exact mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg q)) (by positivity)) _) (sq_nonneg _)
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
    · have hprime : Continuous (primeBlock Q) := continuous_genExpSum _ _ _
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

/-- Quartic Lemma 2.5 on arbitrary subarcs in rational coordinates. The variable
`k` indexes the positive denominator `k+1`, and the sets `J` can omit unreduced numerators. -/
theorem prime_pruning (η : ℝ) (hη : η ≤ 1/16) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P Q : ℝ) (K : ℕ), 0 < P → (K:ℝ)≤Q →
      ∀ (J : (k : ℕ) → ZMod (k+1) → Set ℝ),
      (∑ k ∈ range K, ∑ a : ZMod (k+1), ∫ b in J k a, primeArcIntegrand Q η (P^4) a b) ≤
        D*Q^2/P^4 := by
  obtain ⟨C,hC,he⟩ := translated_prime_mean (show (0:ℝ)<1/16 by norm_num)
  let W := weightMoment (1/4) 3
  have hs : Summable (fun k : ℕ => W (k+1)) := (summable_nat_add_iff 1).mpr
    (weight_moment_summable (by norm_num : (0:ℝ)≤1/4) (by norm_num) (by norm_num))
  have hW (k : ℕ) : 0 ≤ W k := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w4_nonneg _) _)
  let S := ∑' k : ℕ, W (k+1)
  have hS : 0 ≤ S := tsum_nonneg fun _ => hW _
  refine ⟨(S+1)*C*Real.pi,by positivity,?_⟩
  intro P Q K hP hK J
  have hh (q : ℕ) (hq : 1≤q) : (((q:ℝ)^η*w4 q)^3)*(q:ℝ)^(1/16:ℝ) ≤ W q := by
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h0 : (0:ℝ) < q := by linarith
    rw [mul_pow,← Real.rpow_mul_natCast h0.le]
    dsimp only [W,weightMoment]
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    calc
      _ = (q:ℝ)^(η*(3:ℕ)+(1/16:ℝ))*(w4 q)^3 := by rw [Real.rpow_add h0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)) (pow_nonneg (w4_nonneg _) _)
  have hx : 0<P^4 := by positivity
  calc
    _ ≤ ∑ k ∈ range K, W (k+1) * (C*Q^2*(Real.pi/P^4)) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : ((k+1:ℕ):ℝ) ≤ Q := (show ((k+1:ℕ):ℝ) ≤ K by exact_mod_cast mem_range.mp hk).trans hK
      apply (one_denominator Q η (P^4) _ hx (fun b => he (k+1) Q b hk') (J k)).trans
      have h := mul_le_mul_of_nonneg_right (hh (k+1) (by omega)) (show 0 ≤ C*Q^2*(Real.pi/P^4) by positivity)
      exact (le_of_eq (by ring)).trans h
    _ = (∑ k ∈ range K, W (k+1)) * (C*Q^2*(Real.pi/P^4)) := (sum_mul ..).symm
    _ ≤ S * (C*Q^2*(Real.pi/P^4)) := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun k _ => hW _)) (by positivity)
    _ ≤ _ := by
      have ht : 0 ≤ C*Q^2*(Real.pi/P^4) := by positivity
      exact (mul_le_mul_of_nonneg_right (show S ≤ S+1 by linarith) ht).trans_eq (by ring)

end
end KawadaWooley.QuarticRationalMean
end

section
namespace KawadaWooley.QuarticRationalMean
open Finset MeasureTheory QuarticWeight KawadaQuarticMajorArcs
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def translateCube (η X : ℝ) (q : ℕ) (a : ZMod q) (j : ℤ) (x : ℝ) :=
  (((q:ℝ)^η*w4 q)/(1+X*|x-((a.val:ℝ)/q+j)|))^3

/-- Sum of the major-arc weight cubes, allowing arbitrary distinct integral translates.
It dominates the weight cube of each constituent arc, including at the shifted endpoints. -/
def circleWeightCube (η X : ℝ) (K : ℕ) (I : Finset ℤ) (x : ℝ) :=
  ∑ j ∈ I, ∑ k ∈ range K, ∑ a : ZMod (k+1), translateCube η X (k+1) a j x

private theorem term_nonneg (η : ℝ) {X : ℝ} (hX : 0 ≤ X) (q : ℕ) (a : ZMod q) (j : ℤ) (x : ℝ) :
    0 ≤ translateCube η X q a j x := by
  unfold translateCube
  exact pow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg _)) (by positivity)) _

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
    (((q:ℝ)^η*w4 q)/(1+X*|x-(a:ℝ)/q|))^3 ≤ circleWeightCube η X K (Icc (-2) 2) x := by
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
  change (((q:ℝ)^η*w4 q)/(1+X*|x-((t.val:ℝ)/q+j)|))^3 ≤ _ at hh
  rw [he] at hh
  exact hh

private theorem translated_integral (η X Q : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (j : ℤ) {l r : ℝ} (hlr : l ≤ r) :
    (∫ x in l..r, translateCube η X q a j x*‖primeBlock Q x‖^2) =
      ∫ b in Set.Ioc (l-((a.val:ℝ)/q+j)) (r-((a.val:ℝ)/q+j)), primeArcIntegrand Q η X a b := by
  let d := (a.val:ℝ)/q+j
  have hp : Function.Periodic (primeBlock Q) 1 := periodic_genExpSum _ _ _
  have he (x : ℝ) : translateCube η X q a j x*‖primeBlock Q x‖^2 =
      primeArcIntegrand Q η X a (x-d) := by
    simp only [translateCube,primeArcIntegrand,d]
    rw [show (a.val:ℝ)/q+(x-((a.val:ℝ)/q+j)) = x-j by ring,
      show primeBlock Q (x-j) = primeBlock Q x by simpa using hp.sub_int_mul_eq (x := x) j]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le (sub_le_sub_right hlr d)]

/-- The Lemma 2.5 bound on any real interval, for the weight dominating every local
quartic arc. The five translates from -2 to 2 cover every center in [-1,2]. -/
theorem circle_pruning (η : ℝ) (hη : η ≤ 1/16) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P Q : ℝ) (K : ℕ) (I : Finset ℤ) {l r : ℝ}, 0 < P → (K:ℝ)≤Q → l≤r →
      (∫ x in l..r, circleWeightCube η (P^4) K I x * ‖primeBlock Q x‖^2) ≤
        (I.card:ℝ)*(D*Q^2/P^4) := by
  obtain ⟨D,hD,hh⟩ := prime_pruning η hη
  refine ⟨D,hD,?_⟩
  intro P Q K I l r hP hK hlr
  let F (j : ℤ) (k : ℕ) (a : ZMod (k+1)) (x : ℝ) := translateCube η (P^4) (k+1) a j x * ‖primeBlock Q x‖^2
  have hc j k a : Continuous (F j k a) := by
    have hc' : Continuous (primeBlock Q) := continuous_genExpSum _ _ _
    exact (translate_continuous η (by positivity : 0 ≤ P^4) (k+1) a j).mul (hc'.norm.pow 2)
  have hc₁ j k : Continuous (fun x => ∑ a, F j k a x) := continuous_finsetSum _ (fun a _ => hc j k a)
  have hc₂ j : Continuous (fun x => ∑ k ∈ range K, ∑ a, F j k a x) := continuous_finsetSum _ (fun k _ => hc₁ j k)
  simp only [circleWeightCube,sum_mul]
  change (∫ x in l..r, ∑ j ∈ I, ∑ k ∈ range K, ∑ a, F j k a x) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc₂ j).intervalIntegrable ..)]
  calc
    _ ≤ ∑ _j ∈ I, D*Q^2/P^4 := by
      refine sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun k _ => (hc₁ j k).intervalIntegrable ..)]
      simp_rw [intervalIntegral.integral_finsetSum (fun a _ => (hc j _ a).intervalIntegrable ..)]
      dsimp only [F]
      simp_rw [translated_integral η (P^4) Q _ j hlr]
      exact hh P Q K hP hK (fun k a => Set.Ioc (l-((a.val:ℝ)/(k+1:ℕ)+j)) (r-((a.val:ℝ)/(k+1:ℕ)+j)))
    _ = _ := by simp

end
end KawadaWooley.QuarticRationalMean
end

section
namespace KawadaWooley.QuarticPrimeMinor
open Finset Filter MeasureTheory QuarticRanges KawadaQuarticMajorArcs
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped ENNReal
noncomputable section

private theorem six_holder {μ : Measure ℝ} (f : Fin 6 → ℝ → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hi : ∀ i, Integrable (f i) μ) :
    (∫ x, ∏ i, (f i x)^(1/6:ℝ) ∂μ) ≤ ∏ i, (∫ x, f i x ∂μ)^(1/6:ℝ) := by
  let r := (1/6:ℝ)
  have hr : 0 ≤ r := by norm_num [r]
  have hp (i : Fin 6) : 0 ≤ ∫ x, f i x ∂μ := integral_nonneg (hf i)
  have ht := prod_nonneg (s := univ) fun (i : Fin 6) _ => Real.rpow_nonneg (hp i) r
  by_cases hj : Integrable (fun x => ∏ i, (f i x)^r) μ
  · apply (ENNReal.ofReal_le_ofReal_iff ht).mp
    change ENNReal.ofReal (∫ x, ∏ i, (f i x)^r ∂μ) ≤ ENNReal.ofReal (∏ i, (∫ x, f i x ∂μ)^r)
    rw [ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun x => prod_nonneg fun i _ => Real.rpow_nonneg (hf i x) _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hp i) _)]
    have hx x : ENNReal.ofReal (∏ i, (f i x)^r) = ∏ i, (ENNReal.ofReal (f i x))^r := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hf i x) _)]
      exact prod_congr rfl fun i _ => (ENNReal.ofReal_rpow_of_nonneg (hf i x) hr).symm
    simp_rw [hx]
    apply (ENNReal.lintegral_prod_norm_pow_le univ
      (fun i _ => (hi i).aemeasurable.ennreal_ofReal) (p := fun _ => r)
      (by norm_num [r]) (fun _ _ => hr)).trans_eq
    refine prod_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (hp i) hr,
      ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hf i))]
  · exact (integral_undef hj).le.trans ht

private theorem prod_pow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (r : ℝ) : ∏ i ∈ s, (f i)^r = (∏ i ∈ s, f i)^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,ih,Real.mul_rpow (hf i) (prod_nonneg (fun j _ => hf j))]

private def holderFactors (P : ℝ) (W : ℝ → ℝ) (x : ℝ) : Fin 6 → ℝ :=
  Fin.cons (W x * ‖primeBlock (size P 4) x‖^2)
    (fun i => ‖primeBlock (size P i) x * G P x‖^2)

private theorem factor_nonneg (P : ℝ) {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x) (x : ℝ) (i : Fin 6) :
    0 ≤ holderFactors P W x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact mul_nonneg (hW x) (sq_nonneg _)
  · exact sq_nonneg _

private theorem factor_product (P : ℝ) {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x) (x : ℝ) :
    ∏ i, (holderFactors P W x i)^(1/6:ℝ) = W x^(1/6:ℝ)*‖G P x‖^2 := by
  rw [prod_pow_real _ _ (factor_nonneg P hW x)]
  have hG : ‖G P x‖ = (∏ j : Fin 5, ‖primeBlock (size P j) x‖)*‖primeBlock (size P 4) x‖ := by
    simp [G,j6,Fin.prod_univ_succ]; ring
  have he : ∏ i, holderFactors P W x i = W x * ‖G P x‖^12 := by
    simp only [holderFactors,Fin.prod_univ_succ (n := 5),Fin.cons_zero,Fin.cons_succ,norm_mul,mul_pow,
      prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow]
    rw [hG]
    ring
  rw [he,Real.mul_rpow (hW x) (pow_nonneg (norm_nonneg _) _),← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

/-- Equation (5.10) for W = Ψ³ on any integration region, with the five natural
mean values and the weighted smallest dyadic prime factor. -/
theorem holder_five_means (P : ℝ) (W : ℝ → ℝ) (T : Set ℝ) (hW : ∀ x, 0 ≤ W x)
    (hw : IntegrableOn (fun x => W x*‖primeBlock (size P 4) x‖^2) T)
    (hm : ∀ j : Fin 5, IntegrableOn (fun x => ‖primeBlock (size P j) x*G P x‖^2) T) :
    (∫ x in T, W x^(1/6:ℝ)*‖G P x‖^2) ≤
      (∫ x in T, W x*‖primeBlock (size P 4) x‖^2)^(1/6:ℝ) *
      ∏ j : Fin 5, (∫ x in T, ‖primeBlock (size P j) x*G P x‖^2)^(1/6:ℝ) := by
  let f (i : Fin 6) (x : ℝ) := holderFactors P W x i
  have hfi i : Integrable (f i) (volume.restrict T) := by
    refine Fin.cases hw (fun j => hm j) i
  have h := six_holder f (fun i x => factor_nonneg P hW x i) hfi
  change (∫ x in T, ∏ i, (holderFactors P W x i)^(1/6:ℝ)) ≤ _ at h
  simp_rw [factor_product P hW] at h
  simpa only [f,holderFactors,Fin.prod_univ_succ (n := 5),Fin.cons_zero,Fin.cons_succ] using h

/-- The five unweighted means can all be taken on the full unit interval, as in (5.10). -/
theorem holder_circle_means (P : ℝ) (W : ℝ → ℝ) {T : Set ℝ} {a : ℝ} (hT : T ⊆ Set.Icc a (a+1))
    (hW : ∀ x, 0 ≤ W x) (hw : IntegrableOn (fun x => W x*‖primeBlock (size P 4) x‖^2) T) :
    (∫ x in T, W x^(1/6:ℝ)*‖G P x‖^2) ≤
      (∫ x in T, W x*‖primeBlock (size P 4) x‖^2)^(1/6:ℝ) *
      ∏ j : Fin 5, (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2)^(1/6:ℝ) := by
  let V j x := ‖primeBlock (size P j) x * G P x‖^2
  have hcG : Continuous (G P) := by
    unfold G
    exact continuous_finsetProd _ (fun i _ => continuous_genExpSum _ _ _)
  have hi j : IntegrableOn (V j) (Set.Icc a (a+1)) :=
    (((continuous_genExpSum _ _ _ : Continuous (primeBlock (size P j))).mul hcG).norm.pow 2).integrableOn_Icc
  have hpG : Function.Periodic (G P) 1 := fun x => prod_congr rfl fun i _ => periodic_genExpSum _ _ _ x
  have hp j : Function.Periodic (V j) 1 := fun x => by
    dsimp [V]
    have hh : primeBlock (size P j) (x+1)=primeBlock (size P j) x := periodic_genExpSum _ _ _ x
    rw [hh,hpG x]
  apply (holder_five_means P W T hW hw (fun j => (hi j).mono_set hT)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (integral_nonneg (fun x => mul_nonneg (hW x) (sq_nonneg _))) _)
  refine prod_le_prod₀ (fun j _ => Real.rpow_nonneg (integral_nonneg (fun x => sq_nonneg _)) _) fun j _ => ?_
  apply Real.rpow_le_rpow (integral_nonneg (fun x => sq_nonneg _)) _ (by norm_num)
  apply (setIntegral_mono_set (hi j) (Eventually.of_forall (fun x => sq_nonneg _)) (Eventually.of_forall hT)).trans
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : a≤a+1)]
  have hx := (hp j).intervalIntegral_add_eq a 0
  rw [zero_add] at hx
  exact hx.le.trans ((prime_mean_comparisons P).2 j)

end
end KawadaWooley.QuarticPrimeMinor
end

section
namespace KawadaWooley.QuarticPrimeMinor
open Finset Filter MeasureTheory QuarticRanges KawadaQuarticMajorArcs
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

private theorem paper_product {P : ℝ} (hP : 1 ≤ P) {A : ℝ} (hA : 0 ≤ A) :
    (A*(size P 4)^2)^(1/6:ℝ) *
      (∏ j : Fin 5, (A*(mass P * size P j)^2)^(1/6:ℝ)) ≤ 4*A*(mass P)^2 := by
  let S := fun j : Fin 5 => size P j
  let M := mass P
  have hM : 0 ≤ M := by dsimp [M,mass,cardinality]; positivity
  have hS (j : Fin 5) : 0 ≤ S j := zero_le_one.trans (size_ge_one hP j)
  have hV : S 4 * (∏ j, S j) ≤ 64*M := by
    have h1 := (mass_bounds hP).1
    rw [← mass_model (zero_lt_one.trans_le hP)] at h1
    calc _ = size P 0*size P 1*size P 2*size P 3*(size P 4)^2 := by simp [S,Fin.prod_univ_succ]; ring
         _ ≤ _ := h1
  change (A*(S 4)^2)^(1/6:ℝ)*(∏ j, (A*(M*S j)^2)^(1/6:ℝ)) ≤ _
  have hr (z : ℝ) (hz : 0 ≤ z) : (z^(1/6:ℝ))^6=z := by
    rw [← Real.rpow_mul_natCast hz]; norm_num
  have hpow : ((A*(S 4)^2)^(1/6:ℝ)*(∏ j, (A*(M*S j)^2)^(1/6:ℝ)))^6 =
      A^6*M^10*(S 4*(∏ j, S j))^2 := by
    rw [mul_pow,hr _ (by positivity),← prod_pow]
    simp_rw [hr _ (mul_nonneg hA (sq_nonneg _))]
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow]
    ring
  apply (pow_le_pow_iff_left₀ (mul_nonneg (Real.rpow_nonneg (by positivity) _) (prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _))
    (by positivity : 0 ≤ 4*A*M^2) (by decide : (6:ℕ)≠0)).mp
  rw [hpow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (hS _) (prod_nonneg fun i _ => hS i)) hV 2) (by positivity : 0 ≤ A^6*M^10)).trans_eq (by ring)

/-- The second integral in (5.7), after the (4.4) mean bounds and the smallest-range
pruning estimate, is at most a constant times F₁(0)² P^{-4} (log P)². -/
theorem second_error_from_means (P : ℝ) (W : ℝ → ℝ) {T : Set ℝ} {a C : ℝ}
    (hT : T ⊆ Set.Icc a (a+1)) (hW : ∀ x, 0 ≤ W x)
    (hi : IntegrableOn (fun x => W x*‖primeBlock (size P 4) x‖^2) T)
    (hP : 1 ≤ P) (hlog : 1 ≤ Real.log P) (hC : 0 ≤ C)
    (hw : (∫ x in T, W x*‖primeBlock (size P 4) x‖^2) ≤ C*(size P 4)^2/P^4)
    (hm : ∀ j : Fin 5, (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2) ≤
      C*(mass P*size P j)^2*(Real.log P)^2/P^4) :
    (∫ x in T, W x^(1/6:ℝ)*‖G P x‖^2) ≤ 4*C*(mass P)^2*(Real.log P)^2/P^4 := by
  let A := C*(Real.log P)^2/P^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs0 : 0 ≤ ∫ x in T, W x*‖primeBlock (size P 4) x‖^2 :=
    integral_nonneg fun x => mul_nonneg (hW x) (sq_nonneg _)
  have hs j : 0 ≤ ∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hu : C*(size P 4)^2/P^4 ≤ A*(size P 4)^2 := by
    dsimp [A]
    have hh : 1 ≤ (Real.log P)^2 := one_le_pow₀ hlog
    have hq : 0 ≤ C*(size P 4)^2/P^4 := by positivity
    apply (le_mul_of_one_le_right hq hh).trans_eq; ring
  apply (holder_circle_means P W hT hW hi).trans
  have hf (j : Fin 5) := (hm j).trans_eq (show C*(mass P*size P j)^2*(Real.log P)^2/P^4=A*(mass P*size P j)^2 by dsimp [A]; ring)
  apply (mul_le_mul (Real.rpow_le_rpow hs0 (hw.trans hu) (by norm_num : (0:ℝ)≤1/6))
    (prod_le_prod₀ (fun j _ => Real.rpow_nonneg (hs j) _) (fun j _ => Real.rpow_le_rpow (hs j) (hf j) (by norm_num : (0:ℝ)≤1/6)))
    (prod_nonneg fun j _ => Real.rpow_nonneg (hs j) _) (Real.rpow_nonneg (mul_nonneg hA (sq_nonneg _)) _)).trans
  exact (paper_product hP hA).trans_eq (by dsimp [A]; ring)

end
end KawadaWooley.QuarticPrimeMinor
end

section
namespace KawadaWooley.QuarticPrimeMinor
open Finset Filter MeasureTheory QuarticRanges QuarticRationalMean KawadaQuarticMajorArcs
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def minorWeightCube (η P : ℝ) : ℝ → ℝ :=
  circleWeightCube η (P^4) ⌊P^(1/4:ℝ)⌋₊ (Icc (-2:ℤ) 2)

/-- The intermediate arcs' positive weight dominates the actual rational-center
weight, including integer translates across the shifted period boundary. -/
theorem local_weight_le {η P x : ℝ} {q : ℕ} (hq : 0 < q) (hqP : (q:ℝ) ≤ P^(1/4:ℝ))
    (a : ℤ) (ha : -1 ≤ (a:ℝ)/q) (ha' : (a:ℝ)/q ≤ 2) :
    (((q:ℝ)^η*QuarticWeight.w4 q)/(1+P^4*|x-(a:ℝ)/q|))^3 ≤ minorWeightCube η P x :=
  rational_le_circle (by positivity) hq (Nat.le_floor hqP) a ha ha'

private theorem scale_bound {P : ℝ} (hP : 1≤P) : (⌊P^(1/4:ℝ)⌋₊:ℝ) ≤ size P 4 := by
  have hq : 0 ≤ P := zero_le_one.trans hP
  apply (Nat.floor_le (Real.rpow_nonneg hq _)).trans
  exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num [rangeExponent] : (1/4:ℝ) ≤ rangeExponent 4)

/-- Equation (5.11) with a concrete major-arc weight and the only remaining
hypothesis the five integer mean bounds from Lemma 4.4. -/
theorem second_error_pruned {η C : ℝ} (hη : η ≤ 1/16)
    (hm : ∀ᶠ P : ℝ in atTop, ∀ j : Fin 5, (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2) ≤
      C*(mass P*size P j)^2*(Real.log P)^2/P^4) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ P : ℝ in atTop, ∀ (a : ℝ) (T : Set ℝ), T ⊆ Set.Icc a (a+1) →
      P^2/(Real.log P)^150*(∫ x in T, (minorWeightCube η P x)^(1/6:ℝ)*‖G P x‖^2) ≤
        E*‖G P 0‖^2/(P^2*(Real.log P)^100) := by
  obtain ⟨D,hD,hd⟩ := circle_pruning η hη
  let B := max C (5*D)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0<5*D) (le_max_right ..)
  refine ⟨4*B*8^12,by positivity,?_⟩
  filter_upwards [hm,G_zero_comparison,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with P hmean hg hP hL
  intro a T hT
  let W := minorWeightCube η P
  have hp : 0<P := zero_lt_one.trans_le hP
  have hl : 0<Real.log P := zero_lt_one.trans_le hL
  have hW := circleWeightCube_nonneg η (by positivity : 0 ≤ P^4) ⌊P^(1/4:ℝ)⌋₊ (Icc (-2:ℤ) 2)
  have hcw : Continuous W := circleWeightCube_continuous η (by positivity) _ _
  have hcg : Continuous (primeBlock (size P 4)) := continuous_genExpSum _ _ _
  have hI : IntegrableOn (fun x => W x*‖primeBlock (size P 4) x‖^2) (Set.Icc a (a+1)) :=
    (hcw.mul (hcg.norm.pow 2)).integrableOn_Icc
  have hwt : (∫ x in T, W x*‖primeBlock (size P 4) x‖^2) ≤ B*(size P 4)^2/P^4 := by
    apply (setIntegral_mono_set hI (Eventually.of_forall (fun x => mul_nonneg (hW x) (sq_nonneg _))) (Eventually.of_forall hT)).trans
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : a≤a+1)]
    have hh := hd P (size P 4) ⌊P^(1/4:ℝ)⌋₊ (Icc (-2:ℤ) 2) hp (scale_bound hP) (by linarith : a≤a+1)
    have hcard : (Icc (-2:ℤ) 2).card=5 := by decide
    rw [hcard] at hh
    apply hh.trans
    calc (↑(5:ℕ):ℝ)*(D*(size P 4)^2/P^4) = (5*D)*(size P 4)^2/P^4 := by norm_num; ring
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (by positivity)
  have hm' j := (hmean j).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C (5*D)) (sq_nonneg _)) (sq_nonneg _)) (by positivity))
  have hz := second_error_from_means P W hT hW (hI.mono_set hT) hP hL hB.le hwt hm'
  have hM : (mass P)^2 ≤ (8:ℝ)^12*‖G P 0‖^2*(Real.log P)^12 := by
    have h0 : 0 ≤ mass P := by unfold mass cardinality; positivity
    exact (pow_le_pow_left₀ h0 hg.1 2).trans_eq (by ring)
  calc
    _ ≤ P^2/(Real.log P)^150 * (4*B*(mass P)^2*(Real.log P)^2/P^4) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (4*B/(P^2*(Real.log P)^148))*(mass P)^2 := by field_simp
    _ ≤ (4*B/(P^2*(Real.log P)^148))*((8:ℝ)^12*‖G P 0‖^2*(Real.log P)^12) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (4*B*8^12)*‖G P 0‖^2/(P^2*(Real.log P)^136) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 100≤136)) (sq_nonneg _))

end
end KawadaWooley.QuarticPrimeMinor
end

section
open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory

namespace KawadaWooley

theorem prime_power_tuple_of_integral_ne_zero
    {s k N lo : ℕ} (B : Fin s → Finset ℕ) (w : Fin s → ℕ → ℂ)
    (hB : ∀ i p, p ∈ B i → lo ≤ p ∧ p ≤ N ∧ p.Prime)
    (a : ℝ) (h : (∫ α in a..(a + 1),
      (∏ i, genExpSum (w i) (fun n : ℕ => (n : ℤ)^k) (B i) α) *
        e (-α * (N : ℝ))) ≠ 0) :
    ∃ p : Fin s → ℕ, (∀ i, p i ∈ Finset.Icc lo N ∧ (p i).Prime) ∧
      (∑ i, (p i)^k) = N := by
  classical
  have hrep := integral_prod_genExpSum_mul_e_neg_shift s w
    (fun _ (n : ℕ) => (n : ℤ)^k) B (N : ℤ) a
  simp only [Int.cast_natCast] at hrep
  rw [hrep, repCountGen] at h
  obtain ⟨p, hmem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hp, hsum⟩ := Finset.mem_filter.mp hmem
  refine ⟨p, ?_, ?_⟩
  · intro i
    obtain ⟨hlo, hhi, hprime⟩ := hB i (p i) (Fintype.mem_piFinset.mp hp i)
    exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hprime⟩
  · exact_mod_cast hsum

end KawadaWooley
end

section
namespace KawadaQuarticMajorArcs
open Finset Filter MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory KawadaQuarticTail
noncomputable section

private theorem prime_integrand_periodic (P : ℝ) (n : ℕ) : Function.Periodic (primeIntegrand P n) 1 := by
  intro α
  have he := e_periodic_mul_int (-(n : ℤ)) α
  simp only [Int.cast_neg,Int.cast_natCast,mul_neg,← neg_mul] at he
  have hp : (∏ i, primeBlock (fourteenScales P i) (α+1)) = ∏ i, primeBlock (fourteenScales P i) α := by
    apply prod_congr rfl
    intro i _
    exact periodic_genExpSum _ _ _ α
  exact congrArg₂ (·*·) hp he

private theorem prime_integrand_continuous (P : ℝ) (n : ℕ) : Continuous (primeIntegrand P n) := by
  exact (continuous_finsetProd _ fun i _ => continuous_genExpSum _ _ _).mul
    (continuous_e.comp (continuous_neg.mul_const _))

private theorem eventual_scale_bounds :
    ∀ᶠ P : ℝ in atTop, ∀ i : Fin 14, 7 ≤ fourteenScales P i ∧ fourteenScales P i ≤ P := by
  apply Filter.eventually_all.mpr
  intro i
  have ht := tendsto_rpow_atTop (by linarith [(exponent_bounds i).1] : 0 < indexExponent i)
  filter_upwards [ht.eventually (eventually_ge_atTop (7:ℝ)),eventually_ge_atTop (1:ℝ)] with P hp h1
  rw [scales_eq]
  exact ⟨hp,by simpa using Real.rpow_le_rpow_of_exponent_le h1 (exponent_bounds i).2⟩

set_option maxRecDepth 32768 in
/-- A little-o estimate for the true complementary integral suffices for the precise natural-number conclusion. -/
theorem fourth_powers_of_minor_estimate
    (hminor : ∀ δ : ℝ, 0 < δ → ∀ᶠ P : ℝ in atTop, ∀ n : ℕ,
      (n:ℝ) = (2*P)^4 → (n:ℤ) ≡ 14 [ZMOD 240] →
      ‖minorArcIntegralFixed (primeIntegrand P n) ((Real.log P)^2000)
        (P^4 / (Real.log P)^2000)‖ ≤ δ*mainScale P) :
    ∃ N₄ : ℕ, 240 ≤ N₄ ∧ ∀ N : ℕ, N₄ ≤ N → N % 240 = 14 →
      ∃ p : Fin 14 → ℕ, (∀ i, p i ∈ Finset.Icc 7 N ∧ (p i).Prime) ∧ (∑ i, p i^4) = N := by
  obtain ⟨c,hc,hmaj⟩ := prime_major_arcs_lower
  let scale (n : ℕ) := (n:ℝ)^(1/4:ℝ)/2
  have ht : Tendsto scale atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hgood := ht.eventually (hmaj.and ((hminor _ (half_pos hc)).and
    (paper_arc_sizes.and (KawadaQuarticTail.paper_truncated_lower.and eventual_scale_bounds))))
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hgood
  refine ⟨max 240 n₀,le_max_left _ _,?_⟩
  intro n hn hmod
  obtain ⟨hmain,herr,⟨hL,hsep⟩,⟨hmass,_⟩,hscales⟩ := h₀ n ((le_max_right _ _).trans hn)
  let P := scale n
  have hnreal : (n:ℝ) = (2*P)^4 := by
    dsimp only [P,scale]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hmod' : (n:ℤ) ≡ 14 [ZMOD 240] := Int.natCast_modEq_iff.mpr (show n ≡ 14 [MOD 240] from hmod)
  let L := (Real.log P)^2000
  let H := P^4/L
  let M := majorArcIntegralFixed (primeIntegrand P n) L H
  let m := minorArcIntegralFixed (primeIntegrand P n) L H
  have hbig : c*mainScale P ≤ M.re := hmain n hnreal hmod'
  have hsmall : ‖m‖ ≤ c/2*mainScale P := herr n hnreal hmod'
  have hnonzero : representationIntegral (primeIntegrand P n) ≠ 0 := by
    rw [representationIntegral_eq_majorArcIntegralFixed_add_minorArcIntegralFixed
      (prime_integrand_periodic P n) hL hsep (prime_integrand_continuous P n).integrableOn_Icc]
    change M+m ≠ 0
    intro hz
    have he := congrArg Complex.re hz
    simp only [Complex.add_re,Complex.zero_re] at he
    have hb := Complex.re_le_norm (-m)
    rw [Complex.neg_re,norm_neg] at hb
    nlinarith only [he,hb,hsmall,hbig,mul_pos hc hmass]
  refine KawadaWooley.prime_power_tuple_of_integral_ne_zero
    (fun i => (Finset.Ioc ⌊fourteenScales P i⌋₊ ⌊2*fourteenScales P i⌋₊).filter Nat.Prime)
    (fun _ _ => 1) ?_ 0 ?_
  · intro i p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    obtain ⟨hscale,hupper⟩ := hscales i
    have ht : 7 ≤ ⌊fourteenScales P i⌋₊ := (Nat.le_floor (by exact_mod_cast hscale))
    have hP : 7 ≤ P := hscale.trans hupper
    have hnupper : 2*P ≤ (n:ℝ) := by
      rw [hnreal]
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2*P) (by decide : 1 ≤ 4)
    refine ⟨ht.trans hl.le,?_,hp'⟩
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.cast_le.mpr hu).trans ((Nat.floor_le (by linarith)).trans ((by linarith : 2*fourteenScales P i ≤ 2*P).trans hnupper))
  · simpa only [zero_add,representationIntegral,primeIntegrand,primeBlock] using hnonzero

end
end KawadaQuarticMajorArcs
end

section
namespace KawadaWooley.QuarticPrimeMinor
open Finset Filter MeasureTheory QuarticRationalMean QuarticRanges KawadaQuarticMajorArcs KawadaQuarticTail KawadaQuarticIntegral
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

private theorem scale_multiset (P : ℝ) (f : ℝ → ℝ) :
    (∏ i : Fin 6, f (size P (j6 i)))^2 = (f P)^2 * ∏ j : Fin 10, f (shortScale P j) := by
  norm_num [j6,size,rangeExponent,shortScale,scales,exponent,Fin.prod_univ_succ]
  ring

/-- Direct comparison with the scale of the archimedean singular integral,
keeping the logarithm from every prime count and the exact six scale multiplicities. -/
theorem prime_mass_vs_main :
    ∀ᶠ P : ℝ in atTop, ‖G P 0‖^2 ≤ 4^12 * P^2 * mainScale P * (Real.log P)^2 := by
  have he j : Tendsto (fun P : ℝ => size P j) atTop atTop := tendsto_rpow_atTop (by
    fin_cases j <;> norm_num [rangeExponent])
  have hc := Filter.eventually_all.mpr (fun j : Fin 5 => (he j).eventually dyadic_prime_mass)
  have hl := Filter.eventually_all.mpr (fun j : Fin 5 => (he j).eventually (eventually_gt_atTop (1:ℝ)))
  filter_upwards [hc,hl,eventually_gt_atTop (1:ℝ)] with P hc hl hP
  let f := fun x : ℝ => x/Real.log x
  have hj (j : Fin 5) : ((primeDyadic (size P j)).card:ℝ) ≤ 4*f (size P j) := by
    have h := (hc j).2
    have hlog := Real.log_pos (hl j)
    simpa [f,mul_div_assoc] using (le_div_iff₀ hlog).mpr h
  have hg := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (primeDyadic (size P (j6 i))).card)
    (fun i _ => hj (j6 i))
  rw [← norm_G_zero,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hg
  apply (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq
  rw [mul_pow,scale_multiset]
  change _ = 4^12*P^2*(shortMass P/(Real.log P)^4)*(Real.log P)^2
  unfold f shortMass
  field_simp [ne_of_gt (Real.log_pos hP)]

/-- The two right-hand sides (5.9) and (5.11), with arbitrary fixed constants,
are little-o of the major-arc lower-bound scale. -/
theorem minor_errors_small (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ P : ℝ in atTop,
      A*‖G P 0‖^2*P^(-(501/250):ℝ) + B*‖G P 0‖^2/(P^2*(Real.log P)^100) ≤ δ*mainScale P := by
  let C := (1+A+B)*4^12
  have hC : 0 < C := by dsimp [C]; positivity
  have he := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/250)).bound
    (show 0 < δ/(2*C) by positivity)
  have hlog := (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2*C/δ))))
  filter_upwards [he,hlog,prime_mass_vs_main,KawadaQuarticTail.paper_truncated_lower,eventually_gt_atTop (1:ℝ)] with P he hL hmass hmain hP
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have hL1 : 1 ≤ Real.log P := (le_max_left ..).trans hL
  have hx := hmain.1.le
  have hsmall : (Real.log P)^2 ≤ δ/(2*C)*P^(1/250:ℝ) := by
    simpa only [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] using he
  have hpow : P^2 * P^(-(501/250):ℝ) = (P^(1/250:ℝ))⁻¹ := by
    rw [← Real.rpow_two,← Real.rpow_add hp,← Real.rpow_neg hp.le]
    congr 1
    norm_num
  have hA' : A*4^12 ≤ C := by dsimp [C]; linarith
  have hB' : B*4^12 ≤ C := by dsimp [C]; linarith
  have hf : A*‖G P 0‖^2*P^(-(501/250):ℝ) ≤ (δ/2)*mainScale P := by
    calc
      _ ≤ A*(4^12*P^2*mainScale P*(Real.log P)^2)*P^(-(501/250):ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hA) (Real.rpow_nonneg hp.le _)
      _ = (A*4^12)*((Real.log P)^2/P^(1/250:ℝ))*mainScale P := by rw [div_eq_mul_inv ((Real.log P)^2) (P^(1/250:ℝ)),← hpow]; ring
      _ ≤ C*(δ/(2*C))*mainScale P := by
        apply mul_le_mul_of_nonneg_right _ hx
        exact mul_le_mul hA' ((div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hsmall)
          (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hp.le _)) hC.le
      _ = _ := by field_simp
  have hlg : 2*C/δ ≤ (Real.log P)^98 :=
    ((le_max_right ..).trans hL).trans (le_self_pow₀ hL1 (by decide : (98:ℕ)≠0))
  have hg : B*‖G P 0‖^2/(P^2*(Real.log P)^100) ≤ (δ/2)*mainScale P := by
    calc
      _ ≤ B*(4^12*P^2*mainScale P*(Real.log P)^2)/(P^2*(Real.log P)^100) := by gcongr
      _ = ((B*4^12)/(Real.log P)^98)*mainScale P := by field_simp
      _ ≤ (δ/2)*mainScale P := by
        apply mul_le_mul_of_nonneg_right _ hx
        apply (div_le_iff₀ (pow_pos hl _)).mpr
        linarith only [hB',(div_le_iff₀ hδ).mp hlg]
  linarith only [hf,hg]

/-- The two pointwise bounds (5.3) and (5.4), in the coordinates of the verified
major arcs. The twelfth root comes from taking the fourth root of Ψ with W = Ψ³. -/
def primeMinorBounds (η κ C P : ℝ) : Prop :=
  let L := (Real.log P)^2000
  let U := minorArcsFixed L (P^4/L)
  let A := C*P^(31/32+κ:ℝ)
  (∀ x ∈ U \ intermediate P, ‖primeBlock P x‖ ≤ A) ∧
  ∀ x ∈ U ∩ intermediate P, ‖primeBlock P x‖ ≤ A+
    (C*P/(Real.log P)^75)*(minorWeightCube η P x)^(1/12:ℝ)

set_option maxRecDepth 32768 in
/-- The full complementary integral is little-o of mainScale after the two
diminishing-range means (4.3), (4.4) and the prime pointwise bounds (5.3), (5.4). -/
theorem minor_estimate_of_paper_inputs {η κ ε C D B : ℝ} (hη : η ≤ 1/16)
    (hκε : 2*κ+ε < 271/1776000) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hpw : ∀ᶠ P : ℝ in atTop, primeMinorBounds η κ C P)
    (hm₁ : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^ε*mass P)
    (hm₂ : ∀ᶠ P : ℝ in atTop, ∀ j : Fin 5, (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2) ≤
      B*(mass P*size P j)^2*(Real.log P)^2/P^4) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ P : ℝ in atTop, ∀ n : ℕ,
      ‖minorArcIntegralFixed (primeIntegrand P n) ((Real.log P)^2000)
        (P^4/(Real.log P)^2000)‖ ≤ δ*mainScale P := by
  obtain ⟨E,hE,h₂⟩ := second_error_pruned hη hm₂
  have h₁ := first_error_from_mean hD hκε hm₁
  intro δ hδ
  have hsum := minor_errors_small (2*C^2*(D*(64*8^12))) (2*C^2*E) (by positivity) (by positivity) hδ
  filter_upwards [hsum,hpw,h₁,h₂,eventually_gt_atTop (1:ℝ)] with P hsum hpw h₁ h₂ hP
  intro n
  let L := (Real.log P)^2000
  let H := P^4/L
  let U := minorArcsFixed L H
  let T := U ∩ intermediate P
  let W := minorWeightCube η P
  let Ψ := fun x => (W x)^(1/3:ℝ)
  let Z := fun x => ‖G P x‖^2
  let A := C*P^(31/32+κ:ℝ)
  let B' := C*P/(Real.log P)^75
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  have hW : ∀ x, 0 ≤ W x := circleWeightCube_nonneg η (by positivity : 0≤P^4) _ _
  have ht : T ⊆ Set.Icc (-(1/H)) (-(1/H)+1) := fun x hx => by
    simpa only [sub_eq_neg_add] using (minorArcsFixed_subset_Icc L H) hx.1
  have hpowers (t : ℝ) (x : ℝ) : (Ψ x)^t = (W x)^((1/3:ℝ)*t) := (Real.rpow_mul (hW x) _ _).symm
  have h12 x : (Ψ x)^(1/4:ℝ) = (W x)^(1/12:ℝ) := by rw [hpowers]; norm_num
  have h6 x : (Ψ x)^(1/2:ℝ) = (W x)^(1/6:ℝ) := by rw [hpowers]; norm_num
  have hWc : Continuous W := circleWeightCube_continuous η (by positivity) _ _
  have hGc : Continuous (G P) := continuous_finsetProd _ fun i _ => continuous_genExpSum _ _ _
  have hint : IntegrableOn (fun x => (Ψ x)^(1/2:ℝ)*‖G P x‖^2) T := by
    simp_rw [h6]
    exact (((hWc.rpow_const fun _ => Or.inr (by norm_num)).mul (hGc.norm.pow 2)).integrableOn_Icc).mono_set ht
  have hm := minor_dissection P L H n Ψ (show 0≤A by dsimp [A]; positivity) (show 0≤B' by dsimp [B']; positivity)
    (fun x _ => Real.rpow_nonneg (hW x) _) hpw.1 (fun x hx => by rw [h12]; exact hpw.2 x hx) hint
  apply hm.trans
  change 2*A^2*(∫ x in (0:ℝ)..1, Z x)+2*B'^2*(∫ x in T, (Ψ x)^(1/2:ℝ)*Z x) ≤ _
  simp_rw [h6]
  have hA2 : 2*A^2 = 2*C^2*P^(31/16+2*κ:ℝ) := by
    unfold A
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    rw [show (31/32+κ)*((2:ℕ):ℝ)=31/16+2*κ by push_cast; ring]
    ring
  have hB2 : 2*B'^2 = 2*C^2*(P^2/(Real.log P)^150) := by dsimp [B']; ring
  rw [hA2,hB2]
  have hh₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*C^2 by positivity)
  have hh₂ := mul_le_mul_of_nonneg_left (h₂ _ _ ht) (show 0 ≤ 2*C^2 by positivity)
  change 2*C^2*(P^(31/16+2*κ:ℝ)*(∫ x in (0:ℝ)..1, Z x)) ≤ _ at hh₁
  change 2*C^2*(P^2/(Real.log P)^150*(∫ x in T, (W x)^(1/6:ℝ)*Z x)) ≤ _ at hh₂
  rw [mul_assoc (2*C^2) (P^(31/16+2*κ:ℝ)),mul_assoc (2*C^2) (P^2/(Real.log P)^150)]
  apply (add_le_add hh₁ hh₂).trans
  calc _ = (2*C^2*(D*(64*8^12)))*‖G P 0‖^2*P^(-(501/250):ℝ) +
      (2*C^2*E)*‖G P 0‖^2/(P^2*(Real.log P)^100) := by ring
       _ ≤ _ := hsum

/-- Reduction to the explicit paper inputs, giving the exact fourth-power
existence conjunct including its required congruence and lower bounds. -/
theorem quartic_of_paper_inputs {η κ ε C D B : ℝ} (hη : η ≤ 1/16)
    (hκε : 2*κ+ε < 271/1776000) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hpw : ∀ᶠ P : ℝ in atTop, primeMinorBounds η κ C P)
    (hm₁ : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^ε*mass P)
    (hm₂ : ∀ᶠ P : ℝ in atTop, ∀ j : Fin 5, (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2) ≤
      B*(mass P*size P j)^2*(Real.log P)^2/P^4) :
    ∃ N₄ : ℕ, 240 ≤ N₄ ∧ ∀ N : ℕ, N₄ ≤ N → N % 240 = 14 →
      ∃ p : Fin 14 → ℕ, (∀ i, p i ∈ Finset.Icc 7 N ∧ (p i).Prime) ∧ (∑ i, p i^4) = N := by
  have h := minor_estimate_of_paper_inputs hη hκε hC hD hpw hm₁ hm₂
  exact fourth_powers_of_minor_estimate fun δ hδ => (h δ hδ).mono fun _ hp n _ _ => hp n

end
end KawadaWooley.QuarticPrimeMinor
end

section
namespace KawadaWooley.QuarticPrimeMinor
open Finset Filter QuarticWeight AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

/-- The rational center at 0 covers the entire negative end of the shifted fundamental interval. -/
theorem fixed_minor_interval {L H x : ℝ} (hL : 1 ≤ L) (hH : 0 < H) (hx : x ∈ minorArcsFixed L H) :
    0 < x ∧ x ≤ 1-1/H := by
  have hz : x ∉ majorArcFixed 1 0 H := by
    intro h
    apply hx.2
    exact Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨by decide,Nat.le_floor hL⟩,
      Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨by decide,h⟩⟩⟩⟩
  refine ⟨?_,hx.1.2⟩
  by_contra! hn
  apply hz
  rw [mem_majorArcFixed_iff]
  simp only [Int.cast_zero,zero_div,sub_zero,abs_of_nonpos hn]
  linarith only [hx.1.1]

/-- On fixed-width minor arcs the reduced denominator or the distance to the rational center
exceeds the logarithmic cut. This includes the center 1 at the right endpoint. -/
theorem fixed_minor_height {L X x : ℝ} (hL : 0 < L) (hX : 0 < X)
    (hx : x ∈ minorArcsFixed L (X/L)) {q a : ℕ} (hq : 0 < q) (hc : a.Coprime q) :
    L ≤ (q:ℝ)*(1+X*|x-(a:ℝ)/q|) := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hn : 0 ≤ X*|x-(a:ℝ)/q| := mul_nonneg hX.le (abs_nonneg _)
  by_cases h : L ≤ q
  · exact h.trans (le_mul_of_one_le_right hq0.le (by linarith))
  have hwidth : 1/(X/L)=L/X := by field_simp
  have hoff : L/X ≤ |x-(a:ℝ)/q| := by
    by_cases ha : a < q
    · have hnon : x ∉ majorArcFixed q (a:ℤ) (X/L) := by
        intro hmem
        exact hx.2 (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor (le_of_not_ge h)⟩,
          Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ha,hc⟩,hmem⟩⟩⟩⟩)
      rw [mem_majorArcFixed_iff,hwidth] at hnon
      simpa only [Int.cast_natCast] using (le_of_lt (lt_of_not_ge hnon))
    · have hr : 1 ≤ (a:ℝ)/q := (one_le_div hq0).mpr (by exact_mod_cast le_of_not_gt ha)
      have hx' := hx.1.2
      rw [hwidth] at hx'
      linarith only [hx',hr,neg_le_abs (x-(a:ℝ)/q)]
  have hv := (div_le_iff₀ hX).mp hoff
  calc L ≤ 1+X*|x-(a:ℝ)/q| := by linarith only [hv]
       _ ≤ _ := le_mul_of_one_le_left (by positivity) h1

/-- Decay of the reduced complete-sum weight in the combined denominator and phase error. -/
theorem height_decay {L u η ν : ℝ} {q : ℕ} (hL : 0 < L) (hu : 0 ≤ u) (hq : 0 < q)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hη : η+ν ≤ 1/4) (hheight : L ≤ (q:ℝ)*(1+u)) :
    (q:ℝ)^η*w4 q/(1+u) ≤ 4^256*L^(-ν) := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hu1 : 1 ≤ 1+u := by linarith
  have hv := Real.rpow_le_rpow_of_nonpos hL hheight (neg_nonpos.mpr hν)
  rw [Real.mul_rpow hq0.le (zero_le_one.trans hu1)] at hv
  have hqr : (q:ℝ)^η*w4 q ≤ 4^256*(q:ℝ)^(-ν) := by
    calc _ ≤ (q:ℝ)^η*(4^256*(q:ℝ)^(-(1/4):ℝ)) :=
               mul_le_mul_of_nonneg_left (w4_bounds hq).2 (Real.rpow_nonneg hq0.le _)
         _ = 4^256*(q:ℝ)^(η+(-(1/4):ℝ)) := by rw [Real.rpow_add hq0]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by positivity)
  have hinv : (1+u)⁻¹ ≤ (1+u)^(-ν) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  rw [div_eq_mul_inv]
  calc _ ≤ (4^256*(q:ℝ)^(-ν))*(1+u)^(-ν) := mul_le_mul hqr hinv (by positivity) (by positivity)
       _ = 4^256*((q:ℝ)^(-ν)*(1+u)^(-ν)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)


/-- Trading half of the rational weight for logarithmic decay in the intermediate arcs. -/
theorem quarter_log_gain {z W t : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z) (hW : z^3 ≤ W)
    (hlog : z ≤ 4^256*(t^2000)^(-(1/5):ℝ)) :
    t^25*Real.sqrt z ≤ (4^256:ℝ)^(1/4:ℝ)*W^(1/12:ℝ)/t^75 := by
  have ht0 := zero_lt_one.trans_le ht
  have hW0 := (pow_nonneg hz 3).trans hW
  have h₁ := Real.rpow_le_rpow (pow_nonneg hz 3) hW (by norm_num : (0:ℝ) ≤ 1/12)
  rw [←Real.rpow_natCast z 3,←Real.rpow_mul hz,show (3:ℕ)*(1/12:ℝ)=(1/4:ℝ) by norm_num] at h₁
  have h₂ := Real.rpow_le_rpow hz hlog (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast t 2000,
    ←Real.rpow_mul ht0.le,←Real.rpow_mul ht0.le,
    show ((2000:ℕ)*(-(1/5):ℝ))*(1/4:ℝ)=(-100:ℝ) by norm_num] at h₂
  by_cases hzero : z=0
  · rw [hzero,Real.sqrt_zero,mul_zero]
    positivity
  have hz' := lt_of_le_of_ne hz (Ne.symm hzero)
  have he : Real.sqrt z=z^(1/4:ℝ)*z^(1/4:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hz']; norm_num
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.rpow_nonneg hz _) (Real.rpow_nonneg hW0 _))
    (pow_nonneg ht0.le 25)).trans_eq
  have hh : t^25*t^(-100:ℝ)=(t^75)⁻¹ := by
    rw [←Real.rpow_natCast t 25,←Real.rpow_add ht0,show ((25:ℕ):ℝ)+(-100) = -((75:ℕ):ℝ) by norm_num,
      Real.rpow_neg ht0.le,Real.rpow_natCast]
  calc _ = ((4^256:ℝ)^(1/4:ℝ)*W^(1/12:ℝ))*(t^25*t^(-100:ℝ)) := by ring
       _ = _ := by rw [hh]; exact (div_eq_mul_inv _ _).symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem intermediate_log_gain {P x η : ℝ} {a q : ℕ} (hp : 1 ≤ Real.log P) (hP : 0 < P)
    (hη : η ≤ 1/20) (hx : x ∈ minorArcsFixed ((Real.log P)^2000) (P^4/(Real.log P)^2000))
    (hq : 0 < q) (hc : a.Coprime q) (hqP : (q:ℝ) ≤ P^(1/4:ℝ))
    (hac : (a:ℝ)/q ≤ 2) :
    (Real.log P)^25*Real.sqrt ((q:ℝ)^η*w4 q/(1+P^4*|x-(a:ℝ)/q|)) ≤
      (4^256:ℝ)^(1/4:ℝ)*(minorWeightCube η P x)^(1/12:ℝ)/(Real.log P)^75 := by
  have ht := zero_lt_one.trans_le hp
  let L : ℝ := (Real.log P)^(2000:ℕ)
  have hpos : 0 < L := by
    dsimp only [L]
    positivity
  have hL := fixed_minor_height (L := L) (X := P^4) (x := x) (a := a) (q := q) hpos (pow_pos hP 4) hx hq hc
  have h := height_decay (L := L) (q := q) (η := η) (ν := 1/5) hpos (show 0 ≤ P^4*|x-(a:ℝ)/q| by positivity) hq
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) (by linarith : η+1/5 ≤ 1/4) hL
  have ha : -1 ≤ (a:ℝ)/q := by linarith only [show 0 ≤ (a:ℝ)/q by positivity]
  have hloc := local_weight_le (η := η) (x := x) hq hqP (a:ℤ)
    (by simpa only [Int.cast_natCast] using ha) (by simpa only [Int.cast_natCast] using hac)
  simp only [Int.cast_natCast] at hloc
  exact quarter_log_gain hp (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg _)) (by positivity)) hloc h

theorem intermediate_fraction {P x : ℝ} (hP : 2 ≤ P) (hx : x ∈ intermediate P)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧ (q:ℝ) ≤ P^(1/4:ℝ) ∧
      (q:ℝ) ≤ P^2 ∧ (a:ℝ)/q ≤ 2 ∧ |(q:ℝ)*x-a| ≤ 1/P^2 := by
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hqden,hq⟩ := Set.mem_iUnion.mp hq
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hq
  obtain ⟨hc,ha⟩ := Set.mem_iUnion.mp ha
  have hq' := mem_Icc.mp hqden
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq'.1
  have hp : 0 < P := by linarith
  have hT := Real.rpow_pos_of_pos hp (1/4:ℝ)
  have hT2 : P^(1/4:ℝ) ≤ P^2 := by
    rw [←Real.rpow_natCast P 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hden : (q:ℝ) ≤ P^(1/4:ℝ) := (Nat.cast_le.mpr hq'.2).trans (Nat.floor_le hT.le)
  rw [majorArcScaled,mem_majorArc_iff] at ha
  have he : |(q:ℝ)*x-a| ≤ 1/P^2 := by
    calc _ = (q:ℝ)*|x-(a:ℝ)/q| := by
             rw [show (q:ℝ)*x-a=q*(x-(a:ℝ)/q) by field_simp,abs_mul,abs_of_pos hqR]
         _ ≤ q*(1/(q*(P^4/P^(1/4:ℝ)))) := mul_le_mul_of_nonneg_left ha hqR.le
         _ = P^(1/4:ℝ)/P^4 := by field_simp
         _ ≤ 1/P^2 := by
           rw [div_le_div_iff₀ (pow_pos hp 4) (pow_pos hp 2),one_mul]
           calc _ ≤ P^2*P^2 := mul_le_mul_of_nonneg_right hT2 (sq_nonneg _)
                _ = _ := by ring
  have hlt : 1/P^2 < 1 := (div_lt_one (pow_pos hp 2)).mpr (by nlinarith)
  have han : 0 ≤ a := by
    by_contra! hn
    have haneg : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith only [le_abs_self ((q:ℝ)*x-a),he,hlt,haneg,mul_nonneg hqR.le hx0]
  have hcast : (a.natAbs:ℝ)=(a:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast han)]
  refine ⟨a.natAbs,q,hq'.1,hc,hden,hden.trans hT2,?_,by rwa [hcast]⟩
  rw [hcast,div_le_iff₀ hqR]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq'.1
  linarith only [neg_le_abs ((q:ℝ)*x-a),he,hlt,hq1,mul_le_mul_of_nonneg_left hx1 hqR.le]

/-- Outside the intermediate arcs the denominator/error saving has exponent 1/32. -/
theorem outer_sqrt_weight {P x : ℝ} (hP : 1 ≤ P) (hx : x ∉ intermediate P)
    {a q : ℕ} (hq : 0 < q) (hc : a.Coprime q) :
    Real.sqrt (w4 q/(1+P^4*|x-(a:ℝ)/q|)) ≤ Real.sqrt (4^256:ℝ)*P^(-(1/32):ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ho := outer_denominator hp hx hq (a:ℤ) (by simpa)
  simp only [Int.cast_natCast] at ho
  rw [show (q:ℝ)*x-a=q*(x-(a:ℝ)/q) by field_simp,abs_mul,abs_of_pos hqR] at ho
  have hgt : P^(1/4:ℝ) ≤ (q:ℝ)*(1+P^4*|x-(a:ℝ)/q|) := ho.trans_eq (by ring)
  have h := height_decay (Real.rpow_pos_of_pos hp _) (show 0 ≤ P^4*|x-(a:ℝ)/q| by positivity) hq
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (by norm_num : (0:ℝ)+1/4 ≤ 1/4) hgt
  simp only [Real.rpow_zero,one_mul,←Real.rpow_mul hp.le] at h
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (P^_),←Real.rpow_mul hp.le]
  norm_num


set_option maxRecDepth 18000 in
set_option maxHeartbeats 1400000 in
/-- The prime exponential sum estimate on reduced rationals implies both pointwise bounds
used in the minor integral for 14 fourth powers of primes. -/
theorem minor_bounds_of_rational_estimate {σ κ C : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1/20)
    (hκ : 2*σ ≤ κ) (hC : 0 < C)
    (hraw : ∀ᶠ P : ℝ in atTop, ∀ (x : ℝ) (q a : ℕ), 0 ≤ x → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^2 → |(q:ℝ)*x-a| ≤ 1/P^2 →
      ‖KawadaQuarticMajorArcs.primeBlock P x‖ ≤ C*(P^(31/32+σ:ℝ) +
        P*(Real.log P)^25*Real.sqrt ((q:ℝ)^σ*w4 q/(1+P^4*|x-(a:ℝ)/q|)))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ P : ℝ in atTop, primeMinorBounds σ κ K P := by
  let A := Real.sqrt (4^256:ℝ)
  let B := (4^256:ℝ)^(1/4:ℝ)
  let K := C*(1+A+B)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hK : 0 < K := mul_pos hC (by linarith)
  have hCK : C ≤ K := by dsimp [K]; nlinarith only [mul_nonneg hC.le hA,mul_nonneg hC.le hB]
  have hBK : C*B ≤ K := by dsimp [K]; nlinarith only [hC,mul_nonneg hC.le hA]
  refine ⟨K,hK,?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 25 hσ).bound (c := 1) (by norm_num)
  filter_upwards [hraw,hlog,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with P hw hlog hP hlogP
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hlg := zero_lt_one.trans_le hlogP
  have hlgp : (Real.log P)^25 ≤ P^σ := by
    have he : (Real.log P)^(25:ℝ) ≤ P^σ := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hlg.le _),
        abs_of_nonneg (Real.rpow_nonneg hp.le _),one_mul] using hlog
    rw [show (25:ℝ)=((25:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
    exact he
  have hpow : P^(31/32+σ:ℝ) ≤ P^(31/32+κ:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  let L := (Real.log P)^(2000:ℕ)
  have hL : 1 ≤ L := one_le_pow₀ hlogP
  have hH : 0 < P^4/L := div_pos (pow_pos hp _) (zero_lt_one.trans_le hL)
  constructor
  · intro x hx
    have hx0 := (fixed_minor_interval hL hH hx.1).1.le
    obtain ⟨a,q,hq,hc,hden,he⟩ := QuarticShift.approximant hx0 (one_le_pow₀ hp1 (n := 2))
    have hraw' := hw x q a hx0 hq hc hden he
    have hfar := outer_sqrt_weight hp1 hx.2 hq hc
    let V := w4 q/(1+P^4*|x-(a:ℝ)/q|)
    have hV : 0 ≤ V := div_nonneg (w4_nonneg _) (by positivity)
    have hqpow : Real.sqrt ((q:ℝ)^σ) ≤ P^σ := by
      apply (Real.sqrt_le_sqrt (Real.rpow_le_rpow (Nat.cast_nonneg q) hden hσ.le)).trans_eq
      rw [Real.sqrt_eq_rpow,←Real.rpow_natCast P 2,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    have hfactor : Real.sqrt ((q:ℝ)^σ*w4 q/(1+P^4*|x-(a:ℝ)/q|)) =
        Real.sqrt ((q:ℝ)^σ)*Real.sqrt V := by
      rw [mul_div_assoc,Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hprod : P*(Real.log P)^25*(Real.sqrt ((q:ℝ)^σ)*Real.sqrt V) ≤ A*P^(31/32+κ:ℝ) := by
      apply (mul_le_mul (mul_le_mul_of_nonneg_left hlgp hp.le)
        (mul_le_mul hqpow hfar (Real.sqrt_nonneg _) (Real.rpow_nonneg hp.le _))
        (by positivity) (by positivity)).trans
      calc _ = A*P^(31/32+2*σ:ℝ) := by
               dsimp [A]
               nth_rw 1 [←Real.rpow_one P]
               rw [show (31/32+2*σ:ℝ) = (1+σ)+(σ+(-(1/32))) by ring,
                 Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp]
               ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hA
    rw [hfactor] at hraw'
    apply hraw'.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add hpow hprod) hC.le).trans
    dsimp only [K]
    nlinarith only [mul_nonneg (mul_nonneg hC.le hB) (Real.rpow_nonneg hp.le (31/32+κ))]
  · intro x hx
    have hx' := fixed_minor_interval hL hH hx.1
    have hx1 : x ≤ 1 := hx'.2.trans (sub_le_self _ (one_div_nonneg.mpr hH.le))
    obtain ⟨a,q,hq,hc,hsmall,hden,hac,he⟩ := intermediate_fraction hP hx.2 hx'.1.le hx1
    have hr := hw x q a hx'.1.le hq hc hden he
    have hi := intermediate_log_gain hlogP hp hσ' hx.1 hq hc hsmall hac
    have hz : 0 ≤ (minorWeightCube σ P x)^(1/12:ℝ) := Real.rpow_nonneg
      (QuarticRationalMean.circleWeightCube_nonneg _ (by positivity : 0≤P^4) _ _ _) _
    apply hr.trans
    have hi' := mul_le_mul_of_nonneg_left hi hp.le
    rw [←mul_assoc] at hi'
    calc _ ≤ C*(P^(31/32+κ:ℝ)+P*(B*(minorWeightCube σ P x)^(1/12:ℝ)/(Real.log P)^75)) :=
               mul_le_mul_of_nonneg_left (add_le_add hpow hi') hC.le
         _ = C*P^(31/32+κ:ℝ)+(C*B)*(P/(Real.log P)^75*(minorWeightCube σ P x)^(1/12:ℝ)) := by ring
         _ ≤ K*P^(31/32+κ:ℝ)+K*(P/(Real.log P)^75*(minorWeightCube σ P x)^(1/12:ℝ)) := by
               exact add_le_add (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hp.le _))
                 (mul_le_mul_of_nonneg_right hBK (mul_nonneg (div_nonneg hp.le (pow_nonneg hlg.le _)) hz))
         _ = _ := by ring

end
end KawadaWooley.QuarticPrimeMinor
end
