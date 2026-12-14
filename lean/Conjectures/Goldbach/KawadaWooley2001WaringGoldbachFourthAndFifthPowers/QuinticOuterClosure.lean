import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticVaughanDissection
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticOuterRecurrences
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticOuterSieve
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeightSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticIntegral
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticAugmentedValues
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticInnerRecurrences
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticKernelExcess

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset MeasureTheory Filter QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

theorem kernel_polynomial (P W x : ℝ) : shortKernel P W x=
    genExpSum (fun _ => 1) (fun z : ℕ×ℤ => differencePhase z.1 z.2) (shifts P W) x := by
  rw [kernel_eq_difference]
  simp [genExpSum]

private theorem center_numerator {N R : ℕ} (hN : 1 ≤ N) (hR : 2*N ≤ R) (r : ℚ) (hr : r.den < N)
    {x : ℝ} (hx : x∈Set.Icc (-(1/(2*(N:ℝ)))) (-(1/(2*(N:ℝ)))+1))
    (ha : |x-(r:ℝ)| ≤ 1/(((R:ℝ)+1)*r.den)) :
    ∃ a∈coprimeResidues r.den,(r:ℝ)=(a:ℝ)/r.den := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hq : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have hq₁ : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hqN : (r.den:ℝ) ≤ N := by exact_mod_cast hr.le
  have hRN : 2*(N:ℝ) ≤ R := by exact_mod_cast hR
  have hRN' : (2:ℝ) < (R:ℝ)+1 := by
    have : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    linarith
  have hden : 0 < ((R:ℝ)+1)*r.den := by positivity
  have hβsmall : 1/(((R:ℝ)+1)*r.den) < 1/(2*(r.den:ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_right hRN' hq)
  have hbsmall : 1/(((R:ℝ)+1)*r.den) < 1/(2*(N:ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ (R:ℝ)+1) hq₁
    linarith
  have hlin := abs_le.mp ha
  have hnum : 0 ≤ r.num := by
    by_contra! hh
    have hh' : (r.num:ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    have hu : (r:ℝ) ≤ -(1/(r.den:ℝ)) := by
      rw [Rat.cast_def,←neg_div]
      exact div_le_div_of_nonneg_right hh' hq.le
    have hnq : 1/(2*(N:ℝ)) ≤ 1/(2*(r.den:ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have he : 1/(r.den:ℝ)=2*(1/(2*(r.den:ℝ))) := by field_simp
    linarith only [hx.1,hu,hnq,he,hβsmall,hlin.2]
  have hlt : r.num < (r.den:ℤ) := by
    by_contra! hh
    have hh' : (r.den:ℝ) ≤ r.num := by exact_mod_cast hh
    have hu : (1:ℝ) ≤ r := by rw [Rat.cast_def];exact (one_le_div hq).mpr hh'
    linarith only [hx.2,hu,hbsmall,hlin.1]
  let a := r.num.natAbs
  have haInt : (a:ℤ)=r.num := by dsimp [a];rw [Int.natCast_natAbs,abs_of_nonneg hnum]
  have haReal : (a:ℝ)=r.num := by exact_mod_cast haInt
  refine ⟨a,mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast (haInt.trans_lt hlt)),r.reduced⟩,?_⟩
  rw [Rat.cast_def,haReal]

/-- The actual minor-error bound outside finitely many reduced rational arcs, on a
translated interval of length one. Both ends of the unit period are treated exactly. -/
theorem finite_kernel_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ (P W : ℝ),2 ≤ P → 0 ≤ W → W ≤ 288*P^(4+1/8:ℝ) →
      let N := length P
      let R := precision P W
      let l := -(1/(2*(N:ℝ)))
      ∀ x∈Set.Icc l (l+1), ‖shortKernel P W x‖ ≤ C*P^(1+ε) ∨
        ∃ q∈Ico 1 N,∃ a∈coprimeResidues q, |x-(a:ℝ)/q| ≤ 1/(((R:ℝ)+1)*q) := by
  obtain ⟨C,hC,hm⟩ := kernel_minor hε
  refine ⟨C,hC,?_⟩
  intro P W hp hw hspan N R l x hx
  have hN : 1 ≤ N := Nat.le_floor (show ((1:ℕ):ℝ) ≤ 2*P by norm_num;linarith)
  have hR : 2*N ≤ R := by
    have hH : 1 ≤ height P W := by dsimp [height];omega
    have hn' : N ≤ N^3 := Nat.le_self_pow (by decide) N
    change 2*N ≤ 1000*height P W*N^3
    exact Nat.mul_le_mul (by omega) hn'
  let near (z : ℝ) := ∃ y : ℚ,y.den < N ∧ |z-(y:ℝ)| ≤ 1/(((R:ℝ)+1)*y.den)
  have halter (z : ℝ) (hz : z∈Set.Ioc 0 1) : ‖shortKernel P W z‖ ≤ C*P^(1+ε) ∨ near z := by
    by_cases hn : z∈core P W
    · right
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hn.2
      obtain ⟨hd,ha⟩ := Set.mem_iUnion.mp hy
      exact ⟨y,hd,ha⟩
    · exact Or.inl (hm P W hp hw hspan z ⟨hz,hn⟩)
  have halt : ‖shortKernel P W x‖ ≤ C*P^(1+ε) ∨ near x := by
    have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have hl : -(1:ℝ) < l ∧ l ≤ 0 := by
      dsimp [l]
      constructor
      · have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) (by linarith : (1:ℝ) < 2*N)
        have h' : 1/(2*(N:ℝ)) < 1 := by simpa only [div_one] using h
        linarith only [h']
      · exact neg_nonpos.mpr (by positivity)
    by_cases hp' : 0 < x
    · exact halter x ⟨hp',by linarith only [hx.2,hl.2]⟩
    have hz : x+1∈Set.Ioc 0 1 := ⟨by linarith only [hx.1,hl.1],by linarith⟩
    rcases halter (x+1) hz with hz|⟨y,hy,hy'⟩
    · left
      simpa only [kernel_polynomial,periodic_genExpSum _ _ _ x] using hz
    · right
      have hd : (y-1).den=y.den := by simpa using Rat.sub_natCast_den y 1
      refine ⟨y-1,hd.trans_lt hy,?_⟩
      rw [hd,Rat.cast_sub,Rat.cast_one,show x-((y:ℝ)-1)=x+1-y by ring]
      exact hy'
  rcases halt with hb|⟨r,hr,hβ⟩
  · exact Or.inl hb
  · right
    obtain ⟨a,ha,he⟩ := center_numerator hN hR r hr hx hβ
    exact ⟨r.den,mem_Ico.mpr ⟨r.den_pos,hr⟩,a,ha,he ▸ hβ⟩

end KawadaWooley.QuinticVaughanShift
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset Filter
open scoped Classical

def outerSpan (X : ℝ) := 288*X^(4+1/8:ℝ)
def lowerCut (X : ℝ) := ⌊X^(51/100:ℝ)⌋₊+1
def outerRadius (X : ℝ) (q : ℕ) := 1/(((precision X (outerSpan X):ℕ):ℝ)+1)/q

/-- The true outer cutoff, integer denominator cut, and rational windows fit
the two overlapping numerical bands. -/
theorem outer_parameters :
    ∀ᶠ X : ℝ in atTop,
      let W := outerSpan X
      let H := height X W
      let N := length X
      let Q := lowerCut X
      2 ≤ X ∧ (0 < H ∧ (H:ℝ) ≤ X ∧ (H:ℝ) ≤ 59*X^(1/8:ℝ) ∧ ⌊cutoff X W⌋ ≤ (H:ℤ)) ∧
      ((N:ℝ) ≤ 2*X ∧ 0 < Q ∧ (Q:ℝ) ≤ X^(21/40:ℝ) ∧ X^(1/2:ℝ) ≤ Q) ∧
      (∀ q∈Ico 1 N, 0 ≤ outerRadius X q ∧ outerRadius X q ≤ 1 ∧
        outerRadius X q*H*X^3*q ≤ 1/650) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).eventually_ge_atTop 59,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 21/40-51/100)).eventually_ge_atTop 2] with X hx hHrange hQrange
  intro W H N Q
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hw : 0 ≤ W := by dsimp [W,outerSpan];positivity
  have hc0 : 0 ≤ cutoff X W := le_min hx0.le (by positivity)
  have hcut : ⌊cutoff X W⌋ ≤ (H:ℤ) := by
    have he := Int.natCast_floor_eq_floor hc0
    dsimp [H,height];push_cast;omega
  have hpow₁ := Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hH : 0 < H := Nat.succ_pos _
  have hH' : (H:ℝ) ≤ 59*X^(1/8:ℝ) := by
    have hcut' : cutoff X W ≤ 58*X^(1/8:ℝ) := by
      apply (min_le_right ..).trans
      apply (div_le_iff₀ (by positivity : 0 < 5*X^4)).mpr
      dsimp [W,outerSpan];rw [Real.rpow_add hx0,Real.rpow_ofNat]
      nlinarith only [mul_nonneg (pow_nonneg hx0.le 4) (Real.rpow_nonneg hx0.le (1/8))]
    have hf := Nat.floor_le hc0
    dsimp [H,height];push_cast;linarith
  have hHX : (H:ℝ) ≤ X := hH'.trans (by
    apply (mul_le_mul_of_nonneg_right hHrange (Real.rpow_nonneg hx0.le (1/8))).trans_eq
    rw [←Real.rpow_add hx0];norm_num)
  have hn : (N:ℝ) ≤ 2*X := Nat.floor_le (by positivity)
  have hXn : X ≤ (N:ℝ) := by
    have h := Nat.lt_floor_add_one (2*X)
    change X ≤ (⌊2*X⌋₊:ℕ)
    linarith
  have hp₅ := Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 51/100)
  have hQ₁ : (Q:ℝ) ≤ X^(21/40:ℝ) := by
    have hf := Nat.floor_le (Real.rpow_nonneg hx0.le (51/100))
    have he : X^(21/40:ℝ)=X^(21/40-51/100:ℝ)*X^(51/100:ℝ) := by
      rw [←Real.rpow_add hx0];congr 1;ring
    rw [he]
    dsimp [Q,lowerCut];push_cast
    linarith only [hf,hp₅,mul_le_mul_of_nonneg_right hQrange (Real.rpow_nonneg hx0.le (51/100))]
  have hQ₂ : X^(1/2:ℝ) ≤ (Q:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/2:ℝ) ≤ 51/100)).trans
    simpa [Q,lowerCut] using (Nat.lt_floor_add_one (X^(51/100:ℝ))).le
  refine ⟨hx,⟨hH,hHX,hH',hcut⟩,⟨hn,Nat.succ_pos _,hQ₁,hQ₂⟩,?_⟩
  intro q hq
  have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (mem_Ico.mp hq).1
  have hq' := zero_lt_one.trans_le hq₁
  let R := precision X W
  have hR : (R:ℝ)=1000*H*(N:ℝ)^3 := by dsimp [R,precision,H,N];push_cast;ring
  have hR0 : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
  have he : outerRadius X q=1/((R:ℝ)+1)/q := rfl
  rw [he]
  refine ⟨by positivity,?_,?_⟩
  · exact (div_le_self (by positivity) hq₁).trans ((one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by linarith : 1 ≤ (R:ℝ)+1)).trans_eq (by norm_num))
  · have hN₁ := pow_le_pow_left₀ hx0.le hXn 3
    field_simp
    rw [hR]
    nlinarith only [mul_le_mul_of_nonneg_left hN₁ (Nat.cast_nonneg H),
      mul_nonneg (Nat.cast_nonneg H) (pow_nonneg hx0.le 3)]

end KawadaWooley.QuinticVaughanShift
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset QuarticRanges KawadaQuinticIntegral KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def tupleFrequency {n : ℕ} (z : Fin n→ℕ) : ℕ := ∑ i,(z i)^5

theorem tuple_polynomial (P : ℝ) (j n : ℕ) :
    genExpSum (fun _ => 1) (fun z => (tupleFrequency z:ℤ))
        (Fintype.piFinset (paperTail P j n))=box (paperTail P j n) := by
  funext x
  simpa [tupleFrequency] using (box_fifth_phase (paperTail P j n) x).symm

private theorem tail_exponents {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) (i : Fin (10-j)) :
    0 ≤ KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9) ∧
    5*KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9) ≤
      KawadaQuinticIntegral.rangeExponent j*(4+1/8) := by
  interval_cases j <;> fin_cases i <;> norm_num [KawadaQuinticIntegral.rangeExponent]

/-- Every frequency of the true tail lies in the sampling interval for its current stage. -/
theorem tuple_frequency_span {P : ℝ} (hP : 1 ≤ P) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5)
    (z : Fin (10-j) → ℕ) (hz : z∈Fintype.piFinset (paperTail P (j+1) (10-j))) :
    (tupleFrequency z:ℝ) ≤ 288*(rangeSize P j)^(4+1/8:ℝ) := by
  let Q := rangeSize P j
  let W := 288*Q^(4+1/8:ℝ)
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hq : 0 < Q := Real.rpow_pos_of_pos hp _
  dsimp only [tupleFrequency]
  push_cast
  have hsingle (i : Fin (10-j)) : (z i:ℝ)^5 ≤ 32*Q^(4+1/8:ℝ) := by
    let e := KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9)
    have hx : (z i:ℝ) ≤ 2*P^e := by
      have h := (mem_Ioc.mp (Fintype.mem_piFinset.mp hz i)).2
      exact (show (z i:ℝ) ≤ ((⌊2*P^e⌋₊:ℕ):ℝ) by exact_mod_cast h).trans
        (Nat.floor_le (by positivity))
    calc
      _ ≤ (2*P^e)^5 := pow_le_pow_left₀ (by positivity) hx _
      _ = 32*P^(e*5) := by rw [mul_pow,←Real.rpow_mul_natCast hp.le];norm_num
      _ ≤ 32*P^(KawadaQuinticIntegral.rangeExponent j*(4+1/8)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hP
        dsimp [e]
        linarith only [(tail_exponents hj hj' i).2]
      _ = _ := by rw [Real.rpow_mul hp.le];rfl
  calc
    _ ≤ ∑ _ : Fin (10-j), 32*Q^(4+1/8:ℝ) := sum_le_sum (fun i _ => hsingle i)
    _ = ((10-j:ℕ):ℝ)*32*Q^(4+1/8:ℝ) := by simp [mul_assoc]
    _ ≤ W := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hn : ((10-j:ℕ):ℝ) ≤ 9 := by exact_mod_cast (show 10-j ≤ 9 by omega)
      linarith

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter KawadaQuinticIntegral KawadaQuinticMoments
open QuinticVaughanShift
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def windowSum (X R : ℝ) (J : Finset ℕ) (F : ℝ→ℂ) :=
  ∑ q∈J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..outerRadius X q,
    max 0 (‖shortKernel X (outerSpan X) ((a:ℝ)/q+β)‖-R)*‖F ((a:ℝ)/q+β)‖^2

/-- Increasing the uniform subtraction decreases every integral of the excess. -/
theorem windowSum_mono {X R T : ℝ} (J : Finset ℕ) (F : ℝ→ℂ) (hF : Continuous F)
    (h : R ≤ T) : windowSum X T J F ≤ windowSum X R J F := by
  have hG : Continuous (shortKernel X (outerSpan X)) := by
    rw [show shortKernel X (outerSpan X)=_ from funext (kernel_polynomial X (outerSpan X))]
    exact continuous_genExpSum ..
  apply sum_le_sum
  intro q hq
  apply sum_le_sum
  intro a ha
  have hc (R : ℝ) : Continuous (fun β : ℝ => max 0 (‖shortKernel X (outerSpan X) ((a:ℝ)/q+β)‖-R)*
      ‖F ((a:ℝ)/q+β)‖^2) :=
    ((continuous_const.max (hG.norm.sub continuous_const)).mul (hF.norm.pow 2)).comp
      (continuous_const.add continuous_id)
  apply intervalIntegral.integral_mono_on (by dsimp [outerRadius];positivity)
    ((hc T).intervalIntegrable ..) ((hc R).intervalIntegrable ..)
  intro β hβ
  exact mul_le_mul_of_nonneg_right (max_le_max_left _ (sub_le_sub_left h _)) (sq_nonneg _)

theorem box_continuous {n : ℕ} (P : ℝ) (j : ℕ) : Continuous (box (paperTail P j n)) := by
  rw [←tuple_polynomial];exact continuous_genExpSum ..

theorem tailMean_nonneg (P : ℝ) (j n : ℕ) : 0 ≤ tailMean P j n :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanUpper
open Finset MeasureTheory QuarticOuterArcs
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

theorem integral_damping {B K : ℝ} (hB : 0 ≤ B) (hK : 0 < K) :
    (∫ β in (0:ℝ)..B, (1+K*β)⁻¹) = Real.log (1+K*B)/K := by
  have hp {β : ℝ} (hβ : β ∈ Set.uIcc 0 B) : 0 < 1+K*β := by
    rw [Set.uIcc_of_le hB] at hβ
    have := hβ.1
    positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := B) (f := fun β => Real.log (1+K*β)/K) (f' := fun β => (1+K*β)⁻¹)
    (fun β hβ => by
      have ha : HasDerivAt (fun y : ℝ => 1+K*y) K β := by
        simpa using (((hasDerivAt_id β).const_mul K).const_add 1)
      convert ((ha.log (hp hβ).ne').div_const K) using 1
      field_simp)
    (by
      apply ContinuousOn.intervalIntegrable
      have hg : Continuous (fun β : ℝ => 1+K*β) := continuous_const.add (continuous_const.mul continuous_id)
      exact hg.continuousOn.inv₀ (fun β hβ => (hp hβ).ne'))
  simpa using h

/-- The translated large sieve integrated against the first-order damping kernel.
The derivative parameter K and the upper endpoints are independent of the polynomial degree. -/
theorem sampled_damping {ι : Type*} (S : Finset ι) (φ : ι→ℕ) (N Q : ℕ)
    (hN : ∀ x∈S,φ x < N) (J : Finset ℕ) (hJ : J⊆Icc 1 Q) (B : ℕ→ℝ) {U K : ℝ}
    (hU : 0 ≤ U) (hK : 0 < K) (hB : ∀ q∈J,0 ≤ B q ∧ B q ≤ U) :
    let F := genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S
    (∑ q ∈ J, ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in (0:ℝ)..B q,
      (1+K*|β|)⁻¹*‖F ((a:ℝ)/q+β)‖^2) ≤
        (Real.log (1+K*U)/K)*((Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)) := by
  intro F
  let d (β : ℝ) := (1+K*|β|)⁻¹
  let Z (q a : ℕ) (β : ℝ) := ‖F ((a:ℝ)/q+β)‖^2
  let R (q : ℕ) := (range q).filter (fun a => a.Coprime q)
  let T := (Real.pi*N+(Q:ℝ)^2)*(∫ α in (0:ℝ)..1,‖F α‖^2)
  have hd : Continuous d := (continuous_const.add (continuous_const.mul continuous_abs)).inv₀
    fun b => (show 0 < 1+K*|b| by positivity).ne'
  have hd0 (b : ℝ) : 0 ≤ d b := by dsimp [d];positivity
  have hZ (q a : ℕ) : Continuous (Z q a) :=
    (((continuous_genExpSum ..).comp (continuous_const.add continuous_id)).norm.pow 2)
  have hI (q a : ℕ) : Continuous (fun β => d β*Z q a β) := hd.mul (hZ ..)
  have hwin (q : ℕ) (hq : q∈J) (a : ℕ) :
      (∫ β in (0:ℝ)..B q, d β*Z q a β) ≤ ∫ β in (0:ℝ)..U,d β*Z q a β := by
    have hb := hB q hq
    apply intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
    · exact Filter.Eventually.of_forall (fun β => mul_nonneg (hd0 _) (sq_nonneg _))
    · exact (hI q a).intervalIntegrable _ _
  have hsample (β : ℝ) : (∑ q ∈ J,∑ a ∈ R q,Z q a β) ≤ T := by
    apply le_trans _ (sampled_tuple_mean S φ N Q hN β)
    apply sum_le_sum_of_subset_of_nonneg hJ
    intro q _ _
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ q ∈ J,∑ a ∈ R q,∫ β in (0:ℝ)..U,d β*Z q a β :=
      sum_le_sum (fun q hq => sum_le_sum (fun a _ => hwin q hq a))
    _ = ∫ β in (0:ℝ)..U, ∑ q ∈ J,∑ a ∈ R q,d β*Z q a β := by
      rw [intervalIntegral.integral_finsetSum (fun q _ =>
        (continuous_finsetSum _ (fun a _ => hI q a)).intervalIntegrable _ _)]
      apply sum_congr rfl
      intro q _
      rw [intervalIntegral.integral_finsetSum (fun a _ => (hI q a).intervalIntegrable _ _)]
    _ ≤ ∫ β in (0:ℝ)..U,d β*T := by
      apply intervalIntegral.integral_mono_on hU
        ((continuous_finsetSum _ (fun q _ => continuous_finsetSum _ (fun a _ => hI q a))).intervalIntegrable _ _)
        ((hd.mul continuous_const).intervalIntegrable _ _)
      intro β _
      simp_rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hsample β) (hd0 β)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      apply Eq.trans _ (integral_damping hU hK)
      apply intervalIntegral.integral_congr
      intro β hβ
      rw [Set.uIcc_of_le hU] at hβ
      simp [d,abs_of_nonneg hβ.1]

/-- Once q reaches the square-root scale, quarter cancellation absorbs precisely
the X^(1/8) excess in the frequency range of the true inner box. -/
theorem upper_sample_power {X q A N Q : ℝ} (hX : 1 ≤ X) (hq : X^(1/2:ℝ) ≤ q)
    (hA : 0 ≤ A) (hN : N ≤ A*X^(4+1/8:ℝ)) (hQ₀ : 0 ≤ Q) (hQ : Q ≤ 2*X) :
    q^(-1/4:ℝ)*X^(-3:ℝ)*(Real.pi*N+Q^2) ≤ (Real.pi*A+4)*X := by
  have hp : 0 < X := zero_lt_one.trans_le hX
  have hq0 : 0 < q := (Real.rpow_pos_of_pos hp (1/2:ℝ)).trans_le hq
  have hqpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp (1/2:ℝ)) hq (by norm_num : (-1/4:ℝ) ≤ 0)
  rw [←Real.rpow_mul hp.le,show (1/2:ℝ)*(-1/4) = -1/8 by norm_num] at hqpow
  have hq₂ := pow_le_pow_left₀ hQ₀ hQ 2
  have hx₂ : X^2 ≤ X^(4+1/8:ℝ) := by
    rw [←Real.rpow_natCast X 2]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have htop : Real.pi*N+Q^2 ≤ (Real.pi*A+4)*X^(4+1/8:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hN Real.pi_pos.le,hq₂,hx₂]
  calc
    _ ≤ q^(-1/4:ℝ)*X^(-3:ℝ)*((Real.pi*A+4)*X^(4+1/8:ℝ)) :=
      mul_le_mul_of_nonneg_left htop (by positivity)
    _ ≤ X^(-1/8:ℝ)*X^(-3:ℝ)*((Real.pi*A+4)*X^(4+1/8:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqpow (by positivity)) (by positivity)
    _ = _ := by
      have he : (X^(-1/8:ℝ)*X^(-3:ℝ))*X^(4+1/8:ℝ)=X := by
        rw [←Real.rpow_add hp,←Real.rpow_add hp]
        norm_num
      linear_combination (Real.pi*A+4)*he

end KawadaWooley.QuinticVaughanUpper
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanUpper

/-- The logarithm from the damping integral is uniform in the actual shift height. -/
theorem outer_window_log {ε X H : ℝ} (he : 0 < ε) (hX : 2 ≤ X) (hH : 0 ≤ H)
    (hHX : H ≤ X) : Real.log (1+H*X^4) ≤ (6/ε)*X^ε := by
  have hp : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have h5 := one_le_pow₀ hx1 (n:=5)
  have h6 := mul_le_mul_of_nonneg_right hX (pow_nonneg hp.le 5)
  have ha : 1+H*X^4 ≤ X^6 := by nlinarith only [mul_le_mul_of_nonneg_right hHX (pow_nonneg hp.le 4),h5,h6]
  calc
    _ ≤ Real.log (X^6) := Real.log_le_log (by positivity) ha
    _ = 6*Real.log X := by rw [Real.log_pow];norm_num
    _ ≤ 6*(X^ε/ε) := by linarith only [Real.log_le_rpow_div hp.le he]
    _ = _ := by ring

/-- All powers in the upper sample, including the full frequency span, normalize
to a single outer length with a twice-epsilon margin. -/
theorem upper_window_cost {ε X H N Q m : ℝ} (he : 0 < ε) (hX : 2 ≤ X)
    (hH : 0 ≤ H) (hHX : H ≤ X) (hN : N ≤ 289*X^(4+1/8:ℝ)) (hN₀ : 0 ≤ N)
    (hQ : Q ≤ 2*X) (hQ₀ : 0 ≤ Q) (hm : 0 ≤ m) :
    (2*X)^ε*(X^(1/2:ℝ))^(-1/4:ℝ)*(Real.log (1+H*X^4)/X^3)*
      ((Real.pi*N+Q^2)*m) ≤ (2^ε*(6/ε)*(Real.pi*289+4))*X^(1+2*ε)*m := by
  have hx : 0 < X := by linarith
  have h1 : 1 ≤ X := by linarith
  have hg := upper_sample_power (A:=289) h1 (le_refl (X^(1/2:ℝ))) (by norm_num) hN hQ₀ hQ
  have hl := outer_window_log he hX hH hHX
  have hinv : X^(-3:ℝ)=(X^3)⁻¹ := by norm_num
  have heq : X^ε*X^ε*X=X^(1+2*ε) := by
    conv_lhs => arg 2;rw [←Real.rpow_one X]
    rw [←Real.rpow_add hx,←Real.rpow_add hx];congr 1;ring
  calc
    _ = 2^ε*X^ε*Real.log (1+H*X^4)*
        ((X^(1/2:ℝ))^(-1/4:ℝ)*X^(-3:ℝ)*(Real.pi*N+Q^2))*m := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le,hinv,div_eq_mul_inv];ring
    _ ≤ 2^ε*X^ε*((6/ε)*X^ε)*((Real.pi*289+4)*X)*m := by
      apply mul_le_mul_of_nonneg_right _ hm
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hg (by positivity) (by positivity)
    _ = _ := by rw [←heq];ring

/-- In the lower range the displacement integral contributes exactly X to the
minus three, before the diagonal comparison for the inner tuple. -/
theorem lower_window_cost {ε X H Q V m : ℝ} (he : 0 < ε) (hX : 2 ≤ X)
    (hH : 0 < H) (hHX : H ≤ X) (hQ₀ : 0 ≤ Q) (hQ : Q ≤ X)
    (hm : 0 ≤ m) (hV : V^2/X^3 ≤ 512*X*m) :
    (2*X)^ε*(X*H)*(Real.log (1+H*X^4)/(H*X^4))*Q^(6*ε)*V^2 ≤
      (2^ε*(6/ε)*512)*X^(1+8*ε)*m := by
  have hx : 0 < X := by linarith
  have hl := outer_window_log he hX hH.le hHX
  have hqpow := Real.rpow_le_rpow hQ₀ hQ (by positivity : 0 ≤ 6*ε)
  have heq : X^ε*X^ε*X^(6*ε)*X=X^(1+8*ε) := by
    conv_lhs => arg 2;rw [←Real.rpow_one X]
    rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx];congr 1;ring
  calc
    _ = 2^ε*X^ε*Real.log (1+H*X^4)*Q^(6*ε)*(V^2/X^3) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le]
      field_simp <;> ring
    _ ≤ 2^ε*X^ε*((6/ε)*X^ε)*X^(6*ε)*(512*X*m) := by
      apply mul_le_mul _ hV (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hqpow (by positivity) (by positivity)
    _ = _ := by rw [←heq];ring

end KawadaWooley.QuinticVaughanUpper
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset QuinticWeight
open scoped Classical

/-- A short finite moment just below the absolute summability threshold.
Splitting at Q^(-1/2) avoids using a pointwise lower bound on the quintic weight. -/
theorem lower_second_weight :
    ∃ C : ℝ,0<C ∧ ∀ Q : ℕ,0<Q → (∑ q ∈ range Q,(w5 q)^2)≤C*(Q:ℝ)^(1/8:ℝ) := by
  have hs := weight_moment_summable (η := 0) (ξ := 9/4) (by norm_num) (by norm_num) (by norm_num)
  let D := ∑' q,weightMoment 0 (9/4) q
  have hD : 0≤D := tsum_nonneg (fun q => by dsimp [weightMoment];positivity [w5_nonneg q])
  refine ⟨1+D,by positivity,?_⟩
  intro Q hQ
  have hp : 0<(Q:ℝ) := Nat.cast_pos.mpr hQ
  have hp1 : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have hm (w : ℝ) (hw : 0≤w) : w^2≤(Q:ℝ)⁻¹+(Q:ℝ)^(1/8:ℝ)*w^(9/4:ℝ) := by
    by_cases hl : w≤(Q:ℝ)^(-(1/2):ℝ)
    · have hh := pow_le_pow_left₀ hw hl 2
      rw [←Real.rpow_mul_natCast hp.le,show (-(1/2):ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · have hh := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) (le_of_lt (lt_of_not_ge hl)) (by norm_num : (0:ℝ)≤1/4)
      rw [←Real.rpow_mul hp.le] at hh
      have he : 1≤(Q:ℝ)^(1/8:ℝ)*w^(1/4:ℝ) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0≤(Q:ℝ)^(1/8:ℝ)))
        rw [←Real.rpow_add hp]
        norm_num
      have hw' : 0<w := lt_trans (Real.rpow_pos_of_pos hp _) (lt_of_not_ge hl)
      have hprod := mul_le_mul_of_nonneg_right he (sq_nonneg w)
      rw [one_mul] at hprod
      have hcombine : w^(1/4:ℝ)*w^2=w^(9/4:ℝ) := by
        rw [←Real.rpow_natCast w 2,←Real.rpow_add hw']
        congr 1
        norm_num
      apply hprod.trans
      rw [mul_assoc,hcombine]
      exact le_add_of_nonneg_left (by positivity)
  have hsum : (∑ q ∈ range Q, (w5 q)^(9/4:ℝ))≤D := by
    simpa [weightMoment,D] using hs.sum_le_tsum (range Q) (fun q _ => by dsimp [weightMoment];positivity [w5_nonneg q])
  have hQpow := Real.one_le_rpow hp1 (by norm_num : (0:ℝ)≤1/8)
  calc
    _ ≤ ∑ q ∈ range Q, ((Q:ℝ)⁻¹+(Q:ℝ)^(1/8:ℝ)*(w5 q)^(9/4:ℝ)) :=
      sum_le_sum (fun q _ => hm _ (w5_nonneg q))
    _ = 1+(Q:ℝ)^(1/8:ℝ)*(∑ q ∈ range Q,(w5 q)^(9/4:ℝ)) := by
      rw [sum_add_distrib,←mul_sum]
      simp [hp.ne']
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left hsum (by positivity : 0≤(Q:ℝ)^(1/8:ℝ))
      linarith

/-- All three choices of the first missing factor, and all two-factor choices,
are covered because the smallest available exponents occur at the last positions.
The widened denominator exponent 21/40 leaves a strict margin. -/
theorem three_error_margins {j : ℕ} (hj : 1≤j) (hj' : j≤5) :
    let e := KawadaQuinticIntegral.rangeExponent
    (21/40:ℝ)*(17/8) * e j < 2*e (j+3) ∧
      (21/40:ℝ)*(37/8) * e j < 2*(e (j+2)+e (j+3)) ∧
      (21/40:ℝ)*(59/8) * e j < 2*(e (j+1)+e (j+2)+e (j+3)) ∧
      e (j+3)≤e (j+2) ∧ e (j+2)≤e (j+1) := by
  interval_cases j <;> norm_num [KawadaQuinticIntegral.rangeExponent]

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset QuinticWeight
open scoped Classical

/-- Expansion of the three completed factors on a small-denominator arc, with each
error retaining its own dyadic length. -/
theorem three_caps {w a b c : ℝ} (hw : 0≤w) (ha : 0≤a) (hab : a≤b) (hbc : b≤c) :
    (w+a)^2*(w+b)^2*(w+c)^2 ≤
      8*(w^6+3*w^4*c^2+3*w^2*(b*c)^2+(a*b*c)^2) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hf (x : ℝ) : (w+x)^2≤2*(w^2+x^2) := by nlinarith only [sq_nonneg (w-x)]
  have haa := pow_le_pow_left₀ ha (hab.trans hbc) 2
  have hbb := pow_le_pow_left₀ hb hbc 2
  have hab' := pow_le_pow_left₀ ha hab 2
  have hmul := mul_le_mul (mul_le_mul (hf a) (hf b) (sq_nonneg _) (by positivity))
    (hf c) (sq_nonneg _) (by positivity)
  apply hmul.trans
  have h₁ := mul_le_mul_of_nonneg_left haa (pow_nonneg hw 4)
  have h₂ := mul_le_mul_of_nonneg_left hbb (pow_nonneg hw 4)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haa (sq_nonneg b)) (sq_nonneg w)
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab' (sq_nonneg c)) (sq_nonneg w)
  nlinarith only [h₁,h₂,h₃,h₄]

private theorem positive_moment {η ξ : ℝ} (q : ℕ) : 0≤weightMoment η ξ q :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (Real.rpow_nonneg (w5_nonneg q) _)

/-- The four weights produced by the three-factor expansion. The one-error term
retains the summable q^(1/2)w₅(q)^4, ensuring that the outer range begins after
the large-sieve threshold. -/
theorem lower_weight_costs :
    ∃ C : ℝ,0<C ∧ ∀ Q : ℕ,0<Q →
      (∑ q ∈ range Q,(q:ℝ)^(3/4:ℝ)*(w5 q)^6)≤C ∧
      (∑ q ∈ range Q,(q:ℝ)^(21/8:ℝ)*(w5 q)^4)≤C*(Q:ℝ)^(17/8:ℝ) ∧
      (∑ q ∈ range Q,(q:ℝ)^(9/2:ℝ)*(w5 q)^2)≤C*(Q:ℝ)^(37/8:ℝ) ∧
      (∑ q ∈ range Q,(q:ℝ)^(51/8:ℝ))≤C*(Q:ℝ)^(59/8:ℝ) := by
  have h₀ := weight_moment_summable (η := 3/4) (ξ := 6) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := weight_moment_summable (η := 1/2) (ξ := 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hd⟩ := lower_second_weight
  let F := ∑' q,weightMoment (3/4) 6 q
  let G := ∑' q,weightMoment (1/2) 4 q
  have hF : 0≤F := tsum_nonneg fun _ => positive_moment _
  have hG : 0≤G := tsum_nonneg fun _ => positive_moment _
  let C := 1+F+G+D
  have hC : 0<C := by dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro Q hQ
  have hp : 0<(Q:ℝ) := Nat.cast_pos.mpr hQ
  have hpow (e : ℝ) (he : 0≤e) (q : ℕ) (hq : q∈range Q) : (q:ℝ)^e≤(Q:ℝ)^e :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_range.mp hq).le) he
  refine ⟨?_,?_,?_,?_⟩
  · have h := h₀.sum_le_tsum (range Q) (fun q _ => positive_moment q)
    exact (show _≤F by simpa [F,weightMoment] using h).trans (by dsimp [C];linarith)
  · have hs (q : ℕ) (hq : q∈range Q) : (q:ℝ)^(21/8:ℝ)*(w5 q)^4 ≤
        (Q:ℝ)^(17/8:ℝ)*weightMoment (1/2) 4 q := by
      have he : (q:ℝ)^(21/8:ℝ)=(q:ℝ)^(17/8:ℝ)*(q:ℝ)^(1/2:ℝ) := by
        by_cases hz : q=0
        · simp [hz,Real.zero_rpow (by norm_num : (21/8:ℝ)≠0),Real.zero_rpow (by norm_num : (17/8:ℝ)≠0)]
        rw [←Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))]
        congr 1
        norm_num
      rw [he,mul_assoc]
      apply mul_le_mul (hpow _ (by norm_num) _ hq) _ (by positivity [w5_nonneg q]) (by positivity)
      simp [weightMoment]
    apply (sum_le_sum hs).trans
    rw [←mul_sum,mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (h₁.sum_le_tsum (range Q) (fun q _ => positive_moment q)).trans (by change G≤C;dsimp [C];linarith)
  · calc
      _ ≤ ∑ q ∈ range Q,(Q:ℝ)^(9/2:ℝ)*(w5 q)^2 := sum_le_sum (fun q hq =>
        mul_le_mul_of_nonneg_right (hpow _ (by norm_num) q hq) (sq_nonneg _))
      _ ≤ (Q:ℝ)^(9/2:ℝ)*(D*(Q:ℝ)^(1/8:ℝ)) := by
        rw [←mul_sum];exact mul_le_mul_of_nonneg_left (hd Q hQ) (by positivity)
      _ = D*(Q:ℝ)^(37/8:ℝ) := by
        rw [show (37/8:ℝ)=9/2+1/8 by norm_num,Real.rpow_add hp];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (by positivity)
  · calc
      _ ≤ ∑ _q ∈ range Q,(Q:ℝ)^(51/8:ℝ) := sum_le_sum (fun q hq => hpow _ (by norm_num) q hq)
      _ = (Q:ℝ)^(59/8:ℝ) := by
        simp only [sum_const,card_range,nsmul_eq_mul]
        conv_lhs => arg 1;rw [←Real.rpow_one (Q:ℝ)]
        rw [←Real.rpow_add hp];congr 1;norm_num
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by dsimp [C];linarith)

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset QuinticWeight
open scoped Classical

private theorem combined_power (q k : ℕ) {r : ℝ} (hr : 0<r) (he : 3/4+(15/16:ℝ)*k=r) :
    (q:ℝ)^(3/4:ℝ)*((q:ℝ)^(15/16:ℝ))^k=(q:ℝ)^r := by
  by_cases hz : q=0
  · simp [hz,Real.zero_rpow hr.ne',Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)]
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg q),←Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)),he]

/-- Summing the normalized three-block amplitude against the q^(3/4) factor.
The hypotheses match the numerical margins for every outer stage. -/
theorem three_block_budget :
    ∃ K : ℝ,0<K ∧ ∀ (Q : ℕ) (a b c : ℝ),0<Q → 0≤a → a≤b → b≤c →
      (Q:ℝ)^(17/8:ℝ)*c^2≤1 →
      (Q:ℝ)^(37/8:ℝ)*(b*c)^2≤1 →
      (Q:ℝ)^(59/8:ℝ)*(a*b*c)^2≤1 →
      (∑ q ∈ range Q,let t := (q:ℝ)^(15/16:ℝ)
        (q:ℝ)^(3/4:ℝ)*(w5 q+t*a)^2*(w5 q+t*b)^2*(w5 q+t*c)^2)≤K := by
  obtain ⟨K,hK,hs⟩ := lower_weight_costs
  refine ⟨64*K,by positivity,?_⟩
  intro Q a b c hQ ha hab hbc h₁ h₂ h₃
  obtain ⟨hf₀,hf₁,hf₂,hf₃⟩ := hs Q hQ
  let f₀ (q : ℕ) := (q:ℝ)^(3/4:ℝ)*(w5 q)^6
  let f₁ (q : ℕ) := (q:ℝ)^(21/8:ℝ)*(w5 q)^4
  let f₂ (q : ℕ) := (q:ℝ)^(9/2:ℝ)*(w5 q)^2
  let f₃ (q : ℕ) := (q:ℝ)^(51/8:ℝ)
  have hs' (q : ℕ) :
      let t := (q:ℝ)^(15/16:ℝ)
      (q:ℝ)^(3/4:ℝ)*(w5 q+t*a)^2*(w5 q+t*b)^2*(w5 q+t*c)^2 ≤
        8*(f₀ q+(3*c^2)*f₁ q+(3*(b*c)^2)*f₂ q+(a*b*c)^2*f₃ q) := by
    intro t
    have ht : 0≤t := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have hh := mul_le_mul_of_nonneg_left (three_caps (w5_nonneg q) (mul_nonneg ht ha)
      (mul_le_mul_of_nonneg_left hab ht) (mul_le_mul_of_nonneg_left hbc ht))
      (Real.rpow_nonneg (Nat.cast_nonneg q) (3/4:ℝ))
    have he₂ := combined_power q 2 (r := 21/8) (by norm_num) (by norm_num)
    have he₄ := combined_power q 4 (r := 9/2) (by norm_num) (by norm_num)
    have he₆ := combined_power q 6 (r := 51/8) (by norm_num) (by norm_num)
    dsimp only [t,f₀,f₁,f₂,f₃] at hh ⊢
    rw [←he₂,←he₄,←he₆]
    linear_combination hh
  have hb₁ : 3*c^2*(∑ q ∈ range Q,f₁ q) ≤ 3*K := by
    have h := mul_le_mul_of_nonneg_left hf₁ (show 0≤3*c^2 by positivity)
    nlinarith only [h,mul_le_mul_of_nonneg_left h₁ hK.le]
  have hb₂ : 3*(b*c)^2*(∑ q ∈ range Q,f₂ q) ≤ 3*K := by
    have h := mul_le_mul_of_nonneg_left hf₂ (show 0≤3*(b*c)^2 by positivity)
    nlinarith only [h,mul_le_mul_of_nonneg_left h₂ hK.le]
  have hb₃ : (a*b*c)^2*(∑ q ∈ range Q,f₃ q)≤K := by
    have h := mul_le_mul_of_nonneg_left hf₃ (sq_nonneg (a*b*c))
    nlinarith only [h,mul_le_mul_of_nonneg_left h₃ hK.le]
  apply (sum_le_sum (fun q _ => hs' q)).trans
  rw [←mul_sum]
  simp only [sum_add_distrib,←mul_sum]
  change (∑ q ∈ range Q,f₀ q)≤K at hf₀
  linarith only [hf₀,hb₁,hb₂,hb₃]

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset Filter QuinticWeight QuarticRanges KawadaQuinticMoments
open scoped Classical

/-- A completed integer fifth-power block at any active lower-band sample. The local
error is normalized by the real dyadic length and has exponent 15/16. -/
theorem lower_block_cap {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {q Q : ℕ} [NeZero q] (a : ℕ) (Y β : ℝ),q ≤ Q → a.Coprime q → 1 ≤ Y →
      |β| *Y^4*q ≤ 1/160 → ‖fifth (dyadic Y) ((a:ℝ)/q+β)‖ ≤
        C*(Q:ℝ)^ε*Y*(w5 q+(q:ℝ)^(15/16:ℝ)*Y⁻¹) := by
  obtain ⟨D,hD,h⟩ := QuinticMonomial.major_estimate hε
  refine ⟨20+D,by positivity,?_⟩
  intro q Q _ a Y β hqQ ha hY hβ
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hQr : 1 ≤ (Q:ℝ) := by exact_mod_cast (NeZero.pos q).trans_le hqQ
  have he := h a ⌊Y⌋₊ (QuarticFirstRepeated.L Y) Y β ha hy (Nat.lt_floor_add_one _).le
    (by rw [QuarticFirstRepeated.ends hy.le];exact Nat.floor_le (by positivity)) hβ
  rw [←QuinticAugmented.eq_sum hy.le] at he
  have hden : 20*w5 q*Y/(1+|β| *Y^5) ≤ 20*w5 q*Y :=
    div_le_self (mul_nonneg (mul_nonneg (by norm_num) (w5_nonneg q)) hy.le) (le_add_of_nonneg_right (by positivity))
  have hpow : (q:ℝ)^(15/16+ε) ≤ (q:ℝ)^(15/16:ℝ)*(Q:ℝ)^ε := by
    rw [Real.rpow_add hqr];gcongr
  have hQ₁ := Real.one_le_rpow hQr hε.le
  have hw := mul_nonneg (w5_nonneg q) hy.le
  have hQw := le_mul_of_one_le_left hw hQ₁
  have ht : 0 ≤ (q:ℝ)^(15/16:ℝ)*(Q:ℝ)^ε := by positivity
  have hcan : Y*Y⁻¹=1 := mul_inv_cancel₀ hy.ne'
  calc
    _ ≤ 20*w5 q*Y+D*(q:ℝ)^(15/16+ε) := he.trans (add_le_add_left hden _)
    _ ≤ 20*((Q:ℝ)^ε*(w5 q*Y))+D*((q:ℝ)^(15/16:ℝ)*(Q:ℝ)^ε) := by
      linarith only [mul_le_mul_of_nonneg_left hpow hD.le,hQw]
    _ ≤ (20+D)*(Q:ℝ)^ε*(Y*w5 q+(q:ℝ)^(15/16:ℝ)) := by
      have hcost : 0 ≤ D*((Q:ℝ)^ε*(w5 q*Y)) :=
        mul_nonneg hD.le (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Q) ε) hw)
      linarith only [hcost,ht]
    _ = _ := by
      field_simp [hy.ne'] <;> ring

set_option maxHeartbeats 1000000 in
/-- On the part of a lower arc where the uniform kernel subtraction has not yet
removed the central term, every leading block meets the derivative hypothesis. -/
theorem active_local_width :
    ∀ᶠ X : ℝ in atTop,∀ {q : ℕ},0 < q → (q:ℝ) ≤ X^(21/40:ℝ) →
      ∀ {Y β : ℝ},0 ≤ Y → Y ≤ X^(33/40:ℝ) → |β| ≤ X^(-4:ℝ)*(q:ℝ)^(-1/4:ℝ) →
        |β| *Y^4*q ≤ 1/160 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop 160] with X hX hlarge
  intro q hq hqX Y β hY hYX hβ
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hq34 := Real.rpow_le_rpow hqr.le hqX (by norm_num : (0:ℝ) ≤ 3/4)
  have hy4 := pow_le_pow_left₀ hY hYX 4
  have hqeq : (q:ℝ)^(-1/4:ℝ)*q=(q:ℝ)^(3/4:ℝ) := by
    conv_lhs => arg 2;rw [←Real.rpow_one (q:ℝ)]
    rw [←Real.rpow_add hqr];congr 1;norm_num
  have hsmall : X^(-1/4:ℝ) ≤ 1/160 := by
    rw [show (-1/4:ℝ)=-(1/4) by norm_num,Real.rpow_neg hx.le]
    change (160:ℝ) ≤ X^(1/4:ℝ) at hlarge
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<160) hlarge)
  calc
    _ ≤ (X^(-4:ℝ)*(q:ℝ)^(-1/4:ℝ))*(X^(33/40:ℝ))^4*q :=
      mul_le_mul_of_nonneg_right (mul_le_mul hβ hy4 (pow_nonneg hY 4) (by positivity)) hqr.le
    _ = (X^(-4:ℝ)*(X^(33/40:ℝ))^4)*(q:ℝ)^(3/4:ℝ) := by rw [←hqeq];ring
    _ ≤ (X^(-4:ℝ)*(X^(33/40:ℝ))^4)*(X^(21/40:ℝ))^(3/4:ℝ) :=
      mul_le_mul_of_nonneg_left hq34 (by positivity)
    _ ≤ X^(-1/4:ℝ) := by
      rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul hx.le,←Real.rpow_add hx,←Real.rpow_add hx]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    _ ≤ _ := hsmall

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset Filter QuarticRanges QuinticWeight KawadaQuinticMoments
open scoped Classical

def threeBox {r : ℕ} (Y₁ Y₂ Y₃ : ℝ) (Z : Fin r→ℝ) (x : ℝ) :=
  fifth (dyadic Y₁) x*fifth (dyadic Y₂) x*fifth (dyadic Y₃) x*box (fun i => dyadic (Z i)) x

theorem box_trivial {r : ℕ} (Z : Fin r→ℝ) (hZ : ∀ i,1 ≤ Z i) (x : ℝ) :
    ‖box (fun i => dyadic (Z i)) x‖ ≤ (2:ℝ)^r*∏ i,Z i := by
  unfold KawadaQuinticMoments.box
  rw [norm_prod]
  calc
    _ ≤ ∏ i,2*Z i := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      (QuinticAugmented.block_norm (Z i) x).trans (dyadic_card_bounds (hZ i)).2)
    _ = _ := by simp [prod_mul_distrib]

/-- All lower-band integer box estimates apply simultaneously to the three leading
variables while the remaining variables retain their true product of lengths. -/
theorem three_block_tail_cap {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {r q Q : ℕ} [NeZero q] (a : ℕ) (Y₁ Y₂ Y₃ β : ℝ) (Z : Fin r→ℝ),
      q ≤ Q → a.Coprime q → 1 ≤ Y₃ → Y₃ ≤ Y₂ → Y₂ ≤ Y₁ → (∀ i,1 ≤ Z i) →
      |β| *Y₁^4*q ≤ 1/160 →
      let t := (q:ℝ)^(15/16:ℝ)
      ‖threeBox Y₁ Y₂ Y₃ Z ((a:ℝ)/q+β)‖ ≤
        C*(Q:ℝ)^(3*ε)*(2:ℝ)^r*(Y₁*Y₂*Y₃*∏ i,Z i)*
          (w5 q+t*Y₁⁻¹)*(w5 q+t*Y₂⁻¹)*(w5 q+t*Y₃⁻¹) := by
  obtain ⟨C,hC,hf⟩ := lower_block_cap hε
  refine ⟨C^3,by positivity,?_⟩
  intro r q Q _ a Y₁ Y₂ Y₃ β Z hQ ha hY₃ h₃₂ h₂₁ hZ hβ t
  have hY₂ := hY₃.trans h₃₂
  have hY₁ := hY₂.trans h₂₁
  have hy₁ := zero_lt_one.trans_le hY₁
  have hy₂ := zero_lt_one.trans_le hY₂
  have hy₃ := zero_lt_one.trans_le hY₃
  have hb {Y : ℝ} (hy : 0 ≤ Y) (hY : Y ≤ Y₁) : |β| *Y^4*q ≤ 1/160 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hY _) (abs_nonneg _))
      (Nat.cast_nonneg _)).trans hβ
  let x := (a:ℝ)/q+β
  have h1 := hf a Y₁ β hQ ha hY₁ hβ
  have h2 := hf a Y₂ β hQ ha hY₂ (hb hy₂.le h₂₁)
  have h3 := hf a Y₃ β hQ ha hY₃ (hb hy₃.le (h₃₂.trans h₂₁))
  have hW := w5_nonneg q
  dsimp [threeBox]
  simp only [norm_mul]
  have h := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
    (norm_nonneg _) (by positivity)) (box_trivial Z hZ x) (norm_nonneg _) (by positivity)
  apply h.trans_eq
  rw [show (Q:ℝ)^(3*ε)=((Q:ℝ)^ε)^3 by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)];congr 1;ring]
  dsimp [t]
  ring

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset MeasureTheory QuinticVaughanUpper
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- Integrate a denominator-dependent cap on the positive rational windows. Counting
the reduced numerators converts q^(-1/4) to the q^(3/4) in the three-block budget. -/
theorem lower_windows (Q : ℕ) (J : Finset ℕ) (B c : ℕ→ℝ) (F : ℝ→ℝ) (hF : Continuous F)
    {A K U : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (hU : 0 ≤ U) (hJ : J⊆Ico 1 Q)
    (hB : ∀ q∈J,0 ≤ B q ∧ B q ≤ U)
    (hpt : ∀ q∈J,∀ a∈coprimeResidues q,∀ β∈Set.Icc 0 (B q),
      F ((a:ℝ)/q+β) ≤ A*(q:ℝ)^(-1/4:ℝ)*(c q)^2*(1+K*β)⁻¹) :
    (∑ q∈J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..B q,F ((a:ℝ)/q+β)) ≤
      A*(Real.log (1+K*U)/K)*(∑ q∈range Q,(q:ℝ)^(3/4:ℝ)*(c q)^2) := by
  let L := Real.log (1+K*U)/K
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hK.le hU))) hK.le
  let T (q : ℕ) := A*(q:ℝ)^(-1/4:ℝ)*(c q)^2
  have hT (q : ℕ) : 0 ≤ T q := by dsimp [T];positivity
  have hi (q : ℕ) (hq : q∈J) (a : ℕ) (ha : a∈coprimeResidues q) :
      (∫ β in (0:ℝ)..B q,F ((a:ℝ)/q+β)) ≤ T q*L := by
    obtain ⟨hb,hbu⟩ := hB q hq
    have hd : ContinuousOn (fun β : ℝ => (1+K*β)⁻¹) (Set.uIcc 0 (B q)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀ (fun β hβ => by
        rw [Set.uIcc_of_le hb] at hβ
        change 1+K*β ≠ 0
        exact (zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hK.le hβ.1))).ne'))
    calc
      _ ≤ ∫ β in (0:ℝ)..B q,T q*(1+K*β)⁻¹ :=
        intervalIntegral.integral_mono_on hb ((hF.comp (continuous_const.add continuous_id)).intervalIntegrable ..)
          ((continuousOn_const.mul hd).intervalIntegrable) (hpt q hq a ha)
      _ = T q*(Real.log (1+K*B q)/K) := by rw [intervalIntegral.integral_const_mul,integral_damping hb hK]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hT q)
        apply div_le_div_of_nonneg_right _ hK.le
        exact Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left hbu hK.le) _)
  have hqsum (q : ℕ) (hq : q∈J) :
      (∑ a∈coprimeResidues q,∫ β in (0:ℝ)..B q,F ((a:ℝ)/q+β)) ≤ A*L*((q:ℝ)^(3/4:ℝ)*(c q)^2) := by
    apply (sum_le_sum (hi q hq)).trans
    simp only [sum_const,nsmul_eq_mul]
    have hc : (coprimeResidues q).card ≤ q := (card_filter_le ..).trans (card_range q).le
    have hqpos : 0 < (q:ℝ) := by exact_mod_cast (mem_Ico.mp (hJ hq)).1
    have he : (q:ℝ)*(q:ℝ)^(-1/4:ℝ)=(q:ℝ)^(3/4:ℝ) := by
      conv_lhs => arg 1;rw [←Real.rpow_one (q:ℝ)]
      rw [←Real.rpow_add hqpos];congr 1;norm_num
    apply (mul_le_mul_of_nonneg_right (show ((coprimeResidues q).card:ℝ) ≤ q by exact_mod_cast hc)
      (mul_nonneg (hT q) hL)).trans_eq
    dsimp [T];linear_combination (A*L*(c q)^2)*he
  apply (sum_le_sum hqsum).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hL)
  apply sum_le_sum_of_subset_of_nonneg (fun q hq => mem_range.mpr (mem_Ico.mp (hJ hq)).2)
  intro q _ _
  positivity

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset MeasureTheory QuinticWeight KawadaQuinticMoments QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- The true three leading integer blocks summed over the lower denominator band.
The support condition expresses exactly the displacement truncation for the
quintic kernel, independently of the remaining inner frequencies. -/
theorem lower_three_windows {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {r Q : ℕ} (J : Finset ℕ) (B : ℕ→ℝ) (E : ℝ→ℝ) (A K U : ℝ)
      (Y₁ Y₂ Y₃ : ℝ) (Z : Fin r→ℝ),0 < Q → 0 ≤ A → 0 < K → 0 ≤ U → Continuous E →
      1 ≤ Y₃ → Y₃ ≤ Y₂ → Y₂ ≤ Y₁ → (∀ i,1 ≤ Z i) → J⊆Ico 1 Q →
      (∀ q∈J,0 ≤ B q ∧ B q ≤ U) →
      (Q:ℝ)^(17/8:ℝ)*(Y₃)⁻¹^2 ≤ 1 →
      (Q:ℝ)^(37/8:ℝ)*(Y₂⁻¹*Y₃⁻¹)^2 ≤ 1 →
      (Q:ℝ)^(59/8:ℝ)*(Y₁⁻¹*Y₂⁻¹*Y₃⁻¹)^2 ≤ 1 →
      (∀ q∈J,∀ a∈coprimeResidues q,∀ β∈Set.Icc 0 (B q),
        E ((a:ℝ)/q+β) ≤ A*(q:ℝ)^(-1/4:ℝ)*(1+K*β)⁻¹ ∧
        (E ((a:ℝ)/q+β)=0 ∨ |β| *Y₁^4*q ≤ 1/160)) →
      let V := (2:ℝ)^r*(Y₁*Y₂*Y₃*∏ i,Z i)
      (∑ q∈J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..B q,
        E ((a:ℝ)/q+β)*‖threeBox Y₁ Y₂ Y₃ Z ((a:ℝ)/q+β)‖^2) ≤
          C*A*(Real.log (1+K*U)/K)*(Q:ℝ)^(6*ε)*V^2 := by
  obtain ⟨C,hC,hcap⟩ := three_block_tail_cap hε
  obtain ⟨D,hD,hbud⟩ := three_block_budget
  refine ⟨D*C^2,by positivity,?_⟩
  intro r Q J B E A K U Y₁ Y₂ Y₃ Z hQ hA hK hU hE hY₃ h₃₂ h₂₁ hZ hJ hB h₁ h₂ h₃ hpt V
  let f := threeBox Y₁ Y₂ Y₃ Z
  let t (q : ℕ) := (q:ℝ)^(15/16:ℝ)
  let c (q : ℕ) := (w5 q+t q*Y₁⁻¹)*(w5 q+t q*Y₂⁻¹)*(w5 q+t q*Y₃⁻¹)
  let d := C*(Q:ℝ)^(3*ε)*V
  have hy₃ := zero_lt_one.trans_le hY₃
  have hy₂ := hy₃.trans_le h₃₂
  have hy₁ := hy₂.trans_le h₂₁
  have hV : 0 ≤ V := by
    have hprod : 0 ≤ ∏ i,Z i := prod_nonneg (fun i _ => zero_le_one.trans (hZ i))
    dsimp [V];positivity
  have hd : 0 ≤ d := by dsimp [d];positivity
  have hc (q : ℕ) : 0 ≤ c q := by dsimp [c,t];positivity [w5_nonneg q]
  have hf : Continuous f :=
    (((continuous_genExpSum ..).mul (continuous_genExpSum ..)).mul (continuous_genExpSum ..)).mul
      (continuous_finsetProd _ (fun i _ => continuous_genExpSum ..))
  have h := lower_windows Q J B c (fun x => E x*‖f x‖^2) (hE.mul (hf.norm.pow 2))
    (A := A*d^2) (mul_nonneg hA (sq_nonneg _)) hK hU hJ hB (by
      intro q hq a ha β hβ
      have hqmem := mem_Ico.mp (hJ hq)
      let _ : NeZero q := ⟨by omega⟩
      have hden : 0 < 1+K*β := by have := hβ.1;positivity
      obtain ⟨he,hlocal⟩ := hpt q hq a ha β hβ
      rcases hlocal with hz|hlocal
      · rw [hz,zero_mul]
        positivity
      have he' := hcap a Y₁ Y₂ Y₃ β Z hqmem.2.le (mem_filter.mp ha).2 hY₃ h₃₂ h₂₁ hZ hlocal
      have hnorm : ‖f ((a:ℝ)/q+β)‖ ≤ d*c q := by
        apply he'.trans_eq
        dsimp [d,V,c,t];ring
      apply (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (by positivity)).trans_eq
      ring)
  have hsum : (∑ q∈range Q,(q:ℝ)^(3/4:ℝ)*(c q)^2) ≤ D := by
    have hh := hbud Q Y₁⁻¹ Y₂⁻¹ Y₃⁻¹ hQ (inv_nonneg.mpr hy₁.le)
      ((inv_le_inv₀ hy₁ hy₂).mpr h₂₁) ((inv_le_inv₀ hy₂ hy₃).mpr h₃₂) h₁ h₂ h₃
    convert hh using 1
    apply sum_congr rfl
    intro q _
    dsimp [c,t]
    ring
  have hl : 0 ≤ Real.log (1+K*U)/K := div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hK.le hU))) hK.le
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A*d^2*(Real.log (1+K*U)/K))).trans_eq
  dsimp [d]
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg Q),show 3*ε*(2:ℕ)=6*ε by push_cast;ring]
  ring

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter QuarticRanges KawadaQuinticIntegral KawadaQuinticMoments
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

theorem box_diagonal {n : ℕ} (A : Fin n→Finset ℕ) :
    (∏ i,((A i).card:ℝ)) ≤ moment (box A) := by
  let S := Fintype.piFinset A
  let φ (z : Fin n→ℕ) := ∑ i,(z i)^5
  let B := S.image φ
  have hphase (x : ℝ) : box A x=genExpSum (fun _ => 1) (fun z => (φ z:ℤ)) S x := by
    simpa only [φ,S,Nat.cast_sum,Nat.cast_pow] using box_fifth_phase A x
  have hcard : (S.card:ℝ)=∑ a ∈ B,((S.filter (fun z => φ z=a)).card:ℝ) := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo φ S B from fun z hz => mem_image_of_mem _ hz),Nat.cast_sum]
  have hS : (∏ i,((A i).card:ℝ))=(S.card:ℝ) := by simp [S,Fintype.card_piFinset]
  rw [hS,hcard,moment]
  simp_rw [hphase]
  rw [QuarticDavenport.fiber_moment _ _ B (fun z hz => mem_image_of_mem _ hz)]
  apply sum_le_sum
  intro a _
  let k := (S.filter fun z => φ z=a).card
  change (k:ℝ) ≤ (k:ℝ)^2
  exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) k)

def tailVolume (P : ℝ) (j : ℕ) := ∏ i : Fin (10-j),rangeSize P (min (j+1+i.val) 9)

/-- The five outer tails all fit within relative exponent four. This converts the
small-denominator P^(-3) volume-squared estimate into the actual inner moment. -/
theorem outer_diagonal_budget {P : ℝ} (hp : 1 ≤ P) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) :
    (tailVolume P j)^2/(rangeSize P j)^3 ≤ 512*rangeSize P j*tailMean P (j+1) (10-j) := by
  let e := KawadaQuinticIntegral.rangeExponent
  let Y (i : Fin (10-j)) := rangeSize P (min (j+1+i.val) 9)
  let T := tailVolume P j
  let X := rangeSize P j
  let A := paperTail P (j+1) (10-j)
  have hP : 0 < P := zero_lt_one.trans_le hp
  have hx : 0 < X := Real.rpow_pos_of_pos hP _
  have hy (i : Fin (10-j)) : 1 ≤ Y i := Real.one_le_rpow hp (by
    dsimp [Y,rangeSize,e,KawadaQuinticIntegral.rangeExponent]
    split_ifs <;> positivity)
  have hn : 10-j ≤ 9 := by omega
  have hsum : (∑ i : Fin (10-j),e (min (j+1+i.val) 9)) ≤ 4*e j := by
    interval_cases j <;> norm_num [e,KawadaQuinticIntegral.rangeExponent,Fin.sum_univ_succ]
  have hT : T ≤ X^4 := by
    dsimp [T,tailVolume,X,rangeSize]
    rw [←Real.rpow_sum_of_pos hP,←Real.rpow_mul_natCast hP.le]
    apply Real.rpow_le_rpow_of_exponent_le hp
    simpa only [e,Nat.cast_ofNat,mul_comm] using hsum
  have hT₀ : 0 ≤ T := prod_nonneg (fun i _ => (hy i).trans' zero_le_one)
  have hT' : T ≤ 512*tailMean P (j+1) (10-j) := by
    have hcard (i : Fin (10-j)) : Y i ≤ 2*((A i).card:ℝ) := by
      have he := (dyadic_card_bounds (hy i)).1
      change (Y i)/2 ≤ ((A i).card:ℝ) at he
      linarith
    calc
      _ ≤ ∏ i : Fin (10-j),2*((A i).card:ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => (hy i).trans' zero_le_one) (fun i _ => hcard i)
      _ = (2:ℝ)^(10-j)*(∏ i,((A i).card:ℝ)) := by simp [prod_mul_distrib]
      _ ≤ _ := by
        have hc : (2:ℝ)^(10-j) ≤ 512 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans_eq (by norm_num)
        exact mul_le_mul hc (box_diagonal A) (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by norm_num)
  change T^2/X^3 ≤ 512*X*tailMean P (j+1) (10-j)
  apply (div_le_iff₀ (pow_pos hx 3)).mpr
  have he := mul_le_mul hT hT' hT₀ (by dsimp [X];positivity)
  linarith only [he]

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLower
open Finset KawadaQuinticIntegral
open scoped Classical

/-- The three small-band error budgets specialized to the exact lengths of each of
the five outer recurrences. The endpoints allow integer rounding in the band cutoff. -/
theorem paper_three_lengths {P : ℝ} (hp : 1 ≤ P) {j Q : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5)
    (hQ : (Q:ℝ) ≤ (rangeSize P j)^(21/40:ℝ)) :
    let Y := fun k : ℕ => rangeSize P (j+k)
    (1 ≤ Y 3 ∧ Y 3 ≤ Y 2 ∧ Y 2 ≤ Y 1 ∧ Y 1=(rangeSize P j)^(33/40:ℝ)) ∧
    (Q:ℝ)^(17/8:ℝ)*(Y 3)⁻¹^2 ≤ 1 ∧
      (Q:ℝ)^(37/8:ℝ)*((Y 2)⁻¹*(Y 3)⁻¹)^2 ≤ 1 ∧
      (Q:ℝ)^(59/8:ℝ)*((Y 1)⁻¹*(Y 2)⁻¹*(Y 3)⁻¹)^2 ≤ 1 := by
  let e := KawadaQuinticIntegral.rangeExponent
  let Y := fun k : ℕ => rangeSize P (j+k)
  have hP : 0<P := zero_lt_one.trans_le hp
  obtain ⟨h₁,h₂,h₃,hz,hy⟩ := three_error_margins hj hj'
  have hpos (k : ℕ) : 0<Y k := Real.rpow_pos_of_pos hP _
  have hpow (b : ℝ) (hb : 0≤b) : (Q:ℝ)^b≤P^((21/40*b)*e j) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ hb).trans_eq
    dsimp [rangeSize]
    rw [←Real.rpow_mul hP.le,←Real.rpow_mul hP.le]
    congr 1
    ring
  have hY₃ : 1≤Y 3 := Real.one_le_rpow hp (by
    dsimp [e,KawadaQuinticIntegral.rangeExponent]
    split_ifs <;> positivity)
  have he₁ : e (j+1)=e j*(33/40) := by interval_cases j <;> norm_num [e,KawadaQuinticIntegral.rangeExponent]
  refine ⟨⟨hY₃,Real.rpow_le_rpow_of_exponent_le hp hz,Real.rpow_le_rpow_of_exponent_le hp hy,?_⟩,?_,?_,?_⟩
  · change P^(e (j+1))=(P^(e j))^(33/40:ℝ)
    rw [←Real.rpow_mul hP.le,he₁]
  · change (Q:ℝ)^(17/8:ℝ)*(Y 3)⁻¹^2≤1
    rw [inv_pow,←div_eq_mul_inv,div_le_one (pow_pos (hpos 3) _)]
    apply (hpow _ (by norm_num)).trans
    change P^(_*e j)≤(P^(e (j+3)))^2
    rw [←Real.rpow_mul_natCast hP.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith only [h₁])
  · change (Q:ℝ)^(37/8:ℝ)*((Y 2)⁻¹*(Y 3)⁻¹)^2≤1
    rw [←mul_inv,inv_pow,←div_eq_mul_inv,div_le_one (pow_pos (mul_pos (hpos 2) (hpos 3)) _)]
    apply (hpow _ (by norm_num)).trans
    change P^(_*e j)≤(P^(e (j+2))*P^(e (j+3)))^2
    rw [←Real.rpow_add hP,←Real.rpow_mul_natCast hP.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith only [h₂])
  · change (Q:ℝ)^(59/8:ℝ)*((Y 1)⁻¹*(Y 2)⁻¹*(Y 3)⁻¹)^2≤1
    rw [←mul_inv,←mul_inv,inv_pow,←div_eq_mul_inv,
      div_le_one (pow_pos (mul_pos (mul_pos (hpos 1) (hpos 2)) (hpos 3)) _)]
    apply (hpow _ (by norm_num)).trans
    change P^(_*e j)≤(P^(e (j+1))*P^(e (j+2))*P^(e (j+3)))^2
    rw [←Real.rpow_add hP,←Real.rpow_add hP,←Real.rpow_mul_natCast hP.le]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith only [h₃])

end KawadaWooley.QuinticVaughanLower
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset
open scoped Classical

/-- Subtracting twice the uniform remainder leaves a supported central contribution.
Its displacement is simultaneously small enough for the three inner monomial completions. -/
theorem active_arc {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ C : ℝ,0 < C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ), a.natAbs.Coprime q →
      ∀ {P W β X : ℝ},0 < P → 0 < H → (H:ℝ) ≤ P → P ≤ X → (q:ℝ) ≤ X →
      (H:ℝ) ≤ D*X^(1/8:ℝ) → ⌊cutoff P W⌋ ≤ (H:ℤ) → |β| *H*P^3*q ≤ 1/650 →
      let E := max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*X^(1+ε))
      E ≤ C*X^ε*(q:ℝ)^(-1/4:ℝ)*(P*H)/(1+|β| *H*P^4) ∧
        (|β| ≤ P^(-4:ℝ)*(q:ℝ)^(-1/4:ℝ) ∨ E=0) := by
  obtain ⟨C,hC,hs⟩ := kernel_excess_power hε hD
  refine ⟨2*C,by positivity,?_⟩
  intro q H _ a ha P W β X hp hH hHP hPX hqX hHX hcut hβ E
  have hX := hp.trans_le hPX
  have h := hs a ha hp hH hHP hPX hqX hHX hcut hβ
  let M := ‖shortKernel P W ((a:ℝ)/q+β)‖
  let A := C*X^(1+ε)
  have hA : 0 ≤ A := by dsimp [A];positivity
  let B := C*X^ε*(q:ℝ)^(-1/4:ℝ)*(P*H)/(1+|β| *H*P^4)
  change max 0 (M-A) ≤ B at h
  have hB : 0 ≤ B := by dsimp [B];positivity
  have hE : E=max 0 (M-2*A) := by dsimp [E,M,A];ring_nf
  have hm : M-A ≤ B := (le_max_right 0 _).trans h
  constructor
  · rw [hE]
    have he : max 0 (M-2*A) ≤ B := max_le hB (by linarith)
    apply he.trans
    calc
      B ≤ 2*B := by linarith only [hB]
      _ = _ := by dsimp [B];ring
  by_cases hnear : |β| ≤ P^(-4:ℝ)*(q:ℝ)^(-1/4:ℝ)
  · exact Or.inl hnear
  right
  have hqβ : (q:ℝ)^(-1/4:ℝ) ≤ |β| *P^4 := by
    have hg := le_of_lt (lt_of_not_ge hnear)
    have hpow : P^(-4:ℝ)=(P^4)⁻¹ := by rw [show (-4:ℝ)=-(4:ℕ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast]
    rw [hpow,mul_comm,←div_eq_mul_inv] at hg
    exact (div_le_iff₀ (pow_pos hp 4)).mp hg
  have hden : 0 < 1+|β| *H*P^4 := by positivity
  have hc : (q:ℝ)^(-1/4:ℝ)*(P*H)/(1+|β| *H*P^4) ≤ P := by
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_right hqβ (show 0 ≤ P*H by positivity)
    linarith only [hh,hp.le]
  have hBA : B ≤ A := by
    have hh := mul_le_mul_of_nonneg_left (hc.trans hPX) (by positivity : 0 ≤ C*X^ε)
    dsimp [B,A]
    rw [Real.rpow_add hX,Real.rpow_one]
    convert hh using 1 <;> ring
  rw [hE,max_eq_left]
  linarith only [hm,hBA]

end KawadaWooley.QuinticVaughanShift
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset QuarticRanges QuinticVaughanLower KawadaQuinticIntegral KawadaQuinticMoments
open KawadaWooley.QuinticPruning (integerRanges)
open scoped Classical

def lengths (P : ℝ) (j n : ℕ) (i : Fin n) := rangeSize P (min (j+i.val) 9)

theorem head_box (P : ℝ) (j n : ℕ) (x : ℝ) :
    box (paperTail P j (n+1)) x=fifth (integerRanges P (min j 9)) x*box (paperTail P (j+1) n) x := by
  simp only [KawadaQuinticMoments.box,Fin.prod_univ_succ,paperTail,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  simp only [Nat.add_succ,Nat.succ_add]

theorem head_volume (P : ℝ) (j n : ℕ) :
    (∏ i,lengths P j (n+1) i)=rangeSize P (min j 9)*(∏ i,lengths P (j+1) n i) := by
  simp only [lengths,Fin.prod_univ_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  simp only [Nat.add_succ,Nat.succ_add]

theorem paper_three_box (P : ℝ) {j n : ℕ} (hj : j ≤ 5) (x : ℝ) :
    box (paperTail P (j+1) (n+3)) x=threeBox (rangeSize P (j+1)) (rangeSize P (j+2))
      (rangeSize P (j+3)) (lengths P (j+4) n) x := by
  rw [head_box,head_box,head_box]
  simp only [min_eq_left (show j+1 ≤ 9 by omega),min_eq_left (show j+2 ≤ 9 by omega),
    min_eq_left (show j+3 ≤ 9 by omega)]
  dsimp only [threeBox]
  change _ = fifth (integerRanges P (j+1)) x*fifth (integerRanges P (j+2)) x*
    fifth (integerRanges P (j+3)) x*box (paperTail P (j+4) n) x
  ring

theorem paper_three_volume (P : ℝ) {j n : ℕ} (hj : j ≤ 5) :
    (∏ i,lengths P (j+1) (n+3) i)=
      rangeSize P (j+1)*rangeSize P (j+2)*rangeSize P (j+3)*(∏ i,lengths P (j+4) n i) := by
  rw [head_volume,head_volume,head_volume]
  simp only [min_eq_left (show j+1 ≤ 9 by omega),min_eq_left (show j+2 ≤ 9 by omega),
    min_eq_left (show j+3 ≤ 9 by omega)]
  ring

theorem length_one {P : ℝ} (hp : 1 ≤ P) (j n : ℕ) (i : Fin n) : 1 ≤ lengths P j n i := by
  apply Real.one_le_rpow hp
  dsimp [KawadaQuinticIntegral.rangeExponent]
  split_ifs <;> positivity

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter KawadaQuinticIntegral KawadaQuinticMoments
open QuinticVaughanShift QuinticVaughanUpper QuinticVaughanLower
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- The lower-denominator rational windows of any of the five outer stages.
The three leading lengths use the fifth-power monomial completion on the active
displacements. The rest of the box is paid for by its diagonal moment. -/
theorem five_lower_windows {ε : ℝ} (hε : 0 < ε) :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ j : ℕ,1 ≤ j → j ≤ 5 → ∀ᶠ P : ℝ in atTop,
      let X := rangeSize P j
      ∀ (J : Finset ℕ),J⊆Ico 1 (length X) → (∀ q∈J,q < lowerCut X) →
      ∀ R : ℝ,C*(2*X)^(1+ε) ≤ R →
        windowSum X R J (box (paperTail P (j+1) (10-j))) ≤
          D*X^(1+8*ε)*tailMean P (j+1) (10-j) := by
  obtain ⟨C,hC,hkernel⟩ := active_arc hε (by norm_num : (0:ℝ) < 59)
  obtain ⟨D,hD,hband⟩ := lower_three_windows hε
  refine ⟨C,D*C*(2^ε*(6/ε)*512)*128^2,hC,by positivity,?_⟩
  intro j hj hj'
  have he : 0 < KawadaQuinticIntegral.rangeExponent j := by interval_cases j <;> norm_num [KawadaQuinticIntegral.rangeExponent]
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop he).eventually outer_parameters,
    (tendsto_rpow_atTop he).eventually active_local_width] with P hp hpar hactive
  intro X J hJ hJ' R hR
  let W := outerSpan X
  let Q := lowerCut X
  let H := height X W
  let T := C*(2*X)^(1+ε)
  let E (x : ℝ) := max 0 (‖shortKernel X W x‖-T)
  let A := C*(2*X)^ε*(X*H)
  let K := (H:ℝ)*X^4
  let Y := fun k : ℕ => rangeSize P (j+k)
  let r := 7-j
  let Z := lengths P (j+4) r
  let V := (2:ℝ)^r*(Y 1*Y 2*Y 3*∏ i,Z i)
  let F := box (paperTail P (j+1) (10-j))
  let m := tailMean P (j+1) (10-j)
  change 2 ≤ X ∧ (0 < H ∧ (H:ℝ) ≤ X ∧ (H:ℝ) ≤ 59*X^(1/8:ℝ) ∧ ⌊cutoff X W⌋ ≤ (H:ℤ)) ∧
    (((length X:ℕ):ℝ) ≤ 2*X ∧ 0 < Q ∧ (Q:ℝ) ≤ X^(21/40:ℝ) ∧ X^(1/2:ℝ) ≤ Q) ∧
    (∀ q∈Ico 1 (length X),0 ≤ outerRadius X q ∧ outerRadius X q ≤ 1 ∧ outerRadius X q*H*X^3*q ≤ 1/650) at hpar
  obtain ⟨hx,hH,hN,hwidth⟩ := hpar
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hr : r+3=10-j := by dsimp [r];omega
  have hHX : (H:ℝ) ≤ 59*(2*X)^(1/8:ℝ) := hH.2.2.1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx0.le (by linarith : X ≤ 2*X) (by norm_num)) (by norm_num))
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr hH.1) (pow_pos hx0 _)
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hCts : Continuous E := by
    have hG : Continuous (shortKernel X W) := by
      rw [show shortKernel X W=_ from funext (kernel_polynomial X W)]
      exact continuous_genExpSum ..
    exact continuous_const.max (hG.norm.sub continuous_const)
  obtain ⟨⟨hY,hY32,hY21,hY1⟩,h₁,h₂,h₃⟩ := paper_three_lengths hp hj hj' hN.2.2.1
  have hQ₁ : (Q:ℝ) ≤ X := hN.2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (21/40:ℝ) ≤ 1)).trans_eq (Real.rpow_one X))
  have hJQ : J⊆Ico 1 Q := fun q hq => mem_Ico.mpr ⟨(mem_Ico.mp (hJ hq)).1,hJ' q hq⟩
  have hpt (q) (hq : q∈J) (a) (ha : a∈coprimeResidues q) (β : ℝ) (hb : β∈Set.Icc 0 (outerRadius X q)) :
      E ((a:ℝ)/q+β) ≤ A*(q:ℝ)^(-1/4:ℝ)*(1+K*β)⁻¹ ∧
      (E ((a:ℝ)/q+β)=0 ∨ |β| *(Y 1)^4*q ≤ 1/160) := by
    have hq' := mem_Ico.mp (hJQ hq)
    let _ : NeZero q := ⟨by omega⟩
    have hqQ : (q:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hq'.2.le
    have hβ : |β| *H*X^3*q ≤ 1/650 := by
      rw [abs_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb.2 (Nat.cast_nonneg H)) (pow_nonneg hx0.le 3)) (Nat.cast_nonneg q)).trans (hwidth q (hJ hq)).2.2
    have hz := hkernel (q:=q) (H:=H) (a:ℤ) (by simpa using (mem_filter.mp ha).2) hx0 hH.1 hH.2.1
      (by linarith : X ≤ 2*X) (hqQ.trans (hQ₁.trans (by linarith))) hHX hH.2.2.2 hβ
    dsimp only at hz
    push_cast at hz
    refine ⟨hz.1.trans_eq ?_,?_⟩
    · rw [abs_of_nonneg hb.1];dsimp [K,A];ring
    · rcases hz.2 with hb'|hz'
      · right
        exact hactive hq'.1 (hqQ.trans hN.2.2.1)
          (by dsimp [Y,rangeSize];positivity) hY1.le hb'
      · exact Or.inl hz'
  have hs := hband (Q:=Q) J (outerRadius X) E A K 1 (Y 1) (Y 2) (Y 3) Z hN.2.1 hA hK (by norm_num)
    hCts hY hY32 hY21 (fun i => length_one hp (j+4) r i) hJQ (fun q hq => ⟨(hwidth q (hJ hq)).1,(hwidth q (hJ hq)).2.1⟩)
    h₁ h₂ h₃ hpt
  have hF : F=threeBox (Y 1) (Y 2) (Y 3) Z := by
    funext x
    dsimp [F];rw [←hr];exact paper_three_box P hj' x
  have hvol : V=(2:ℝ)^r*tailVolume P j := by
    dsimp only [V,Z,Y]
    rw [←paper_three_volume P hj']
    congr 1
    dsimp [tailVolume,lengths];rw [hr]
  have hDr := outer_diagonal_budget hp hj hj'
  have hm : 0 ≤ m := tailMean_nonneg ..
  have htwo : (2:ℝ)^r ≤ 128 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show r ≤ 7 by dsimp [r];omega)).trans_eq (by norm_num)
  have hV : V^2/X^3 ≤ 512*X*(128^2*m) := by
    rw [hvol,mul_pow,mul_div_assoc]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) htwo 2) hDr (by positivity) (by positivity)).trans_eq
    ring
  have hcost := lower_window_cost (X:=X) (H:=(H:ℝ)) (Q:=(Q:ℝ)) (m:=128^2*m) hε hx (Nat.cast_pos.mpr hH.1) hH.2.1 (Nat.cast_nonneg Q)
    hQ₁ (mul_nonneg (by positivity) hm) hV
  have hs' : windowSum X T J F ≤ D*C*((2*X)^ε*(X*H)*(Real.log (1+H*X^4)/(H*X^4))*
      (Q:ℝ)^(6*ε)*V^2) := by
    dsimp only at hs
    simpa only [windowSum,hF,E,T,W,A,K,V,mul_one,mul_assoc] using hs
  exact (windowSum_mono J F (box_continuous ..) hR).trans
    (hs'.trans ((mul_le_mul_of_nonneg_left hcost (mul_nonneg hD.le hC.le)).trans_eq (by dsimp only [m];ring)))

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanUpper
open Finset MeasureTheory QuinticVaughanShift
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- The whole upper denominator band in one application of the translated large sieve.
The frequency span is that of the actual inner tuple, and no block is replaced by a
trivial pointwise bound before sampling. -/
theorem upper_windows {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ C : ℝ,0 < C ∧ ∀ {ι : Type*} (S : Finset ι) (φ : ι→ℕ) (N Q H : ℕ) (J : Finset ℕ)
      (B : ℕ→ℝ) (K P W X U : ℝ), (∀ x∈S,φ x < N) → 0 < H → 0 < K → 0 < P → 0 ≤ U →
      (H:ℝ) ≤ P → P ≤ X → (Q:ℝ) ≤ X → (H:ℝ) ≤ D*X^(1/8:ℝ) →
      J⊆Icc 1 Q → (∀ q∈J,K ≤ q) → ⌊cutoff P W⌋ ≤ (H:ℤ) →
      (∀ q∈J,0 ≤ B q ∧ B q ≤ U ∧ B q*H*P^3*q ≤ 1/650) →
      let F := genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S
      (∑ q∈J,∑ a∈coprimeResidues q, ∫ β in (0:ℝ)..B q,
        max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*X^(1+ε))*‖F ((a:ℝ)/q+β)‖^2) ≤
        C*X^ε*K^(-1/4:ℝ)*(Real.log (1+(H:ℝ)*P^4*U)/P^3)*
          ((Real.pi*N+(Q:ℝ)^2)*(∫ x in (0:ℝ)..1,‖F x‖^2)) := by
  obtain ⟨C,hC,hs⟩ := kernel_excess_power hε hD
  refine ⟨C,hC,?_⟩
  intro ι S φ N Q H J B K P W X U hN hH hK hP hU hHP hPX hQX hHX hJ hKq hcut hB F
  let A := C*X^ε*K^(-1/4:ℝ)*(P*H)
  let t := (H:ℝ)*P^4
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hH) (pow_pos hP _)
  let G := shortKernel P W
  let E (x : ℝ) := max 0 (‖G x‖-C*X^(1+ε))
  have hG : Continuous G := by
    rw [show G=genExpSum (fun _ => 1) (fun z : ℕ×ℤ => differencePhase z.1 z.2) (shifts P W)
      from funext (QuinticVaughanShift.kernel_polynomial P W)]
    exact continuous_genExpSum _ _ _
  have hX := hP.trans_le hPX
  have hA : 0 ≤ A := by dsimp [A];positivity
  let f (q a : ℕ) (β : ℝ) := F ((a:ℝ)/q+β)
  have hf (q a : ℕ) : Continuous (f q a) := (continuous_genExpSum ..).comp (continuous_const.add continuous_id)
  have hd : Continuous (fun β : ℝ => (1+t*|β|)⁻¹) := (continuous_const.add (continuous_const.mul continuous_abs)).inv₀
    fun b => (show 0 < 1+t*|b| by positivity).ne'
  have hi (q : ℕ) (hq : q∈J) (a : ℕ) (ha : a∈coprimeResidues q) :
      (∫ β in (0:ℝ)..B q,E ((a:ℝ)/q+β)*‖f q a β‖^2) ≤
        A*(∫ β in (0:ℝ)..B q,(1+t*|β|)⁻¹*‖f q a β‖^2) := by
    have hq' := mem_Icc.mp (hJ hq)
    let _ : NeZero q := ⟨by omega⟩
    have hac := (mem_filter.mp ha).2
    have he : Continuous (fun β => E ((a:ℝ)/q+β)) :=
      (continuous_const.max (hG.norm.sub continuous_const)).comp (continuous_const.add continuous_id)
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (hB q hq).1 ((he.mul ((hf q a).norm.pow 2)).intervalIntegrable ..)
      ((continuous_const.mul (hd.mul ((hf q a).norm.pow 2))).intervalIntegrable ..)
    intro β hβ
    have hb : |β| *H*P^3*q ≤ 1/650 := by
      rw [abs_of_nonneg hβ.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hβ.2 (Nat.cast_nonneg H)) (pow_nonneg hP.le 3)) (Nat.cast_nonneg q)).trans (hB q hq).2.2
    have hh := hs (a:ℤ) (by simpa using hac) hP hH hHP hPX
      ((show (q:ℝ) ≤ Q by exact_mod_cast hq'.2).trans hQX) hHX hcut hb
    push_cast at hh
    have hk := Real.rpow_le_rpow_of_nonpos hK (hKq q hq) (by norm_num : (-1/4:ℝ) ≤ 0)
    have he' : E ((a:ℝ)/q+β) ≤ A*(1+t*|β|)⁻¹ := by
      apply hh.trans
      dsimp [A,t]
      rw [show (1:ℝ)+|β| *H*P^4=1+H*P^4*|β| by ring,div_eq_mul_inv]
      gcongr
    change E ((a:ℝ)/q+β)*‖f q a β‖^2 ≤ A*((1+t*|β|)⁻¹*‖f q a β‖^2)
    exact (mul_le_mul_of_nonneg_right he' (sq_nonneg _)).trans_eq (by ring)
  have hsamp := sampled_damping S φ N Q hN J hJ B hU ht (fun q hq => ⟨(hB q hq).1,(hB q hq).2.1⟩)
  calc
    _ ≤ ∑ q ∈ J,∑ a∈coprimeResidues q,A*∫ β in (0:ℝ)..B q,(1+t*|β|)⁻¹*‖f q a β‖^2 :=
      sum_le_sum (fun q hq => sum_le_sum (hi q hq))
    _ = A*∑ q ∈ J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..B q,(1+t*|β|)⁻¹*‖f q a β‖^2 := by
      simp_rw [←mul_sum]
    _ ≤ A*((Real.log (1+t*U)/t)*((Real.pi*N+(Q:ℝ)^2)*(∫ x in (0:ℝ)..1,‖F x‖^2))) :=
      mul_le_mul_of_nonneg_left hsamp hA
    _ = _ := by
      dsimp [A,t]
      field_simp <;> ring

end KawadaWooley.QuinticVaughanUpper
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter KawadaQuinticIntegral KawadaQuinticMoments
open QuinticVaughanShift QuinticVaughanUpper
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- The upper-denominator part of every outer recurrence with the true integer
box and its actual inner moment. The starting modulus is the square-root scale. -/
theorem five_upper_windows {ε : ℝ} (hε : 0 < ε) :
    ∃ C D : ℝ,0 < C ∧ 0 < D ∧ ∀ j : ℕ,1 ≤ j → j ≤ 5 → ∀ᶠ P : ℝ in atTop,
      let X := rangeSize P j
      ∀ (J : Finset ℕ),J⊆Ico 1 (length X) → (∀ q∈J,lowerCut X ≤ q) →
      ∀ R : ℝ,C*(2*X)^(1+ε) ≤ R →
        windowSum X R J (box (paperTail P (j+1) (10-j))) ≤
          D*X^(1+2*ε)*tailMean P (j+1) (10-j) := by
  obtain ⟨C,hC,hband⟩ := upper_windows.{0} hε (by norm_num : (0:ℝ) < 59)
  refine ⟨C,C*(2^ε*(6/ε)*(Real.pi*289+4)),hC,by positivity,?_⟩
  intro j hj hj'
  have he : 0 < KawadaQuinticIntegral.rangeExponent j := by interval_cases j <;> norm_num [KawadaQuinticIntegral.rangeExponent]
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop he).eventually outer_parameters] with P hp hpar
  intro X J hJ hJ' R hR
  let W := outerSpan X
  let N := length X
  let H := height X W
  let L := ⌊W⌋₊+1
  let B : Finset (Fin (10-j)→ℕ) := Fintype.piFinset (paperTail P (j+1) (10-j))
  let F := box (paperTail P (j+1) (10-j))
  change 2 ≤ X ∧ (0 < H ∧ (H:ℝ) ≤ X ∧ (H:ℝ) ≤ 59*X^(1/8:ℝ) ∧ ⌊cutoff X W⌋ ≤ (H:ℤ)) ∧
    ((N:ℝ) ≤ 2*X ∧ 0 < lowerCut X ∧ (lowerCut X:ℝ) ≤ X^(21/40:ℝ) ∧ X^(1/2:ℝ) ≤ lowerCut X) ∧
    (∀ q∈Ico 1 N,0 ≤ outerRadius X q ∧ outerRadius X q ≤ 1 ∧ outerRadius X q*H*X^3*q ≤ 1/650) at hpar
  obtain ⟨hx,hH,hN,hwidth⟩ := hpar
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hW : 0 ≤ W := by dsimp [W,outerSpan];positivity
  have hf (z) (hz : z ∈ B) : tupleFrequency z < L := by
    exact Nat.lt_succ_of_le (Nat.le_floor (tuple_frequency_span hp hj hj' z hz))
  have hL : (L:ℝ) ≤ 289*X^(4+1/8:ℝ) := by
    have hpow := Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 4+1/8)
    have hfloor := Nat.floor_le hW
    dsimp [L];push_cast;change (⌊W⌋₊:ℝ) ≤ 288*X^(4+1/8:ℝ) at hfloor;linarith only [hfloor,hpow]
  have hHX : (H:ℝ) ≤ 59*(2*X)^(1/8:ℝ) := by
    apply hH.2.2.1.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have hJ₁ : J⊆Icc 1 N := fun q hq => mem_Icc.mpr ⟨(mem_Ico.mp (hJ hq)).1,(mem_Ico.mp (hJ hq)).2.le⟩
  have hqmin (q) (hq : q∈J) : X^(1/2:ℝ) ≤ (q:ℝ) :=
    hN.2.2.2.trans (by exact_mod_cast hJ' q hq)
  have hs := hband (ι:=Fin (10-j)→ℕ) B (fun z => tupleFrequency z) L N H J (outerRadius X) (X^(1/2:ℝ)) X W (2*X) 1 hf
    hH.1 (by positivity) hx0 (by norm_num) hH.2.1 (by linarith) hN.1 hHX hJ₁ hqmin
    hH.2.2.2 (fun q hq => hwidth q (hJ hq))
  dsimp only at hs
  rw [tuple_polynomial] at hs
  have hm := tailMean_nonneg P (j+1) (10-j)
  have hcost := upper_window_cost (X:=X) (H:=(H:ℝ)) hε hx (Nat.cast_nonneg H) hH.2.1 hL (Nat.cast_nonneg L)
    hN.1 (Nat.cast_nonneg N) hm
  have hs' : windowSum X (C*(2*X)^(1+ε)) J F ≤
      C*((2*X)^ε*(X^(1/2:ℝ))^(-1/4:ℝ)*(Real.log (1+H*X^4)/X^3)*
        ((Real.pi*L+(N:ℝ)^2)*tailMean P (j+1) (10-j))) := by
    simpa only [windowSum,mul_one,mul_assoc,F,tailMean,moment] using hs
  exact (windowSum_mono J F (box_continuous ..) hR).trans
    (hs'.trans ((mul_le_mul_of_nonneg_left hcost hC.le).trans_eq (by ring)))

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset MeasureTheory Filter QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private theorem norm_even {ι : Type*} (φ : ι→ℤ) (S : Finset ι) (x : ℝ) :
    ‖genExpSum (fun _ => 1) φ S (-x)‖=‖genExpSum (fun _ => 1) φ S x‖ := by
  rw [←norm_star (genExpSum (fun _ => 1) φ S x),star_genExpSum]
  simp [genExpSum]

/-- The remaining central mass is bounded by integrals over positive rational
offsets with a freely chosen uniform subtraction. The threshold is paid against
the actual inner mean only once, even when the windows overlap. -/
theorem rational_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {ι : Type*} (S : Finset ι) (φ : ι→ℤ) (P W R : ℝ),
      2 ≤ P → 0 ≤ W → W ≤ 288*P^(4+1/8:ℝ) → 0 ≤ R →
      let F := genExpSum (fun _ => 1) φ S
      let w := fun q : ℕ => 1/(((precision P W:ℕ):ℝ)+1)/q
      (∫ x in core P W,‖shortKernel P W x‖*‖F x‖^2) ≤
        (C*P^(1+ε)+R)*(∫ x in (0:ℝ)..1,‖F x‖^2)+
          2*∑ q ∈ Ico 1 (length P),∑ a∈coprimeResidues q,
            ∫ β in (0:ℝ)..w q,max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-R)*‖F ((a:ℝ)/q+β)‖^2 := by
  obtain ⟨C,hC,hcov⟩ := finite_kernel_cover hε
  refine ⟨C,hC,?_⟩
  intro ι S φ P W R hp hw hspan hR F w
  let J := Ico 1 (length P)
  let l := -(1/(2*(length P:ℝ)))
  let L := C*P^(1+ε)+R
  let G := shortKernel P W
  let T (x : ℝ) := ‖F x‖^2
  let E (c x : ℝ) := max 0 (‖G x‖-c)*T x
  have hG : Continuous G := by
    rw [show G=genExpSum (fun _ => 1) (fun z : ℕ×ℤ => differencePhase z.1 z.2) (shifts P W)
      from funext (kernel_polynomial P W)]
    exact continuous_genExpSum _ _ _
  have hT : Continuous T := (continuous_genExpSum ..).norm.pow 2
  have hE (c : ℝ) : Continuous (E c) := (continuous_const.max (hG.norm.sub continuous_const)).mul hT
  have hEn c x : 0 ≤ E c x := mul_nonneg (le_max_left ..) (sq_nonneg _)
  have hEp : Function.Periodic (E L) 1 := by
    intro x
    dsimp [E,G,T,F]
    rw [kernel_polynomial,kernel_polynomial,periodic_genExpSum _ _ _ x,periodic_genExpSum _ _ _ x]
  have hEe x : E L (-x)=E L x := by
    dsimp [E,G,T,F]
    rw [kernel_polynomial,kernel_polynomial,norm_even,norm_even]
  have hq (q : ℕ) (hq : q∈J) : 0 < q := (mem_Ico.mp hq).1
  have hwidth (q : ℕ) (_ : q∈J) : 0 ≤ w q := by dsimp [w];positivity
  have hcover := QuarticArcCover.positive_cover J w l hq hwidth (E L) (hE L) (hEn L) hEp hEe (by
    intro x hx
    rcases hcov P W hp hw hspan x hx with hm|⟨q,hq,a,ha,hb⟩
    · left
      have hGL : ‖G x‖ ≤ L := hm.trans (le_add_of_nonneg_right hR)
      dsimp [E]
      rw [max_eq_left (sub_nonpos.mpr hGL),zero_mul]
    · right
      refine ⟨q,hq,a,ha,?_⟩
      simp only [←div_div] at hb
      have hv := abs_le.mp hb
      exact ⟨by dsimp [w];linarith only [hv.1],by dsimp [w];linarith only [hv.2]⟩)
  have hRL : R ≤ L := le_add_of_nonneg_left (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
  have hloc : (∫ x in (0:ℝ)..1,E L x) ≤ 2*∑ q∈J,∑ a∈coprimeResidues q,
      ∫ β in (0:ℝ)..w q,E R ((a:ℝ)/q+β) := by
    apply hcover.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro a _
    have hc (c : ℝ) : Continuous fun β => E c ((a:ℝ)/q+β) := (hE c).comp (continuous_const.add continuous_id)
    apply intervalIntegral.integral_mono_on (hwidth q hq) ((hc L).intervalIntegrable ..) ((hc R).intervalIntegrable ..)
    intro β _
    exact mul_le_mul_of_nonneg_right (max_le_max_left _ (sub_le_sub_left hRL _)) (sq_nonneg _)
  have hsplit : (∫ x in (0:ℝ)..1,‖G x‖*T x) ≤ L*(∫ x in (0:ℝ)..1,T x)+∫ x in (0:ℝ)..1,E L x := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (f:=fun x => L*T x) (g:=E L)
      ((continuous_const.mul hT).intervalIntegrable ..) ((hE L).intervalIntegrable ..)]
    apply intervalIntegral.integral_mono_on (by norm_num) ((hG.norm.mul hT).intervalIntegrable ..)
      (((continuous_const.mul hT).add (hE L)).intervalIntegrable ..)
    intro x _
    have ht : 0 ≤ T x := sq_nonneg _
    have hle : ‖G x‖ ≤ L+max 0 (‖G x‖-L) := by linarith [le_max_right 0 (‖G x‖-L)]
    change ‖G x‖*T x ≤ L*T x+E L x
    simpa only [E,add_mul] using mul_le_mul_of_nonneg_right hle ht
  have hsub : (∫ x in core P W,‖G x‖*T x) ≤ ∫ x in (0:ℝ)..1,‖G x‖*T x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_mono_set ((hG.norm.mul hT).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    exact Filter.Eventually.of_forall Set.inter_subset_left
  exact hsub.trans (hsplit.trans (add_le_add_right hloc _))

end KawadaWooley.QuinticVaughanShift
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter KawadaQuinticIntegral KawadaQuinticMoments
open scoped Classical

private theorem propagate (A B F : ℕ→ℝ) (hA : ∀ j,0≤A j) :
    ∀ k : ℕ,(∀ j<k,F j≤A j*F (j+1)+B j) →
      F 0 ≤ (∏ i ∈ range k,A i)*F k+∑ j ∈ range k, (∏ i ∈ range j,A i)*B j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hs
    have hi := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have hstep := mul_le_mul_of_nonneg_left (hs k (Nat.lt_succ_self k))
      (show 0≤∏ i ∈ range k,A i from prod_nonneg (fun i _ => hA i))
    rw [prod_range_succ,sum_range_succ]
    linarith only [hi,hstep]

private theorem mean_nonnegative (P : ℝ) (j n : ℕ) : 0≤tailMean P j n := by
  unfold tailMean moment
  exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)

/-- All seven fifth-power recurrences joined on the actual dyadic product.
The terminal mean carries exactly its original loss; the five remaining rational-arc
integrals enter additively, each with only the outer factors preceding its stage. -/
theorem seven_recurrences {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,
      let A := fun i : ℕ => C*(rangeSize P (i+1))^(1+ε)
      let E := fun i : ℕ => if i<5 then coreMass P (i+1) else 0
      tailMean P 1 10 ≤ (∏ i ∈ range 7,A i)*tailMean P 8 3+
        ∑ j ∈ range 7,(∏ i ∈ range j,A i)*E j := by
  obtain ⟨D,hD,ho⟩ := five_outer_recurrences hε
  obtain ⟨K,hK,hi⟩ := two_inner_recurrences hε
  let C := D+K
  have hC : 0<C := by dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ho 1 (by decide) (by decide),ho 2 (by decide) (by decide),
    ho 3 (by decide) (by decide),ho 4 (by decide) (by decide),ho 5 (by decide) (by decide),
    hi 6 4 (by decide),hi 7 3 (by decide)] with P hp h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let A (j : ℕ) := C*(rangeSize P (j+1))^(1+ε)
  let E (j : ℕ) := if j<5 then coreMass P (j+1) else 0
  let F (j : ℕ) := tailMean P (j+1) (10-j)
  have hp0 : 0<P := zero_lt_one.trans_le hp
  have hA (j : ℕ) : 0≤A j := mul_nonneg hC.le (Real.rpow_nonneg (Real.rpow_nonneg hp0.le _) _)
  have hmul (j n : ℕ) {T k : ℝ} (hk : k≤C) :
    k*(rangeSize P j)^(1+ε)*tailMean P (j+1) n+T≤C*(rangeSize P j)^(1+ε)*tailMean P (j+1) n+T :=
    by exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (Real.rpow_nonneg hp0.le _) _)) (mean_nonnegative ..)) T
  have hD' : D≤C := by dsimp [C];linarith
  have hK' : K≤C := by dsimp [C];linarith
  apply propagate A E F hA 7
  intro j hj
  interval_cases j
  · exact h₁.trans (hmul 1 9 hD')
  · exact h₂.trans (hmul 2 8 hD')
  · exact h₃.trans (hmul 3 7 hD')
  · exact h₄.trans (hmul 4 6 hD')
  · exact h₅.trans (hmul 5 5 hD')
  · simpa [A,E,F] using (add_le_add_left h₆ (0:ℝ)).trans (hmul 6 4 hK')
  · simpa [A,E,F] using (add_le_add_left h₇ (0:ℝ)).trans (hmul 7 3 hK')

end KawadaWooley.QuinticDavenport
end
end

section
noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter KawadaQuinticIntegral KawadaQuinticMoments
open QuinticVaughanShift
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

/-- The rational windows together bound the original central integral at each
outer stage. The upper and lower ranges meet at the same integer denominator. -/
theorem five_central_integrals {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ j : ℕ,1 ≤ j → j ≤ 5 → ∀ᶠ P : ℝ in atTop,
      coreMass P j ≤ C*(rangeSize P j)^(1+8*ε)*tailMean P (j+1) (10-j) := by
  obtain ⟨A,hA,hbase⟩ := rational_mass.{0} hε
  obtain ⟨B,E,hB,hE,hlo⟩ := five_lower_windows hε
  obtain ⟨C,F,hC,hF,hhi⟩ := five_upper_windows hε
  let D := A+(B+C)*2^(1+ε)+2*(E+F)
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro j hj hj'
  have he : 0 < KawadaQuinticIntegral.rangeExponent j := by interval_cases j <;> norm_num [KawadaQuinticIntegral.rangeExponent]
  filter_upwards [hlo j hj hj',hhi j hj hj',(tendsto_rpow_atTop he).eventually_ge_atTop 2] with P hl hh hx
  let X := rangeSize P j
  let W := outerSpan X
  let R := (B+C)*(2*X)^(1+ε)
  let J := Ico 1 (length X)
  let J₁ := J.filter (fun q => q < lowerCut X)
  let J₂ := J.filter (fun q => ¬ q < lowerCut X)
  let f := box (paperTail P (j+1) (10-j))
  let m := tailMean P (j+1) (10-j)
  have hx' : 2 ≤ X := hx
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hm : 0 ≤ m := tailMean_nonneg ..
  have hR : 0 ≤ R := by dsimp [R];positivity
  have hlow := hl J₁ (filter_subset ..) (fun q hq => (mem_filter.mp hq).2) R
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) (by positivity))
  have hhigh := hh J₂ (filter_subset ..) (fun q hq => le_of_not_gt (mem_filter.mp hq).2) R
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity))
  have hb := hbase (Fintype.piFinset (paperTail P (j+1) (10-j))) (fun z => (tupleFrequency z:ℤ))
    X W R hx' (by dsimp [W,outerSpan];positivity) le_rfl hR
  dsimp only at hb
  rw [tuple_polynomial] at hb
  have hsum : windowSum X R J₁ f+windowSum X R J₂ f=windowSum X R J f :=
    sum_filter_add_sum_filter_not ..
  have hb' : coreMass P j ≤ (A*X^(1+ε)+R)*m+2*windowSum X R J f := hb
  have h₁ := Real.rpow_le_rpow_of_exponent_le hx1 (show 1+ε ≤ 1+8*ε by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hx1 (show 1+2*ε ≤ 1+8*ε by linarith)
  have hR' : A*X^(1+ε)+R=(A+(B+C)*2^(1+ε))*X^(1+ε) := by
    dsimp [R];rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le];ring
  have hsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ A+(B+C)*2^(1+ε))) hm
  have hlarge := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hF.le) hm
  rw [hR',←hsum] at hb'
  change windowSum X R J₁ f ≤ E*X^(1+8*ε)*m at hlow
  change windowSum X R J₂ f ≤ F*X^(1+2*ε)*m at hhigh
  change coreMass P j ≤ D*X^(1+8*ε)*m
  dsimp only [D]
  linarith only [hb',hlow,hhigh,hsmall,hlarge]

/-- Vaughan's five outer recurrences for the actual Kawada–Wooley fifth-power ranges. -/
theorem five_unconditional_recurrences {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ j : ℕ,1 ≤ j → j ≤ 5 → ∀ᶠ P : ℝ in atTop,
      tailMean P j (10-j+1) ≤ C*(rangeSize P j)^(1+ε)*tailMean P (j+1) (10-j) := by
  obtain ⟨C,hC,h₁⟩ := five_outer_recurrences hε
  obtain ⟨D,hD,h₂⟩ := five_central_integrals (show 0 < ε/8 by positivity)
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro j hj hj'
  filter_upwards [h₁ j hj hj',h₂ j hj hj'] with P ha hb
  rw [show 1+8*(ε/8)=1+ε by ring] at hb
  calc
    _ ≤ _ := ha
    _ ≤ C*(rangeSize P j)^(1+ε)*tailMean P (j+1) (10-j)+D*(rangeSize P j)^(1+ε)*tailMean P (j+1) (10-j) :=
      by exact add_le_add le_rfl hb
    _ = _ := by ring

end KawadaWooley.QuinticDavenport
end
end
