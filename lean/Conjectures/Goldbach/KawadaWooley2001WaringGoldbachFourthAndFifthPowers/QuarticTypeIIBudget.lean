import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDivisorAverage
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum
import Mathlib.Analysis.PSeries
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticShiftPairs
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPruning
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGauss
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftApprox
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftPartition
import Mathlib.NumberTheory.Harmonic.Bounds

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- The contribution (3.20) of the outer indices whose reduced fraction agrees with a/q.
P N log P is the common factor in (3.17), and the sum costs one additional logarithm. -/
theorem matched_shift_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} (P α : ℝ) (S : Finset ℕ) (t d : ℕ → ℕ),
      2 ≤ P → 0 < q → a.Coprime q → S ⊆ Icc 1 ⌊2*P⌋₊ →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ t i*i^4*a=q*d i) →
      (∑ i ∈ S, (t i:ℝ)^(ε/2)*w4 (t i)/(i:ℝ)^2/
        (1+(P^4/(i:ℝ)^4)*|(i:ℝ)^4*α-(d i:ℝ)/t i|)) ≤
        C*(q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|) := by
  have hδ : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hw⟩ := gcd_weight_average_real hδ
  refine ⟨C,hC,?_⟩
  intro q a P α S t d hP hq haq hS he
  let Z := 1+P^4*|α-(a:ℝ)/q|
  let T := (q:ℝ)^(ε/2)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let f := fun i : ℕ => w4 (q/q.gcd (i^4))/(i:ℝ)
  have hpos (i : ℕ) : 0 ≤ f i := div_nonneg (w4_nonneg _) (Nat.cast_nonneg _)
  have hterm (i : ℕ) (hi : i ∈ S) : (t i:ℝ)^(ε/2)*w4 (t i)/(i:ℝ)^2/
      (1+(P^4/(i:ℝ)^4)*|(i:ℝ)^4*α-(d i:ℝ)/t i|) ≤ (T/Z)*f i := by
    have hi1 : 1 ≤ i := (mem_Icc.mp (hS hi)).1
    have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi1
    have hi1' : 1 ≤ (i:ℝ) := by exact_mod_cast hi1
    obtain ⟨ht,hdt,hid⟩ := he i hi
    have ht' : 0 < (t i:ℝ) := Nat.cast_pos.mpr ht
    have hid' : (t i:ℝ)*(i:ℝ)^4*a=(q:ℝ)*d i := by exact_mod_cast hid
    have hden := KawadaWooley.Vaughan.rational_denominator hq haq hdt hid
    rw [Nat.gcd_comm (i^4)] at hden
    have htq : (t i:ℝ) ≤ q := by rw [hden]; exact_mod_cast Nat.div_le_self q _
    have htpot := Real.rpow_le_rpow ht'.le htq hδ.le
    have hf : (d i:ℝ)/t i=(i:ℝ)^4*((a:ℝ)/q) := by field_simp; linarith only [hid']
    have hdiff : |(i:ℝ)^4*α-(d i:ℝ)/t i| = (i:ℝ)^4*|α-(a:ℝ)/q| := by
      rw [hf,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hi'.le 4)]
    rw [hdiff]
    have hden' : Z ≤ 1+(P^4/(i:ℝ)^4)*((i:ℝ)^4*|α-(a:ℝ)/q|) := by
      have hf' : (P^4/(i:ℝ)^4)*((i:ℝ)^4*|α-(a:ℝ)/q|) = P^4*|α-(a:ℝ)/q| := by field_simp
      rw [hf']
    have hsq : (i:ℝ) ≤ (i:ℝ)^2 := by nlinarith only [hi1',sq_nonneg ((i:ℝ)-1)]
    calc _ ≤ ((t i:ℝ)^(ε/2)*w4 (t i)/(i:ℝ)^2)/Z := div_le_div_of_nonneg_left
               (div_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _) (w4_nonneg _)) (sq_nonneg _)) hZ hden'
         _ ≤ (T*w4 (t i)/i)/Z := by
              apply div_le_div_of_nonneg_right _ hZ.le
              apply (div_le_div_of_nonneg_left
                (mul_nonneg (Real.rpow_nonneg ht'.le _) (w4_nonneg _)) hi' hsq).trans
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htpot (w4_nonneg _)) hi'.le
         _ = _ := by dsimp [f]; rw [hden]; ring
  have hsum := sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => hpos i)
  have hres := hw q (2*P) hq (by linarith)
  calc _ ≤ ∑ i ∈ S, (T/Z)*f i := sum_le_sum hterm
       _ = (T/Z)*∑ i ∈ S, f i := (mul_sum ..).symm
       _ ≤ (T/Z)*(C*(q:ℝ)^(ε/2)*w4 q*Real.log (2*P)) :=
         mul_le_mul_of_nonneg_left (hsum.trans hres) (by positivity)
       _ = C*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2))*w4 q*Real.log (2*P)/Z := by dsimp [T]; ring
       _ = _ := by rw [← Real.rpow_add hq',show ε/2+ε/2=ε by ring]

/-- The inequalities (3.1) and (3.18) force agreement with the global rational center. -/
theorem outer_shift_lock {P M α : ℝ} {a q i d t : ℕ} (hP : 2 < P) (hM : M ≤ P)
    (hi : 0 < i) (hi8 : (i:ℝ)^8 ≤ M) (ht2 : (t:ℝ)^2 ≤ M)
    (hq : (q:ℝ) ≤ P^2) (ha : |(q:ℝ)*α-a| ≤ 1/P^2)
    (hd : |(t:ℝ)*(i^4:ℕ)*α-d| ≤ (i:ℝ)^4*Real.sqrt M/P^4) :
    t*i^4*a=q*d := by
  have hp : 0 < P := by linarith
  have hi1 : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hm0 : 0 ≤ M := (sq_nonneg _).trans ht2
  have hti : (t:ℝ)*(i:ℝ)^4 ≤ M := by
    apply (sq_le_sq₀ (by positivity) hm0).mp
    rw [mul_pow,←pow_mul,show 4*2=8 by rfl,pow_two M]
    exact mul_le_mul ht2 hi8 (pow_nonneg (Nat.cast_nonneg _) _) hm0
  have his : (i:ℝ)^4*Real.sqrt M ≤ M := by
    have hisq : ((i:ℝ)^4)^2 ≤ M := by simpa only [←pow_mul,show 4*2=8 by rfl] using hi8
    have hh := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hisq) (Real.sqrt_nonneg M)
    simpa only [←sq,Real.sq_sqrt hm0] using hh
  apply KawadaWooley.Vaughan.rational_agreement α
  calc _ ≤ (t:ℝ)*(i^4:ℕ)*(1/P^2) + (q:ℝ)*((i:ℝ)^4*Real.sqrt M/P^4) := by
           exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
             (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
       _ ≤ P*(1/P^2)+P^2*(P/P^4) := by
           rw [Nat.cast_pow]
           exact add_le_add (mul_le_mul_of_nonneg_right (hti.trans hM) (by positivity))
             (mul_le_mul hq (div_le_div_of_nonneg_right (his.trans hM) (pow_nonneg hp.le 4))
               (by positivity) (sq_nonneg _))
       _ = 2/P := by field_simp; ring
       _ < 1 := (div_lt_one hp).mpr hP

/-- The outer resonant sum (3.20), starting at the two paper approximation inequalities. -/
theorem near_shift_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} (P M α : ℝ) (S : Finset ℕ) (t d : ℕ → ℕ),
      2 < P → M ≤ P → 0 < q → a.Coprime q → (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 →
      S ⊆ Icc 1 ⌊2*P⌋₊ →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ (i:ℝ)^8 ≤ M ∧ (t i:ℝ)^2 ≤ M ∧
        |(t i:ℝ)*(i^4:ℕ)*α-d i| ≤ (i:ℝ)^4*Real.sqrt M/P^4) →
      (∑ i ∈ S, (t i:ℝ)^(ε/2)*w4 (t i)/(i:ℝ)^2/
        (1+(P^4/(i:ℝ)^4)*|(i:ℝ)^4*α-(d i:ℝ)/t i|)) ≤
        C*(q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|) := by
  obtain ⟨C,hC,hs⟩ := matched_shift_average hε
  refine ⟨C,hC,?_⟩
  intro q a P M α S t d hP hM hq haq hqhi ha hS he
  apply hs P α S t d hP.le hq haq hS
  intro i hi
  obtain ⟨ht,hdt,h8,h2,hd⟩ := he i hi
  exact ⟨ht,hdt,outer_shift_lock hP hM (mem_Icc.mp (hS hi)).1 h8 h2 hqhi ha hd⟩

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- Failure of either outer approximation in (3.18) supplies the M^(-1/8) saving in (3.19). -/
theorem far_shift_decay {P M θ : ℝ} {i t d : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hi : 0 < i) (ht : 0 < t)
    (hfar : M < (t:ℝ)^2 ∨ (i:ℝ)^4*Real.sqrt M/P^4 < |(t:ℝ)*θ-d|) :
    w4 t/(1+(P^4/(i:ℝ)^4)*|θ-(d:ℝ)/t|) ≤ 4^256/(M^(1/8:ℝ)) := by
  let z := (P^4/(i:ℝ)^4)*|θ-(d:ℝ)/t|
  have hZ : 0 ≤ z := by dsimp [z]; positivity
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hnear : M^(1/2:ℝ) ≤ (t:ℝ)*(1+z) := by
    rw [← Real.sqrt_eq_rpow]
    rcases hfar with ht2|hres
    · have hst : Real.sqrt M ≤ t := (Real.sqrt_le_iff).2 ⟨ht'.le,ht2.le⟩
      exact hst.trans (le_mul_of_one_le_right ht'.le (by linarith))
    · have heq : |(t:ℝ)*θ-d|=t*|θ-(d:ℝ)/t| := by
        calc _ = |(t:ℝ)*(θ-(d:ℝ)/t)| := by congr 1; field_simp
             _ = _ := by rw [abs_mul,abs_of_pos ht']
      rw [heq,div_lt_iff₀ (pow_pos hP _)] at hres
      have hle : Real.sqrt M ≤ (t:ℝ)*z := by
        dsimp [z]
        calc _ ≤ ((t:ℝ)*|θ-(d:ℝ)/t| *P^4)/(i:ℝ)^4 := (le_div_iff₀ (pow_pos hi' 4)).mpr (by linarith only [hres])
             _ = _ := by ring
      linarith only [hle,ht']
  have hmain := KawadaWooley.QuarticMonomial.minor_weight hM ht hZ hnear
  have hpow : M^(7/8:ℝ) = M/M^(1/8:ℝ) := by
    nth_rw 2 [←Real.rpow_one M]
    rw [←Real.rpow_sub hM]; norm_num
  change w4 t/(1+z) ≤ _
  calc _ = (w4 t*M/(1+z))/M := by field_simp
       _ ≤ (4^256*M^(7/8:ℝ))/M := div_le_div_of_nonneg_right hmain hM.le
       _ = _ := by rw [hpow]; field_simp

/-- The tail in n₀ beyond M^(1/8) costs at most 2/M^(1/8). -/
theorem sum_large_shift_sq {M : ℝ} (hM : 0 < M) {B : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Icc 1 B) (hbig : ∀ i ∈ S, M < (i:ℝ)^8) :
    (∑ i ∈ S, ((i:ℝ)^2)⁻¹) ≤ 2/M^(1/8:ℝ) := by
  let R := M^(1/8:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hM _
  have hs : S ⊆ Ioo ⌊R⌋₊ (B+1) := by
    intro i hi
    have hi1 := (mem_Icc.mp (hS hi)).1
    have he := Real.rpow_lt_rpow hM.le (hbig i hi) (by norm_num : (0:ℝ)<1/8)
    rw [← Real.rpow_natCast (i:ℝ) 8,←Real.rpow_mul (Nat.cast_nonneg _),show (8:ℕ)*(1/8:ℝ)=1 by norm_num,
      Real.rpow_one] at he
    exact mem_Ioo.mpr ⟨(Nat.floor_lt hR.le).mpr he,by have := (mem_Icc.mp (hS hi)).2; omega⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans
  apply (sum_Ioo_inv_sq_le (α := ℝ) ⌊R⌋₊ (B+1)).trans
  exact div_le_div_of_nonneg_left (by norm_num) hR (Nat.lt_floor_add_one R).le

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- Sum (3.17) over every outer shift index. This combines both exceptional ranges in
(3.19) with the matched rational contribution (3.20). -/
theorem outer_shift_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} (P M α : ℝ) (S : Finset ℕ) (t d : ℕ → ℕ),
      2 < P → 0 < M → M ≤ P → 0 < q → a.Coprime q → (q:ℝ) ≤ P^2 →
      |(q:ℝ)*α-a| ≤ 1/P^2 → S ⊆ Icc 1 ⌊2*P⌋₊ →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ (t i:ℝ) ≤ P^4) →
      (∑ i ∈ S, (t i:ℝ)^(ε/4)*w4 (t i)/(i:ℝ)^2/
        (1+(P^4/(i:ℝ)^4)*|(i:ℝ)^4*α-(d i:ℝ)/t i|)) ≤
        C*(P^ε/M^(1/8:ℝ) + (q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|)) := by
  classical
  obtain ⟨D,hD,hclose⟩ := near_shift_average hε
  let K : ℝ := 4^256
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨D+4*K,by positivity,?_⟩
  intro q a P M α S t d hP hM hMP hq haq hqhi ha hS ht
  have hp : 0<P := by linarith
  let R := M^(1/8:ℝ)
  have hR : 0<R := Real.rpow_pos_of_pos hM _
  let Z (i : ℕ) := 1+(P^4/(i:ℝ)^4)*|(i:ℝ)^4*α-(d i:ℝ)/t i|
  have hZ (i : ℕ) : 1 ≤ Z i := by dsimp [Z]; exact le_add_of_nonneg_right (by positivity)
  let f (i : ℕ) := (t i:ℝ)^(ε/4)*w4 (t i)/(i:ℝ)^2/Z i
  let close := fun i : ℕ => (i:ℝ)^8 ≤ M ∧ (t i:ℝ)^2 ≤ M ∧
      |(t i:ℝ)*(i^4:ℕ)*α-d i| ≤ (i:ℝ)^4*Real.sqrt M/P^4
  let G := S.filter close
  let F := S.filter (fun i => ¬close i)
  let A : Finset ℕ := F.filter (fun i : ℕ => M < (i:ℝ)^8)
  let B : Finset ℕ := F.filter (fun i : ℕ => ¬M < (i:ℝ)^8)
  have hGF : (∑ i ∈ S, f i) = (∑ i ∈ G, f i)+(∑ i ∈ F, f i) :=
    (sum_filter_add_sum_filter_not S close f).symm
  have hAB : (∑ i ∈ F, f i) = (∑ i ∈ A, f i)+(∑ i ∈ B, f i) :=
    (sum_filter_add_sum_filter_not F (fun i : ℕ => M < (i:ℝ)^8) f).symm
  have hAS : A ⊆ S := (filter_subset ..).trans (filter_subset ..)
  have hBS : B ⊆ S := (filter_subset ..).trans (filter_subset ..)
  have hGS : G ⊆ S := filter_subset ..
  have hpow {i : ℕ} (hi : i ∈ S) : (t i:ℝ)^(ε/4) ≤ P^ε := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (ht i hi).2.2 (by positivity : 0≤ε/4)).trans_eq
    rw [←Real.rpow_natCast P 4,←Real.rpow_mul hp.le,show (4:ℕ)*(ε/4)=ε by push_cast; ring]
  have hweight {i : ℕ} (hi : i ∈ S) : w4 (t i) ≤ K := by
    apply (w4_bounds (ht i hi).1).2.trans
    apply mul_le_of_le_one_right hK.le
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (ht i hi).1) (by norm_num)
  have hpoint (i : ℕ) : f i = (t i:ℝ)^(ε/4)*(w4 (t i)/Z i)*((i:ℝ)^2)⁻¹ := by dsimp [f]; ring
  have hbig : (∑ i ∈ A, f i) ≤ (P^ε*K)*(2/R) := by
    calc _ ≤ ∑ i ∈ A, (P^ε*K)*((i:ℝ)^2)⁻¹ := by
             apply sum_le_sum
             intro i hi
             rw [hpoint]
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             have hzl := (div_le_self (w4_nonneg _) (hZ i)).trans (hweight (hAS hi))
             exact mul_le_mul (hpow (hAS hi)) hzl (div_nonneg (w4_nonneg _) (zero_le_one.trans (hZ _)))
               (Real.rpow_nonneg hp.le _)
         _ = (P^ε*K)*∑ i ∈ A, ((i:ℝ)^2)⁻¹ := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (sum_large_shift_sq hM A (hAS.trans hS)
           (fun i hi => (mem_filter.mp hi).2)) (mul_nonneg (Real.rpow_nonneg hp.le _) hK.le)
  have hsmall : (∑ i ∈ B, f i) ≤ (P^ε*(K/R))*2 := by
    have hsub : B ⊆ Ioo 0 (⌊2*P⌋₊+1) := by
      intro i hi
      have hi' := mem_Icc.mp (hS (hBS hi))
      exact mem_Ioo.mpr ⟨hi'.1,by omega⟩
    have hsum : (∑ i ∈ B, ((i:ℝ)^2)⁻¹) ≤ 2 := by
      apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans
      simpa using sum_Ioo_inv_sq_le (α:=ℝ) 0 (⌊2*P⌋₊+1)
    calc _ ≤ ∑ i ∈ B, (P^ε*(K/R))*((i:ℝ)^2)⁻¹ := by
             apply sum_le_sum
             intro i hi
             rw [hpoint]
             have hab := mem_filter.mp hi
             have hc : ¬close i := (mem_filter.mp hab.1).2
             have hi8 : (i:ℝ)^8 ≤ M := le_of_not_gt hab.2
             have hfar : M < (t i:ℝ)^2 ∨ (i:ℝ)^4*Real.sqrt M/P^4 < |(t i:ℝ)*((i:ℝ)^4*α)-d i| := by
               by_contra! hf
               apply hc
               exact ⟨hi8,hf.1,by simpa only [Nat.cast_pow,mul_assoc] using hf.2⟩
             have hdec := far_shift_decay hp hM (mem_Icc.mp (hS (hBS hi))).1 (ht i (hBS hi)).1 hfar
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact mul_le_mul (hpow (hBS hi)) hdec (div_nonneg (w4_nonneg _) (zero_le_one.trans (hZ _)))
               (Real.rpow_nonneg hp.le _)
         _ = (P^ε*(K/R))*∑ i ∈ B, ((i:ℝ)^2)⁻¹ := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  let Q := (q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|)
  have hQ : 0≤Q := by dsimp [Q]; positivity [w4_nonneg q,Real.log_nonneg (by linarith : 1≤2*P)]
  have hgood : (∑ i ∈ G, f i) ≤ D*Q := by
    have hh := hclose P M α G t d hP hMP hq haq hqhi ha (hGS.trans hS) (fun i hi =>
      ⟨(ht i (hGS hi)).1,(ht i (hGS hi)).2.1,(mem_filter.mp hi).2⟩)
    apply (sum_le_sum fun i hi => ?_).trans (hh.trans_eq (by dsimp [Q]; ring))
    apply div_le_div_of_nonneg_right _ (zero_le_one.trans (hZ _))
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (w4_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (ht i (hGS hi)).1) (by linarith)
  change (∑ i ∈ S, f i) ≤ (D+4*K)*(P^ε/R+Q)
  rw [hGF,hAB]
  have hslack : 0 ≤ D*(P^ε/R)+4*K*Q := by positivity
  calc _ ≤ D*Q+((P^ε*K)*(2/R)+(P^ε*(K/R))*2) := add_le_add hgood (add_le_add hbig hsmall)
       _ ≤ (D*Q+((P^ε*K)*(2/R)+(P^ε*(K/R))*2))+(D*(P^ε/R)+4*K*Q) :=
         le_add_of_nonneg_right hslack
       _ = _ := by ring

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticMonomial
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticWeight
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
/-- Quartic Weyl bound on rational arcs of an arbitrary fixed positive width. -/
theorem quartic_dichotomy_scaled {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {A L : ℕ},
      1 ≤ P → 0 ≤ θ → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^4)‖
      S ≤ C*P^(7/8+ε) ∨ ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧
        (q:ℝ)*(1+|θ-(a:ℝ)/q| *P^4) < ρ*P^(1/2:ℝ) ∧
        S ≤ C*w4 q*P/(1+|θ-(a:ℝ)/q| *P^4) := by
  obtain ⟨C,hC,hw⟩ := quartic_dichotomy hε
  let K : ℝ := 4^256*ρ^(-(1/4):ℝ)
  let B := max C (C*K)
  have hB : C ≤ B := le_max_left ..
  refine ⟨B,hC.trans_le hB,?_⟩
  intro P θ A L hP hθ hA hL
  have hp : 0 < P := zero_lt_one.trans_le hP
  rcases hw hP hθ hA hL with h|⟨a,q,hq,hcop,_,h⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hB (by positivity)))
  let t := |θ-(a:ℝ)/q| *P^4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 < 1+t := by linarith
  have hwn := w4_nonneg q
  by_cases hf : ρ*P^(1/2:ℝ) ≤ (q:ℝ)*(1+t)
  · left
    have hd := minor_weight_scaled hr hp hq ht hf
    have he : P^(7/8:ℝ) ≤ P^(7/8+ε) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    apply h.trans
    calc C*w4 q*P/(1+t) = C*(w4 q*P/(1+t)) := by ring
         _ ≤ C*(K*P^(7/8:ℝ)) := mul_le_mul_of_nonneg_left hd hC.le
         _ = (C*K)*P^(7/8:ℝ) := by ring
         _ ≤ B*P^(7/8+ε) := mul_le_mul (le_max_right ..) he (by positivity) (hC.trans_le hB).le
  · refine Or.inr ⟨a,q,hq,hcop,lt_of_not_ge hf,h.trans ?_⟩
    change C*w4 q*P/(1+t) ≤ B*w4 q*P/(1+t)
    gcongr

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley.QuarticMonomial
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticWeight
noncomputable section

private theorem norm_neg_phase (θ : ℝ) (A L : ℕ) :
    ‖∑ n ∈ Ioc A (A+L), e ((-θ)*(n:ℝ)^4)‖ = ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^4)‖ := by
  simp_rw [neg_mul,←star_e,←star_sum,norm_star]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
/-- A signed frequency version for the differences produced by bilinear Cauchy-Schwarz. -/
theorem quartic_signed {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {A L : ℕ},
      1 ≤ P → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^4)‖
      S ≤ C*P^(7/8+ε) ∨ ∃ (b : ℤ) (q : ℕ), 0 < q ∧ b.natAbs.Coprime q ∧
        (q:ℝ)*(1+|θ-(b:ℝ)/q| *P^4) < ρ*P^(1/2:ℝ) ∧
        S ≤ C*w4 q*P/(1+|θ-(b:ℝ)/q| *P^4) := by
  obtain ⟨C,hC,hw⟩ := quartic_dichotomy_scaled hr hε
  refine ⟨C,hC,?_⟩
  intro P θ A L hP hA hL
  by_cases hθ : 0 ≤ θ
  · rcases hw hP hθ hA hL with h|⟨a,q,hq,hc,hw',hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨(a:ℤ),q,hq,by simpa using hc,by simpa using hw',by simpa using hs⟩
  rcases hw hP (neg_nonneg.mpr (le_of_not_ge hθ)) hA hL with h|⟨a,q,hq,hc,hw',hs⟩
  · exact Or.inl (by simpa only [norm_neg_phase] using h)
  have hx : |θ-((-(a:ℤ):ℤ):ℝ)/q| = |(-θ)-(a:ℝ)/q| := by
    push_cast
    rw [←abs_neg ((-θ)-(a:ℝ)/q)]
    congr 1
    ring
  refine Or.inr ⟨-(a:ℤ),q,hq,by simpa using hc,?_,?_⟩
  · rw [hx]; exact hw'
  · rw [hx]; simpa only [norm_neg_phase] using hs

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley.Bilinear
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticMonomial KawadaWooley.QuarticWeight
noncomputable section

def pairFreq (α : ℝ) (p : ℕ × ℕ) := frequency 4 α p.1 p.2

def rectWeyl (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (p : ℕ × ℕ) :=
  ‖correlation 4 α M M' lo hi p.1 p.2‖

def rationalMass (M : ℕ) (θ : ℝ) (r : ℤ × ℕ) : ℝ :=
  w4 r.2/(1+|θ-(r.1:ℝ)/r.2| *(M:ℝ)^4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
/-- Only pairs with a small reduced denominator can exceed the Weyl threshold in the common interval. -/
theorem correlation_arcs {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) {M M' : ℕ} (lo hi : ℕ → ℕ), 0 < M → M' ≤ 2*M →
      ∃ r : ℕ × ℕ → ℤ × ℕ, ∀ p,
        C*(M:ℝ)^(7/8+ε) < rectWeyl α M M' lo hi p →
        0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
          ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^4) < ρ*(M:ℝ)^(1/2:ℝ) ∧
          rectWeyl α M M' lo hi p ≤ C*(M:ℝ)*rationalMass M (pairFreq α p) (r p) := by
  classical
  obtain ⟨C,hC,hw⟩ := quartic_signed hr hε
  refine ⟨C,hC,?_⟩
  intro α M M' lo hi hM hM'
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have heach (p : ℕ × ℕ) :
      ∃ r : ℤ × ℕ, C*(M:ℝ)^(7/8+ε) < rectWeyl α M M' lo hi p →
        0 < r.2 ∧ r.1.natAbs.Coprime r.2 ∧
          (r.2:ℝ)*(1+|pairFreq α p-(r.1:ℝ)/r.2| *(M:ℝ)^4) < ρ*(M:ℝ)^(1/2:ℝ) ∧
          rectWeyl α M M' lo hi p ≤ C*(M:ℝ)*rationalMass M (pairFreq α p) r := by
    by_cases hbig : C*(M:ℝ)^(7/8+ε) < rectWeyl α M M' lo hi p
    · let a := leftEnd M lo p.1 p.2
      let w := width M M' lo hi p.1 p.2
      have hwpos : 0 < w := by
        by_contra! hz
        have he : width M M' lo hi p.1 p.2 = 0 := Nat.eq_zero_of_le_zero hz
        simp [rectWeyl,correlation,he] at hbig
        exact (not_lt_of_ge (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hbig)
      have ha : M ≤ a := le_max_left ..
      have hab : a+w ≤ 2*M := by
        dsimp only [w,width] at hwpos
        dsimp only [a,w,width]
        omega
      have h := hw (θ := pairFreq α p) hMr
        (show (M:ℝ) ≤ (a:ℝ)+1 by exact_mod_cast (show M ≤ a+1 by omega))
        (show ((a+w:ℕ):ℝ) ≤ 2*(M:ℝ) by exact_mod_cast hab)
      rcases h with h|⟨b,q,hq,hc,hn,hh⟩
      · exact (not_lt_of_ge h hbig).elim
      · refine ⟨(b,q),fun _ => ⟨hq,hc,hn,hh.trans_eq ?_⟩⟩
        dsimp only [rationalMass]
        ring
    · exact ⟨(0,1),fun h => (hbig h).elim⟩
  choose r hs using heach
  exact ⟨r,hs⟩

end
end KawadaWooley.Bilinear
end

section
namespace KawadaWooley.Bilinear
open Finset KawadaWooley.QuarticWeight
noncomputable section

/-- Large correlation pairs in the actual, cut-off bilinear sum. -/
def largePairs (T : Finset ℕ) (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (B : ℝ) :=
  (T ×ˢ T).filter (fun p => B < rectWeyl α M M' lo hi p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem quartic_bilinear_arc_budget {ρ ε : ℝ} (hr : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) {M M' : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ)
      (a b : ℕ → ℂ), 0 < M → M' ≤ 2*M →
      let B := C*(M:ℝ)^(7/8+ε)
      let E := largePairs T α M M' lo hi B
      ∃ r : ℕ × ℕ → ℤ × ℕ,
        (∀ p ∈ E, 0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
          ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^4) < ρ*(M:ℝ)^(1/2:ℝ)) ∧
        ‖bilinear 4 α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
          (B*(∑ n ∈ T, ‖b n‖)^2+C*(M:ℝ)*∑ p ∈ E, ‖b p.1‖*‖b p.2‖*rationalMass M (pairFreq α p) (r p)) := by
  classical
  obtain ⟨C,hC,hw⟩ := correlation_arcs hr hε
  refine ⟨C,hC,?_⟩
  intro α M M' T lo hi a b hM hM'
  let B := C*(M:ℝ)^(7/8+ε)
  let V := rectWeyl α M M' lo hi
  let E := largePairs T α M M' lo hi B
  let W := fun p : ℕ × ℕ => ‖b p.1‖*‖b p.2‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW p : 0 ≤ W p := by dsimp [W]; positivity
  obtain ⟨r,hrat⟩ := hw α lo hi hM hM'
  let F := fun p => rationalMass M (pairFreq α p) (r p)
  have hb p (hp : p ∈ E) : B < V p := (mem_filter.mp hp).2
  refine ⟨r,fun p hp => ⟨(hrat p (hb p hp)).1,(hrat p (hb p hp)).2.1,(hrat p (hb p hp)).2.2.1⟩,?_⟩
  apply (bilinear_square_le 4 α M M' T lo hi a b).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  change (∑ n ∈ T, ∑ k ∈ T, W (n,k)*V (n,k)) ≤ B*(∑ n ∈ T, ‖b n‖)^2+C*M*(∑ p ∈ E, W p*F p)
  have he : ∑ p ∈ T ×ˢ T, W p = (∑ n ∈ T, ‖b n‖)^2 := by
    rw [sum_product,pow_two,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [W]
    rw [mul_sum]
  rw [←sum_product',←he,Finset.mul_sum,Finset.mul_sum]
  change (∑ p ∈ T ×ˢ T, W p*V p) ≤ _+(∑ p ∈ (T ×ˢ T).filter (fun p => B < V p), C*M*(W p*F p))
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases h : B < V p
  · rw [ite_eq_left h]
    have hsum : V p ≤ C*M*F p := (hrat p h).2.2.2
    apply (mul_le_mul_of_nonneg_left hsum (hW p)).trans
    nlinarith only [mul_nonneg hB (hW p)]
  · rw [ite_eq_right h,add_zero,mul_comm B]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hW p)

end
end KawadaWooley.Bilinear
end

section
namespace KawadaWooley.Bilinear
open Finset KawadaWooley.QuarticWeight
noncomputable section

theorem unsigned_pair_error (θ : ℝ) (b : ℤ) (q : ℕ) :
    abs (abs θ-(b.natAbs:ℝ)/q) ≤ abs (θ-(b:ℝ)/q) := by
  have hb : abs ((b:ℝ)/q) = (b.natAbs:ℝ)/q := by
    simp only [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  rw [←hb]
  exact abs_abs_sub_abs_le_abs_sub ..

theorem unsigned_pair_mass (M : ℕ) (θ : ℝ) (b : ℤ) (q : ℕ) :
    rationalMass M θ (b,q) ≤ w4 q/(1+abs (abs θ-(b.natAbs:ℝ)/q)*(M:ℝ)^4) := by
  apply div_le_div_of_nonneg_left (w4_nonneg _) (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (unsigned_pair_error θ b q)
    (pow_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ)) 4)) 1

/-- The absolute pair-frequency in primitive coordinates has positive dilation g⁴ l D(n,l). -/
theorem primitive_frequency {x y : ℕ} (hx : 0 < x) (hxy : x<y) {α : ℝ} (hα : 0 ≤ α) :
    let (g,n,l) := KawadaWooley.QuarticShift.coords x y
    abs (pairFreq α (x,y)) = (g:ℝ)^4*l*(KawadaWooley.QuarticShift.dividedDiff n l:ℝ)*α := by
  have h := KawadaWooley.QuarticShift.coords_spec hx hxy
  generalize he : KawadaWooley.QuarticShift.coords x y = t at h ⊢
  rcases t with ⟨g,n,l⟩
  obtain ⟨_,_,_,_,_,_,hp⟩ := h
  have hh : (x:ℝ)^4+((g:ℝ)^4*l)*(KawadaWooley.QuarticShift.dividedDiff n l:ℝ)=(y:ℝ)^4 := by exact_mod_cast hp
  dsimp only [pairFreq,frequency]
  have hp' : (x:ℝ)^4 ≤ (y:ℝ)^4 := pow_le_pow_left₀ (Nat.cast_nonneg x) (by exact_mod_cast hxy.le) 4
  rw [abs_mul,abs_of_nonneg hα,abs_of_nonpos (sub_nonpos.mpr hp')]
  linear_combination -α*hh

end
end KawadaWooley.Bilinear
end

section
namespace KawadaWooley.Bilinear
open Finset KawadaWooley.QuarticWeight
noncomputable section

/-- The rational-approximation condition in the off-diagonal shift estimate. -/
def orderedArc (M : ℕ) (α : ℝ) (p : ℕ × ℕ) (r : ℤ × ℕ) : Prop :=
  0 < r.2 ∧ r.1.natAbs.Coprime r.2 ∧
    (r.2:ℝ)*(1+|pairFreq α p-(r.1:ℝ)/r.2| *(M:ℝ)^4) < Real.sqrt M/16

private def swapRat (r : ℤ × ℕ) : ℤ × ℕ := (-r.1,r.2)

private theorem freq_swap (α : ℝ) (p : ℕ × ℕ) :
    pairFreq α p.swap = -pairFreq α p := by
  simp only [pairFreq,frequency,Prod.fst_swap,Prod.snd_swap]
  ring

private theorem error_swap (α : ℝ) (p : ℕ × ℕ) (r : ℤ × ℕ) :
    |pairFreq α p.swap-((swapRat r).1:ℝ)/(swapRat r).2| = |pairFreq α p-(r.1:ℝ)/r.2| := by
  dsimp only [swapRat]
  rw [freq_swap,Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]

private theorem mass_swap (M : ℕ) (α : ℝ) (p : ℕ × ℕ) (r : ℤ × ℕ) :
    rationalMass M (pairFreq α p.swap) (swapRat r) = rationalMass M (pairFreq α p) r := by
  unfold rationalMass
  rw [error_swap]
  rfl

private theorem arc_swap {M : ℕ} {α : ℝ} {p : ℕ × ℕ} {r : ℤ × ℕ}
    (h : orderedArc M α p r) : orderedArc M α p.swap (swapRat r) := by
  obtain ⟨hq,hc,he⟩ := h
  refine ⟨hq,by simpa [swapRat] using hc,?_⟩
  rw [error_swap]
  exact he

/-- A reduced fraction meeting the exceptional cutoff at zero frequency must be 0/1. -/
private theorem mass_diag {M : ℕ} {α : ℝ} {p : ℕ × ℕ} {r : ℤ × ℕ}
    (hM : 0<M) (he : p.1=p.2) (h : orderedArc M α p r) :
    rationalMass M (pairFreq α p) r = 1 := by
  have hz : pairFreq α p = 0 := by simp [pairFreq,frequency,he]
  rcases r with ⟨a,q⟩
  obtain ⟨hq,hc,herr⟩ := h
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hM' : (1:ℝ)≤M := by exact_mod_cast hM
  change (q:ℝ)*(1+|pairFreq α p-(a:ℝ)/q| *(M:ℝ)^4) < Real.sqrt M/16 at herr
  rw [hz,zero_sub,abs_neg,abs_div,abs_of_pos hq'] at herr
  have hid : (q:ℝ)*(1+|(a:ℝ)|/q*(M:ℝ)^4) = q+|(a:ℝ)| * (M:ℝ)^4 := by field_simp [hq'.ne']
  rw [hid] at herr
  have hroot : Real.sqrt M ≤ (M:ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hM')
  have hpow : (M:ℝ) ≤ (M:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM' (by decide : 1≤4)
  have ha : a=0 := by
    by_contra hh
    have hab : (1:ℝ) ≤ |(a:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1:ℤ)≤|a| by have : 0 < |a| := abs_pos.mpr hh; omega)
    have hprod := mul_le_mul_of_nonneg_right hab (by positivity : (0:ℝ)≤(M:ℝ)^4)
    linarith
  subst a
  have hq1 : q=1 := by simpa using hc
  simp [rationalMass,hz,hq1]

private theorem mass_nonneg (M : ℕ) (θ : ℝ) (r : ℤ × ℕ) : 0 ≤ rationalMass M θ r :=
  div_nonneg (w4_nonneg _) (by positivity)

private theorem pair_box {T : Finset ℕ} {N : ℝ} (ht : ∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N)
    {p : ℕ × ℕ} (hp : p ∈ T ×ˢ T) (ho : p.1<p.2) :
    0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hxy : (0:ℝ)<p.2 := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt ho)
  have hN : 0<N := by linarith only [hxy,(ht _ hy).2]
  exact ⟨Nat.cast_pos.mp (hN.trans_le (ht _ hx).1),ho,(ht _ hx).1,(ht _ hy).2⟩

/-- The two orientations of an exceptional pair use independent signed numerators.
After reversing a decreasing pair, both its mass and its admissibility are preserved. -/
theorem ordered_mass_split {M : ℕ} {N α L : ℝ} {T : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {r : ℕ × ℕ → ℤ × ℕ} (hM : 0<M) (hT : ∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N)
    (hE : E ⊆ T ×ˢ T) (hr : ∀ p ∈ E, orderedArc M α p (r p))
    (hL : ∀ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℤ × ℕ),
      (∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N) →
      (∀ p ∈ S, orderedArc M α p (v p)) →
        (∑ p ∈ S, rationalMass M (pairFreq α p) (v p)) ≤ L) :
    (∑ p ∈ E, rationalMass M (pairFreq α p) (r p)) ≤ T.card+2*L := by
  classical
  let F := fun p => rationalMass M (pairFreq α p) (r p)
  let D := E.filter (fun p => p.1=p.2)
  let U := E.filter (fun p => p.1<p.2)
  let V := E.filter (fun p => p.2<p.1)
  have hp : (∑ p ∈ E, F p) = (∑ p ∈ D, F p)+(∑ p ∈ U, F p)+(∑ p ∈ V, F p) := by
    simp only [D,U,V,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]
  have hd : (∑ p ∈ D, F p) ≤ T.card := by
    have he : (∑ p ∈ D, F p) = D.card := by
      calc _ = ∑ _p ∈ D, (1:ℝ) := sum_congr rfl (fun p hp =>
              mass_diag hM (mem_filter.mp hp).2 (hr p (mem_filter.mp hp).1))
           _ = _ := by simp
    rw [he]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (hE (mem_filter.mp hp).1)).1
    · intro p hp q hq he
      exact Prod.ext he (by rw [← (mem_filter.mp hp).2,← (mem_filter.mp hq).2]; exact he)
  have hu : (∑ p ∈ U, F p) ≤ L := hL U r
    (fun p hp => pair_box hT (hE (mem_filter.mp hp).1) (mem_filter.mp hp).2)
    (fun p hp => hr p (mem_filter.mp hp).1)
  let S := V.image Prod.swap
  let v := fun p : ℕ × ℕ => swapRat (r p.swap)
  have hv : (∑ p ∈ V, F p) ≤ L := by
    have hbox : ∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N := by
      rintro _ hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨he,ho⟩ := mem_filter.mp hq
      have h := mem_product.mp (hE he)
      exact pair_box hT (mem_product.mpr ⟨h.2,h.1⟩) ho
    have harc : ∀ p ∈ S, orderedArc M α p (v p) := by
      rintro _ hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact arc_swap (hr _ (mem_filter.mp hq).1)
    have hs := hL S v hbox harc
    rw [show S = V.image Prod.swap from rfl, sum_image (fun p _ q _ he => Prod.swap_injective he)] at hs
    simpa only [v,Prod.swap_swap,mass_swap,F] using hs
  change (∑ p ∈ E, F p) ≤ _
  rw [hp]
  linarith only [hd,hu,hv]

/-- A single positive ordered-pair bound controls both off-diagonal orientations
in the original cutoff bilinear sum. Diagonal pairs contribute at most one per
index before applying the coefficient bound. -/
theorem quartic_bilinear_ordered_budget {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (α N : ℝ) {M M' : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ)
      (a b : ℕ → ℂ) (K L : ℝ), 0<M → M'≤2*M → 0≤K →
      (∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T, ‖b n‖≤K) →
      (∀ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℤ × ℕ),
        (∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N) →
        (∀ p ∈ S, orderedArc M α p (v p)) →
          (∑ p ∈ S, rationalMass M (pairFreq α p) (v p)) ≤ L) →
      let B := C*(M:ℝ)^(7/8+ε)
      ‖bilinear 4 α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
        (B*(K*T.card)^2+C*(M:ℝ)*K^2*(T.card+2*L)) := by
  classical
  obtain ⟨C,hC,H⟩ := quartic_bilinear_arc_budget (ρ := 1/16) (by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro α N M M' T lo hi a b K L hM hM' hK hT hb hL
  let B := C*(M:ℝ)^(7/8+ε)
  let E := largePairs T α M M' lo hi B
  obtain ⟨r,hr,hbil⟩ := H α T lo hi a b hM hM'
  have hE : E ⊆ T ×ˢ T := filter_subset _ _
  have harc (p : ℕ × ℕ) (hp : p ∈ E) : orderedArc M α p (r p) := by
    obtain ⟨hq,hc,he⟩ := hr p hp
    refine ⟨hq,hc,?_⟩
    rw [Real.sqrt_eq_rpow]
    linarith only [he]
  have hsum := ordered_mass_split hM hT hE harc hL
  have hnorm : (∑ n ∈ T, ‖b n‖) ≤ K*T.card := calc
    _ ≤ ∑ _n ∈ T, K := sum_le_sum hb
    _ = _ := by simp [mul_comm]
  have hweighted :
      (∑ p ∈ E, ‖b p.1‖*‖b p.2‖*rationalMass M (pairFreq α p) (r p)) ≤
        K^2*(T.card+2*L) := by
    calc
      _ ≤ ∑ p ∈ E, K^2*rationalMass M (pairFreq α p) (r p) := by
        apply sum_le_sum
        intro p hp
        have hh := mem_product.mp (hE hp)
        apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
        rw [sq]
        exact mul_le_mul (hb p.1 hh.1) (hb p.2 hh.2) (norm_nonneg _) hK
      _ = K^2*∑ p ∈ E, rationalMass M (pairFreq α p) (r p) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  apply hbil.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  change B*(∑ n ∈ T, ‖b n‖)^2+C*M*(∑ p ∈ E, ‖b p.1‖*‖b p.2‖*rationalMass M (pairFreq α p) (r p))
    ≤ B*(K*T.card)^2+C*M*K^2*(T.card+2*L)
  rw [mul_assoc (C*M) (K^2)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun n _ => norm_nonneg (b n)) hnorm 2)
      (show 0 ≤ B by dsimp [B]; positivity)
  · exact mul_le_mul_of_nonneg_left hweighted (by positivity)

end
end KawadaWooley.Bilinear
end

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- Endpoint damping for the reduced modulus t/(t,l), with an explicit divisor-count cost. -/
theorem shift_weight_damped {t : ℕ} (ht : 0 < t) (L : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (∑ l ∈ Icc 1 L, w4 (t/t.gcd l)/(1+Z*l)) ≤
      (t.divisors.card:ℝ)^3*w4 t*((L:ℝ)/(1+Z*L))*(1+Real.log L) := by
  let A := (t.divisors.card:ℝ)^2*w4 t
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (w4_nonneg _)
  have hw (l : ℕ) : w4 (t/t.gcd l) ≤ A*((t.gcd l:ℕ):ℝ) := by
    have hd0 := Nat.gcd_pos_of_pos_left l ht
    have hvd : v4 (t.gcd l) ∣ t.gcd l := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (4:ℕ) ≠ 0)).mp
      (dvd_pow_self _ (by decide))
    have hv : (v4 (t.gcd l):ℝ) ≤ t.gcd l := by exact_mod_cast Nat.le_of_dvd hd0 hvd
    calc _ ≤ (t.divisors.card:ℝ)^2*(v4 (t.gcd l):ℝ)*w4 t := weight_divisor_bound ht (Nat.gcd_dvd_left ..)
         _ = A*(v4 (t.gcd l):ℝ) := by dsimp [A]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hv hA
  calc _ ≤ ∑ l ∈ Icc 1 L, A*((t.gcd l:ℝ)/(1+Z*l)) := by
           apply sum_le_sum
           intro l _
           rw [← mul_div_assoc]
           exact div_le_div_of_nonneg_right (hw l) (by positivity)
       _ = A*(∑ l ∈ Icc 1 L, (t.gcd l:ℝ)/(1+Z*l)) := (Finset.mul_sum ..).symm
       _ ≤ A*(((L:ℝ)/(1+Z*L))*(t.divisors.card:ℝ)*(1+Real.log L)) :=
         mul_le_mul_of_nonneg_left (KawadaWooley.QuarticPruning.sum_gcd_damped ht hZ) hA
       _ = _ := by dsimp [A]; ring

/-- The damped sum over the filtered shifts in (3.16), uniformly for real L ≥ 1. -/
theorem shift_weight_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℕ} (L Z : ℝ) (S : Finset ℕ), 0 < t → 1 ≤ L → 0 ≤ Z →
      S ⊆ Icc 1 ⌊L⌋₊ →
      (∑ l ∈ S, w4 (t/t.gcd l)/(1+Z*l)) ≤
        C*(t:ℝ)^ε*w4 t*(L/(1+Z*L))*(1+Real.log L) := by
  obtain ⟨C,hC,hd⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (show 0 < ε/3 by positivity)
  refine ⟨C^3,pow_pos hC _,?_⟩
  intro t L Z S ht hL hZ hS
  let N := ⌊L⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hL)
  have hNr : (N:ℝ) ≤ L := Nat.floor_le (zero_le_one.trans hL)
  have hNpos : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hlog : 1+Real.log N ≤ 1+Real.log L := add_le_add le_rfl (Real.log_le_log hNpos hNr)
  have hlog0 : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hfrac : (N:ℝ)/(1+Z*N) ≤ L/(1+Z*L) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hNr]
  have hcard : (t.divisors.card:ℝ)^3 ≤ C^3*(t:ℝ)^ε := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd t ht) 3).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 2
    norm_num
  apply (sum_le_sum_of_subset_of_nonneg hS fun l _ _ => div_nonneg (w4_nonneg _) (by positivity)).trans
  apply (shift_weight_damped ht N hZ).trans
  have hweight := mul_le_mul_of_nonneg_right hcard (w4_nonneg t)
  have hprod := mul_le_mul hweight hfrac (by positivity) (mul_nonneg (by positivity) (w4_nonneg t))
  exact mul_le_mul hprod hlog hlog0 (mul_nonneg (mul_nonneg (by positivity) (w4_nonneg t)) (by positivity))

/-- The primitive-shift normalization of (3.16) and (3.17), with N = P/(2M).
Take β = |n₀⁴ α − d/t| for the approximant to the dilated frequency. -/
theorem shift_weight_paper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t n₀ : ℕ} {P M N β : ℝ} (S : Finset ℕ),
      0 < t → 0 < n₀ → 2 ≤ P → 1 ≤ M → 0 < N → 2*M*N=P → 0 ≤ β →
      (n₀:ℝ) ≤ 4*N → S ⊆ Icc 1 ⌊4*N/n₀⌋₊ →
      (∑ l ∈ S, (P/n₀)*w4 (t/t.gcd l)/(1+(P^3*M*β/(n₀:ℝ)^3)*l)) ≤
        C*(t:ℝ)^ε*w4 t*(P*N/(n₀:ℝ)^2)*(1+Real.log (2*P))/(1+(P^4/(n₀:ℝ)^4)*β) := by
  obtain ⟨C,hC,hw⟩ := shift_weight_average hε
  refine ⟨4*C,by positivity,?_⟩
  intro t n₀ P M N β S ht hn hP hM hN hscale hβ hcut hS
  have hn' : 0 < (n₀:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n₀:ℝ) := by exact_mod_cast hn
  have hp : 0 < P := by linarith
  let L := 4*N/n₀
  let Z := P^3*M*β/(n₀:ℝ)^3
  have hL : 1 ≤ L := (one_le_div hn').mpr hcut
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hLmax : L ≤ 2*P := by
    apply (div_le_self (by positivity : 0 ≤ 4*N) hn1).trans
    rw [← hscale]
    nlinarith only [mul_le_mul_of_nonneg_right hM hN.le]
  have hlog : 1+Real.log L ≤ 1+Real.log (2*P) := add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hL) hLmax)
  have hdecay : Z*L=2*(P^4/(n₀:ℝ)^4)*β := by
    dsimp [Z,L]
    rw [← hscale]
    ring
  have hden : 1+(P^4/(n₀:ℝ)^4)*β ≤ 1+Z*L := by rw [hdecay]; nlinarith only [show 0 ≤ P^4/(n₀:ℝ)^4*β by positivity]
  have hden0 : 0 < 1+(P^4/(n₀:ℝ)^4)*β := by positivity
  have hfrac := div_le_div_of_nonneg_left (zero_le_one.trans hL) hden0 hden
  have hs := hw L Z S ht hL hZ hS
  have hwt : 0 ≤ C*(t:ℝ)^ε*w4 t := mul_nonneg (by positivity) (w4_nonneg _)
  calc _ = (P/n₀)*∑ l ∈ S, w4 (t/t.gcd l)/(1+Z*l) := by
           rw [Finset.mul_sum]
           apply sum_congr rfl
           intro l _
           dsimp [Z]
           ring
       _ ≤ (P/n₀)*(C*(t:ℝ)^ε*w4 t*(L/(1+Z*L))*(1+Real.log L)) :=
         mul_le_mul_of_nonneg_left hs (by positivity)
       _ ≤ (P/n₀)*(C*(t:ℝ)^ε*w4 t*(L/(1+(P^4/(n₀:ℝ)^4)*β))*(1+Real.log (2*P))) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply mul_le_mul (mul_le_mul_of_nonneg_left hfrac hwt) hlog
           · linarith [Real.log_nonneg hL]
           · exact mul_nonneg hwt (div_nonneg (zero_le_one.trans hL) hden0.le)
       _ = _ := by dsimp [L]; ring

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.QuarticRootFiber
noncomputable section
open scoped Classical

private theorem mem_roots {G : Type*} [CommGroup G] [Fintype G] (x : G) :
    x ∈ fourthRoots G ↔ x^4 = 1 := by simp [fourthRoots]

def solutions (N l d : ℕ) :=
  (Icc 1 N).filter (fun n => n.Coprime l ∧ d ∣ dividedDiff n l)

/-- Each fourth root contributes at most one congruence class modulo d/gcd(d,l). -/
theorem root_classes {d : ℕ} [NeZero d] (N l : ℕ) :
    (solutions N l d).card ≤ (N/(d/d.gcd l)+1)*(fourthRoots (ZMod d)ˣ).card := by
  let S := solutions N l d
  let k := d/d.gcd l
  have hex (n : ℕ) (hn : n ∈ S) := exists_rotation (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
  let y := fun n => if h : n ∈ S then (hex n h).choose else 1
  have hy {n : ℕ} (hn : n ∈ S) : (y n)^4=1 ∧ ((y n : (ZMod d)ˣ):ZMod d)*n=(n:ZMod d)+l := by
    simpa only [y,dif_pos hn] using (hex n hn).choose_spec
  have hinj : S.card ≤ ((range (N/k+1)) ×ˢ fourthRoots (ZMod d)ˣ).card := by
    apply card_le_card_of_injOn (fun n => (n/k,y n))
    · intro n hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2)),
        (mem_roots _).mpr (hy hn).1⟩
    · intro n hn m hm hpair
      have hdiv : n/k=m/k := congrArg Prod.fst hpair
      have he : y n=y m := congrArg Prod.snd hpair
      have hy' : ((y n : (ZMod d)ˣ):ZMod d)*m=(m:ZMod d)+l := he ▸ (hy hm).2
      have hmod : n ≡ m [MOD k] := same_rotation (NeZero.pos d) (y n) (hy hn).2 hy'
      calc n = n % k+k*(n/k) := (Nat.mod_add_div n k).symm
           _ = m % k+k*(m/k) := congrArg₂ (· + ·) hmod (congrArg (fun t => k*t) hdiv)
           _ = m := Nat.mod_add_div m k
  simpa only [card_product,card_range,S,k] using hinj

/-- Number of divided differences divisible by d among primitive shifts up to N. -/
theorem solution_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N l d : ℕ) [NeZero d],
      ((solutions N l d).card:ℝ) ≤ C*(d:ℝ)^ε*(1+4*(N:ℝ)/d) := by
  obtain ⟨C,hC,hf⟩ := unit_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro N l d _
  by_cases he : (solutions N l d).Nonempty
  · obtain ⟨n,hn⟩ := he
    have h4 := gcd_shift_divides_four (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
    let g := d.gcd l
    let k := d/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos d)
    have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hgg : g ∣ d := Nat.gcd_dvd_left _ _
    have hk : k*g=d := Nat.div_mul_cancel hgg
    have h4' : (g:ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 4) h4
    have hq : ((N/k:ℕ):ℝ) ≤ 4*(N:ℝ)/d := by
      apply (le_div_iff₀ hd).mpr
      have hh : (N/k)*k ≤ N := Nat.div_mul_le_self ..
      have hhr : ((N/k:ℕ):ℝ)*k ≤ N := by exact_mod_cast hh
      calc ((N/k:ℕ):ℝ)*d = (((N/k:ℕ):ℝ)*k)*g := by rw [←hk,Nat.cast_mul]; ring
           _ ≤ (N:ℝ)*4 := mul_le_mul hhr h4' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
           _ = _ := mul_comm ..
    have hr : ((fourthRoots (ZMod d)ˣ).card:ℝ) ≤ C*(d:ℝ)^ε := by
      convert hf d (1:(ZMod d)ˣ) using 3
      ext x
      simp [fourthRoots]
    have hh : ((solutions N l d).card:ℝ) ≤ (((N/k:ℕ):ℝ)+1)*((fourthRoots (ZMod d)ˣ).card:ℝ) := by
      exact_mod_cast root_classes N l
    apply hh.trans
    rw [mul_comm (C*_)]
    exact mul_le_mul (by linarith only [hq]) hr (Nat.cast_nonneg _) (by positivity)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.QuarticWeight
noncomputable section
open scoped Classical

private theorem sum_classes (N l s : ℕ) (hs : 0 < s) :
    let T := (Icc 1 N).filter (fun n => n.Coprime l)
    (∑ n ∈ T, w4 (s/(s.gcd (dividedDiff n l)))) ≤
      ∑ d ∈ s.divisors, w4 (s/d)*((solutions N l d).card:ℝ) := by
  intro T
  have hm : ∀ n ∈ T, s.gcd (dividedDiff n l) ∈ s.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hs.ne'⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro d hd
  let F := T.filter (fun n => s.gcd (dividedDiff n l)=d)
  have hsub : F ⊆ solutions N l d := by
    intro n hn
    obtain ⟨hnt,he⟩ := mem_filter.mp hn
    obtain ⟨hi,hc⟩ := mem_filter.mp hnt
    exact mem_filter.mpr ⟨hi,hc,he ▸ Nat.gcd_dvd_right s (dividedDiff n l)⟩
  calc _ = ∑ n ∈ F, w4 (s/d) := sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
       _ = w4 (s/d)*(F.card:ℝ) := by simp [mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (w4_nonneg _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 700000 in
/-- The sum of reduced quartic weights over primitive shifts, as in (3.11). -/
theorem divided_weight_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N l s : ℕ, 0 < s →
      (∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime l), w4 (s/(s.gcd (dividedDiff n l)))) ≤
        C*(s:ℝ)^ε*(1+(N:ℝ)*w4 s) := by
  obtain ⟨A,hA,hcnt⟩ := solution_count (half_pos hε)
  obtain ⟨B,hB,hw⟩ := divisor_average_linear (half_pos hε)
  obtain ⟨D,hD,hdv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow (half_pos hε)
  let K : ℝ := 4^256
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨A*(K*D+4*B),by positivity,?_⟩
  intro N l s hs
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  let z := (s:ℝ)^(ε/2)
  have hz : 0 < z := Real.rpow_pos_of_pos hs' _
  have hsq : z*z = (s:ℝ)^ε := by dsimp [z]; rw [←Real.rpow_add hs']; congr 1; ring
  have hrow (d : ℕ) (hd : d ∈ s.divisors) : ((solutions N l d).card:ℝ) ≤ A*z*(1+4*(N:ℝ)/d) := by
    have hd0 := Nat.pos_of_mem_divisors hd
    haveI : NeZero d := ⟨hd0.ne'⟩
    apply (hcnt N l d).trans
    gcongr
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_dvd hs (Nat.mem_divisors.mp hd).1) (half_pos hε).le
  have hu : (∑ d ∈ s.divisors, w4 (s/d)) ≤ K*D*z := by
    calc _ ≤ ∑ d ∈ s.divisors, K := by
                apply sum_le_sum
                intro d hd
                have hd0 := Nat.pos_of_mem_divisors hd
                have hn := Nat.div_pos (Nat.le_of_dvd hs (Nat.mem_divisors.mp hd).1) hd0
                have h1 : 1 ≤ ((s/d:ℕ):ℝ) := by exact_mod_cast hn
                apply (w4_bounds hn).2.trans
                exact mul_le_of_le_one_right hK.le (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
         _ = K*(s.divisors.card:ℝ) := by simp [mul_comm]
         _ ≤ K*(D*z) := mul_le_mul_of_nonneg_left (hdv s hs) hK.le
         _ = _ := by ring
  apply (sum_classes N l s hs).trans
  calc _ ≤ ∑ d ∈ s.divisors, w4 (s/d)*(A*z*(1+4*(N:ℝ)/d)) :=
            sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hrow d hd) (w4_nonneg _)
       _ = A*z*((∑ d ∈ s.divisors, w4 (s/d))+4*N*∑ d ∈ s.divisors, w4 (s/d)/(d:ℝ)) := by
            simp only [mul_add,mul_sum,←sum_add_distrib]
            apply sum_congr rfl
            intro d _
            ring
       _ ≤ A*z*(K*D*z+4*N*(B*z*w4 s)) :=
            mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul_of_nonneg_left (hw s hs) (by positivity))) (by positivity)
       _ ≤ A*(K*D+4*B)*(z*z)*(1+(N:ℝ)*w4 s) := by
            have hw0 := w4_nonneg s
            nlinarith only [show 0 ≤ A*K*D*(z*z)*N*w4 s by positivity,show 0 ≤ 4*A*B*(z*z) by positivity]
       _ = _ := by rw [hsq]

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.QuarticWeight
noncomputable section
open scoped Classical

theorem diff_bounds (n l : ℕ) : 4*n^3 ≤ dividedDiff n l ∧ dividedDiff n l ≤ 4*(n+l)^3 := by
  unfold dividedDiff
  constructor <;> nlinarith only [Nat.zero_le (n^2*l),Nat.zero_le (n*l^2),Nat.zero_le (l^3)]

/-- Summing the resonant rows after their reduced fractions have been identified. -/
theorem matched_shift_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s c N l : ℕ} (T : Finset ℕ) (r b : ℕ → ℕ) {θ H U Y : ℝ},
      0 < s → c.Coprime s → 0 < H → 0 < U → 0 ≤ Y → (s:ℝ)*U ≤ H →
      T ⊆ (Icc 1 N).filter (fun n => n.Coprime l) →
      (∀ n ∈ T, let D := (dividedDiff n l:ℝ)
        0 < r n ∧ (b n).Coprime (r n) ∧ Y ≤ D ∧ D*|(s:ℝ)*θ-c| ≤ 1/U ∧
        (r n:ℝ)*(1+|D*θ-(b n:ℝ)/r n| *H) < U) →
      (∑ n ∈ T, w4 (r n)/(1+|(dividedDiff n l:ℝ)*θ-(b n:ℝ)/r n| *H)) ≤
        C*(s:ℝ)^ε*(1+(N:ℝ)*w4 s)/(1+Y*|θ-(c:ℝ)/s| *H) := by
  obtain ⟨C,hC,hw⟩ := divided_weight_average hε
  refine ⟨C,hC,?_⟩
  intro s c N l T r b θ H U Y hs hc hH hU hY hsU hsub hall
  have hden : 0 < 1+Y*|θ-(c:ℝ)/s| *H := by positivity
  calc
    _ ≤ ∑ n ∈ T, w4 (s/(s.gcd (dividedDiff n l)))/(1+Y*|θ-(c:ℝ)/s| *H) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hr,hb,hy,hd,hnear⟩ := hall n hn
        have hh := (lock_shift hs hr hc hb hH hU hd hsU hnear).2
        rw [hh,Nat.gcd_comm (dividedDiff n l) s]
        exact div_le_div_of_nonneg_left (w4_nonneg _) hden (by gcongr)
    _ = (∑ n ∈ T, w4 (s/(s.gcd (dividedDiff n l))))/(1+Y*|θ-(c:ℝ)/s| *H) := (sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right
         ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => w4_nonneg _)).trans (hw N l s hs)) hden.le

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.QuarticWeight
noncomputable section
open scoped Classical

/-- Primitive quartic shifts with n+l ≤ 4M share a single reduced rational approximation for each l. -/
theorem shifted_sum_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M θ : ℝ} (hM : 1 ≤ M) (hθ : 0 ≤ θ),
      ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ 16*M^3*Real.sqrt M ∧
      |(s:ℝ)*θ-c| ≤ 1/(16*M^3*Real.sqrt M) ∧
      ∀ {N l : ℕ} (T : Finset ℕ) (b r : ℕ → ℕ) {Y : ℝ}, 0 ≤ Y →
      T ⊆ (Icc 1 N).filter (fun n => n.Coprime l) →
      (∀ n ∈ T, ((n+l:ℕ):ℝ) ≤ 4*M ∧ Y ≤ (dividedDiff n l:ℝ) ∧
        0 < r n ∧ (b n).Coprime (r n) ∧
        (r n:ℝ)*(1+|(dividedDiff n l:ℝ)*θ-(b n:ℝ)/r n| *M^4) < Real.sqrt M/16) →
      (∑ n ∈ T, w4 (r n)/(1+|(dividedDiff n l:ℝ)*θ-(b n:ℝ)/r n| *M^4)) ≤
        C*(s:ℝ)^ε*(1+(N:ℝ)*w4 s)/(1+Y*|θ-(c:ℝ)/s| *M^4) := by
  obtain ⟨C,hC,hw⟩ := matched_shift_sum hε
  refine ⟨C,hC,?_⟩
  intro M θ hM hθ
  have hM0 := zero_lt_one.trans_le hM
  let J := 16*M^3*Real.sqrt M
  let U := Real.sqrt M/16
  have hU : 0 < U := by dsimp [U]; positivity
  have hJ : 1 ≤ J := by
    have hroot : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
    dsimp [J]
    calc (1:ℝ) ≤ M^3*Real.sqrt M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hroot
         _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hM0.le 3) (Real.sqrt_nonneg M)]
  have hJ0 := zero_lt_one.trans_le hJ
  have hsU : J*U=M^4 := by
    dsimp [J,U]
    nlinarith only [congrArg (fun z : ℝ => M^3*z) (Real.sq_sqrt hM0.le)]
  obtain ⟨c,s,hs,hc,hden,he⟩ := approximant hθ hJ
  refine ⟨c,s,hs,hc,hden,he,?_⟩
  intro N l T b r Y hY hsub hall
  apply hw T r b hs hc (pow_pos hM0 4) hU hY ((mul_le_mul_of_nonneg_right hden hU.le).trans_eq hsU) hsub
  intro n hn
  obtain ⟨hsize,hy,hr,hb,hnear⟩ := hall n hn
  refine ⟨hr,hb,hy,?_,hnear⟩
  have hmax : (dividedDiff n l:ℝ) ≤ 256*M^3 := by
    have hh : (dividedDiff n l:ℝ) ≤ 4*((n+l:ℕ):ℝ)^3 := by exact_mod_cast (diff_bounds n l).2
    apply hh.trans
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (n+l) : (0:ℝ) ≤ ((n+l:ℕ):ℝ)) hsize 3]
  apply (mul_le_mul hmax he (abs_nonneg _) (by positivity)).trans
  rw [mul_one_div,div_le_div_iff₀ hJ0 hU,one_mul]
  dsimp [U,J]
  ring_nf <;> exact le_rfl

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.QuarticWeight KawadaWooley.Bilinear
noncomputable section

/-- The primitive variable n lies above N/g. Its divided difference has scale (N/g)^3. -/
theorem primitive_row_scale {U : ℝ} {n l : ℕ} (hU : 0 ≤ U) (hn : U ≤ n) :
    4*U^3 ≤ (dividedDiff n l : ℝ) := by
  have h : 4*(n:ℝ)^3 ≤ (dividedDiff n l:ℝ) := by exact_mod_cast (diff_bounds n l).1
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hn 3) (by norm_num : (0:ℝ) ≤ 4)).trans h

theorem primitive_fiber_frequency {α : ℝ} (hα : 0 ≤ α) (g l n : ℕ) :
    abs (pairFreq α (g*n,g*(n+l))) =
      (dividedDiff n l:ℝ)*((g:ℝ)^4*l*α) := by
  have hh : (n:ℝ)^4+(l:ℝ)*(dividedDiff n l:ℝ)=((n:ℝ)+l)^4 := by exact_mod_cast (shifted_fourth n l).symm
  have hle : ((g*n:ℕ):ℝ)^4 ≤ ((g*(n+l):ℕ):ℝ)^4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg (g*n)) (by exact_mod_cast Nat.mul_le_mul_left g (Nat.le_add_right n l)) 4
  dsimp only [pairFreq,frequency]
  rw [abs_mul,abs_of_nonneg hα,abs_of_nonpos (sub_nonpos.mpr hle)]
  push_cast
  linear_combination -α*(g:ℝ)^4*hh

/-- A single fraction controls the full row of exceptional pairs with a fixed gcd and shift.
The width U is the scale of the smaller primitive coordinate (the original scale divided by g). -/
theorem primitive_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} {U α : ℝ} (g l : ℕ) (hM : 0 < M)
      (hU : 0 ≤ U) (hUM : U ≤ M) (hα : 0 ≤ α),
      let θ := (g:ℝ)^4*l*α
      ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ 16*(M:ℝ)^3*Real.sqrt M ∧
        |(s:ℝ)*θ-c| ≤ 1/(16*(M:ℝ)^3*Real.sqrt M) ∧
        ∀ (T : Finset ℕ) (r : ℕ → ℤ × ℕ),
        (∀ n ∈ T, 0 < n ∧ n.Coprime l ∧ U ≤ n ∧ ((n+l:ℕ):ℝ) ≤ 4*U ∧
          0 < (r n).2 ∧ (r n).1.natAbs.Coprime (r n).2 ∧
          ((r n).2:ℝ)*(1+|pairFreq α (g*n,g*(n+l))-((r n).1:ℝ)/(r n).2| *
            (M:ℝ)^4) < Real.sqrt M/16) →
        (∑ n ∈ T, rationalMass M (pairFreq α (g*n,g*(n+l))) (r n)) ≤
          C*(s:ℝ)^ε*(1+(⌊4*U⌋₊:ℝ)*w4 s)/(1+4*U^3*|θ-(c:ℝ)/s| *(M:ℝ)^4) := by
  obtain ⟨C,hC,hw⟩ := shifted_sum_cutoff hε
  refine ⟨C,hC,?_⟩
  intro M U α g l hM hU hUM hα
  let θ := (g:ℝ)^4*l*α
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
  obtain ⟨c,s,hs,hcs,hden,herr,hrow⟩ := hw hM' (show 0 ≤ θ by dsimp [θ]; positivity)
  refine ⟨c,s,hs,hcs,hden,herr,?_⟩
  intro T r hall
  let f := fun n => pairFreq α (g*n,g*(n+l))
  have hf n : |f n| = (dividedDiff n l:ℝ)*θ := primitive_fiber_frequency hα g l n
  have hsub : T ⊆ (Icc 1 ⌊4*U⌋₊).filter (fun n => n.Coprime l) := by
    intro n hn
    obtain ⟨hn',hc,_,hnl,_⟩ := hall n hn
    have hle : (n:ℝ) ≤ ((n+l:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n l
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn',Nat.le_floor (hle.trans hnl)⟩,hc⟩
  apply le_trans (sum_le_sum fun n (_ : n ∈ T) => unsigned_pair_mass M (f n) (r n).1 (r n).2)
  simp only [hf]
  apply hrow T (fun n => (r n).1.natAbs) (fun n => (r n).2) (show 0 ≤ 4*U^3 by positivity) hsub
  intro n hn
  obtain ⟨_,_,hmin,hmax,hr,hc,he⟩ := hall n hn
  refine ⟨hmax.trans (by linarith),primitive_row_scale hU hmin,hr,hc,?_⟩
  have h := unsigned_pair_error (f n) (r n).1 (r n).2
  rw [hf] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ)) 4)) 1) (Nat.cast_nonneg (r n).2)) he

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.Bilinear KawadaWooley.QuarticWeight
noncomputable section

def primitiveWidth (N : ℝ) (k : ℕ × ℕ) := N/k.1
def shiftFreq (α : ℝ) (k : ℕ × ℕ) := (k.1:ℝ)^4*k.2*α

/-- The off-diagonal exceptional mass, with one reduced fraction for each gcd and shift.
The damping uses the primitive width, including the cube of the gcd in the denominator. -/
theorem off_diagonal_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} {N α : ℝ} (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℤ × ℕ),
      0 < M → 0 ≤ N → N ≤ M → 0 ≤ α →
      (∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2 ∧ N ≤ p.1 ∧ (p.2:ℝ) ≤ 4*N) →
      (∀ p ∈ S, 0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
        ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^4) < Real.sqrt M/16) →
      ∃ c s : ℕ × ℕ → ℕ,
        (∀ k, 0 < s k ∧ (c k).Coprime (s k) ∧ (s k:ℝ) ≤ 16*(M:ℝ)^3*Real.sqrt M ∧
          |(s k:ℝ)*shiftFreq α k-c k| ≤ 1/(16*(M:ℝ)^3*Real.sqrt M)) ∧
        (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤
          ∑ k ∈ S.image rowKey, C*(s k:ℝ)^ε*(1+(⌊4*primitiveWidth N k⌋₊:ℝ)*w4 (s k))/
          (1+4*(primitiveWidth N k)^3*|shiftFreq α k-(c k:ℝ)/s k| *(M:ℝ)^4) := by
  classical
  obtain ⟨C,hC,hw⟩ := primitive_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro M N α S r hM hN hNM hα hbox herr
  have hU k : 0 ≤ primitiveWidth N k := div_nonneg hN (Nat.cast_nonneg _)
  have hUM k : primitiveWidth N k ≤ M := by
    by_cases hg : k.1=0
    · simp [primitiveWidth,hg]
    · have h1 : (1:ℝ) ≤ k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
      exact (div_le_self hN h1).trans hNM
  choose c s h using fun (k : ℕ × ℕ) => hw k.1 k.2 hM (hU k) (hUM k) hα
  refine ⟨c,s,fun k => ⟨(h k).1,(h k).2.1,(h k).2.2.1,(h k).2.2.2.1⟩,?_⟩
  have hpos p (hp : p ∈ S) := And.intro (hbox p hp).1 (hbox p hp).2.1
  rw [sum_primitive_rows S (S.image rowKey) _ hpos (fun p hp => mem_image_of_mem _ hp)]
  apply sum_le_sum
  intro k _
  apply (h k).2.2.2.2 (rowSet S k) (fun n => r (rowPair k n))
  intro n hn
  obtain ⟨hpair,hg,hn',_,hc⟩ := row_member hn hpos
  have hgp : 0 < (k.1:ℝ) := Nat.cast_pos.mpr hg
  have hl : N ≤ (k.1:ℝ)*n := by exact_mod_cast (hbox _ hpair).2.2.1
  have hu : (k.1:ℝ)*((n+k.2:ℕ):ℝ) ≤ 4*N := by exact_mod_cast (hbox _ hpair).2.2.2
  have hleft : primitiveWidth N k ≤ n := (div_le_iff₀ hgp).mpr (by linarith only [hl])
  have hright : ((n+k.2:ℕ):ℝ) ≤ 4*primitiveWidth N k := by
    unfold primitiveWidth
    rw [← mul_div_assoc,le_div_iff₀ hgp]
    linarith only [hu]
  exact ⟨hn',hc,hleft,hright,herr _ hpair⟩

/-- Count the distinct gcd/shift keys and their width-weighted mass in the dyadic box. -/
theorem shift_key_counts {X : ℝ} (hX : 1 ≤ X) (T : ℕ → Finset ℕ)
    (hT : ∀ i ∈ Icc 1 ⌊X⌋₊, T i ⊆ Icc 1 ⌊X/i⌋₊) :
    (∑ i ∈ Icc 1 ⌊X⌋₊, ((T i).card:ℝ)) ≤ X*(1+Real.log X) ∧
    (∑ i ∈ Icc 1 ⌊X⌋₊, (X/i)*((T i).card:ℝ)) ≤ 2*X^2 := by
  have hX0 := zero_lt_one.trans_le hX
  have hcard i (hi : i ∈ Icc 1 ⌊X⌋₊) : ((T i).card:ℝ) ≤ X/i := by
    have h : (T i).card ≤ ⌊X/i⌋₊ := by simpa using card_le_card (hT i hi)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg hX0.le (Nat.cast_nonneg _)))
  have hhar : (∑ i ∈ Icc 1 ⌊X⌋₊, (i:ℝ)⁻¹) = (harmonic ⌊X⌋₊:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  constructor
  · calc _ ≤ ∑ i ∈ Icc 1 ⌊X⌋₊, X/i := sum_le_sum hcard
         _ = X*(harmonic ⌊X⌋₊:ℝ) := by simp only [div_eq_mul_inv,←mul_sum,hhar]
         _ ≤ X*(1+Real.log X) := by
           apply mul_le_mul_of_nonneg_left _ hX0.le
           apply (harmonic_le_one_add_log ⌊X⌋₊).trans
           exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)) (Nat.floor_le hX0.le)) 1
  · have he : Icc 1 ⌊X⌋₊ = Ioo 0 (⌊X⌋₊+1) := by ext i; simp only [mem_Icc,mem_Ioo]; omega
    have hs : (∑ i ∈ Icc 1 ⌊X⌋₊, ((i:ℝ)^2)⁻¹) ≤ 2 := by
      simpa only [he,Nat.cast_zero,zero_add,div_one] using sum_Ioo_inv_sq_le (α := ℝ) 0 (⌊X⌋₊+1)
    calc _ ≤ ∑ i ∈ Icc 1 ⌊X⌋₊, (X/i)*(X/i) := by
              exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcard i hi) (by positivity)
         _ = X^2 * (∑ i ∈ Icc 1 ⌊X⌋₊, ((i:ℝ)^2)⁻¹) := by
           rw [mul_sum]
           exact sum_congr rfl fun i _ => by simp only [div_eq_mul_inv,←inv_pow]; ring
         _ ≤ X^2*2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
         _ = _ := by ring

/-- Embed a sparse set of positive (g,l) keys in the full hyperbolic summation region. -/
theorem sum_le_key_box {K : Finset (ℕ × ℕ)} {X : ℝ} (F : ℕ × ℕ → ℝ)
    (hF : ∀ k, 0 ≤ F k) (hK : ∀ k ∈ K, k.1 ∈ Icc 1 ⌊X⌋₊ ∧ k.2 ∈ Icc 1 ⌊X/k.1⌋₊) :
    (∑ k ∈ K, F k) ≤ ∑ i ∈ Icc 1 ⌊X⌋₊, ∑ l ∈ Icc 1 ⌊X/i⌋₊, F (i,l) := by
  classical
  rw [←sum_fiberwise_of_maps_to (fun k hk => (hK k hk).1) F]
  apply sum_le_sum
  intro i _
  let S := K.filter fun k => k.1=i
  have hsub : S.image Prod.snd ⊆ Icc 1 ⌊X/i⌋₊ := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    obtain ⟨hm,rfl⟩ := mem_filter.mp hk
    exact (hK k hm).2
  calc _ = ∑ l ∈ S.image Prod.snd, F (i,l) := by
           rw [sum_image]
           · apply sum_congr rfl
             intro k hk
             rw [← (mem_filter.mp hk).2]
           · intro p hp q hq he
             exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hF (i,l))

theorem pair_key_bounds {S : Finset (ℕ × ℕ)} {X : ℝ}
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2 ∧ (p.2:ℝ) ≤ X) :
    ∀ k ∈ S.image rowKey, k.1 ∈ Icc 1 ⌊X⌋₊ ∧ k.2 ∈ Icc 1 ⌊X/k.1⌋₊ := by
  intro k hk
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
  obtain ⟨hx,hxy,hu⟩ := hS p hp
  have h := coords_spec hx hxy
  unfold rowKey
  generalize he : coords p.1 p.2=t at h ⊢
  rcases t with ⟨g,n,l⟩
  obtain ⟨hg,hn,hl,_,_,hy,_⟩ := h
  have hprod : g*l ≤ p.2 := by rw [←hy]; exact Nat.mul_le_mul_left g (Nat.le_add_left l n)
  have hg' : g ≤ p.2 := (Nat.le_mul_of_pos_right g hl).trans hprod
  have hl' : (l:ℝ)*(g:ℝ) ≤ (p.2:ℝ) := by rw [mul_comm]; exact_mod_cast hprod
  exact ⟨mem_Icc.mpr ⟨hg,Nat.le_floor ((Nat.cast_le.mpr hg').trans hu)⟩,
    mem_Icc.mpr ⟨hl,Nat.le_floor ((le_div_iff₀ (Nat.cast_pos.mpr hg)).mpr (hl'.trans hu))⟩⟩

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open KawadaWooley.QuarticWeight KawadaWooley.QuarticMonomial
noncomputable section

/-- Lock the individual shift approximants c/s to a common d/t at the scale of the
primitive variables. V is the maximum primitive shift, 4N/g. -/
theorem intermediate_approximation {θ M V : ℝ} (hθ : 0 ≤ θ) (hM : 1 ≤ M) (hV : 1 ≤ V) :
    let H := 4*M^4*V^3
    let J := 4*M^3*Real.sqrt M*V^3
    ∃ d t : ℕ, 0 < t ∧ d.Coprime t ∧ (t:ℝ) ≤ J ∧ |(t:ℝ)*θ-d| ≤ 1/J ∧
      ∀ l c s : ℕ, (l:ℝ) ≤ V → 0 < s → c.Coprime s →
      (s:ℝ)*(1+|(l:ℝ)*θ-(c:ℝ)/s| *H) < Real.sqrt M →
      s=t/(l.gcd t) ∧
      w4 s/(1+|(l:ℝ)*θ-(c:ℝ)/s| *H) =
        w4 (t/(l.gcd t))/(1+(l:ℝ)*|θ-(d:ℝ)/t| *H) := by
  have hM0 := zero_lt_one.trans_le hM
  have hV0 := zero_lt_one.trans_le hV
  have hs : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  have hm3 : 1 ≤ 4*M^3 := by linarith only [one_le_pow₀ hM (n := 3)]
  have hj : 1 ≤ 4*M^3*Real.sqrt M*V^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm3 hs) (one_le_pow₀ hV)
  apply common_shift_fraction hθ hj (by positivity : 0 < 4*M^4*V^3) (Real.sqrt_pos.mpr hM0)
  · calc _ = 4*M^3*V^3*(Real.sqrt M)^2 := by ring
         _ = 4*M^4*V^3 := by rw [Real.sq_sqrt hM0.le]; ring
         _ ≤ 4*M^4*V^3 := le_rfl
  · have hv3 : V ≤ V^3 := by simpa using pow_le_pow_right₀ hV (show 1 ≤ 3 by decide)
    calc V*Real.sqrt M ≤ V^3*Real.sqrt M := mul_le_mul_of_nonneg_right hv3 (Real.sqrt_nonneg _)
         _ ≤ (4*M^3)*(V^3*Real.sqrt M) := le_mul_of_one_le_left (by positivity) hm3
         _ = _ := by ring

/-- Failure of the intermediate joint denominator/error test saves M^(1/8).
The constants convert from the lock width to the primitive divided-difference width. -/
theorem intermediate_far {s : ℕ} {M V e : ℝ} (hM : 0 < M) (hV : 0 ≤ V)
    (he : 0 ≤ e) (hs : 0 < s) (hfar : Real.sqrt M ≤ (s:ℝ)*(1+e*(4*M^4*V^3))) :
    w4 s/(1+e*(M^4*V^3/16)) ≤ 64*4^256/M^(1/8:ℝ) := by
  let z := e*(4*M^4*V^3)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hf : M^(1/2:ℝ) ≤ (s:ℝ)*(1+z) := by simpa only [←Real.sqrt_eq_rpow] using hfar
  have hr := minor_weight hM hs hz hf
  have hp : M^(7/8:ℝ) = M/M^(1/8:ℝ) := by
    nth_rw 2 [←Real.rpow_one M]
    rw [←Real.rpow_sub hM]; norm_num
  have hz' : 0 < 1+z := by linarith only [hz]
  have hm : w4 s/(1+z) ≤ 4^256/M^(1/8:ℝ) := by
    calc _ = (w4 s*M/(1+z))/M := by field_simp
         _ ≤ (4^256*M^(7/8:ℝ))/M := div_le_div_of_nonneg_right hr hM.le
         _ = _ := by rw [hp]; field_simp
  have ht : 0 < 1+e*(M^4*V^3/16) := by positivity
  have hscale : 1+z ≤ 64*(1+e*(M^4*V^3/16)) := by dsimp [z]; linarith
  calc _ ≤ 64*(w4 s/(1+z)) := by
           rw [show 64*(w4 s/(1+z))=(64*w4 s)/(1+z) by ring,div_le_div_iff₀ ht hz']
           nlinarith only [mul_le_mul_of_nonneg_left hscale (w4_nonneg s)]
       _ ≤ 64*(4^256/M^(1/8:ℝ)) := mul_le_mul_of_nonneg_left hm (by norm_num)
       _ = _ := by ring

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open KawadaWooley.QuarticWeight
noncomputable section

private theorem kernel_enlarge {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    w/(1+z) ≤ 64*(w/(1+64*z)) := by
  have h₁ : 0 < 1+z := by positivity
  have h₂ : 0 < 1+64*z := by positivity
  rw [show 64*(w/(1+64*z))=(64*w)/(1+64*z) by ring,div_le_div_iff₀ h₁ h₂]
  nlinarith only [hw]

/-- Each primitive shift costs either the M^(-1/8) error or a single weight with
denominator t/gcd(t,l). All l at the same primitive scale share d/t. -/
theorem intermediate_kernel {θ M V δ : ℝ} (hθ : 0 ≤ θ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (hδ : 0 ≤ δ) :
    ∃ d t : ℕ, 0 < t ∧ d.Coprime t ∧ (t:ℝ) ≤ 4*M^3*Real.sqrt M*V^3 ∧
      ∀ {l c s : ℕ} {B : ℝ}, (l:ℝ) ≤ V → 0 < s → c.Coprime s → (s:ℝ) ≤ B →
      (s:ℝ)^δ*(w4 s/(1+|(l:ℝ)*θ-(c:ℝ)/s| *(M^4*V^3/16))) ≤
        64*(B^δ*(4^256/M^(1/8:ℝ)) +
          (t:ℝ)^δ*(w4 (t/t.gcd l)/(1+(l:ℝ)*|θ-(d:ℝ)/t| *(4*M^4*V^3)))) := by
  obtain ⟨d,t,ht,hd,htB,_,hlock⟩ := intermediate_approximation hθ hM hV
  refine ⟨d,t,ht,hd,htB,?_⟩
  intro l c s B hl hs hc hsB
  have hM0 := zero_lt_one.trans_le hM
  have hV0 := zero_lt_one.trans_le hV
  let e := |(l:ℝ)*θ-(c:ℝ)/s|
  have he : 0 ≤ e := abs_nonneg _
  have hB0 := (Nat.cast_nonneg s : (0:ℝ) ≤ s).trans hsB
  let A := B^δ*(4^256/M^(1/8:ℝ))
  let Z := w4 (t/t.gcd l)/(1+(l:ℝ)*|θ-(d:ℝ)/t| *(4*M^4*V^3))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; exact div_nonneg (w4_nonneg _) (by positivity)
  change (s:ℝ)^δ*(w4 s/(1+e*(M^4*V^3/16))) ≤ 64*(A+(t:ℝ)^δ*Z)
  by_cases hn : (s:ℝ)*(1+e*(4*M^4*V^3)) < Real.sqrt M
  · obtain ⟨hs',heq⟩ := hlock l c s hl hs hc hn
    have hst : (s:ℝ)^δ ≤ (t:ℝ)^δ := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg s) _ hδ
      exact_mod_cast hs' ▸ Nat.div_le_self t (l.gcd t)
    have heq' : w4 s/(1+e*(4*M^4*V^3))=Z := by simpa [Z,e,Nat.gcd_comm] using heq
    have hk := kernel_enlarge (w4_nonneg s) (show 0 ≤ e*(M^4*V^3/16) by positivity)
    rw [show 64*(e*(M^4*V^3/16))=e*(4*M^4*V^3) by ring,heq'] at hk
    nlinarith only [mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg (Nat.cast_nonneg s) δ),
      mul_le_mul_of_nonneg_right hst hZ,hA]
  · have hsmall := intermediate_far hM0 hV0.le he hs (le_of_not_gt hn)
    have hsb := Real.rpow_le_rpow (Nat.cast_nonneg s : (0:ℝ) ≤ (s:ℝ)) hsB hδ
    have hlarge : 0 ≤ (t:ℝ)^δ*Z := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hZ
    calc _ ≤ B^δ*(64*4^256/M^(1/8:ℝ)) :=
            mul_le_mul hsb hsmall (div_nonneg (w4_nonneg _) (by positivity)) (Real.rpow_nonneg hB0 δ)
         _ = 64*A := by dsimp [A]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlarge) (by norm_num)

/-- The common rational and pair estimate with P=2MN, in the units used by the outer sum. -/
theorem dyadic_shift_kernel {P M N α δ : ℝ} {g : ℕ} (hP : 1024 ≤ P) (hM : 1 ≤ M)
    (hMP : M ≤ P) (hN : 0 < N) (hscale : 2*M*N=P) (hg : 0 < g) (hcap : (g:ℝ) ≤ 4*N)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    ∃ d t : ℕ, 0 < t ∧ d.Coprime t ∧ (t:ℝ) ≤ P^4 ∧
      ∀ {l c s : ℕ} {B : ℝ}, (l:ℝ) ≤ 4*N/g → 0 < s → c.Coprime s → (s:ℝ) ≤ B →
      (s:ℝ)^δ*(w4 s/(1+4*(N/g)^3*|(g:ℝ)^4*l*α-(c:ℝ)/s| *M^4)) ≤
      64*(B^δ*(4^256/M^(1/8:ℝ)) +
        (t:ℝ)^δ*(w4 (t/t.gcd l)/(1+(P^3*M*|(g:ℝ)^4*α-(d:ℝ)/t|/(g:ℝ)^3)*l))) := by
  let θ := (g:ℝ)^4*α
  let V := 4*N/g
  have hg' : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hgone : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g from hg)
  have hM0 := zero_lt_one.trans_le hM
  have hP0 : 0 < P := by linarith
  have hV : 1 ≤ V := (one_le_div hg').2 hcap
  obtain ⟨d,t,ht,hd,htJ,hw⟩ := intermediate_kernel (show 0 ≤ θ by dsimp [θ]; positivity) hM hV hδ
  have hsqrt := Real.sq_sqrt hM0.le
  have hroot : 32*Real.sqrt M ≤ P := by
    nlinarith only [hP0,Real.sqrt_nonneg M,hsqrt,hMP,mul_le_mul_of_nonneg_right hP hP0.le]
  have hJ : 4*M^3*Real.sqrt M*V^3 = 32*Real.sqrt M*P^3/(g:ℝ)^3 := by dsimp [V]; rw [←hscale]; ring
  have hupper : (t:ℝ) ≤ P^4 := by
    rw [hJ] at htJ
    apply (htJ.trans (div_le_self (by positivity) (one_le_pow₀ hgone))).trans
    calc _ ≤ P*P^3 := mul_le_mul_of_nonneg_right hroot (by positivity)
         _ = _ := by ring
  have hH : 4*M^4*V^3 = 32*(P^3*M/(g:ℝ)^3) := by dsimp [V]; rw [←hscale]; ring
  refine ⟨d,t,ht,hd,hupper,?_⟩
  intro l c s B hl hs hc hsB
  have hh := hw hl hs hc hsB
  have hshift : (l:ℝ)*θ = (g:ℝ)^4*l*α := by dsimp [θ]; ring
  rw [hshift,hH] at hh
  have hreal : M^4*V^3/16 = 4*(N/g)^3*M^4 := by dsimp [V]; ring
  rw [hreal] at hh
  rw [show 4*(N/g)^3*|(g:ℝ)^4*l*α-(c:ℝ)/s| *M^4 =
    |(g:ℝ)^4*l*α-(c:ℝ)/s| *(4*(N/g)^3*M^4) by ring]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 64)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  apply div_le_div_of_nonneg_left (w4_nonneg _) (by positivity)
  dsimp [θ]
  let z := P^3*M*|(g:ℝ)^4*α-(d:ℝ)/t|/(g:ℝ)^3*(l:ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have heq : (l:ℝ)*|(g:ℝ)^4*α-(d:ℝ)/t| *(32*(P^3*M/(g:ℝ)^3)) = 32*z := by
    dsimp [z]; ring
  rw [heq]
  change 1+z ≤ 1+32*z
  linarith

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

set_option maxHeartbeats 800000 in
/-- The complete sum of the common-fraction shift terms between (3.16) and (3.20). -/
theorem summed_shift_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P M N α : ℝ} {q a : ℕ} (S : Finset ℕ) (T : ℕ → Finset ℕ) (t d : ℕ → ℕ),
      2 < P → 1 ≤ M → M ≤ P → 0 < N → 2*M*N=P →
      0 < q → a.Coprime q → (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 →
      S ⊆ Icc 1 ⌊4*N⌋₊ → (∀ i ∈ S, T i ⊆ Icc 1 ⌊4*N/i⌋₊) →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ (t i:ℝ) ≤ P^4) →
      (∑ i ∈ S, (t i:ℝ)^(ε/8)*∑ l ∈ T i, (P/i)*w4 (t i/(t i).gcd l)/
        (1+(P^3*M*|(i:ℝ)^4*α-(d i:ℝ)/t i|/(i:ℝ)^3)*l)) ≤
        C*P*N*(1+Real.log (2*P))*(P^ε/M^(1/8:ℝ) +
          (q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|)) := by
  obtain ⟨A,hA,hin⟩ := shift_weight_paper (show 0<ε/8 by positivity)
  obtain ⟨B,hB,hout⟩ := outer_shift_average hε
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro P M N α q a S T t d hP hM hMP hN hscale hq haq hqhi ha hS hT ht
  have hp : 0 < P := by linarith
  have hcap : 4*N ≤ 2*P := by rw [←hscale]; nlinarith only [mul_le_mul_of_nonneg_right hM hN.le]
  have hS' := hS.trans (Icc_subset_Icc le_rfl (Nat.floor_mono hcap))
  let H := A*P*N*(1+Real.log (2*P))
  have hH : 0 ≤ H := by dsimp [H]; positivity [Real.log_nonneg (by linarith : 1 ≤ 2*P)]
  let f := fun i : ℕ => (t i:ℝ)^(ε/4)*w4 (t i)/(i:ℝ)^2/
        (1+(P^4/(i:ℝ)^4)*|(i:ℝ)^4*α-(d i:ℝ)/t i|)
  have hout' := hout P M α S t d hP (zero_lt_one.trans_le hM) hMP hq haq hqhi ha hS' ht
  have hrow (i : ℕ) (hi : i ∈ S) :
      (t i:ℝ)^(ε/8)*∑ l ∈ T i, (P/i)*w4 (t i/(t i).gcd l)/
        (1+(P^3*M*|(i:ℝ)^4*α-(d i:ℝ)/t i|/(i:ℝ)^3)*l) ≤ H*f i := by
    have hi' := mem_Icc.mp (hS hi)
    have hiR : (i:ℝ) ≤ 4*N := (Nat.le_floor_iff (by positivity : 0 ≤ 4*N)).mp hi'.2
    have h := hin (T i) (ht i hi).1 hi'.1 hP.le hM hN hscale (abs_nonneg ((i:ℝ)^4*α-(d i:ℝ)/t i)) hiR (hT i hi)
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t i:ℝ)^(ε/8))).trans_eq
    have hpow : (t i:ℝ)^(ε/4)=(t i:ℝ)^(ε/8)*(t i:ℝ)^(ε/8) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (ht i hi).1),show ε/8+ε/8=ε/4 by ring]
    dsimp [H,f]
    rw [hpow]
    ring
  calc _ ≤ ∑ i ∈ S, H*f i := sum_le_sum hrow
       _ = H*∑ i ∈ S, f i := (mul_sum ..).symm
       _ ≤ _ := (mul_le_mul_of_nonneg_left hout' hH).trans_eq (by dsimp [H]; ring)

end
end KawadaWooley.QuarticWeight
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.QuarticWeight KawadaWooley.Bilinear
noncomputable section

/-- Sum the uniform and width-weighted errors, retaining the rational main term. -/
theorem grid_budget {X A E : ℝ} (hX : 1 ≤ X) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (F Z : ℕ → ℕ → ℝ) (hF : ∀ i ∈ Icc 1 ⌊X⌋₊, ∀ l ∈ Icc 1 ⌊X/i⌋₊,
      F i l ≤ A + (X/i)*E + (X/i)*Z i l) :
    (∑ i ∈ Icc 1 ⌊X⌋₊, ∑ l ∈ Icc 1 ⌊X/i⌋₊, F i l) ≤
      A*(X*(1+Real.log X)) + E*(2*X^2) +
      ∑ i ∈ Icc 1 ⌊X⌋₊, ∑ l ∈ Icc 1 ⌊X/i⌋₊, (X/i)*Z i l := by
  let I := Icc 1 ⌊X⌋₊
  let T := fun i : ℕ => Icc 1 ⌊X/i⌋₊
  obtain ⟨hc,hw⟩ := shift_key_counts hX T (fun _ _ => Subset.rfl)
  have hrow i : (∑ l ∈ T i, (A+(X/i)*E+(X/i)*Z i l)) =
      A*((T i).card:ℝ)+E*((X/i)*((T i).card:ℝ))+(∑ l ∈ T i, (X/i)*Z i l) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  calc _ ≤ ∑ i ∈ I, ∑ l ∈ T i, (A+(X/i)*E+(X/i)*Z i l) :=
              sum_le_sum fun i hi => sum_le_sum fun l hl => hF i hi l hl
       _ = A*(∑ i ∈ I, ((T i).card:ℝ))+E*(∑ i ∈ I, (X/i)*((T i).card:ℝ))+
             (∑ i ∈ I, ∑ l ∈ T i, (X/i)*Z i l) := by
           simp only [hrow,sum_add_distrib,mul_sum]
       _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc hA)
         (mul_le_mul_of_nonneg_left hw hE)) le_rfl

private theorem cell_budget {C u w W D A E Z : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hW : 0 ≤ W) (hD : 1 ≤ D) (huA : u ≤ A) (hz : u*(w/D) ≤ E+Z) :
    C*u*(1+(⌊W⌋₊:ℝ)*w)/D ≤ C*A+W*(C*E)+W*(C*Z) := by
  have hD0 := zero_lt_one.trans_le hD
  have he : u/D ≤ A := (div_le_self hu hD).trans huA
  have hw' : 0 ≤ u*(w/D) := mul_nonneg hu (div_nonneg hw hD0.le)
  have hprod := mul_le_mul (Nat.floor_le hW) hz hw' hW
  calc _ = C*(u/D+(⌊W⌋₊:ℝ)*(u*(w/D))) := by ring
       _ ≤ C*(A+W*(E+Z)) := mul_le_mul_of_nonneg_left (add_le_add he hprod) hC
       _ = _ := by ring


set_option maxHeartbeats 1500000 in
/-- Scalar mass bound for the positive off-diagonal Type II pairs, including the global arc. -/
theorem positive_pair_estimate {ε : ℝ} (hε : 0 < ε) :
    ∃ C J : ℝ, 0 < C ∧ 0 < J ∧ ∀ {M : ℕ} {P N α : ℝ} {q a : ℕ}
      (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℤ × ℕ),
      1024 ≤ P → 0 < M → (M:ℝ) ≤ P → 0 < N → N ≤ M → 2*(M:ℝ)*N=P → 0 ≤ α →
      0 < q → a.Coprime q → (q:ℝ) ≤ P^2 → |(q:ℝ)*α-a| ≤ 1/P^2 →
      (∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2 ∧ N ≤ p.1 ∧ (p.2:ℝ) ≤ 4*N) →
      (∀ p ∈ S, 0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
        ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^4) < Real.sqrt M/16) →
      let B := 16*(M:ℝ)^3*Real.sqrt M
      let E := 4^256/(M:ℝ)^(1/8:ℝ)
      let main := P^ε/(M:ℝ)^(1/8:ℝ) + (q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|)
      (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤
        C*(B^(ε/8)*(4*N*(1+Real.log (4*N))) + (64*B^(ε/8)*E)*(2*(4*N)^2) +
          (128/(M:ℝ))*(J*P*N*(1+Real.log (2*P))*main)) := by
  classical
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,ho⟩ := off_diagonal_bound hδ
  obtain ⟨J,hJ,houter⟩ := summed_shift_weight hε
  refine ⟨C,J,hC,hJ,?_⟩
  intro M P N α q a S r hP hm hMP hN hNM hscale hα hq haq hqa hax hbox herr
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hm)
  have hm0 := zero_lt_one.trans_le hm1
  have hX : 1 ≤ 4*N := by
    by_contra! hlt
    nlinarith only [mul_lt_mul_of_pos_left hlt hm0,hscale,hMP,hm0]
  let I := Icc 1 ⌊4*N⌋₊
  let V := fun i : ℕ => 4*N/i
  let T := fun i : ℕ => Icc 1 ⌊V i⌋₊
  let B := 16*(M:ℝ)^3*Real.sqrt M
  let E := 4^256/(M:ℝ)^(1/8:ℝ)
  obtain ⟨c,s,hfrac,hpairs⟩ := ho S r hm hN.le hNM hα hbox herr
  have hcap i (hi : i ∈ I) : (i:ℝ) ≤ 4*N := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (by positivity))
  choose! d t hrows using fun (i : ℕ) (hi : i ∈ I) =>
    dyadic_shift_kernel hP hm1 hMP hN hscale (mem_Icc.mp hi).1 (hcap i hi) hα hδ.le
  let D := fun i l : ℕ => 1+4*(N/i)^3*|(i:ℝ)^4*l*α-(c (i,l):ℝ)/s (i,l)| *(M:ℝ)^4
  let F := fun i l : ℕ => (s (i,l):ℝ)^δ*(1+(⌊V i⌋₊:ℝ)*w4 (s (i,l)))/D i l
  let G := fun i l : ℕ => w4 (t i/(t i).gcd l)/
      (1+(P^3*(M:ℝ)*|(i:ℝ)^4*α-(d i:ℝ)/t i|/(i:ℝ)^3)*l)
  let Z := fun i l : ℕ => 64*((t i:ℝ)^δ*G i l)
  have hD i l : 1 ≤ D i l := by dsimp [D]; exact le_add_of_nonneg_right (by positivity)
  have hZ i l : 0 ≤ F i l := by
    dsimp [F]
    apply div_nonneg _ (zero_le_one.trans (hD i l))
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (w4_nonneg _)))
  have hkey := pair_key_bounds (fun p hp => ⟨(hbox p hp).1,(hbox p hp).2.1,(hbox p hp).2.2.2⟩)
  have hstart : (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤ C*(∑ i ∈ I, ∑ l ∈ T i, F i l) := by
    apply hpairs.trans
    calc _ = C*(∑ k ∈ S.image rowKey, F k.1 k.2) := by
              rw [mul_sum]
              apply sum_congr rfl
              intro k _
              rcases k with ⟨i,l⟩
              dsimp [F,D,V,primitiveWidth,shiftFreq]
              rw [←mul_div_assoc 4 N (i:ℝ)]
              ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_key_box (fun k => F k.1 k.2) (fun k => hZ k.1 k.2) hkey) hC.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hgrid := grid_budget hX (Real.rpow_nonneg hB δ)
    (show 0 ≤ 64*B^δ*E by positivity) F Z
  have hcell i (hi : i ∈ I) l (hl : l ∈ T i) :
      F i l ≤ B^δ+V i*(64*B^δ*E)+V i*Z i l := by
    have hl' : (l:ℝ) ≤ V i := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans
      (Nat.floor_le (show 0 ≤ V i by dsimp [V]; positivity))
    have hf := hfrac (i,l)
    have hnear := (hrows i hi).2.2.2 hl' hf.1 hf.2.1 hf.2.2.1
    have huA := Real.rpow_le_rpow (Nat.cast_nonneg (s (i,l)) : (0:ℝ) ≤ (s (i,l):ℝ)) hf.2.2.1 hδ.le
    have hh : (s (i,l):ℝ)^δ*(w4 (s (i,l))/D i l) ≤ 64*B^δ*E+Z i l := by
      change _ ≤ 64*B^δ*E+64*((t i:ℝ)^δ*G i l)
      calc _ ≤ 64*(B^δ*E+(t i:ℝ)^δ*G i l) := hnear
           _ = _ := by ring
    simpa only [one_mul] using cell_budget (zero_le_one : (0:ℝ) ≤ 1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w4_nonneg _) (show 0 ≤ V i by dsimp [V]; positivity)
      (hD i l) huA hh
  have houter' := houter I T t d (by linarith : 2 < P) hm1 hMP hN hscale hq haq hqa hax
    Subset.rfl (fun _ _ => Subset.rfl) (fun i hi => ⟨(hrows i hi).1,(hrows i hi).2.1,(hrows i hi).2.2.1⟩)
  have hmain : (∑ i ∈ I, ∑ l ∈ T i, V i*Z i l) ≤ (128/(M:ℝ))*
      (J*P*N*(1+Real.log (2*P))*(P^ε/(M:ℝ)^(1/8:ℝ)+(q:ℝ)^ε*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|))) := by
    apply le_trans ?_ (mul_le_mul_of_nonneg_left houter' (by positivity : 0 ≤ 128/(M:ℝ)))
    apply le_of_eq
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←mul_assoc,mul_sum]
    apply sum_congr rfl
    intro l _
    dsimp [V,Z,G,δ]
    rw [show 4*N/(i:ℝ) = (2/(M:ℝ))*(P/i) by rw [←hscale]; field_simp; ring]
    ring
  exact hstart.trans (mul_le_mul_of_nonneg_left ((hgrid hcell).trans (add_le_add le_rfl hmain)) hC.le)

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
open Finset KawadaWooley.Bilinear KawadaWooley.QuarticWeight
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
/-- Absorb the logarithms, the denominator loss, and the primitive width factor
in the positive-pair estimate into one arbitrarily small power of P. The
nonnegative input W is the damped quartic weight of the global denominator. -/
theorem positive_pair_envelope_sharp {ε C J : ℝ} (hε : 0<ε) (hC : 0<C) (hJ : 0<J) :
    ∃ K : ℝ, 0<K ∧ ∀ {P M N q W : ℝ}, 1024≤P → 1≤M → M≤P → 0<N → 2*M*N=P →
      0≤q → 0≤W →
      let θ := ε/4
      let B := 16*M^3*Real.sqrt M
      let E := 4^256/M^(1/8:ℝ)
      let main := P^θ/M^(1/8:ℝ)+q^θ*W*Real.log (2*P)
      C*(B^(θ/8)*(4*N*(1+Real.log (4*N))) + (64*B^(θ/8)*E)*(2*(4*N)^2) +
        (128/M)*(J*P*N*(1+Real.log (2*P))*main)) ≤
        K*(P^ε*(N+N^2/M^(1/8:ℝ)) + N^2*q^θ*(1+Real.log (2*P))^2*W) := by
  let θ := ε/4
  let D := 1+2^θ/θ
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  let G := 2048*(4:ℝ)^256
  let F := 4*D+G+256*J*D+256*J
  have hG : 0<G := by dsimp [G]; positivity
  have hF : 0<F := by dsimp [F]; positivity
  refine ⟨C*F,mul_pos hC hF,?_⟩
  intro P M N q W hP hM hMP hN hscale hq hW
  have hp : 1≤P := by linarith
  have hp0 : 0<P := zero_lt_one.trans_le hp
  have hm0 : 0<M := zero_lt_one.trans_le hM
  let R := P^θ
  let U := M^(1/8:ℝ)
  let B := 16*M^3*Real.sqrt M
  have hR : 1≤R := Real.one_le_rpow hp hθ.le
  have hr0 : 0<R := zero_lt_one.trans_le hR
  have hu : 0<U := Real.rpow_pos_of_pos hm0 _
  have hr4 : R^4=P^ε := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hp0.le,show θ*((4:ℕ):ℝ)=ε by dsimp [θ]; ring]
  have hN' : 4*N≤2*P := by nlinarith only [mul_le_mul_of_nonneg_right hM hN.le,hscale]
  have hlog : 1+Real.log (2*P) ≤ D*R := by
    have hl := Real.log_le_rpow_div (mul_nonneg (by norm_num) hp0.le : 0≤2*P) hθ
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp0.le] at hl
    change _ ≤ (1+2^θ/θ)*P^θ
    calc _ ≤ P^θ+(2^θ*P^θ/θ) := add_le_add hR hl
         _ = _ := by ring
  have hlN : 1+Real.log (4*N) ≤ D*R :=
    (add_le_add_right (Real.log_le_log (by positivity) hN') 1).trans hlog
  have hl0 : 0≤Real.log (2*P) := Real.log_nonneg (by linarith)
  have hlN0 : 0≤1+Real.log (4*N) := by
    have h2N : 1 ≤ 2*N := by
      by_contra! hh
      linarith only [mul_lt_mul_of_pos_left hh hm0,hscale,hMP]
    have h := Real.log_nonneg (show 1≤4*N by linarith)
    linarith
  have hB : B^(θ/8) ≤ R := by
    have hs : Real.sqrt M ≤ P := (Real.sqrt_le_self_iff.mpr (Or.inr hM)).trans hMP
    have hb : B ≤ P^5 := calc
      _ ≤ P*P^3*P := by dsimp [B]; gcongr; linarith
      _ = _ := by ring
    calc _ ≤ (P^5)^(θ/8) := Real.rpow_le_rpow (by dsimp [B]; positivity) hb (by positivity)
         _ = P^(5*(θ/8)) := by rw [← Real.rpow_natCast P 5,← Real.rpow_mul hp0.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  let V := N^2/U
  let Z := N^2*q^θ*(1+Real.log (2*P))^2*W
  have hv : 0≤V := by dsimp [V]; positivity
  have hz : 0≤Z := by dsimp [Z]; positivity
  have h₁ : B^(θ/8)*(4*N*(1+Real.log (4*N))) ≤ 4*D*R^2*N := calc
    _ ≤ R*(4*N*(D*R)) := by gcongr
    _ = _ := by ring
  have h₂ : (64*B^(θ/8)*(4^256/U))*(2*(4*N)^2) ≤ G*R*V := calc
    _ ≤ (64*R*(4^256/U))*(2*(4*N)^2) := by gcongr
    _ = _ := by dsimp [G,V]; ring
  have hlog' : Real.log (2*P) ≤ 1+Real.log (2*P) := by linarith
  have hl0' : 0≤1+Real.log (2*P) := by linarith
  have h₃ : (128/M)*(J*P*N*(1+Real.log (2*P))*(P^θ/U+q^θ*W*Real.log (2*P))) ≤
      (256*J*D)*R^2*V+(256*J)*Z := calc
    _ = 256*J*N^2*(P^θ/U)*(1+Real.log (2*P)) +
          (256*J)*N^2*q^θ*W*(1+Real.log (2*P))*Real.log (2*P) := by
            rw [←hscale]; field_simp; ring
    _ ≤ 256*J*N^2*(P^θ/U)*(D*R) + (256*J)*N^2*q^θ*W*(1+Real.log (2*P))*(1+Real.log (2*P)) := by gcongr
    _ = _ := by dsimp [V,Z,R]; ring
  have hR1 : R≤R^4 := by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1≤4)
  have hR2 : R^2≤R^4 := pow_le_pow_right₀ hR (by decide : 2≤4)
  have hsub : N≤N+V := by linarith
  have hvsub : V≤N+V := by linarith
  let A := R^4*(N+V)+Z
  have hsum : 0 ≤ R^4*(N+V) := by positivity
  have hmajor : R^4*(N+V) ≤ A := le_add_of_nonneg_right hz
  have hc₁ : 4*D*R^2*N ≤ (4*D)*A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hR2 hsub hN.le (by positivity)).trans hmajor) (by positivity)
  have hc₂ : G*R*V ≤ G*A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hR1 hvsub hv (by positivity)).trans hmajor) hG.le
  have hc₃ : (256*J*D)*R^2*V ≤ (256*J*D)*A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hR2 hvsub hv (by positivity)).trans hmajor) (by positivity)
  have hc₄ : (256*J)*Z ≤ (256*J)*A :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsum) (by positivity)
  change C*(_+_+_) ≤ (C*F)*(P^ε*(N+V)+Z)
  rw [←hr4,mul_assoc C F]
  apply mul_le_mul_of_nonneg_left _ hC.le
  change _ ≤ (4*D+G+256*J*D+256*J)*A
  linarith only [h₁,h₂,h₃,hc₁,hc₂,hc₃,hc₄]

/-- Positive-pair mass with the global rational term retaining logarithmic loss only. -/
def typeIIEnvelope (ε P M N q W : ℝ) :=
  P^ε*(N+N^2/M^(1/8:ℝ))+N^2*q^(ε/4)*(1+Real.log (2*P))^2*W

def typeIIRationalWeight (P α : ℝ) (a q : ℕ) :=
  w4 q/(1+P^4*|α-(a:ℝ)/q|)

theorem positive_pair_estimate_sharp {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ {M : ℕ} {P N α : ℝ} {q a : ℕ}
      (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℤ × ℕ),
      1024≤P → 0<M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^2 → |(q:ℝ)*α-a|≤1/P^2 →
      (∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N) →
      (∀ p ∈ S, orderedArc M α p (r p)) →
      (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤
        K*typeIIEnvelope ε P M N q (typeIIRationalWeight P α a q) := by
  let θ := ε/4
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨C,J,hC,hJ,H⟩ := positive_pair_estimate hθ
  obtain ⟨K,hK,G⟩ := positive_pair_envelope_sharp hε hC hJ
  refine ⟨K,hK,?_⟩
  intro M P N α q a S r hP hM hMP hN hNM hscale hα hq hc hqP he hbox harc
  let W := typeIIRationalWeight P α a q
  have hW : 0≤W := div_nonneg (w4_nonneg _) (by positivity)
  have hw : (q:ℝ)^θ*w4 q*Real.log (2*P)/(1+P^4*|α-(a:ℝ)/q|) =
      (q:ℝ)^θ*W*Real.log (2*P) := by dsimp [W,typeIIRationalWeight]; ring
  have hh := H S r hP hM hMP hN hNM hscale hα hq hc hqP he hbox harc
  dsimp only at hh
  rw [hw] at hh
  exact hh.trans (G hP (by exact_mod_cast hM) hMP hN hscale (Nat.cast_nonneg _) hW)

private theorem box_card {T : Finset ℕ} {N : ℝ} (hN : 0<N)
    (hT : ∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N) : (T.card:ℝ) ≤ 4*N := by
  have ht : T ⊆ Icc 1 ⌊4*N⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (hN.trans_le (hT n hn).1),Nat.le_floor (hT n hn).2⟩
  have h := card_le_card ht
  simp at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

/-- The squared, cutoff Type II sum, with the global denominator carrying only
a small power of q and two logarithms, before estimating the outer coefficients. -/
theorem quartic_typeII_square_sharp {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {M M' : ℕ} {P N α : ℝ} {q a : ℕ} (T : Finset ℕ)
      (lo hi : ℕ → ℕ) (A b : ℕ → ℂ) (K : ℝ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^2 → |(q:ℝ)*α-a|≤1/P^2 → 0≤K →
      (∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T, ‖b n‖≤K) →
      ‖bilinear 4 α M M' T lo hi A b‖^2 ≤
        C*(∑ m ∈ Ioc M M', ‖A m‖^2)*K^2*M *
          typeIIEnvelope ε P M N q (typeIIRationalWeight P α a q) := by
  obtain ⟨C,hC,H⟩ := quartic_bilinear_ordered_budget hε
  obtain ⟨J,hJ,G⟩ := positive_pair_estimate_sharp hε
  refine ⟨C*(20+2*J),by positivity,?_⟩
  intro M M' P N α q a T lo hi A b K hP hM hM' hMP hN hNM heq hα hq hc hqP he hK hT hb
  let W := typeIIRationalWeight P α a q
  let U := (M:ℝ)^(1/8:ℝ)
  let F := typeIIEnvelope ε P M N q W
  let V := ∑ m ∈ Ioc M M', ‖A m‖^2
  let m : ℝ := M
  have hm : 0 < m := Nat.cast_pos.mpr hM
  have hp : 1≤P := by linarith
  have hu : 0<U := Real.rpow_pos_of_pos hm _
  have hv : 0≤V := sum_nonneg (fun _ _ => sq_nonneg _)
  have hW : 0≤W := div_nonneg (w4_nonneg _) (by positivity)
  have hPε := Real.one_le_rpow hp hε.le
  have hh := H α N T lo hi A b K (J*F) hM hM' hK hT hb
    (fun S r hbox harc => G S r hP hM hMP hN hNM heq hα hq hc hqP he hbox harc)
  have hcard := box_card hN hT
  have hbase : m^(7/8+ε) ≤ m*P^ε/U := by
    apply (le_div_iff₀ hu).mpr
    change m^(7/8+ε)*m^(1/8:ℝ) ≤ m*P^ε
    rw [← Real.rpow_add hm,show (7/8:ℝ)+ε+1/8=1+ε by ring,Real.rpow_add hm,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hMP hε.le) hm.le
  have htail : 0≤N^2*(q:ℝ)^(ε/4)*(1+Real.log (2*P))^2*W := by positivity
  have hF₁ : P^ε*(N^2/U) ≤ F := by
    dsimp only [F,typeIIEnvelope]
    linarith only [htail, mul_nonneg (zero_le_one.trans hPε) hN.le]
  have hF₂ : N ≤ F := by
    have h : N ≤ P^ε*N := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPε hN.le
    dsimp only [F,typeIIEnvelope]
    linarith only [h,htail,mul_nonneg (zero_le_one.trans hPε) (div_nonneg (sq_nonneg N) hu.le)]
  have hcard' : (T.card:ℝ) ≤ 4*F := hcard.trans (by linarith only [hF₂])
  have h₁ : C*m^(7/8+ε)*(K*T.card)^2 ≤ 16*C*m*K^2*F := calc
    _ ≤ C*(m*P^ε/U)*(K*(4*N))^2 := by gcongr
    _ = 16*C*m*K^2*(P^ε*(N^2/U)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF₁ (by positivity)
  have h₂ : C*m*K^2*(T.card+2*(J*F)) ≤ C*m*K^2*((4+2*J)*F) :=
    mul_le_mul_of_nonneg_left (by linarith only [hcard']) (by positivity)
  apply hh.trans
  change V*(_+_) ≤ _
  calc _ ≤ V*(16*C*m*K^2*F+C*m*K^2*((4+2*J)*F)) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hv
       _ = _ := by change _ = (C*(20+2*J))*V*K^2*m*F; ring

/-- When q ≤ P², the same envelope gives the coarser form with P^ε
multiplying the entire expression. -/
theorem typeIIEnvelope_le {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P M N q W : ℝ}, 1≤P → 0<M → 0≤N → 0≤q → q≤P^2 → 0≤W →
      typeIIEnvelope ε P M N q W ≤ C*P^ε*(N+N^2/M^(1/8:ℝ)+N^2*W) := by
  let θ := ε/4
  let D := 1+2^θ/θ
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨1+D^2,by positivity,?_⟩
  intro P M N q W hP hM hN hq hqP hW
  have hp := zero_lt_one.trans_le hP
  let R := P^θ
  have hR : 1≤R := Real.one_le_rpow hP hθ.le
  have hr : 0<R := zero_lt_one.trans_le hR
  have hr4 : R^4=P^ε := by
    dsimp [R]; rw [← Real.rpow_mul_natCast hp.le,show θ*((4:ℕ):ℝ)=ε by dsimp [θ]; ring]
  have hlog : 1+Real.log (2*P) ≤ D*R := by
    have hl := Real.log_le_rpow_div (mul_nonneg (by norm_num) hp.le : 0≤2*P) hθ
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp.le] at hl
    change _ ≤ (1+2^θ/θ)*P^θ
    calc _ ≤ P^θ+(2^θ*P^θ/θ) := add_le_add hR hl
         _ = _ := by ring
  have hqR : q^θ≤R^2 := by
    calc _ ≤ (P^2)^θ := Real.rpow_le_rpow hq hqP hθ.le
         _ = R^2 := by
           rw [← Real.rpow_natCast P 2,← Real.rpow_mul hp.le]
           dsimp [R]
           rw [← Real.rpow_mul_natCast hp.le,mul_comm]
           norm_num
  have hl0 := Real.log_nonneg (show 1≤2*P by linarith)
  have hx : q^θ*(1+Real.log (2*P))^2 ≤ D^2*P^ε := calc
    _ ≤ R^2*(D*R)^2 := by gcongr
    _ = D^2*P^ε := by rw [←hr4]; ring
  let V := N+N^2/M^(1/8:ℝ)
  let Z := N^2*W
  have hv : 0≤V := by dsimp [V]; positivity
  have hz : 0≤Z := by dsimp [Z]; positivity
  have hpε : 0≤P^ε := Real.rpow_nonneg hp.le _
  have hc : P^ε*V ≤ P^ε*(V+Z) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) hpε
  have hc' : D^2*P^ε*Z ≤ D^2*P^ε*(V+Z) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) (by positivity)
  calc
    _ = P^ε*V+(q^θ*(1+Real.log (2*P))^2)*Z := by dsimp [typeIIEnvelope,θ,V,Z]; ring
    _ ≤ P^ε*V+(D^2*P^ε)*Z := add_le_add_right (mul_le_mul_of_nonneg_right hx hz) _
    _ ≤ (1+D^2)*P^ε*(V+Z) := by linarith only [hc,hc']

end
end KawadaWooley.QuarticShift
end
