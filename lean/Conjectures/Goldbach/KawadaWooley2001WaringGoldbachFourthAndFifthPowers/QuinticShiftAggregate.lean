import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDivisorAverage
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeightSum
import Mathlib.Analysis.PSeries
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPruning
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticShiftDivisors
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticTrilinearLock
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPairSymmetry
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftPartition
import Mathlib.NumberTheory.Harmonic.Bounds

section
namespace KawadaWooley.QuinticWeight
open Finset
noncomputable section

/-- The contribution (3.20) of the outer indices whose reduced fraction agrees with a/q.
P N log P is the common factor in (3.17), and the sum costs one additional logarithm. -/
theorem matched_shift_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} (P α : ℝ) (S : Finset ℕ) (t d : ℕ → ℕ),
      2 ≤ P → 0 < q → a.Coprime q → S ⊆ Icc 1 ⌊2*P⌋₊ →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ t i*i^5*a=q*d i) →
      (∑ i ∈ S, (t i:ℝ)^(ε/2)*w5 (t i)/(i:ℝ)^2/
        (1+(P^5/(i:ℝ)^5)*|(i:ℝ)^5*α-(d i:ℝ)/t i|)) ≤
        C*(q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|) := by
  have hδ : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hw⟩ := gcd_weight_average_real hδ
  refine ⟨C,hC,?_⟩
  intro q a P α S t d hP hq haq hS he
  let Z := 1+P^5*|α-(a:ℝ)/q|
  let T := (q:ℝ)^(ε/2)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let f := fun i : ℕ => w5 (q/q.gcd (i^5))/(i:ℝ)
  have hpos (i : ℕ) : 0 ≤ f i := div_nonneg (w5_nonneg _) (Nat.cast_nonneg _)
  have hterm (i : ℕ) (hi : i ∈ S) : (t i:ℝ)^(ε/2)*w5 (t i)/(i:ℝ)^2/
      (1+(P^5/(i:ℝ)^5)*|(i:ℝ)^5*α-(d i:ℝ)/t i|) ≤ (T/Z)*f i := by
    have hi1 : 1 ≤ i := (mem_Icc.mp (hS hi)).1
    have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi1
    have hi1' : 1 ≤ (i:ℝ) := by exact_mod_cast hi1
    obtain ⟨ht,hdt,hid⟩ := he i hi
    have ht' : 0 < (t i:ℝ) := Nat.cast_pos.mpr ht
    have hid' : (t i:ℝ)*(i:ℝ)^5*a=(q:ℝ)*d i := by exact_mod_cast hid
    have hden := KawadaWooley.Vaughan.rational_denominator hq haq hdt hid
    rw [Nat.gcd_comm (i^5)] at hden
    have htq : (t i:ℝ) ≤ q := by rw [hden]; exact_mod_cast Nat.div_le_self q _
    have htpot := Real.rpow_le_rpow ht'.le htq hδ.le
    have hf : (d i:ℝ)/t i=(i:ℝ)^5*((a:ℝ)/q) := by field_simp; linarith only [hid']
    have hdiff : |(i:ℝ)^5*α-(d i:ℝ)/t i| = (i:ℝ)^5*|α-(a:ℝ)/q| := by
      rw [hf,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hi'.le 5)]
    rw [hdiff]
    have hden' : Z ≤ 1+(P^5/(i:ℝ)^5)*((i:ℝ)^5*|α-(a:ℝ)/q|) := by
      have hf' : (P^5/(i:ℝ)^5)*((i:ℝ)^5*|α-(a:ℝ)/q|) = P^5*|α-(a:ℝ)/q| := by field_simp
      rw [hf']
    have hsq : (i:ℝ) ≤ (i:ℝ)^2 := by nlinarith only [hi1',sq_nonneg ((i:ℝ)-1)]
    calc _ ≤ ((t i:ℝ)^(ε/2)*w5 (t i)/(i:ℝ)^2)/Z := div_le_div_of_nonneg_left
               (div_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _) (w5_nonneg _)) (sq_nonneg _)) hZ hden'
         _ ≤ (T*w5 (t i)/i)/Z := by
              apply div_le_div_of_nonneg_right _ hZ.le
              apply (div_le_div_of_nonneg_left
                (mul_nonneg (Real.rpow_nonneg ht'.le _) (w5_nonneg _)) hi' hsq).trans
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htpot (w5_nonneg _)) hi'.le
         _ = _ := by dsimp [f]; rw [hden]; ring
  have hsum := sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => hpos i)
  have hres := hw q (2*P) hq (by linarith)
  calc _ ≤ ∑ i ∈ S, (T/Z)*f i := sum_le_sum hterm
       _ = (T/Z)*∑ i ∈ S, f i := (mul_sum ..).symm
       _ ≤ (T/Z)*(C*(q:ℝ)^(ε/2)*w5 q*Real.log (2*P)) :=
         mul_le_mul_of_nonneg_left (hsum.trans hres) (by positivity)
       _ = C*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2))*w5 q*Real.log (2*P)/Z := by dsimp [T]; ring
       _ = _ := by rw [← Real.rpow_add hq',show ε/2+ε/2=ε by ring]

/-- Two coprime centers agree whenever the two (3.18) inequalities hold. -/
theorem outer_shift_lock {P M α : ℝ} {a q i d t : ℕ} (hP : 2 < P) (hM : M ≤ P)
    (hi : 0 < i) (hi16 : (i:ℝ)^16 ≤ M) (ht : (t:ℝ) ≤ M^(5/16:ℝ))
    (hq : (q:ℝ) ≤ P^(5/2:ℝ)) (ha : |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ))
    (hd : |(t:ℝ)*(i^5:ℕ)*α-d| ≤ (i:ℝ)^5*M^(5/16:ℝ)/P^5) :
    t*i^5*a=q*d := by
  have hp : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hi1 : 1≤(i:ℝ) := by exact_mod_cast hi
  have hM1 := (one_le_pow₀ (n:=16) hi1).trans hi16
  have hM0 := zero_lt_one.trans_le hM1
  have hi5 : (i:ℝ)^5 ≤ M^(5/16:ℝ) := by
    have hh := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg i) 16) hi16 (by norm_num : (0:ℝ)≤5/16)
    rwa [←Real.rpow_natCast (i:ℝ) 16,←Real.rpow_mul (Nat.cast_nonneg i),show ((16:ℕ):ℝ)*(5/16)=5 by norm_num,Real.rpow_ofNat] at hh
  have hbase : M^(5/16:ℝ)*M^(5/16:ℝ) ≤ P := by
    rw [←Real.rpow_add hM0]
    apply (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (5/16:ℝ)+5/16≤1)).trans
    simpa only [Real.rpow_one] using hM
  have hti := (mul_le_mul ht hi5 (pow_nonneg (Nat.cast_nonneg i) 5) (Real.rpow_nonneg hM0.le _)).trans hbase
  have his := (mul_le_mul_of_nonneg_right hi5 (Real.rpow_nonneg hM0.le (5/16))).trans hbase
  have hJ : 0<P^(5/2:ℝ) := Real.rpow_pos_of_pos hp _
  have he : P^(5/2:ℝ)*P^(5/2:ℝ)=P^5 := by rw [←Real.rpow_add hp]; norm_num
  have hPL : P^2 ≤ P^(5/2:ℝ) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : (2:ℝ)≤5/2)
  apply KawadaWooley.Vaughan.rational_agreement α
  calc _ ≤ (t:ℝ)*(i^5:ℕ)*(1/P^(5/2:ℝ)) + (q:ℝ)*((i:ℝ)^5*M^(5/16:ℝ)/P^5) :=
            by exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
       _ ≤ P*(1/P^(5/2:ℝ))+P^(5/2:ℝ)*(P/P^5) := by
            rw [Nat.cast_pow]
            exact add_le_add (mul_le_mul_of_nonneg_right hti (by positivity))
              (mul_le_mul hq (div_le_div_of_nonneg_right his (pow_nonneg hp.le 5)) (by positivity) hJ.le)
       _ = (2*P)/P^(5/2:ℝ) := by rw [←he]; field_simp; ring
       _ < 1 := (div_lt_one hJ).mpr ((by nlinarith only [mul_lt_mul_of_pos_right hP hp] : 2*P<P^2).trans_le hPL)

/-- The outer resonant sum (3.20), starting at the two paper approximation inequalities. -/
theorem near_shift_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} (P M α : ℝ) (S : Finset ℕ) (t d : ℕ → ℕ),
      2 < P → M ≤ P → 0 < q → a.Coprime q → (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) →
      S ⊆ Icc 1 ⌊2*P⌋₊ →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ (i:ℝ)^16 ≤ M ∧ (t i:ℝ) ≤ M^(5/16:ℝ) ∧
        |(t i:ℝ)*(i^5:ℕ)*α-d i| ≤ (i:ℝ)^5*M^(5/16:ℝ)/P^5) →
      (∑ i ∈ S, (t i:ℝ)^(ε/2)*w5 (t i)/(i:ℝ)^2/
        (1+(P^5/(i:ℝ)^5)*|(i:ℝ)^5*α-(d i:ℝ)/t i|)) ≤
        C*(q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|) := by
  obtain ⟨C,hC,hs⟩ := matched_shift_average hε
  refine ⟨C,hC,?_⟩
  intro q a P M α S t d hP hM hq haq hqhi ha hS he
  apply hs P α S t d hP.le hq haq hS
  intro i hi
  obtain ⟨ht,hdt,h8,h2,hd⟩ := he i hi
  exact ⟨ht,hdt,outer_shift_lock hP hM (mem_Icc.mp (hS hi)).1 h8 h2 hqhi ha hd⟩

end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticWeight
open Finset
noncomputable section

/-- The failed height conditions in (3.18) yield exactly the Weyl saving. -/
theorem far_shift_decay {P M θ : ℝ} {i t d : ℕ} (hP : 0<P) (hM : 0<M)
    (hi : 0 < i) (ht : 0<t)
    (hfar : M^(5/16:ℝ)<(t:ℝ) ∨ (i:ℝ)^5*M^(5/16:ℝ)/P^5 < |(t:ℝ)*θ-d|) :
    w5 t/(1+(P^5/(i:ℝ)^5)*|θ-(d:ℝ)/t|) ≤ 5^3125/M^(1/16:ℝ) := by
  let z := (P^5/(i:ℝ)^5)*|θ-(d:ℝ)/t|
  have hz : 0≤z := by dsimp [z]; positivity
  have ht' := Nat.cast_pos (α:=ℝ).mpr ht
  have hi' := Nat.cast_pos (α:=ℝ).mpr hi
  have hnear : M^(5/16:ℝ) ≤ (t:ℝ)*(1+z) := by
    rcases hfar with htr|hres
    · exact htr.le.trans (le_mul_of_one_le_right ht'.le (by linarith))
    have he : |(t:ℝ)*θ-d|=t*|θ-(d:ℝ)/t| := by
      rw [show (t:ℝ)*θ-d=t*(θ-(d:ℝ)/t) by field_simp,abs_mul,abs_of_pos ht']
    rw [he,div_lt_iff₀ (pow_pos hP _)] at hres
    have hle : M^(5/16:ℝ)≤(t:ℝ)*z := by
      dsimp [z]
      calc _ ≤ ((t:ℝ)*|θ-(d:ℝ)/t| *P^5)/(i:ℝ)^5 := (le_div_iff₀ (pow_pos hi' 5)).mpr (by linarith only [hres])
           _ = _ := by ring
    linarith only [hle,ht']
  have h := QuinticPruning.height_decay (η:=0) (ν:=1/5) (Real.rpow_pos_of_pos hM _) hz ht
    (by norm_num) (by norm_num) (by norm_num) hnear
  rw [Real.rpow_zero,one_mul,←Real.rpow_mul hM.le,show (5/16:ℝ)*(-(1/5))= -(1/16) by norm_num,Real.rpow_neg hM.le,←div_eq_mul_inv] at h
  exact h

/-- The tail in n₀ beyond M^(1/16) costs at most 2/M^(1/16). -/
theorem sum_large_shift_sq {M : ℝ} (hM : 0 < M) {B : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Icc 1 B) (hbig : ∀ i ∈ S, M < (i:ℝ)^16) :
    (∑ i ∈ S, ((i:ℝ)^2)⁻¹) ≤ 2/M^(1/16:ℝ) := by
  let R := M^(1/16:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hM _
  have hs : S ⊆ Ioo ⌊R⌋₊ (B+1) := by
    intro i hi
    have hi1 := (mem_Icc.mp (hS hi)).1
    have he := Real.rpow_lt_rpow hM.le (hbig i hi) (by norm_num : (0:ℝ)<1/16)
    rw [← Real.rpow_natCast (i:ℝ) 16,←Real.rpow_mul (Nat.cast_nonneg _),show (16:ℕ)*(1/16:ℝ)=1 by norm_num,
      Real.rpow_one] at he
    exact mem_Ioo.mpr ⟨(Nat.floor_lt hR.le).mpr he,by have := (mem_Icc.mp (hS hi)).2; omega⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans
  apply (sum_Ioo_inv_sq_le (α := ℝ) ⌊R⌋₊ (B+1)).trans
  exact div_le_div_of_nonneg_left (by norm_num) hR (Nat.lt_floor_add_one R).le

end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticWeight
open Finset
noncomputable section

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- Sum (3.17) over every outer shift index. This combines both exceptional ranges in
(3.19) with the matched rational contribution (3.20). -/
theorem outer_shift_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} (P M α : ℝ) (S : Finset ℕ) (t d : ℕ → ℕ),
      2 < P → 0 < M → M ≤ P → 0 < q → a.Coprime q → (q:ℝ) ≤ P^(5/2:ℝ) →
      |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) → S ⊆ Icc 1 ⌊2*P⌋₊ →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ (t i:ℝ) ≤ P^6) →
      (∑ i ∈ S, (t i:ℝ)^(ε/6)*w5 (t i)/(i:ℝ)^2/
        (1+(P^5/(i:ℝ)^5)*|(i:ℝ)^5*α-(d i:ℝ)/t i|)) ≤
        C*(P^ε/M^(1/16:ℝ) + (q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|)) := by
  classical
  obtain ⟨D,hD,hclose⟩ := near_shift_average hε
  obtain ⟨K,hK,hKe⟩ : ∃ K : ℝ, 0<K ∧ K=5^3125 := ⟨_,by positivity,rfl⟩
  refine ⟨D+4*K,by positivity,?_⟩
  intro q a P M α S t d hP hM hMP hq haq hqhi ha hS ht
  have hp : 0<P := by linarith
  let R := M^(1/16:ℝ)
  have hR : 0<R := Real.rpow_pos_of_pos hM _
  let Z (i : ℕ) := 1+(P^5/(i:ℝ)^5)*|(i:ℝ)^5*α-(d i:ℝ)/t i|
  have hZ (i : ℕ) : 1 ≤ Z i := by dsimp [Z]; exact le_add_of_nonneg_right (by positivity)
  let f (i : ℕ) := (t i:ℝ)^(ε/6)*w5 (t i)/(i:ℝ)^2/Z i
  let close := fun i : ℕ => (i:ℝ)^16 ≤ M ∧ (t i:ℝ) ≤ M^(5/16:ℝ) ∧
      |(t i:ℝ)*(i^5:ℕ)*α-d i| ≤ (i:ℝ)^5*M^(5/16:ℝ)/P^5
  let G := S.filter close
  let F := S.filter (fun i => ¬close i)
  let A : Finset ℕ := F.filter (fun i : ℕ => M < (i:ℝ)^16)
  let B : Finset ℕ := F.filter (fun i : ℕ => ¬M < (i:ℝ)^16)
  have hGF : (∑ i ∈ S, f i) = (∑ i ∈ G, f i)+(∑ i ∈ F, f i) :=
    (sum_filter_add_sum_filter_not S close f).symm
  have hAB : (∑ i ∈ F, f i) = (∑ i ∈ A, f i)+(∑ i ∈ B, f i) :=
    (sum_filter_add_sum_filter_not F (fun i : ℕ => M < (i:ℝ)^16) f).symm
  have hAS : A ⊆ S := (filter_subset ..).trans (filter_subset ..)
  have hBS : B ⊆ S := (filter_subset ..).trans (filter_subset ..)
  have hGS : G ⊆ S := filter_subset ..
  have hpow {i : ℕ} (hi : i ∈ S) : (t i:ℝ)^(ε/6) ≤ P^ε := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (ht i hi).2.2 (by positivity : 0≤ε/6)).trans_eq
    rw [←Real.rpow_natCast P 6,←Real.rpow_mul hp.le,show (6:ℕ)*(ε/6)=ε by push_cast; ring]
  have hweight {i : ℕ} (hi : i ∈ S) : w5 (t i) ≤ K := by
    rw [hKe]
    apply (w5_upper (t i)).trans
    apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (ht i hi).1) (by norm_num)
  have hpoint (i : ℕ) : f i = (t i:ℝ)^(ε/6)*(w5 (t i)/Z i)*((i:ℝ)^2)⁻¹ := by dsimp [f]; ring
  have hbig : (∑ i ∈ A, f i) ≤ (P^ε*K)*(2/R) := by
    calc _ ≤ ∑ i ∈ A, (P^ε*K)*((i:ℝ)^2)⁻¹ := by
             apply sum_le_sum
             intro i hi
             rw [hpoint]
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             have hzl := (div_le_self (w5_nonneg _) (hZ i)).trans (hweight (hAS hi))
             exact mul_le_mul (hpow (hAS hi)) hzl (div_nonneg (w5_nonneg _) (zero_le_one.trans (hZ _)))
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
             have hi8 : (i:ℝ)^16 ≤ M := le_of_not_gt hab.2
             have hfar : M^(5/16:ℝ) < (t i:ℝ) ∨ (i:ℝ)^5*M^(5/16:ℝ)/P^5 < |(t i:ℝ)*((i:ℝ)^5*α)-d i| := by
               by_contra! hf
               apply hc
               exact ⟨hi8,hf.1,by simpa only [Nat.cast_pow,mul_assoc] using hf.2⟩
             have hdec := far_shift_decay hp hM (mem_Icc.mp (hS (hBS hi))).1 (ht i (hBS hi)).1 hfar
             rw [←hKe] at hdec
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact mul_le_mul (hpow (hBS hi)) hdec (div_nonneg (w5_nonneg _) (zero_le_one.trans (hZ _)))
               (Real.rpow_nonneg hp.le _)
         _ = (P^ε*(K/R))*∑ i ∈ B, ((i:ℝ)^2)⁻¹ := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  let Q := (q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|)
  have hQ : 0≤Q := by dsimp [Q]; positivity [w5_nonneg q,Real.log_nonneg (by linarith : 1≤2*P)]
  have hgood : (∑ i ∈ G, f i) ≤ D*Q := by
    have hh := hclose P M α G t d hP hMP hq haq hqhi ha (hGS.trans hS) (fun i hi =>
      ⟨(ht i (hGS hi)).1,(ht i (hGS hi)).2.1,(mem_filter.mp hi).2⟩)
    apply (sum_le_sum fun i hi => ?_).trans (hh.trans_eq (by dsimp [Q]; ring))
    apply div_le_div_of_nonneg_right _ (zero_le_one.trans (hZ _))
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (w5_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (ht i (hGS hi)).1) (by linarith)
  change (∑ i ∈ S, f i) ≤ (D+4*K)*(P^ε/R+Q)
  rw [hGF,hAB]
  have hslack : 0 ≤ D*(P^ε/R)+4*K*Q := by positivity
  calc _ ≤ D*Q+((P^ε*K)*(2/R)+(P^ε*(K/R))*2) := add_le_add hgood (add_le_add hbig hsmall)
       _ ≤ (D*Q+((P^ε*K)*(2/R)+(P^ε*(K/R))*2))+(D*(P^ε/R)+4*K*Q) :=
         le_add_of_nonneg_right hslack
       _ = _ := by ring

end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticWeight
open Finset
noncomputable section

/-- Endpoint damping for the reduced modulus t/(t,l), with an explicit divisor-count cost. -/
theorem shift_weight_damped {t : ℕ} (ht : 0 < t) (L : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (∑ l ∈ Icc 1 L, w5 (t/t.gcd l)/(1+Z*l)) ≤
      (t.divisors.card:ℝ)^4*w5 t*((L:ℝ)/(1+Z*L))*(1+Real.log L) := by
  let A := (t.divisors.card:ℝ)^3*w5 t
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (w5_nonneg _)
  have hw (l : ℕ) : w5 (t/t.gcd l) ≤ A*((t.gcd l:ℕ):ℝ) := by
    have hd0 := Nat.gcd_pos_of_pos_left l ht
    have hvd : v5 (t.gcd l) ∣ t.gcd l := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : (5:ℕ) ≠ 0)).mp
      (dvd_pow_self _ (by decide))
    have hv : (v5 (t.gcd l):ℝ) ≤ t.gcd l := by exact_mod_cast Nat.le_of_dvd hd0 hvd
    calc _ ≤ (t.divisors.card:ℝ)^3*(v5 (t.gcd l):ℝ)*w5 t := weight_divisor_bound ht (Nat.gcd_dvd_left ..)
         _ = A*(v5 (t.gcd l):ℝ) := by dsimp [A]; ring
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
      (∑ l ∈ S, w5 (t/t.gcd l)/(1+Z*l)) ≤
        C*(t:ℝ)^ε*w5 t*(L/(1+Z*L))*(1+Real.log L) := by
  obtain ⟨C,hC,hd⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (show 0 < ε/4 by positivity)
  refine ⟨C^4,pow_pos hC _,?_⟩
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
  have hcard : (t.divisors.card:ℝ)^4 ≤ C^4*(t:ℝ)^ε := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd t ht) 4).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 2
    norm_num
  apply (sum_le_sum_of_subset_of_nonneg hS fun l _ _ => div_nonneg (w5_nonneg _) (by positivity)).trans
  apply (shift_weight_damped ht N hZ).trans
  have hweight := mul_le_mul_of_nonneg_right hcard (w5_nonneg t)
  have hprod := mul_le_mul hweight hfrac (by positivity) (mul_nonneg (by positivity) (w5_nonneg t))
  exact mul_le_mul hprod hlog hlog0 (mul_nonneg (mul_nonneg (by positivity) (w5_nonneg t)) (by positivity))

/-- The primitive-shift normalization of (3.16) and (3.17), with N = P/(2M).
Take β = |n₀⁵ α − d/t| for the approximant to the dilated frequency. -/
theorem shift_weight_paper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t n₀ : ℕ} {P M N β : ℝ} (S : Finset ℕ),
      0 < t → 0 < n₀ → 2 ≤ P → 1 ≤ M → 0 < N → 2*M*N=P → 0 ≤ β →
      (n₀:ℝ) ≤ 4*N → S ⊆ Icc 1 ⌊4*N/n₀⌋₊ →
      (∑ l ∈ S, (P/n₀)*w5 (t/t.gcd l)/(1+(P^4*M*β/(n₀:ℝ)^4)*l)) ≤
        C*(t:ℝ)^ε*w5 t*(P*N/(n₀:ℝ)^2)*(1+Real.log (2*P))/(1+(P^5/(n₀:ℝ)^5)*β) := by
  obtain ⟨C,hC,hw⟩ := shift_weight_average hε
  refine ⟨4*C,by positivity,?_⟩
  intro t n₀ P M N β S ht hn hP hM hN hscale hβ hcut hS
  have hn' : 0 < (n₀:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n₀:ℝ) := by exact_mod_cast hn
  have hp : 0 < P := by linarith
  let L := 4*N/n₀
  let Z := P^4*M*β/(n₀:ℝ)^4
  have hL : 1 ≤ L := (one_le_div hn').mpr hcut
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hLmax : L ≤ 2*P := by
    apply (div_le_self (by positivity : 0 ≤ 4*N) hn1).trans
    rw [← hscale]
    nlinarith only [mul_le_mul_of_nonneg_right hM hN.le]
  have hlog : 1+Real.log L ≤ 1+Real.log (2*P) := add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hL) hLmax)
  have hdecay : Z*L=2*(P^5/(n₀:ℝ)^5)*β := by
    dsimp [Z,L]
    rw [← hscale]
    ring
  have hden : 1+(P^5/(n₀:ℝ)^5)*β ≤ 1+Z*L := by rw [hdecay]; nlinarith only [show 0 ≤ P^5/(n₀:ℝ)^5*β by positivity]
  have hden0 : 0 < 1+(P^5/(n₀:ℝ)^5)*β := by positivity
  have hfrac := div_le_div_of_nonneg_left (zero_le_one.trans hL) hden0 hden
  have hs := hw L Z S ht hL hZ hS
  have hwt : 0 ≤ C*(t:ℝ)^ε*w5 t := mul_nonneg (by positivity) (w5_nonneg _)
  calc _ = (P/n₀)*∑ l ∈ S, w5 (t/t.gcd l)/(1+Z*l) := by
           rw [Finset.mul_sum]
           apply sum_congr rfl
           intro l _
           dsimp [Z]
           ring
       _ ≤ (P/n₀)*(C*(t:ℝ)^ε*w5 t*(L/(1+Z*L))*(1+Real.log L)) :=
         mul_le_mul_of_nonneg_left hs (by positivity)
       _ ≤ (P/n₀)*(C*(t:ℝ)^ε*w5 t*(L/(1+(P^5/(n₀:ℝ)^5)*β))*(1+Real.log (2*P))) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply mul_le_mul (mul_le_mul_of_nonneg_left hfrac hwt) hlog
           · linarith [Real.log_nonneg hL]
           · exact mul_nonneg hwt (div_nonneg (zero_le_one.trans hL) hden0.le)
       _ = _ := by dsimp [L]; ring

end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticWeight
open Finset
noncomputable section

set_option maxHeartbeats 800000 in
/-- The complete sum of the common-fraction shift terms between (3.16) and (3.20). -/
theorem summed_shift_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P M N α : ℝ} {q a : ℕ} (S : Finset ℕ) (T : ℕ → Finset ℕ) (t d : ℕ → ℕ),
      2 < P → 1 ≤ M → M ≤ P → 0 < N → 2*M*N=P →
      0 < q → a.Coprime q → (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) →
      S ⊆ Icc 1 ⌊4*N⌋₊ → (∀ i ∈ S, T i ⊆ Icc 1 ⌊4*N/i⌋₊) →
      (∀ i ∈ S, 0 < t i ∧ (d i).Coprime (t i) ∧ (t i:ℝ) ≤ P^6) →
      (∑ i ∈ S, (t i:ℝ)^(ε/12)*∑ l ∈ T i, (P/i)*w5 (t i/(t i).gcd l)/
        (1+(P^4*M*|(i:ℝ)^5*α-(d i:ℝ)/t i|/(i:ℝ)^4)*l)) ≤
        C*P*N*(1+Real.log (2*P))*(P^ε/M^(1/16:ℝ) +
          (q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|)) := by
  obtain ⟨A,hA,hin⟩ := shift_weight_paper (show 0<ε/12 by positivity)
  obtain ⟨B,hB,hout⟩ := outer_shift_average hε
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro P M N α q a S T t d hP hM hMP hN hscale hq haq hqhi ha hS hT ht
  have hp : 0 < P := by linarith
  have hcap : 4*N ≤ 2*P := by rw [←hscale]; nlinarith only [mul_le_mul_of_nonneg_right hM hN.le]
  have hS' := hS.trans (Icc_subset_Icc le_rfl (Nat.floor_mono hcap))
  let H := A*P*N*(1+Real.log (2*P))
  have hH : 0 ≤ H := by dsimp [H]; positivity [Real.log_nonneg (by linarith : 1 ≤ 2*P)]
  let f := fun i : ℕ => (t i:ℝ)^(ε/6)*w5 (t i)/(i:ℝ)^2/
        (1+(P^5/(i:ℝ)^5)*|(i:ℝ)^5*α-(d i:ℝ)/t i|)
  have hout' := hout P M α S t d hP (zero_lt_one.trans_le hM) hMP hq haq hqhi ha hS' ht
  have hrow (i : ℕ) (hi : i ∈ S) :
      (t i:ℝ)^(ε/12)*∑ l ∈ T i, (P/i)*w5 (t i/(t i).gcd l)/
        (1+(P^4*M*|(i:ℝ)^5*α-(d i:ℝ)/t i|/(i:ℝ)^4)*l) ≤ H*f i := by
    have hi' := mem_Icc.mp (hS hi)
    have hiR : (i:ℝ) ≤ 4*N := (Nat.le_floor_iff (by positivity : 0 ≤ 4*N)).mp hi'.2
    have h := hin (T i) (ht i hi).1 hi'.1 hP.le hM hN hscale (abs_nonneg ((i:ℝ)^5*α-(d i:ℝ)/t i)) hiR (hT i hi)
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t i:ℝ)^(ε/12))).trans_eq
    have hpow : (t i:ℝ)^(ε/6)=(t i:ℝ)^(ε/12)*(t i:ℝ)^(ε/12) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (ht i hi).1),show ε/12+ε/12=ε/6 by ring]
    dsimp [H,f]
    rw [hpow]
    ring
  calc _ ≤ ∑ i ∈ S, H*f i := sum_le_sum hrow
       _ = H*∑ i ∈ S, f i := (mul_sum ..).symm
       _ ≤ _ := (mul_le_mul_of_nonneg_left hout' hH).trans_eq (by dsimp [H]; ring)

end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticShift
open Finset KawadaWooley.QuinticRootFiber
noncomputable section
open scoped Classical

private theorem mem_roots {G : Type*} [CommGroup G] [Fintype G] (x : G) :
    x ∈ fifthRoots G ↔ x^5 = 1 := by simp [fifthRoots]

def solutions (N l d : ℕ) :=
  (Icc 1 N).filter (fun n => n.Coprime l ∧ d ∣ dividedDiff n l)

/-- Each fifth root contributes at most one congruence class modulo d/gcd(d,l). -/
theorem root_classes {d : ℕ} [NeZero d] (N l : ℕ) :
    (solutions N l d).card ≤ (N/(d/d.gcd l)+1)*(fifthRoots (ZMod d)ˣ).card := by
  let S := solutions N l d
  let k := d/d.gcd l
  have hex (n : ℕ) (hn : n ∈ S) := exists_rotation (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
  let y := fun n => if h : n ∈ S then (hex n h).choose else 1
  have hy {n : ℕ} (hn : n ∈ S) : (y n)^5=1 ∧ ((y n : (ZMod d)ˣ):ZMod d)*n=(n:ZMod d)+l := by
    simpa only [y,dif_pos hn] using (hex n hn).choose_spec
  have hinj : S.card ≤ ((range (N/k+1)) ×ˢ fifthRoots (ZMod d)ˣ).card := by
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
      ((solutions N l d).card:ℝ) ≤ C*(d:ℝ)^ε*(1+5*(N:ℝ)/d) := by
  obtain ⟨C,hC,hf⟩ := unit_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro N l d _
  by_cases he : (solutions N l d).Nonempty
  · obtain ⟨n,hn⟩ := he
    have h5 := gcd_shift_divides_five (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
    let g := d.gcd l
    let k := d/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos d)
    have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hgg : g ∣ d := Nat.gcd_dvd_left _ _
    have hk : k*g=d := Nat.div_mul_cancel hgg
    have h5' : (g:ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 5) h5
    have hq : ((N/k:ℕ):ℝ) ≤ 5*(N:ℝ)/d := by
      apply (le_div_iff₀ hd).mpr
      have hh : (N/k)*k ≤ N := Nat.div_mul_le_self ..
      have hhr : ((N/k:ℕ):ℝ)*k ≤ N := by exact_mod_cast hh
      calc ((N/k:ℕ):ℝ)*d = (((N/k:ℕ):ℝ)*k)*g := by rw [←hk,Nat.cast_mul]; ring
           _ ≤ (N:ℝ)*5 := mul_le_mul hhr h5' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
           _ = _ := mul_comm ..
    have hr : ((fifthRoots (ZMod d)ˣ).card:ℝ) ≤ C*(d:ℝ)^ε := by
      convert hf d (1:(ZMod d)ˣ) using 3
      ext x
      simp [fifthRoots]
    have hh : ((solutions N l d).card:ℝ) ≤ (((N/k:ℕ):ℝ)+1)*((fifthRoots (ZMod d)ˣ).card:ℝ) := by
      exact_mod_cast root_classes N l
    apply hh.trans
    rw [mul_comm (C*_)]
    exact mul_le_mul (by linarith only [hq]) hr (Nat.cast_nonneg _) (by positivity)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open Finset KawadaWooley.QuinticWeight
noncomputable section
open scoped Classical

private theorem sum_classes (N l s : ℕ) (hs : 0 < s) :
    let T := (Icc 1 N).filter (fun n => n.Coprime l)
    (∑ n ∈ T, w5 (s/(s.gcd (dividedDiff n l)))) ≤
      ∑ d ∈ s.divisors, w5 (s/d)*((solutions N l d).card:ℝ) := by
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
  calc _ = ∑ n ∈ F, w5 (s/d) := sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
       _ = w5 (s/d)*(F.card:ℝ) := by simp [mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (w5_nonneg _)

private theorem uniform_weight_bound : ∃ K : ℝ, 0<K ∧ ∀ j : ℕ, 0<j → w5 j ≤ K := by
  refine ⟨5^3125,by positivity,?_⟩
  intro j hj
  apply (w5_upper j).trans
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj) (by norm_num))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 700000 in
/-- The sum of reduced quintic weights over primitive shifts, as in (3.11). -/
theorem divided_weight_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N l s : ℕ, 0 < s →
      (∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime l), w5 (s/(s.gcd (dividedDiff n l)))) ≤
        C*(s:ℝ)^ε*(1+(N:ℝ)*w5 s) := by
  obtain ⟨A,hA,hcnt⟩ := solution_count (half_pos hε)
  obtain ⟨B,hB,hw⟩ := divisor_average_linear (half_pos hε)
  obtain ⟨D,hD,hdv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow (half_pos hε)
  obtain ⟨K,hK,hKj⟩ := uniform_weight_bound
  refine ⟨A*(K*D+5*B),by positivity,?_⟩
  intro N l s hs
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  let z := (s:ℝ)^(ε/2)
  have hz : 0 < z := Real.rpow_pos_of_pos hs' _
  have hsq : z*z = (s:ℝ)^ε := by dsimp [z]; rw [←Real.rpow_add hs']; congr 1; ring
  have hrow (d : ℕ) (hd : d ∈ s.divisors) : ((solutions N l d).card:ℝ) ≤ A*z*(1+5*(N:ℝ)/d) := by
    have hd0 := Nat.pos_of_mem_divisors hd
    haveI : NeZero d := ⟨hd0.ne'⟩
    apply (hcnt N l d).trans
    gcongr
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_dvd hs (Nat.mem_divisors.mp hd).1) (half_pos hε).le
  have hu : (∑ d ∈ s.divisors, w5 (s/d)) ≤ K*D*z := by
    calc _ ≤ ∑ d ∈ s.divisors, K := by
                apply sum_le_sum
                intro d hd
                have hd0 := Nat.pos_of_mem_divisors hd
                have hn := Nat.div_pos (Nat.le_of_dvd hs (Nat.mem_divisors.mp hd).1) hd0
                exact hKj _ hn
         _ = K*(s.divisors.card:ℝ) := by simp [mul_comm]
         _ ≤ K*(D*z) := mul_le_mul_of_nonneg_left (hdv s hs) hK.le
         _ = _ := by ring
  apply (sum_classes N l s hs).trans
  calc _ ≤ ∑ d ∈ s.divisors, w5 (s/d)*(A*z*(1+5*(N:ℝ)/d)) :=
            sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hrow d hd) (w5_nonneg _)
       _ = A*z*((∑ d ∈ s.divisors, w5 (s/d))+5*N*∑ d ∈ s.divisors, w5 (s/d)/(d:ℝ)) := by
            simp only [mul_add,mul_sum,←sum_add_distrib]
            apply sum_congr rfl
            intro d _
            ring
       _ ≤ A*z*(K*D*z+5*N*(B*z*w5 s)) :=
            mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul_of_nonneg_left (hw s hs) (by positivity))) (by positivity)
       _ ≤ A*(K*D+5*B)*(z*z)*(1+(N:ℝ)*w5 s) := by
            have hw0 := w5_nonneg s
            nlinarith only [show 0 ≤ A*K*D*(z*z)*N*w5 s by positivity,show 0 ≤ 5*A*B*(z*z) by positivity]
       _ = _ := by rw [hsq]

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open Finset KawadaWooley.QuinticWeight
noncomputable section
open scoped Classical

theorem diff_bounds (n l : ℕ) : 5*n^4 ≤ dividedDiff n l ∧ dividedDiff n l ≤ 5*(n+l)^4 := by
  unfold dividedDiff
  constructor <;> nlinarith only [Nat.zero_le (n^3*l),Nat.zero_le (n^2*l^2),Nat.zero_le (n*l^3),Nat.zero_le (l^4)]

/-- Summing the resonant rows after their reduced fractions have been identified. -/
theorem matched_shift_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s c N l : ℕ} (T : Finset ℕ) (r b : ℕ → ℕ) {θ H U Y : ℝ},
      0 < s → c.Coprime s → 0 < H → 0 < U → 0 ≤ Y → (s:ℝ)*U ≤ H →
      T ⊆ (Icc 1 N).filter (fun n => n.Coprime l) →
      (∀ n ∈ T, let D := (dividedDiff n l:ℝ)
        0 < r n ∧ (b n).Coprime (r n) ∧ Y ≤ D ∧ D*|(s:ℝ)*θ-c| ≤ 1/U ∧
        (r n:ℝ)*(1+|D*θ-(b n:ℝ)/r n| *H) < U) →
      (∑ n ∈ T, w5 (r n)/(1+|(dividedDiff n l:ℝ)*θ-(b n:ℝ)/r n| *H)) ≤
        C*(s:ℝ)^ε*(1+(N:ℝ)*w5 s)/(1+Y*|θ-(c:ℝ)/s| *H) := by
  obtain ⟨C,hC,hw⟩ := divided_weight_average hε
  refine ⟨C,hC,?_⟩
  intro s c N l T r b θ H U Y hs hc hH hU hY hsU hsub hall
  have hden : 0 < 1+Y*|θ-(c:ℝ)/s| *H := by positivity
  calc
    _ ≤ ∑ n ∈ T, w5 (s/(s.gcd (dividedDiff n l)))/(1+Y*|θ-(c:ℝ)/s| *H) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hr,hb,hy,hd,hnear⟩ := hall n hn
        have hh := (QuinticTrilinear.lock_fraction hs hr hc hb hH hU hd hsU hnear).2
        rw [hh,Nat.gcd_comm (dividedDiff n l) s]
        exact div_le_div_of_nonneg_left (w5_nonneg _) hden (by gcongr)
    _ = (∑ n ∈ T, w5 (s/(s.gcd (dividedDiff n l))))/(1+Y*|θ-(c:ℝ)/s| *H) := (sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right
         ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => w5_nonneg _)).trans (hw N l s hs)) hden.le

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open Finset KawadaWooley.QuinticWeight
noncomputable section
open scoped Classical

/-- Primitive quintic shifts with n+l ≤ 4M share a single reduced rational approximation for each l. -/
theorem shifted_sum_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M θ : ℝ} (hM : 1 ≤ M) (hθ : 0 ≤ θ),
      ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ 64*M^(75/16:ℝ) ∧
      |(s:ℝ)*θ-c| ≤ 1/(64*M^(75/16:ℝ)) ∧
      ∀ {N l : ℕ} (T : Finset ℕ) (b r : ℕ → ℕ) {Y : ℝ}, 0 ≤ Y →
      T ⊆ (Icc 1 N).filter (fun n => n.Coprime l) →
      (∀ n ∈ T, ((n+l:ℕ):ℝ) ≤ 4*M ∧ Y ≤ (dividedDiff n l:ℝ) ∧
        0 < r n ∧ (b n).Coprime (r n) ∧
        (r n:ℝ)*(1+|(dividedDiff n l:ℝ)*θ-(b n:ℝ)/r n| *M^5) < M^(5/16:ℝ)/64) →
      (∑ n ∈ T, w5 (r n)/(1+|(dividedDiff n l:ℝ)*θ-(b n:ℝ)/r n| *M^5)) ≤
        C*(s:ℝ)^ε*(1+(N:ℝ)*w5 s)/(1+Y*|θ-(c:ℝ)/s| *M^5) := by
  obtain ⟨C,hC,hw⟩ := matched_shift_sum hε
  refine ⟨C,hC,?_⟩
  intro M θ hM hθ
  have hM0 := zero_lt_one.trans_le hM
  let J := 64*M^(75/16:ℝ)
  let U := M^(5/16:ℝ)/64
  have hU : 0 < U := by dsimp [U]; positivity
  have hJ : 1 ≤ J := by
    dsimp [J]
    linarith only [Real.one_le_rpow hM (by norm_num : (0:ℝ)≤75/16)]
  have hJ0 := zero_lt_one.trans_le hJ
  have hsU : J*U=M^5 := by
    calc _ = M^(75/16:ℝ)*M^(5/16:ℝ) := by dsimp [J,U]; ring
         _ = _ := by rw [←Real.rpow_add hM0]; norm_num
  obtain ⟨c,s,hs,hc,hden,he⟩ := QuarticShift.approximant hθ hJ
  refine ⟨c,s,hs,hc,hden,he,?_⟩
  intro N l T b r Y hY hsub hall
  apply hw T r b hs hc (pow_pos hM0 5) hU hY ((mul_le_mul_of_nonneg_right hden hU.le).trans_eq hsU) hsub
  intro n hn
  obtain ⟨hsize,hy,hr,hb,hnear⟩ := hall n hn
  refine ⟨hr,hb,hy,?_,hnear⟩
  have hmax : (dividedDiff n l:ℝ) ≤ 1280*M^4 := by
    have hh : (dividedDiff n l:ℝ) ≤ 5*((n+l:ℕ):ℝ)^4 := by exact_mod_cast (diff_bounds n l).2
    apply hh.trans
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (n+l) : (0:ℝ) ≤ ((n+l:ℕ):ℝ)) hsize 4]
  apply (mul_le_mul hmax he (abs_nonneg _) (by positivity)).trans
  rw [mul_one_div,div_le_div_iff₀ hJ0 hU,one_mul]
  dsimp [U,J]
  have he : M^4*M^(5/16:ℝ) ≤ M^(75/16:ℝ) := by
    rw [←Real.rpow_natCast M 4,←Real.rpow_add hM0]
    apply Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  nlinarith only [he,Real.rpow_nonneg hM0.le (75/16:ℝ)]

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open KawadaWooley.Bilinear
open Finset KawadaWooley.QuinticWeight KawadaWooley.QuinticBilinear
noncomputable section

/-- The primitive variable n lies above N/g. Its divided difference has scale (N/g)^4. -/
theorem primitive_row_scale {U : ℝ} {n l : ℕ} (hU : 0 ≤ U) (hn : U ≤ n) :
    5*U^4 ≤ (dividedDiff n l : ℝ) := by
  have h : 5*(n:ℝ)^4 ≤ (dividedDiff n l:ℝ) := by exact_mod_cast (diff_bounds n l).1
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hn 4) (by norm_num : (0:ℝ) ≤ 5)).trans h

theorem primitive_fiber_frequency {α : ℝ} (hα : 0 ≤ α) (g l n : ℕ) :
    abs (pairFreq α (g*n,g*(n+l))) =
      (dividedDiff n l:ℝ)*((g:ℝ)^5*l*α) := by
  have hh : (n:ℝ)^5+(l:ℝ)*(dividedDiff n l:ℝ)=((n:ℝ)+l)^5 := by exact_mod_cast (shifted_fifth n l).symm
  have hle : ((g*n:ℕ):ℝ)^5 ≤ ((g*(n+l):ℕ):ℝ)^5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg (g*n)) (by exact_mod_cast Nat.mul_le_mul_left g (Nat.le_add_right n l)) 5
  dsimp only [pairFreq,frequency]
  rw [abs_mul,abs_of_nonneg hα,abs_of_nonpos (sub_nonpos.mpr hle)]
  push_cast
  linear_combination -α*(g:ℝ)^5*hh

/-- A single fraction controls the full row of exceptional pairs with a fixed gcd and shift.
The width U is the scale of the smaller primitive coordinate (the original scale divided by g). -/
theorem primitive_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} {U α : ℝ} (g l : ℕ) (hM : 0 < M)
      (hU : 0 ≤ U) (hUM : U ≤ M) (hα : 0 ≤ α),
      let θ := (g:ℝ)^5*l*α
      ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ 64*(M:ℝ)^(75/16:ℝ) ∧
        |(s:ℝ)*θ-c| ≤ 1/(64*(M:ℝ)^(75/16:ℝ)) ∧
        ∀ (T : Finset ℕ) (r : ℕ → ℤ × ℕ),
        (∀ n ∈ T, 0 < n ∧ n.Coprime l ∧ U ≤ n ∧ ((n+l:ℕ):ℝ) ≤ 4*U ∧
          0 < (r n).2 ∧ (r n).1.natAbs.Coprime (r n).2 ∧
          ((r n).2:ℝ)*(1+|pairFreq α (g*n,g*(n+l))-((r n).1:ℝ)/(r n).2| *
            (M:ℝ)^5) < (M:ℝ)^(5/16:ℝ)/64) →
        (∑ n ∈ T, rationalMass M (pairFreq α (g*n,g*(n+l))) (r n)) ≤
          C*(s:ℝ)^ε*(1+(⌊4*U⌋₊:ℝ)*w5 s)/(1+5*U^4*|θ-(c:ℝ)/s| *(M:ℝ)^5) := by
  obtain ⟨C,hC,hw⟩ := shifted_sum_cutoff hε
  refine ⟨C,hC,?_⟩
  intro M U α g l hM hU hUM hα
  let θ := (g:ℝ)^5*l*α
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
  apply hrow T (fun n => (r n).1.natAbs) (fun n => (r n).2) (show 0 ≤ 5*U^4 by positivity) hsub
  intro n hn
  obtain ⟨_,_,hmin,hmax,hr,hc,he⟩ := hall n hn
  refine ⟨hmax.trans (by linarith),primitive_row_scale hU hmin,hr,hc,?_⟩
  have h := unsigned_pair_error (f n) (r n).1 (r n).2
  rw [hf] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ)) 5)) 1) (Nat.cast_nonneg (r n).2)) he

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open QuinticWeight
noncomputable section

/-- A single rational d/t controls every exceptional l-row at fixed gcd,
as in (3.13) and (3.14). -/
theorem intermediate_approximation {θ M V : ℝ} (hθ : 0≤θ) (hM : 1≤M) (hV : 1≤V) :
    let H := 5*M^5*V^4
    let J := 5*M^(75/16:ℝ)*V^4
    ∃ d t : ℕ, 0<t ∧ d.Coprime t ∧ (t:ℝ)≤J ∧ |(t:ℝ)*θ-d|≤1/J ∧
      ∀ l c s : ℕ, (l:ℝ)≤V → 0<s → c.Coprime s →
      (s:ℝ)*(1+|(l:ℝ)*θ-(c:ℝ)/s| *H) < M^(5/16:ℝ) →
      s=t/(l.gcd t) ∧ w5 s/(1+|(l:ℝ)*θ-(c:ℝ)/s| *H)=w5 (t/(l.gcd t))/(1+(l:ℝ)*|θ-(d:ℝ)/t| *H) := by
  let J := 5*M^(75/16:ℝ)*V^4
  let H := 5*M^5*V^4
  let U := M^(5/16:ℝ)
  have hm := zero_lt_one.trans_le hM
  have hv := zero_lt_one.trans_le hV
  have hU : 0<U := Real.rpow_pos_of_pos hm _
  have hH : 0<H := by dsimp [H]; positivity
  have hJ : 1≤J := by dsimp [J]; apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hV); linarith only [Real.one_le_rpow hM (by norm_num : (0:ℝ)≤75/16)]
  have hJU : J*U=H := by
    have he : M^(75/16:ℝ)*M^(5/16:ℝ)=M^5 := by rw [←Real.rpow_add hm]; norm_num
    dsimp only [J,U,H]
    rw [←he]
    ring
  have hV4 : V≤V^4 := by simpa only [pow_one] using pow_le_pow_right₀ hV (by decide : 1≤4)
  have hVU : V*U≤J := by
    have hMu : U≤M^(75/16:ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    have h := mul_le_mul hV4 hMu hU.le (pow_nonneg hv.le 4)
    dsimp [J]
    nlinarith only [h,mul_nonneg (pow_nonneg hv.le 4) (Real.rpow_nonneg hm.le (75/16))]
  obtain ⟨d,t,ht,hd,htJ,he⟩ := QuarticShift.approximant hθ hJ
  refine ⟨d,t,ht,hd,htJ,he,?_⟩
  intro l c s hl hs hc hn
  apply QuinticTrilinear.lock_fraction ht hs hd hc hH hU _ ((mul_le_mul_of_nonneg_right htJ hU.le).trans_eq hJU) hn
  apply (mul_le_mul hl he (abs_nonneg _) hv.le).trans
  rw [mul_one_div,div_le_div_iff₀ (zero_lt_one.trans_le hJ) hU,one_mul]
  exact hVU

theorem intermediate_far {s : ℕ} {M V e : ℝ} (hM : 0<M) (hV : 0≤V) (he : 0≤e) (hs : 0<s)
    (hfar : M^(5/16:ℝ) ≤ (s:ℝ)*(1+e*(5*M^5*V^4))) :
    w5 s/(1+e*(5*M^5*V^4/256)) ≤ 256*5^3125/M^(1/16:ℝ) := by
  let z := e*(5*M^5*V^4)
  have hz : 0≤z := by dsimp [z]; positivity
  have h := QuinticPruning.height_decay (η:=0) (ν:=1/5) (Real.rpow_pos_of_pos hM _) hz hs
    (by norm_num) (by norm_num) (by norm_num) hfar
  rw [Real.rpow_zero,one_mul,←Real.rpow_mul hM.le,show (5/16:ℝ)*(-(1/5))= -(1/16) by norm_num,
    Real.rpow_neg hM.le,←div_eq_mul_inv] at h
  have hz' : 0<1+z := by linarith
  have hz'' : 0<1+e*(5*M^5*V^4/256) := by positivity
  have hb : 1+z≤256*(1+e*(5*M^5*V^4/256)) := by dsimp [z]; linarith
  calc _ ≤ 256*(w5 s/(1+z)) := by
             rw [show 256*(w5 s/(1+z))=(256*w5 s)/(1+z) by ring,div_le_div_iff₀ hz'' hz']
             nlinarith only [mul_le_mul_of_nonneg_left hb (w5_nonneg s)]
       _ ≤ 256*(5^3125/M^(1/16:ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
       _ = _ := by ring

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open KawadaWooley.QuinticWeight
noncomputable section

private theorem kernel_enlarge {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    w/(1+z) ≤ 256*(w/(1+256*z)) := by
  have h₁ : 0 < 1+z := by positivity
  have h₂ : 0 < 1+256*z := by positivity
  rw [show 256*(w/(1+256*z))=(256*w)/(1+256*z) by ring,div_le_div_iff₀ h₁ h₂]
  nlinarith only [hw]

/-- Each primitive shift costs either the M^(-1/16) error or a single weight with
denominator t/gcd(t,l). All l at the same primitive scale share d/t. -/
theorem intermediate_kernel {θ M V δ : ℝ} (hθ : 0 ≤ θ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (hδ : 0 ≤ δ) :
    ∃ d t : ℕ, 0 < t ∧ d.Coprime t ∧ (t:ℝ) ≤ 5*M^(75/16:ℝ)*V^4 ∧
      ∀ {l c s : ℕ} {B : ℝ}, (l:ℝ) ≤ V → 0 < s → c.Coprime s → (s:ℝ) ≤ B →
      (s:ℝ)^δ*(w5 s/(1+|(l:ℝ)*θ-(c:ℝ)/s| *(5*M^5*V^4/256))) ≤
        256*(B^δ*(5^3125/M^(1/16:ℝ)) +
          (t:ℝ)^δ*(w5 (t/t.gcd l)/(1+(l:ℝ)*|θ-(d:ℝ)/t| *(5*M^5*V^4)))) := by
  obtain ⟨d,t,ht,hd,htB,_,hlock⟩ := intermediate_approximation hθ hM hV
  refine ⟨d,t,ht,hd,htB,?_⟩
  intro l c s B hl hs hc hsB
  have hM0 := zero_lt_one.trans_le hM
  have hV0 := zero_lt_one.trans_le hV
  let e := |(l:ℝ)*θ-(c:ℝ)/s|
  have he : 0 ≤ e := abs_nonneg _
  have hB0 := (Nat.cast_nonneg s : (0:ℝ) ≤ s).trans hsB
  let A := B^δ*(5^3125/M^(1/16:ℝ))
  let Z := w5 (t/t.gcd l)/(1+(l:ℝ)*|θ-(d:ℝ)/t| *(5*M^5*V^4))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; exact div_nonneg (w5_nonneg _) (by positivity)
  change (s:ℝ)^δ*(w5 s/(1+e*(5*M^5*V^4/256))) ≤ 256*(A+(t:ℝ)^δ*Z)
  by_cases hn : (s:ℝ)*(1+e*(5*M^5*V^4)) < M^(5/16:ℝ)
  · obtain ⟨hs',heq⟩ := hlock l c s hl hs hc hn
    have hst : (s:ℝ)^δ ≤ (t:ℝ)^δ := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg s) _ hδ
      exact_mod_cast hs' ▸ Nat.div_le_self t (l.gcd t)
    have heq' : w5 s/(1+e*(5*M^5*V^4))=Z := by simpa [Z,e,Nat.gcd_comm] using heq
    have hk := kernel_enlarge (w5_nonneg s) (show 0 ≤ e*(5*M^5*V^4/256) by positivity)
    rw [show 256*(e*(5*M^5*V^4/256))=e*(5*M^5*V^4) by ring,heq'] at hk
    nlinarith only [mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg (Nat.cast_nonneg s) δ),
      mul_le_mul_of_nonneg_right hst hZ,hA]
  · have hsmall := intermediate_far hM0 hV0.le he hs (le_of_not_gt hn)
    have hsb := Real.rpow_le_rpow (Nat.cast_nonneg s : (0:ℝ) ≤ (s:ℝ)) hsB hδ
    have hlarge : 0 ≤ (t:ℝ)^δ*Z := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hZ
    calc _ ≤ B^δ*(256*5^3125/M^(1/16:ℝ)) :=
            mul_le_mul hsb hsmall (div_nonneg (w5_nonneg _) (by positivity)) (Real.rpow_nonneg hB0 δ)
         _ = 256*A := by dsimp [A]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlarge) (by norm_num)

/-- The common rational and pair estimate with P=2MN, in the units used by the outer sum. -/
theorem dyadic_shift_kernel {P M N α δ : ℝ} {g : ℕ} (hP : 1024 ≤ P) (hM : 1 ≤ M)
    (hMP : M ≤ P) (hN : 0 < N) (hscale : 2*M*N=P) (hg : 0 < g) (hcap : (g:ℝ) ≤ 4*N)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) :
    ∃ d t : ℕ, 0 < t ∧ d.Coprime t ∧ (t:ℝ) ≤ P^6 ∧
      ∀ {l c s : ℕ} {B : ℝ}, (l:ℝ) ≤ 4*N/g → 0 < s → c.Coprime s → (s:ℝ) ≤ B →
      (s:ℝ)^δ*(w5 s/(1+5*(N/g)^4*|(g:ℝ)^5*l*α-(c:ℝ)/s| *M^5)) ≤
      256*(B^δ*(5^3125/M^(1/16:ℝ)) +
        (t:ℝ)^δ*(w5 (t/t.gcd l)/(1+(P^4*M*|(g:ℝ)^5*α-(d:ℝ)/t|/(g:ℝ)^4)*l))) := by
  let θ := (g:ℝ)^5*α
  let V := 4*N/g
  have hg' : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hgone : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g from hg)
  have hM0 := zero_lt_one.trans_le hM
  have hP0 : 0 < P := by linarith
  have hV : 1 ≤ V := (one_le_div hg').2 hcap
  obtain ⟨d,t,ht,hd,htJ,hw⟩ := intermediate_kernel (show 0 ≤ θ by dsimp [θ]; positivity) hM hV hδ
  have hlarge : 5*M^(75/16:ℝ)*V^4 ≤ 5*M^5*V^4 := by
    have hb : M^(75/16:ℝ)≤M^5 := by simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (75/16:ℝ)≤5)
    gcongr
  have hJ : 5*M^5*V^4 = 80*M*P^4/(g:ℝ)^4 := by dsimp [V]; rw [←hscale]; ring
  have hupper : (t:ℝ) ≤ P^6 := by
    apply (htJ.trans hlarge).trans
    rw [hJ]
    apply (div_le_self (by positivity) (one_le_pow₀ hgone)).trans
    calc 80*M*P^4 ≤ (P*P)*P^4 := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hMP hM0.le hP0.le) (pow_nonneg hP0.le 4)
         _ = _ := by ring
  have hH : 5*M^5*V^4 = 80*(P^4*M/(g:ℝ)^4) := by dsimp [V]; rw [←hscale]; ring
  refine ⟨d,t,ht,hd,hupper,?_⟩
  intro l c s B hl hs hc hsB
  have hh := hw hl hs hc hsB
  have hshift : (l:ℝ)*θ = (g:ℝ)^5*l*α := by dsimp [θ]; ring
  have hreal : 5*M^5*V^4/256 = 5*(N/g)^4*M^5 := by dsimp [V]; ring
  rw [hshift,hreal,hH] at hh
  rw [show 5*(N/g)^4*|(g:ℝ)^5*l*α-(c:ℝ)/s| *M^5 =
    |(g:ℝ)^5*l*α-(c:ℝ)/s| *(5*(N/g)^4*M^5) by ring]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 256)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  apply div_le_div_of_nonneg_left (w5_nonneg _) (by positivity)
  dsimp [θ]
  let z := P^4*M*|(g:ℝ)^5*α-(d:ℝ)/t|/(g:ℝ)^4*(l:ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have heq : (l:ℝ)*|(g:ℝ)^5*α-(d:ℝ)/t| *(80*(P^4*M/(g:ℝ)^4)) = 80*z := by
    dsimp [z]; ring
  rw [heq]
  change 1+z ≤ 1+80*z
  linarith

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open KawadaWooley.QuarticShift (rowKey rowPair rowSet rowIndex sum_primitive_rows row_member recover_pair)
open Finset KawadaWooley.QuinticBilinear KawadaWooley.QuinticWeight
noncomputable section

def primitiveWidth (N : ℝ) (k : ℕ × ℕ) := N/k.1
def shiftFreq (α : ℝ) (k : ℕ × ℕ) := (k.1:ℝ)^5*k.2*α

/-- The off-diagonal exceptional mass, with one reduced fraction for each gcd and shift.
The damping uses the primitive width, including the fourth power of the gcd in the denominator. -/
theorem off_diagonal_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} {N α : ℝ} (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℤ × ℕ),
      0 < M → 0 ≤ N → N ≤ M → 0 ≤ α →
      (∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2 ∧ N ≤ p.1 ∧ (p.2:ℝ) ≤ 4*N) →
      (∀ p ∈ S, 0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
        ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^5) < (M:ℝ)^(5/16:ℝ)/64) →
      ∃ c s : ℕ × ℕ → ℕ,
        (∀ k, 0 < s k ∧ (c k).Coprime (s k) ∧ (s k:ℝ) ≤ 64*(M:ℝ)^(75/16:ℝ) ∧
          |(s k:ℝ)*shiftFreq α k-c k| ≤ 1/(64*(M:ℝ)^(75/16:ℝ))) ∧
        (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤
          ∑ k ∈ S.image rowKey, C*(s k:ℝ)^ε*(1+(⌊4*primitiveWidth N k⌋₊:ℝ)*w5 (s k))/
          (1+5*(primitiveWidth N k)^4*|shiftFreq α k-(c k:ℝ)/s k| *(M:ℝ)^5) := by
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
  have h := KawadaWooley.QuarticShift.coords_spec hx hxy
  unfold rowKey
  generalize he : KawadaWooley.QuarticShift.coords p.1 p.2=t at h ⊢
  rcases t with ⟨g,n,l⟩
  obtain ⟨hg,hn,hl,_,_,hy,_⟩ := h
  have hprod : g*l ≤ p.2 := by rw [←hy]; exact Nat.mul_le_mul_left g (Nat.le_add_left l n)
  have hg' : g ≤ p.2 := (Nat.le_mul_of_pos_right g hl).trans hprod
  have hl' : (l:ℝ)*(g:ℝ) ≤ (p.2:ℝ) := by rw [mul_comm]; exact_mod_cast hprod
  exact ⟨mem_Icc.mpr ⟨hg,Nat.le_floor ((Nat.cast_le.mpr hg').trans hu)⟩,
    mem_Icc.mpr ⟨hl,Nat.le_floor ((le_div_iff₀ (Nat.cast_pos.mpr hg)).mpr (hl'.trans hu))⟩⟩

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticShift
open KawadaWooley.QuarticShift (rowKey)
open Finset KawadaWooley.QuinticWeight KawadaWooley.QuinticBilinear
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
      0 < q → a.Coprime q → (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) →
      (∀ p ∈ S, 0 < p.1 ∧ p.1 < p.2 ∧ N ≤ p.1 ∧ (p.2:ℝ) ≤ 4*N) →
      (∀ p ∈ S, 0 < (r p).2 ∧ (r p).1.natAbs.Coprime (r p).2 ∧
        ((r p).2:ℝ)*(1+|pairFreq α p-((r p).1:ℝ)/(r p).2| *(M:ℝ)^5) < (M:ℝ)^(5/16:ℝ)/64) →
      let B := 64*(M:ℝ)^(75/16:ℝ)
      let E := 5^3125/(M:ℝ)^(1/16:ℝ)
      let main := P^ε/(M:ℝ)^(1/16:ℝ) + (q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|)
      (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤
        C*(B^(ε/12)*(4*N*(1+Real.log (4*N))) + (256*B^(ε/12)*E)*(2*(4*N)^2) +
          (512/(M:ℝ))*(J*P*N*(1+Real.log (2*P))*main)) := by
  classical
  let δ := ε/12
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
  let B := 64*(M:ℝ)^(75/16:ℝ)
  let E := 5^3125/(M:ℝ)^(1/16:ℝ)
  obtain ⟨c,s,hfrac,hpairs⟩ := ho S r hm hN.le hNM hα hbox herr
  have hcap i (hi : i ∈ I) : (i:ℝ) ≤ 4*N := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (by positivity))
  choose! d t hrows using fun (i : ℕ) (hi : i ∈ I) =>
    dyadic_shift_kernel hP hm1 hMP hN hscale (mem_Icc.mp hi).1 (hcap i hi) hα hδ.le
  let D := fun i l : ℕ => 1+5*(N/i)^4*|(i:ℝ)^5*l*α-(c (i,l):ℝ)/s (i,l)| *(M:ℝ)^5
  let F := fun i l : ℕ => (s (i,l):ℝ)^δ*(1+(⌊V i⌋₊:ℝ)*w5 (s (i,l)))/D i l
  let G := fun i l : ℕ => w5 (t i/(t i).gcd l)/
      (1+(P^4*(M:ℝ)*|(i:ℝ)^5*α-(d i:ℝ)/t i|/(i:ℝ)^4)*l)
  let Z := fun i l : ℕ => 256*((t i:ℝ)^δ*G i l)
  have hD i l : 1 ≤ D i l := by dsimp [D]; exact le_add_of_nonneg_right (by positivity)
  have hZ i l : 0 ≤ F i l := by
    dsimp [F]
    apply div_nonneg _ (zero_le_one.trans (hD i l))
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (w5_nonneg _)))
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
    (show 0 ≤ 256*B^δ*E by positivity) F Z
  have hcell i (hi : i ∈ I) l (hl : l ∈ T i) :
      F i l ≤ B^δ+V i*(256*B^δ*E)+V i*Z i l := by
    have hl' : (l:ℝ) ≤ V i := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans
      (Nat.floor_le (show 0 ≤ V i by dsimp [V]; positivity))
    have hf := hfrac (i,l)
    have hnear := (hrows i hi).2.2.2 hl' hf.1 hf.2.1 hf.2.2.1
    have huA := Real.rpow_le_rpow (Nat.cast_nonneg (s (i,l)) : (0:ℝ) ≤ (s (i,l):ℝ)) hf.2.2.1 hδ.le
    have hh : (s (i,l):ℝ)^δ*(w5 (s (i,l))/D i l) ≤ 256*B^δ*E+Z i l := by
      change _ ≤ 256*B^δ*E+256*((t i:ℝ)^δ*G i l)
      calc _ ≤ 256*(B^δ*E+(t i:ℝ)^δ*G i l) := hnear
           _ = _ := by ring
    simpa only [one_mul] using cell_budget (zero_le_one : (0:ℝ) ≤ 1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg _) (show 0 ≤ V i by dsimp [V]; positivity)
      (hD i l) huA hh
  have houter' := houter I T t d (by linarith : 2 < P) hm1 hMP hN hscale hq haq hqa hax
    Subset.rfl (fun _ _ => Subset.rfl) (fun i hi => ⟨(hrows i hi).1,(hrows i hi).2.1,(hrows i hi).2.2.1⟩)
  have hmain : (∑ i ∈ I, ∑ l ∈ T i, V i*Z i l) ≤ (512/(M:ℝ))*
      (J*P*N*(1+Real.log (2*P))*(P^ε/(M:ℝ)^(1/16:ℝ)+(q:ℝ)^ε*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|))) := by
    apply le_trans ?_ (mul_le_mul_of_nonneg_left houter' (by positivity : 0 ≤ 512/(M:ℝ)))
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
end KawadaWooley.QuinticShift
end
