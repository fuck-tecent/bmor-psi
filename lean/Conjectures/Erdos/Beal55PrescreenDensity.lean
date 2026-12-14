import Mathlib
import Main
import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.Erdos.Beal55SplitPrimeEstimate
import Conjectures.Erdos.Beal55Baseline
import Conjectures.Erdos.Beal55OrderWitness
import Conjectures.Erdos.Beal55MiddleLoss
import Conjectures.Erdos.Beal55LargeLoss

open Finset
set_option maxHeartbeats 2000000 in
theorem Beal55Via.four
    (hk : (by
      classical
      exact
        ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, r.Prime → 7 ≤ r → ∀ a b : Bool,
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
        let n := Module.finrank ℚ K
        let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
          Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
        n = r * (r-1) * (if a then 2 else 1) * (if b then 2 else 1) ∧
        Real.log |(NumberField.discr K : ℝ)| / n ≤ C * Real.log (5 * (r : ℝ)) ∧
        ∀ p : ℕ, p.Prime → 7 ≤ p →
          (split p ↔ r ∣ p-1 ∧ (5 : ZMod p) ^ ((p-1)/r) = 1 ∧
            (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4))))
    (hs : (by
      classical
      exact
        let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
        ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
        let n := Module.finrank ℚ K
        let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
          Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
        ∀ X : ℕ, 100 ≤ X →
        |(((primes X).filter split).card : ℝ) - ((primes X).card : ℝ) / n| ≤
          C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / n))) : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 100 ≤ X → ∀ r : ℕ, r.Prime → 7 ≤ r →
    (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3 → ∀ a b : Bool,
    let S := (primes X).filter fun p => 7 ≤ p ∧ bad p r ∧
      (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
    let d := (r : ℝ) * ((r : ℝ)-1) * (if a then 2 else 1) * (if b then 2 else 1)
    |(S.card : ℝ) - ((primes X).card : ℝ) / d| ≤ C * Real.sqrt X * Real.log X) := by
  classical
  dsimp only at hs ⊢
  obtain ⟨C,hC,hk⟩ := hk
  obtain ⟨B,hB,hs⟩ := hs
  refine ⟨B*(1+C*2)+7,by positivity,?_⟩
  intro X hX r hr hr7 hbound a b
  obtain ⟨K,fieldK,numK,galK,hK⟩ := hk r hr hr7 a b
  dsimp only at hK
  obtain ⟨hdeg,hdisc,hiff⟩ := hK
  let n := Module.finrank ℚ K
  let ps := (Finset.Icc 2 X).filter Nat.Prime
  let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
  let pred := fun p : ℕ => 7 ≤ p ∧
      (r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧ (5 : ZMod p) ^ ((p-1)/r) = 1) ∧
      (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
  let S := ps.filter pred
  let T := ps.filter split
  have st : S ⊆ T := by
    intro p hp
    obtain ⟨hp,hp7,⟨_,_,hd,hw⟩,hp3,hp5⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,(hiff p (Finset.mem_filter.mp hp).2 hp7).mpr
      ⟨hd,hw,hp3,hp5⟩⟩
  have ts : T ⊆ S ∪ Finset.range 7 := by
    intro p hp
    obtain ⟨hp,hs'⟩ := Finset.mem_filter.mp hp
    by_cases h : 7 ≤ p
    · obtain ⟨hd,hw,h3,h5⟩ := (hiff p (Finset.mem_filter.mp hp).2 h).mp hs'
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h,⟨hr,hr7,hd,hw⟩,h3,h5⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hst : (S.card:ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card st
  have hts : (T.card:ℝ) ≤ S.card + (7:ℝ) := by
    have h := (Finset.card_le_card ts).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h
    exact_mod_cast h
  have hx : (100:ℝ) ≤ X := by exact_mod_cast hX
  have hl : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith : 0 < (X:ℝ))).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hsq : 1 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hrX : (r:ℝ) ≤ (X:ℝ) := by
    have h := (le_div_iff₀ (by positivity : 0 < Real.log (X:ℝ) ^ 3)).mp hbound
    have h' := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n:=3)) (Nat.cast_nonneg (α:=ℝ) r)
    have h'' := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
    nlinarith
  have hr' : (7:ℝ) ≤ r := by exact_mod_cast hr7
  have hlog : Real.log (5*(r:ℝ)) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 5) (show (5:ℝ) ≤ X by linarith),
      Real.log_le_log (by linarith : (0:ℝ) < r) hrX]
  have he := hs K X hX
  let d := (r : ℝ)*((r:ℝ)-1)*(if a then (2:ℝ) else 1)*(if b then (2:ℝ) else 1)
  have hn : (n:ℝ) = d := by
    unfold n d
    rw [hdeg]
    have hle : 1 ≤ r := by omega
    cases a <;> cases b <;> simp [Nat.cast_sub hle]
  change |(T.card:ℝ) - (ps.card:ℝ) / (n:ℝ)| ≤
      B * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (n:ℝ)) at he
  have hupper := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (Real.log X)) (hdisc.trans (mul_le_mul_of_nonneg_left hlog hC.le)))
      (show 0 ≤ B * Real.sqrt X by positivity)
  have he' := he.trans hupper
  rw [hn] at he'
  change |(S.card:ℝ) - (ps.card:ℝ) / d| ≤ (B*(1+C*2)+7)*Real.sqrt X*Real.log X
  have hh := one_le_mul_of_one_le_of_one_le hsq hl
  rw [abs_le] at he' ⊢
  constructor <;> nlinarith only [he'.1,he'.2,hst,hts,hh]

namespace BealSmall55
open Finset Filter Topology
open scoped Classical
noncomputable section


def primes (X : ℕ) := (Icc 2 X).filter Nat.Prime
def wt (r : ℕ) : ℝ := 1 / ((r:ℝ)*((r:ℝ)-1))

set_option maxHeartbeats 1800000 in
lemma telescope (n : ℕ) : ∑ r ∈ Icc 7 n, wt r ≤ 1/6 := by
  by_cases hn : n < 6
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]; norm_num
  have he (k : ℕ) (hk : 6 ≤ k) :
      ∑ r ∈ Icc 7 k, wt r = 1/6 - 1/(k:ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have es : Icc 7 (k+1) = insert (k+1) (Icc 7 k) := by
        ext x
        simp only [mem_insert,mem_Icc]
        omega
      have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      rw [es,sum_insert (by simp),ih,wt,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      ring
  rw [he n (by omega)]
  exact sub_le_self _ (by positivity)

set_option maxHeartbeats 1800000 in
lemma sum_main (n X : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (∑ r ∈ Icc 7 n, (((primes X).card:ℝ)/4 * wt r + e)) ≤
      1/24 * (primes X).card + n*e := by
  have h : ((Icc 7 n).card:ℝ) ≤ n := by
    exact_mod_cast (show (Icc 7 n).card ≤ n by rw [Nat.card_Icc]; omega)
  have ht := mul_le_mul_of_nonneg_left (telescope n)
    (by positivity : 0 ≤ ((primes X).card:ℝ)/4)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [ht,mul_le_mul_of_nonneg_right h he]

set_option maxHeartbeats 1800000 in
lemma errors (C ε : ℝ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 100 ≤ X ∧
      (⌊Real.sqrt X / (Real.log X)^3⌋₊ : ℝ) * (4 * (C * Real.sqrt X * Real.log X)) ≤
        ε * (primes X).card := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 100,
    hl.eventually_ge_atTop (4*C/(ε*Real.log 2))] with X hx hX
  refine ⟨hx,?_⟩
  have hx' : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hh := (div_le_iff₀ (mul_pos he hl2)).mp hX
  have hpi : (X:ℝ)*Real.log 2 / Real.log X ≤ (primes X).card := by
    rw [primes,← Nat.primesLE_eq_filter_Icc_two,Nat.primesLE_card_eq_primeCounting]
    exact Chebyshev.pi_ge_of_four_le (by omega)
  calc
    _ ≤ Real.sqrt X / (Real.log X)^3 * (4 * (C * Real.sqrt X * Real.log X)) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = 4*C*X / (Real.log X)^2 := by
      field_simp
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)]
    _ ≤ ε * ((X:ℝ)*Real.log 2 / Real.log X) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) X)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpi he.le

end
end BealSmall55

open Finset BealSmall55 Filter
set_option maxHeartbeats 2000000 in
theorem Beal55Via.small
    (hf : (by
      classical
      exact
        let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
        let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
          (5 : ZMod p) ^ ((p-1)/r) = 1
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 100 ≤ X → ∀ r : ℕ, r.Prime → 7 ≤ r →
        (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3 → ∀ a b : Bool,
        let S := (primes X).filter fun p => 7 ≤ p ∧ bad p r ∧
          (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
        let d := (r : ℝ) * ((r : ℝ)-1) * (if a then 2 else 1) * (if b then 2 else 1)
        |(S.card : ℝ) - ((primes X).card : ℝ) / d| ≤ C * Real.sqrt X * Real.log X)) : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
      ∃ r : ℕ, bad p r ∧ (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3)).card : ℝ) ≤
      (1/24 + ε) * ((primes X).card : ℝ)) := by
  classical
  dsimp only at hf ⊢
  obtain ⟨C,hC,hf⟩ := hf
  intro ε he
  apply eventually_atTop.mp
  filter_upwards [BealSmall55.errors C ε hC he] with X hh
  obtain ⟨hx,herr⟩ := hh
  let U := Real.sqrt X / (Real.log X)^3
  let R := Icc 7 ⌊U⌋₊
  let err := C * Real.sqrt X * Real.log X
  have hx' : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hE : 0 ≤ err := by unfold err; positivity
  let ps := BealSmall55.primes X
  let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
  let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
  let A := ps.filter fun p => 7 ≤ p ∧ ok p ∧ ∃ r : ℕ, bad p r ∧ (r:ℝ) ≤ U
  let E := fun r : ℕ => ps.filter fun p => 7 ≤ p ∧ ok p ∧ bad p r
  let K := fun (r : ℕ) (a b : Bool) => ps.filter fun p => 7 ≤ p ∧ bad p r ∧
      (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
  have cov : A ⊆ R.biUnion E := by
    intro p hp
    obtain ⟨hp,h7,hp',r,hr,hr'⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr.2.1,Nat.le_floor hr'⟩,
      mem_filter.mpr ⟨hp,h7,hp',hr⟩⟩
  have bound (r : ℕ) (hr : r ∈ R) :
      ((E r).card:ℝ) ≤ (ps.card:ℝ)/4 * BealSmall55.wt r + 4 * err := by
    obtain ⟨h7,hu⟩ := mem_Icc.mp hr
    have hr7 : (7:ℝ) ≤ r := by exact_mod_cast h7
    by_cases h : r.Prime
    · have hi : (r:ℝ) ≤ U := (Nat.le_floor_iff (by unfold U; positivity)).mp hu
      have hsub : E r ∪ (K r true false ∪ K r false true) ⊆ K r false false := by
        intro p hp
        simp [K,E,ok] at hp ⊢
        tauto
      have hd : Disjoint (E r) (K r true false ∪ K r false true) := by
        rw [Finset.disjoint_left]
        intro p hp hk
        simp [E,K,ok] at hp hk
        omega
      have hi' : K r true false ∩ K r false true = K r true true := by
        ext p
        simp [K]
        tauto
      have hcard : ((E r).card:ℝ) + (K r true false).card + (K r false true).card ≤
          ((K r false false).card:ℝ) + (K r true true).card := by
        have hu' := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd] at hu'
        have hk := Finset.card_union_add_card_inter (K r true false) (K r false true)
        rw [hi'] at hk
        exact_mod_cast (show (E r).card + (K r true false).card + (K r false true).card ≤
          (K r false false).card + (K r true true).card by omega)
      let d := (r:ℝ)*((r:ℝ)-1)
      have q (a b : Bool) : |((K r a b).card:ℝ) - ps.card /
          (d * (if a then 2 else 1) * (if b then 2 else 1))| ≤ err :=
        hf X hx r h h7 hi a b
      have aa := q false false
      have ab := q false true
      have ba := q true false
      have bb := q true true
      simp only [Bool.false_eq_true,ite_false,ite_true,mul_one] at aa ab ba bb
      change ((E r).card:ℝ) ≤ (ps.card:ℝ)/4 * (1/d) + 4 * err
      simp only [← div_div] at aa ab ba bb
      rw [mul_one_div,div_right_comm]
      linarith only [hcard,(abs_le.mp aa).2,(abs_le.mp ab).1,(abs_le.mp ba).1,(abs_le.mp bb).2]
    · have hem : E r = ∅ := by ext p; simp [E,bad,h]
      rw [hem,card_empty,Nat.cast_zero]
      have hr' : 0 < (r:ℝ)-1 := by linarith
      unfold BealSmall55.wt
      positivity
  have hc : (A.card:ℝ) ≤ ∑ r ∈ R, ((E r).card:ℝ) := by
    exact_mod_cast ((Finset.card_le_card cov).trans Finset.card_biUnion_le)
  have hs := (hc.trans (Finset.sum_le_sum bound)).trans
    (sum_main ⌊U⌋₊ X (4*err) (by positivity))
  change (A.card:ℝ) ≤ (1/24 + ε) * (ps.card:ℝ)
  rw [add_mul]
  exact hs.trans (add_le_add (le_refl _) herr)

open Finset
set_option maxHeartbeats 2000000 in
theorem Beal55Via.last
    (hb : (by
      classical
      exact
        let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
        let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
        let digit := fun p : ℕ => (Nat.digits 2 ((p-1)/4)).sum % 2 = 1
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        |((((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧ digit p)).card : ℝ) -
          ((primes X).card : ℝ) / 8)| ≤ ε * ((primes X).card : ℝ)))
    (ho : (∀ p : ℕ, Nat.Prime p → 7 ≤ p → p % 3 = 2 → (p % 5 = 2 ∨ p % 5 = 3) →
      p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧
      (orderOf (5 : ZMod p) ≠ p - 1 →
        ∃ r : ℕ, Nat.Prime r ∧ 7 ≤ r ∧ r ∣ (p - 1) ∧
          (5 : ZMod p) ^ ((p - 1) / r) = 1)))
    (hs : (by
      classical
      exact
        let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
        let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
        let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
          (5 : ZMod p) ^ ((p-1)/r) = 1
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
          ∃ r : ℕ, bad p r ∧ (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3)).card : ℝ) ≤
          (1/24 + ε) * ((primes X).card : ℝ)))
    (hm : (by
      classical
      exact
        let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
        let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
        let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
          (5 : ZMod p) ^ ((p-1)/r) = 1
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
          ∃ r : ℕ, bad p r ∧ Real.sqrt X / (Real.log X)^3 < (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt X * Real.log X)).card : ℝ) ≤
          ε * ((primes X).card : ℝ)))
    (hl : (by
      classical
      exact
        let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
        let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
        let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
          (5 : ZMod p) ^ ((p-1)/r) = 1
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
          ∃ r : ℕ, bad p r ∧ Real.sqrt X * Real.log X < (r : ℝ))).card : ℝ) ≤
          ε * ((primes X).card : ℝ))) : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let digit := fun p : ℕ => (Nat.digits 2 ((p-1)/4)).sum % 2 = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (1/12 - ε) * ((primes X).card : ℝ) ≤
      (((primes X).filter (fun p => 7 ≤ p ∧ orderOf (5 : ZMod p) = p-1 ∧
        p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧ digit p)).card : ℝ)) := by
  classical
  dsimp only at hb hs hm hl ⊢
  intro ε he
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨B,hB⟩ := hb (ε/4) he'
  obtain ⟨S,hS⟩ := hs (ε/4) he'
  obtain ⟨M,hM⟩ := hm (ε/4) he'
  obtain ⟨L,hL⟩ := hl (ε/4) he'
  refine ⟨B+S+M+L,fun X hX => ?_⟩
  let ps := (Finset.Icc 2 X).filter Nat.Prime
  let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
  let digit := fun p : ℕ => (Nat.digits 2 ((p-1)/4)).sum % 2 = 1
  let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
  let u := Real.sqrt X / (Real.log X)^3
  let v := Real.sqrt X * Real.log X
  let base := ps.filter (fun p => 7 ≤ p ∧ ok p ∧ digit p)
  let A := ps.filter (fun p => 7 ≤ p ∧ orderOf (5 : ZMod p) = p-1 ∧
        p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧ digit p)
  let I := ps.filter (fun p => 7 ≤ p ∧ ok p ∧ ∃ r : ℕ, bad p r ∧ (r:ℝ) ≤ u)
  let J := ps.filter (fun p => 7 ≤ p ∧ ok p ∧ ∃ r : ℕ, bad p r ∧ u < (r:ℝ) ∧ (r:ℝ) ≤ v)
  let K := ps.filter (fun p => 7 ≤ p ∧ ok p ∧ ∃ r : ℕ, bad p r ∧ v < (r:ℝ))
  have hh : base ⊆ A ∪ I ∪ J ∪ K := by
    intro p hp
    obtain ⟨h0,hp7,hp0,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hn,hn',hw⟩ := ho p (Finset.mem_filter.mp h0).2 hp7 hp0.1 hp0.2
    simp only [Finset.mem_union]
    by_cases hz : orderOf (5 : ZMod p) = p-1
    · exact .inl (.inl (.inl (Finset.mem_filter.mpr ⟨h0,hp7,hz,hn,hn',hd⟩)))
    obtain ⟨r,hr⟩ := hw hz
    rcases le_or_gt (r:ℝ) u with h|h
    · exact .inl (.inl (.inr (Finset.mem_filter.mpr ⟨h0,hp7,hp0,r,hr,h⟩)))
    rcases le_or_gt (r:ℝ) v with k|k
    · exact .inl (.inr (Finset.mem_filter.mpr ⟨h0,hp7,hp0,r,hr,h,k⟩))
    exact .inr (Finset.mem_filter.mpr ⟨h0,hp7,hp0,r,hr,k⟩)
  have hc : (base.card:ℝ) ≤ (A.card:ℝ)+I.card+J.card+K.card := by
    have h₁ := Finset.card_le_card hh
    have h₂ := Finset.card_union_le (A ∪ I ∪ J) K
    have h₃ := Finset.card_union_le (A ∪ I) J
    have h₄ := Finset.card_union_le A I
    exact_mod_cast (show base.card ≤ A.card + I.card + J.card + K.card by omega)
  have h1 : |(base.card:ℝ) - ps.card / (8:ℝ)| ≤ ε/4 * ps.card := hB X (by omega)
  have h2 : (I.card:ℝ) ≤ (1/24 + ε/4) * ps.card := hS X (by omega)
  have h3 : (J.card:ℝ) ≤ ε/4 * ps.card := hM X (by omega)
  have h4 : (K.card:ℝ) ≤ ε/4 * ps.card := hL X (by omega)
  change (1/12 - ε) * (ps.card:ℝ) ≤ A.card
  linarith only [(abs_le.mp h1).1,h2,h3,h4,hc]

theorem Conjectures.Erdos.Beal55PrescreenDensity : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let digit := fun p : ℕ => (Nat.digits 2 ((p-1)/4)).sum % 2 = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (1/12 - ε) * ((primes X).card : ℝ) ≤
      (((primes X).filter (fun p => 7 ≤ p ∧ orderOf (5 : ZMod p) = p-1 ∧
        p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧ digit p)).card : ℝ)) := by
  have four := Beal55Via.four Conjectures.Erdos.Beal55KummerRealization
    Conjectures.Erdos.Beal55SplitPrimeEstimate
  have small := Beal55Via.small four
  exact Beal55Via.last Conjectures.Erdos.Beal55Baseline
    Conjectures.Erdos.Beal55OrderWitness small
    Conjectures.Erdos.Beal55MiddleLoss Conjectures.Erdos.Beal55LargeLoss
