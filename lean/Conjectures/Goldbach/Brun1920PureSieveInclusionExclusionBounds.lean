import Mathlib
open Finset
namespace WangBrun
private def partialSum (R : Finset ℕ) (t : ℕ) : ℤ := ∑ S ∈ R.powerset.filter (fun S => S.card ≤ t),(-1:ℤ)^S.card
private theorem chooseSum (R : Finset ℕ) (t : ℕ) :
    partialSum R t = ∑ k ∈ range (t+1),(-1:ℤ)^k*R.card.choose k := by
  classical
  let I := R.powerset.filter (fun S => S.card ≤ t)
  have maps : ∀ S ∈ I,S.card ∈ range (t+1) := fun S h => mem_range.mpr (by have := (mem_filter.mp h).2; omega)
  change (∑ S ∈ I,(-1:ℤ)^S.card) = _
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro k hk
  have eq : I.filter (fun S => S.card=k) = R.powersetCard k := by
    ext S
    simp only [I,mem_filter,mem_powerset,mem_powersetCard]
    have hp := mem_range.mp hk
    aesop
  rw [eq]
  calc
    _ = ∑ _S ∈ R.powersetCard k,(-1:ℤ)^k := sum_congr rfl fun _ h => by rw [(mem_powersetCard.mp h).2]
    _ = _ := by simp [card_powersetCard,mul_comm]
private theorem bracket (R : Finset ℕ) (m : ℕ) : partialSum R (2*m+1) ≤ (if R=∅ then 1 else 0) ∧
    (if R=∅ then 1 else 0) ≤ partialSum R (2*m) := by
  classical
  by_cases h : R=∅
  · subst R
    have zero (t : ℕ) : partialSum ∅ t = 1 := by
      simp [partialSum,Finset.filter_singleton]
    simp [zero]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))
    simp only [chooseSum,h,ite_false,hk,Int.alternating_sum_range_choose_eq_choose,
      pow_add,pow_mul,neg_one_sq,one_pow,pow_one,one_mul,neg_one_mul]
    constructor <;> omega
end WangBrun
open WangBrun
theorem Conjectures.Goldbach.Brun1920PureSieveInclusionExclusionBounds : (letI := Classical.propDecidable;
∀ (A Q : Finset ℕ) (m : ℕ),
  (∀ p : ℕ, p ∈ Q → Nat.Prime p) →
  Finset.sum (Q.powerset.filter (fun S : Finset ℕ => S.card ≤ 2 * m + 1))
    (fun S : Finset ℕ =>
      ((-1 : ℤ) ^ S.card) *
        ((A.filter (fun a : ℕ => (Finset.prod S (fun p : ℕ => p)) ∣ a)).card : ℤ)) ≤
  ((A.filter (fun a : ℕ => ∀ p : ℕ, p ∈ Q → ¬(p ∣ a))).card : ℤ) ∧
  ((A.filter (fun a : ℕ => ∀ p : ℕ, p ∈ Q → ¬(p ∣ a))).card : ℤ) ≤
  Finset.sum (Q.powerset.filter (fun S : Finset ℕ => S.card ≤ 2 * m))
    (fun S : Finset ℕ =>
      ((-1 : ℤ) ^ S.card) *
        ((A.filter (fun a : ℕ => (Finset.prod S (fun p : ℕ => p)) ∣ a)).card : ℤ))) := by
  classical
  intro A Q m prime
  letI := Classical.propDecidable
  let R := fun n => Q.filter (· ∣ n)
  let total := fun t => ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ t),
    (-1:ℤ)^S.card*((A.filter (fun n => (∏ p ∈ S,p) ∣ n)).card:ℤ)
  have alldiv (S : Finset ℕ) (hS : S ⊆ Q) (n : ℕ) :
      ((∏ p ∈ S,p) ∣ n) ↔ ∀ p ∈ S,p ∣ n := by
    constructor
    · exact fun hd p hp => (dvd_prod_of_mem id hp).trans hd
    · intro h
      induction S using Finset.induction_on with
      | empty => simp
      | insert p S hp ih =>
        have hs := Finset.Subset.trans (subset_insert p S) hS
        have pQ := hS (mem_insert_self p S)
        have cp : p.Coprime (∏ j ∈ S,j) := Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes (prime _ pQ) (prime _ (hs hq))).mpr (fun eq => hp (eq ▸ hq))
        rw [prod_insert hp]
        exact cp.mul_dvd_of_dvd_of_dvd (h _ (mem_insert_self ..)) (ih hs (fun q hq => h _ (mem_insert_of_mem hq)))
  have expand (t : ℕ) : total t = ∑ n ∈ A,partialSum (R n) t := by
    have cnt (S : Finset ℕ) : ((A.filter (fun n => (∏ p ∈ S,p) ∣ n)).card:ℤ) =
        ∑ n ∈ A, if (∏ p ∈ S,p) ∣ n then 1 else 0 := by simp [←sum_filter]
    dsimp only [total]
    simp_rw [cnt,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    let I := Q.powerset.filter (fun S => S.card ≤ t)
    have eq : I.filter (fun S => (∏ p ∈ S,p) ∣ n) = (R n).powerset.filter (fun S => S.card ≤ t) := by
      ext S
      simp only [I,R,mem_filter,mem_powerset]
      constructor
      · rintro ⟨⟨hs,ht⟩,hv⟩
        exact ⟨fun p hp => mem_filter.mpr ⟨hs hp,(alldiv _ hs n).mp hv p hp⟩,ht⟩
      · rintro ⟨hs,ht⟩
        have hS : S ⊆ Q := fun p hp => (mem_filter.mp (hs hp)).1
        exact ⟨⟨hS,ht⟩,(alldiv _ hS n).mpr fun p hp => (mem_filter.mp (hs hp)).2⟩
    change (∑ S ∈ I,_) = _
    simp only [mul_ite,mul_one,mul_zero,←sum_filter,eq,partialSum]
    apply sum_congr _ (fun _ _ => rfl)
    ext S; simp
  have clean : ((A.filter (fun n => ∀ p ∈ Q,¬p ∣ n)).card:ℤ) =
      ∑ n ∈ A, (if R n=∅ then 1 else 0) := by
    have eq (n) : R n=∅ ↔ ∀ p ∈ Q,¬p ∣ n := by simp [R,Finset.filter_eq_empty_iff]
    simp_rw [eq]; simp [←sum_filter]
  change total (2*m+1) ≤ _ ∧ _ ≤ total (2*m)
  rw [expand,expand,clean]
  constructor <;> apply sum_le_sum <;> intro n _
  · by_cases hh : R n=∅ <;> simpa only [hh,ite_true,ite_false] using (bracket (R n) m).1
  · by_cases hh : R n=∅ <;> simpa only [hh,ite_true,ite_false] using (bracket (R n) m).2

