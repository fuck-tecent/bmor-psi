import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ClassNumber
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Distribution

/-! Presieving in two orientations. No residue field has only two
elements, so both summands can be made units even at the fixed primes. -/
open NumberField Finset CMGold MaynardFiniteRay
open scoped Classical
noncomputable section
namespace Disc35

variable {I J p : Idl} {a b z : R}

theorem unit_red (I : Idl) (a : R) : IsUnit (red I a) ↔ IsCoprime (prin a) I :=
  unit_residue (iso a)

theorem prime_red (hp : Prime p) : IsUnit (red p a) ↔ ¬p ∣ prin a := by
  let := max_prime hp
  let := Ideal.Quotient.field p
  rw [isUnit_iff_ne_zero,ne_eq,red_iff_dvd]

theorem red_sub_iff (I : Idl) (x y : R) : red I x = red I y ↔ I ∣ prin (x-y) := by
  rw [← red_iff_dvd,map_sub,sub_eq_zero]

theorem red_of_dvd (hd : I ∣ J) (h : red J a = red J b) : red I a = red I b :=
  (red_sub_iff ..).mpr (hd.trans ((red_sub_iff ..).mp h))

theorem avoid_two (hp : Prime p) (z : R) :
    ∃ u : O ⧸ p, IsUnit u ∧ IsUnit (red p z - u) := by
  let := red_finite hp.ne_zero
  let := Fintype.ofFinite (O ⧸ p)
  let := max_prime hp
  let := Ideal.Quotient.field p
  have h : ({0,red p z} : Finset (O ⧸ p)).card < (univ : Finset (O ⧸ p)).card := by
    rw [card_univ,← Nat.card_eq_fintype_card,red_card]
    exact lt_of_le_of_lt ((card_insert_le ..).trans (by simp : ({red p z} : Finset _).card+1 ≤ 2))
      (norm_large hp)
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert,mem_singleton,not_or] at hu
  exact ⟨u,isUnit_iff_ne_zero.mpr hu.1,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hu.2))⟩

def modulus (s : Finset Idl) := ∏ p ∈ s, p

theorem modulus_nz {s : Finset Idl} (hs : ∀ p ∈ s, Prime p) : modulus s ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

theorem modulus_sqfree {s : Finset Idl} (hs : ∀ p ∈ s, Prime p) : Squarefree (modulus s) := by
  apply squarefree_prod_of_pairwise_isCoprime
  · exact fun p hp q hq h => (coprime_distinct (hs p hp) (hs q hq) h).isRelPrime
  exact fun p hp => (hs p hp).squarefree

theorem dvd_modulus {s : Finset Idl} (hp : p ∈ s) : p ∣ modulus s :=
  dvd_prod_of_mem (fun q => q) hp

theorem prime_dvd_modulus {s : Finset Idl} (hs : ∀ p ∈ s, Prime p) (hp : Prime p) :
    p ∣ modulus s ↔ p ∈ s := by
  refine ⟨fun h => ?_,dvd_modulus⟩
  obtain ⟨q,hq,hd⟩ := (hp.dvd_finsetProd_iff (fun q => q)).mp h
  exact (associated_iff_eq.mp ((hp.dvd_prime_iff_associated (hs q hq)).mp hd)).symm ▸ hq

theorem modulus_coprime {s : Finset Idl} (hs : ∀ p ∈ s, Prime p) (hp : Prime p)
    (hn : p ∉ s) : IsCoprime p (modulus s) :=
  IsCoprime.prod_right fun q hq => coprime_distinct hp (hs q hq) (by rintro rfl; contradiction)

theorem merge_units (hc : IsCoprime I J) (u : (O ⧸ I)ˣ) (v : (O ⧸ J)ˣ) :
    ∃ w : (O ⧸ (I*J))ˣ, ∀ a : R,
      red (I*J) a = ↑w ↔ red I a = ↑u ∧ red J a = ↑v := by
  obtain ⟨r,hr⟩ := crt hc u v
  obtain ⟨a,rfl⟩ := red_surj _ r
  obtain ⟨ha,hb⟩ := (hr a).mp rfl
  have h : IsUnit (red (I*J) a) := by
    rw [unit_red,IsCoprime.mul_right_iff,← unit_red,← unit_red,ha,hb]
    exact ⟨u.isUnit,v.isUnit⟩
  exact ⟨h.unit,hr⟩

theorem pair_units (s : Finset Idl) (hs : ∀ p ∈ s, Prime p) (z : R) :
    ∃ r : O ⧸ modulus s, IsUnit r ∧ IsUnit (red (modulus s) z - r) := by
  induction s using Finset.induction_on with
  | empty =>
    have h (a : R) : IsUnit (red (modulus ∅) a) := by
      rw [unit_red,modulus,prod_empty]; exact isCoprime_one_right
    exact ⟨red _ 0,h 0,by rw [map_zero,sub_zero]; exact h _⟩
  | @insert p s hn ih =>
    have hp := hs _ (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Prime q := fun q h => hs q (mem_insert_of_mem h)
    obtain ⟨u,hu,hu'⟩ := avoid_two hp z
    obtain ⟨v,hv,hv'⟩ := ih hs'
    obtain ⟨r,hr⟩ := merge_units (modulus_coprime hs' hp hn) hu.unit hv.unit
    obtain ⟨a,ha⟩ := red_surj _ (r:O ⧸ (p*modulus s))
    obtain ⟨he,hf⟩ := (hr a).mp ha
    change red p a = u at he
    change red (modulus s) a = v at hf
    rw [show modulus (insert p s) = p * modulus s from prod_insert hn]
    refine ⟨r,r.isUnit,?_⟩
    rw [← ha,← map_sub,unit_red,IsCoprime.mul_right_iff,← unit_red,← unit_red,
      map_sub,map_sub,he,hf]
    exact ⟨hu',hv'⟩

/-- Exact finite base. The threshold B is in norm units. -/
def fixedPrimes (z : R) (B : ℕ) :=
  thetaSet (max 3 B) (fun _ => True) ∪ (UniqueFactorizationMonoid.normalizedFactors (prin z)).toFinset

theorem mem_fixedPrimes {B : ℕ} (hz : z ≠ 0) :
    p ∈ fixedPrimes z B ↔ Prime p ∧ (p.absNorm ≤ max 3 B ∨ p ∣ prin z) := by
  simp only [fixedPrimes,mem_union,thetaSet,mem_filter,mem_idealBall,
    Multiset.mem_toFinset,UniqueFactorizationMonoid.mem_normalizedFactors_iff (prin_nz hz)]
  exact ⟨fun h => h.elim (fun h => ⟨h.2,Or.inl h.1.1.2⟩)
    (fun h => ⟨h.1,Or.inr h.2⟩),fun h => h.2.elim
      (fun h' => Or.inl ⟨⟨⟨h.1.ne_zero,h'⟩,trivial⟩,h.1⟩)
      (fun h' => Or.inr ⟨h.1,h'⟩)⟩

structure Admissible (z : R) (B : ℕ) (H : Idl) (r s : (O ⧸ H)ˣ) : Prop where
  nonzero : H ≠ 0
  sqfree : Squarefree H
  ram_dvd : ram ∣ H
  primes : ∀ p : Idl, Prime p → (p ∣ H ↔ p.absNorm ≤ max 3 B ∨ p ∣ prin z)
  add : (r:O ⧸ H) + s = red H z

theorem Admissible.swap {B : ℕ} {H : Idl} {r s : (O ⧸ H)ˣ} (h : Admissible z B H r s) :
    Admissible z B H s r :=
  ⟨h.nonzero,h.sqfree,h.ram_dvd,h.primes,by rw [add_comm,h.add]⟩

theorem Admissible.reflect {B : ℕ} {H : Idl} {r s : (O ⧸ H)ˣ} (h : Admissible z B H r s)
    (a : R) : red H (z-a) = ↑s ↔ red H a = ↑r := by
  rw [map_sub,← h.add,sub_eq_iff_eq_add,add_comm (↑s : O ⧸ H),add_left_inj,eq_comm]

theorem admissible_pair {z : R} (hz : z ≠ 0) (B : ℕ) :
    ∃ (H : Idl) (r s : (O ⧸ H)ˣ), H = modulus (fixedPrimes z B) ∧ Admissible z B H r s := by
  let t := fixedPrimes z B
  have ht (p) (hp : p ∈ t) := ((mem_fixedPrimes hz).mp hp).1
  obtain ⟨r,hr,hs⟩ := pair_units t ht z
  have hm : ram ∈ t :=
    (mem_fixedPrimes hz).mpr ⟨ram_prime,Or.inl (ram_norm.le.trans (le_max_left _ _))⟩
  refine ⟨_,hr.unit,hs.unit,rfl,modulus_nz ht,modulus_sqfree ht,dvd_modulus hm,?_,?_⟩
  · intro p hp
    rw [prime_dvd_modulus ht hp,mem_fixedPrimes hz,and_iff_right hp]
  exact add_sub_cancel _ _

end Disc35
end
