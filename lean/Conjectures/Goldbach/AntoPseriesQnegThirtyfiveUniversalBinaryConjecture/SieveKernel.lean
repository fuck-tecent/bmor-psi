import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Field
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Prices

/-! Squarefree moduli and positive finite measures for the sieve.
A residue condition will restrict the support of the measure. The mass
assigned to a point is unchanged by every further restriction. -/
open Finset
open scoped Classical
noncomputable section
namespace Disc35

namespace Sieve

def Primes (s : Finset Idl) := ∀ p ∈ s, Prime p

variable {s d e : Finset Idl} {I p : Idl}

theorem Primes.sub (hs : Primes s) (hd : d ⊆ s) : Primes d := fun q h => hs q (hd h)

theorem Primes.union (hd : Primes d) (he : Primes e) : Primes (d ∪ e) :=
  fun q h => (mem_union.mp h).elim (hd q) (he q)

theorem Primes.prod_ne (hs : Primes s) : (∏ p ∈ s, p) ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

theorem Primes.prod_dvd (hs : Primes s) : (∏ p ∈ s, p) ∣ I ↔ ∀ p ∈ s, p ∣ I :=
  ⟨fun h _ hp => (dvd_prod_of_mem (fun q => q) hp).trans h,
    prod_dvd_of_coprime fun _ hp _ hq h => coprime_distinct (hs _ hp) (hs _ hq) h⟩

theorem Primes.dvd_prod (hs : Primes s) (hp : Prime p) :
    p ∣ (∏ q ∈ s, q) ↔ p ∈ s := by
  refine ⟨fun h => ?_,dvd_prod_of_mem (fun q => q)⟩
  obtain ⟨q,hq,hd⟩ := (hp.dvd_finsetProd_iff (fun q => q)).mp h
  exact (associated_iff_eq.mp ((hp.dvd_prime_iff_associated (hs q hq)).mp hd)).symm ▸ hq

theorem Primes.inj (hd : Primes d) (he : Primes e)
    (h : (∏ p ∈ d, p) = ∏ p ∈ e, p) : d = e := by
  ext p
  exact ⟨fun hp => (he.dvd_prod (hd p hp)).mp (h ▸ (hd.dvd_prod (hd p hp)).mpr hp),
    fun hp => (hd.dvd_prod (he p hp)).mp (h.symm ▸ (he.dvd_prod (he p hp)).mpr hp)⟩

theorem Primes.coprime (hd : Primes d) (he : Primes e) (h : Disjoint d e) :
    IsCoprime (∏ p ∈ d, p) (∏ q ∈ e, q) :=
  IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun q hq =>
    coprime_distinct (hd p hp) (he q hq) (by rintro rfl; exact disjoint_left.mp h hp hq)

theorem Primes.norm (hs : Primes s) :
    Real.log (((∏ p ∈ s, p).absNorm) : ℝ) = ∑ p ∈ s, Real.log (p.absNorm:ℝ) := by
  rw [map_prod,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (norm_pos (hs p hp).ne_zero).ne'

structure Weight (X : Type*) where
  points : Finset X
  mass : X → ℝ
  pos : ∀ x ∈ points, 0 ≤ mass x

namespace Weight
variable {X : Type*} (a : Weight X)

def measure (P : X → Prop) := ∑ x ∈ a.points with P x, a.mass x

def restrict (P : X → Prop) : Weight X :=
  ⟨a.points.filter P,a.mass,fun x h => a.pos x (mem_filter.mp h).1⟩

theorem nonneg (P : X → Prop) : 0 ≤ a.measure P :=
  sum_nonneg fun x hx => a.pos x (mem_filter.mp hx).1

theorem congr {P Q : X → Prop} (h : ∀ x ∈ a.points, P x ↔ Q x) :
    a.measure P = a.measure Q := by rw [measure,measure,filter_congr h]

theorem restrict_measure (P Q : X → Prop) :
    (a.restrict P).measure Q = a.measure (fun x => P x ∧ Q x) := by
  simp only [measure,restrict,filter_filter]

theorem split (P Q : X → Prop) :
    a.measure (fun x => ¬ P x ∧ Q x) + (a.restrict P).measure Q = a.measure Q := by
  rw [a.restrict_measure,add_comm]
  simpa only [measure,filter_filter,and_comm] using
    sum_filter_add_sum_filter_not (a.points.filter Q) P a.mass

end Weight
end Sieve

theorem squarefree_support {s : Finset Idl} (h : Sieve.Primes s) :
    Squarefree (∏ p ∈ s, p) ∧ ∀ I : Idl, ((∏ p ∈ s, p) ∣ I ↔ ∀ p ∈ s, p ∣ I) := by
  refine ⟨squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (h p hp).squarefree),
    fun _ => h.prod_dvd⟩
  exact fun p hp q hq hne => (coprime_distinct (h p hp) (h q hq) hne).isRelPrime

end Disc35
end
