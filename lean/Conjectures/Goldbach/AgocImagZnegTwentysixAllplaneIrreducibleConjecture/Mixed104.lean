import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Fresh104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Lower104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real
open scoped Classical nonZeroDivisors
variable {I p : Idl} {L : ℝ} {z : R}

theorem hit_single (hc : IsCoprime I p) (hd : ¬ dual L p)
    (r : O ⧸ I) (s : Finset Idl) (z : R) :
    ∃ u : O ⧸ (I*p),
      tally (pool L I r) (hit z L) (insert p s) =
        tally (pool L (I*p) u) (hit z L) s := by
  obtain ⟨u,hu⟩ := crt hc r 0
  refine ⟨u,?_⟩
  unfold tally
  congr 2
  ext a
  simp only [mem_filter,mem_pool,hu,allHit,forall_mem_insert,hit,hd,false_and,or_false]
  tauto

theorem hit_double (hc : IsCoprime I p) (hz : red p z ≠ 0)
    (r : O ⧸ I) (s : Finset Idl) (hd : dual L p) :
    ∃ u v : O ⧸ (I*p),
      tally (pool L I r) (hit z L) (insert p s) =
        tally (pool L (I*p) u) (hit z L) s + tally (pool L (I*p) v) (hit z L) s := by
  obtain ⟨u,hu⟩ := crt hc r 0
  obtain ⟨v,hv⟩ := crt hc r (red p z)
  refine ⟨u,v,?_⟩
  unfold tally
  have hdj : Disjoint ((pool L (I*p) u).filter (allHit (hit z L) s))
      ((pool L (I*p) v).filter (allHit (hit z L) s)) := by
    rw [disjoint_left]
    intro a ha ha'
    have h₁ := ((hu a).mp (mem_pool.mp (mem_filter.mp ha).1).2).2
    have h₂ := ((hv a).mp (mem_pool.mp (mem_filter.mp ha').1).2).2
    exact hz (h₂.symm.trans h₁)
  rw [← Nat.cast_add,← card_union_of_disjoint hdj]
  congr 2
  ext a
  simp only [mem_filter,mem_pool,mem_union,hu,hv,allHit,forall_mem_insert,hit,hd,true_and]
  tauto

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {z : R} {I : Idl} {L : ℝ} {s : Finset Idl}

theorem hit_mean (L : ℝ) (I p : Idl) (s : Finset Idl) (hp : p ∉ s) (hd : dual L p) :
    mean L I * coeff (weight L) (insert p s) = 2 * (mean L (I*p) * coeff (weight L) s) := by
  rw [mean_mul,coeff,coeff,prod_insert hp,weight,ite_eq_left hd,g]
  ring

theorem hit_distribution (hl : 100000000 ≤ L)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I + wt ell s ≤ 10598/1000*L) (r : O ⧸ I) :
    |tally (pool L I r) (hit z L) s - mean L I * coeff (weight L) s| ≤
      precision L * mean L I * coeff (weight L) s := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    rw [tally_empty,coeff,prod_empty,mul_one,mul_one]
    exact pool_bound hl hi (by simpa [wt] using hb) r
  | @insert p s hn ih =>
    obtain ⟨hp',hz⟩ := hp p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, Prime q ∧ red q z ≠ 0 := fun q hq => hp q (mem_insert_of_mem hq)
    have ht : ∀ q ∈ s, IsCoprime (I*p) q := fun q hq =>
      (hc q (mem_insert_of_mem hq)).mul_left
        (coprime_distinct hp' (hs q hq).1 (by rintro rfl;exact hn hq))
    have hu : ell (I*p) + wt ell s ≤ 10598/1000*L := by
      rw [ell_mul hi hp'.ne_zero,add_assoc]
      rwa [wt,sum_insert hn] at hb
    have ih' := ih hs (mul_ne_zero hi hp'.ne_zero) ht hu
    by_cases hd : dual L p
    · obtain ⟨u,v,he⟩ := hit_double (hc p (mem_insert_self _ _)) hz r s hd
      rw [he,mul_assoc (precision L),hit_mean L I p s hn hd]
      have h := add_le_add (ih' u) (ih' v)
      rw [abs_le] at *
      grind
    obtain ⟨u,he⟩ := hit_single (hc p (mem_insert_self _ _)) hd r s z
    have hmain : mean L I * coeff (weight L) (insert p s) =
        mean L (I*p) * coeff (weight L) s := by
      rw [coeff,coeff,prod_insert hn,mean_mul,show weight L p = invN p from if_neg hd,mul_assoc]
    rw [he,mul_assoc (precision L),hmain,← mul_assoc]
    exact ih' u

theorem level_hit (hl : 100000000 ≤ L) (hi : I ≠ 0) (r : O ⧸ I)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0 ∧ IsCoprime I p)
    {t : ℝ} (ht : ell I + t ≤ 10598/1000*L) :
    Level (pool L I r) (hit z L) ell (weight L) s (mean L I) (precision L) t := by
  intro d hd hb
  exact hit_distribution hl (fun p h => ⟨(hp p (hd h)).1,(hp p (hd h)).2.1⟩)
    hi (fun p h => (hp p (hd h)).2.2) (by linarith) r


variable {B : ℝ} {j : ℕ}

theorem Stage.refined (S : Stage z B) (hl : S.Ready L) (hi : Rich L I) (c : R)
    (hj : j ≤ 1325) :
    Level (S.along L I c) (hit z L) ell (weight L) (levels B L I j)
      (S.y L * invN I) (precision L) (budget L - ell I) := by
  obtain ⟨w,hw⟩ := crt (S.large_coprime hl hi.1) S.r (red I c)
  have he : S.along L I c = pool L (S.H*I) w := by
    ext a
    simp only [Stage.along,Stage.x,mem_filter,mem_pool,hw,and_assoc]
  rw [he,Stage.y,← mean_mul]
  refine level_hit hl.1 (mul_ne_zero S.pos hi.1.1) w ?_ ?_
  · intro p hp
    have hl' : 0 < L := by linarith [hl.1]
    obtain ⟨h₁,h₂,h₃⟩ := S.big (levels_sub hl' hl.2.1 hj hp)
    refine ⟨h₁,h₂,h₃.mul_left ?_⟩
    rcases extra_of_mem hl' hj hp with ha|ha
    · exact hi.1.coprime h₁ (mem_band.mp ha).2.2
    refine coprime_test hi.1.1 fun q hq hd hd' => ha.2.2 ?_
    by_cases hqp : q = p
    · rwa [← hqp]
    exact (hq.not_isUnit ((coprime_distinct hq h₁ hqp).isUnit_of_dvd hd')).elim
  rw [ell_mul S.pos hi.1.1,budget]
  linarith [hl.2.2]

end Disc104.Fine
end
