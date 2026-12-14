import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Geometry104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors
open Mine41 Real

def pool (L : ℝ) (I : Idl) (r : O ⧸ I) := fibre I r (side L) (side L)
def mean (L : ℝ) (I : Idl) := (side L:ℝ)^2 * invN I

variable {I p : Idl} {L : ℝ} {z : R}

theorem mem_pool {r : O ⧸ I} {a : R} : a ∈ pool L I r ↔ a ∈ space L ∧ red I a = r :=
  mem_filter

theorem mean_mul (L : ℝ) (I J : Idl) : mean L (I*J) = mean L I * invN J := by
  rw [mean,mean,invN_mul,mul_assoc]

theorem pool_bound (hl : 100000000 ≤ L) (hi : I ≠ 0)
    (hb : ell I ≤ 10598/1000*L) (r : O ⧸ I) :
    |((pool L I r).card:ℝ) - mean L I| ≤ precision L * mean L I := by
  have h := area_uniform hl hi ((ell_le hi).mp hb) r (side L)
  have hp := mass_pos hi
  have ha : |mass I * ((pool L I r).card:ℝ) - (side L:ℝ)^2| ≤ precision L * (side L:ℝ)^2 := h
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul,abs_of_pos hp, mul_sub,
    mul_left_comm (mass I) (precision L),show mass I * mean L I = (side L:ℝ)^2 by
      rw [mean,invN,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]]
  exact ha

theorem mark_split (hc : IsCoprime I p) (hz : red p z ≠ 0)
    (r : O ⧸ I) (s : Finset Idl) (L : ℝ) :
    ∃ u v : O ⧸ (I*p),
      tally (pool L I r) (mark z) (insert p s) =
        tally (pool L (I*p) u) (mark z) s + tally (pool L (I*p) v) (mark z) s := by
  obtain ⟨u,hu⟩ := crt hc r 0
  obtain ⟨v,hv⟩ := crt hc r (red p z)
  refine ⟨u,v,?_⟩
  unfold tally
  have hd : Disjoint ((pool L (I*p) u).filter (allHit (mark z) s))
      ((pool L (I*p) v).filter (allHit (mark z) s)) := by
    rw [disjoint_left]
    intro a ha ha'
    have h₁ := ((hu a).mp (mem_pool.mp (mem_filter.mp ha).1).2).2
    have h₂ := ((hv a).mp (mem_pool.mp (mem_filter.mp ha').1).2).2
    exact hz (h₂.symm.trans h₁)
  rw [← Nat.cast_add,← card_union_of_disjoint hd]
  congr 2
  ext a
  simp only [mem_filter,mem_pool,mem_union,hu,hv,allHit,forall_mem_insert,mark]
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

theorem mark_main (L : ℝ) (I p : Idl) (s : Finset Idl) (hp : p ∉ s) :
    mean L I * coeff g (insert p s) = 2 * (mean L (I*p) * coeff g s) := by
  rw [mean_mul,coeff,coeff,prod_insert hp,g]
  ring

theorem distribution (hl : 100000000 ≤ L)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I + wt ell s ≤ 10598/1000*L) (r : O ⧸ I) :
    |tally (pool L I r) (mark z) s - mean L I * coeff g s| ≤
      precision L * mean L I * coeff g s := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    rw [tally_empty,coeff,prod_empty,mul_one,mul_one]
    exact pool_bound hl hi (by simpa [wt] using hb) r
  | @insert p s hn ih =>
    obtain ⟨hp',hz⟩ := hp p (mem_insert_self _ _)
    obtain ⟨u,v,he⟩ := mark_split (hc p (mem_insert_self _ _)) hz r s L
    have hs : ∀ q ∈ s, Prime q ∧ red q z ≠ 0 := fun q hq => hp q (mem_insert_of_mem hq)
    have ht : ∀ q ∈ s, IsCoprime (I*p) q := fun q hq =>
      (hc q (mem_insert_of_mem hq)).mul_left
        (coprime_distinct hp' (hs q hq).1 (by rintro rfl;exact hn hq))
    have hu : ell (I*p) + wt ell s ≤ 10598/1000*L := by
      rw [ell_mul hi hp'.ne_zero,add_assoc]
      rwa [wt,sum_insert hn] at hb
    have ih' := ih hs (mul_ne_zero hi hp'.ne_zero) ht hu
    rw [he,mul_assoc (precision L),mark_main L I p s hn]
    have h := add_le_add (ih' u) (ih' v)
    rw [abs_le] at *
    grind

theorem level_pool (hl : 100000000 ≤ L) (hi : I ≠ 0) (r : O ⧸ I)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0 ∧ IsCoprime I p)
    {t : ℝ} (ht : ell I + t ≤ 10598/1000*L) :
    Level (pool L I r) (mark z) ell g s (mean L I) (precision L) t := by
  intro d hd hb
  exact distribution hl (fun p h => ⟨(hp p (hd h)).1,(hp p (hd h)).2.1⟩)
    hi (fun p h => (hp p (hd h)).2.2) (by linarith) r

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {z : R} {B L : ℝ} {I J : Idl}

structure Stage (z : R) (B : ℝ) extends Disc104.Setup z B

namespace Stage

variable (S : Stage z B)
def x (L : ℝ) := pool L S.H S.r
def y (L : ℝ) := mean L S.H

theorem big {p : Idl} (hp : p ∈ band B L) :
    Prime p ∧ red p z ≠ 0 ∧ IsCoprime S.H p := by
  obtain ⟨ha,hb,_⟩ := mem_band.mp hp
  refine ⟨ha,fun he => ?_,S.free p ha hb⟩
  exact hb.not_ge ((ell_mono ((red_iff_dvd _ _).mp he) S.nonzero).trans S.bound)

def Ready (L : ℝ) : Prop := 100000000 ≤ L ∧ B ≤ L ∧ ell S.H ≤ 1/500*L

theorem ready : ∀ᶠ L in atTop, S.Ready L := by
  filter_upwards [eventually_ge_atTop (100000000:ℝ),eventually_ge_atTop B,
    eventually_ge_atTop (500 * ell S.H)] with L ha hb hc
  exact ⟨ha,hb,by linarith⟩

theorem level (hl : S.Ready L) :
    Level (S.x L) (mark z) ell g (band B L) (S.y L) (precision L) (2649/250*L) :=
  level_pool hl.1 S.pos S.r (fun _ => S.big) (by linarith [hl.2.2])

theorem large_coprime (hl : S.Ready L) (hi : Rough L I) : IsCoprime S.H I := by
  refine coprime_test S.pos fun p hp hd hd' => hp.not_isUnit ?_
  exact (S.free p hp (hl.2.1.trans_lt (hi.2 p hp hd'))).symm.isUnit_of_dvd hd

end Stage

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real
variable {z : R} {B L : ℝ} {I : Idl}

namespace Stage

variable (S : Stage z B)

def along (L : ℝ) (I : Idl) (c : R) :=
  (S.x L).filter (fun a => red I a = red I c)

theorem level_along (hl : S.Ready L) (hi : Rough L I) (c : R) :
    Level (S.along L I c) (mark z) ell g (band B L)
      (S.y L * invN I) (precision L) (2649/250*L - ell I) := by
  obtain ⟨w,hw⟩ := crt (S.large_coprime hl hi) S.r (red I c)
  have he : S.along L I c = pool L (S.H*I) w := by
    ext a
    simp only [along,x,mem_filter,mem_pool,hw,and_assoc]
  rw [he,y,← mean_mul]
  refine level_pool hl.1 (mul_ne_zero S.pos hi.1) w ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := S.big hp
    exact ⟨h₁,h₂,h₃.mul_left (hi.coprime h₁ (mem_band.mp hp).2.2)⟩
  rw [ell_mul S.pos hi.1]
  linarith [hl.2.2]

theorem positive (hl : S.Ready L) : 0 < S.y L :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (side_height (by linarith [hl.1] : 1024 ≤ L)).1) _)
    (invN_pos S.pos)

end Stage

end Disc104.Fine
end
