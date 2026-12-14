import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Presieve

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*}

def allHit (m : ι → α → Prop) (s : Finset ι) (a : α) : Prop := ∀ i ∈ s, m i a
def safe (m : ι → α → Prop) (s : Finset ι) (a : α) : Prop := ∀ i ∈ s, ¬ m i a

def tally (x : Finset α) (m : ι → α → Prop) (s : Finset ι) : ℝ :=
  (x.filter (allHit m s)).card
def survivors (x : Finset α) (m : ι → α → Prop) (s : Finset ι) : ℝ :=
  (x.filter (safe m s)).card

theorem tally_empty (x : Finset α) (m : ι → α → Prop) : tally x m ∅ = x.card := by
  rw [tally,filter_true_of_mem (by simp [allHit])]

theorem survivors_empty (x : Finset α) (m : ι → α → Prop) : survivors x m ∅ = x.card := by
  rw [survivors,filter_true_of_mem (by simp [safe])]

theorem allHit_insert (m : ι → α → Prop) (i : ι) (s : Finset ι) (a : α) :
    allHit m (insert i s) a ↔ m i a ∧ allHit m s a := by
  simp [allHit]

theorem survivors_insert (x : Finset α) (m : ι → α → Prop) (i : ι) (s : Finset ι) :
    survivors x m (insert i s) + survivors (x.filter (m i)) m s = survivors x m s := by
  unfold survivors
  have he : x.filter (safe m (insert i s)) = (x.filter (safe m s)).filter (fun a => ¬ m i a) := by
    ext a
    simp [safe,and_left_comm,and_comm]
  have he' : (x.filter (m i)).filter (safe m s) = (x.filter (safe m s)).filter (m i) := by
    ext a
    simp [and_comm,and_assoc]
  rw [he,he']
  rw [add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

def wt (w : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, w i
def coeff (g : ι → ℝ) (s : Finset ι) := ∏ i ∈ s, g i

def Level (x : Finset α) (m : ι → α → Prop) (w g : ι → ℝ) (s : Finset ι)
    (y ε t : ℝ) : Prop :=
  ∀ d ⊆ s, wt w d ≤ t → |tally x m d - y * coeff g d| ≤ ε * y * coeff g d

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

def mark (z : R) (p : Idl) (a : R) : Prop :=
  red p a = 0 ∨ red p a = red p z

theorem mark_iff (z : R) (p : Idl) (a : R) :
    mark z p a ↔ p ∣ prin a ∨ p ∣ prin (z-a) := by
  rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

def pool (L : ℝ) (I : Idl) (r : O ⧸ I) := fibre I r (side L) (side L)
def mean (L : ℝ) (I : Idl) := (side L:ℝ)^2 * invN I

variable {I p : Idl} {L : ℝ} {z : R}

theorem mem_pool {r : O ⧸ I} {a : R} : a ∈ pool L I r ↔ a ∈ space L ∧ red I a = r :=
  mem_filter

theorem mean_mul (L : ℝ) (I J : Idl) : mean L (I*J) = mean L I * invN J := by
  rw [mean,mean,invN_mul,mul_assoc]

theorem pool_bound (hl : 100000 ≤ L) (hi : I ≠ 0)
    (hb : ell I ≤ 792/100*L) (r : O ⧸ I) :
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

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {z : R} {I : Idl} {L : ℝ} {s : Finset Idl}

theorem mark_main (L : ℝ) (I p : Idl) (s : Finset Idl) (hp : p ∉ s) :
    mean L I * coeff g (insert p s) = 2 * (mean L (I*p) * coeff g s) := by
  rw [mean_mul,coeff,coeff,prod_insert hp,g]
  ring

theorem distribution (hl : 100000 ≤ L)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I + wt ell s ≤ 792/100*L) (r : O ⧸ I) :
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
    have hu : ell (I*p) + wt ell s ≤ 792/100*L := by
      rw [ell_mul hi hp'.ne_zero,add_assoc]
      rwa [wt,sum_insert hn] at hb
    have ih' := ih hs (mul_ne_zero hi hp'.ne_zero) ht hu
    rw [he,mul_assoc (precision L),mark_main L I p s hn]
    have h := add_le_add (ih' u) (ih' v)
    rw [abs_le] at *
    grind

theorem level_pool (hl : 100000 ≤ L) (hi : I ≠ 0) (r : O ⧸ I)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0 ∧ IsCoprime I p)
    {t : ℝ} (ht : ell I + t ≤ 792/100*L) :
    Level (pool L I r) (mark z) ell g s (mean L I) (precision L) t := by
  intro d hd hb
  exact distribution hl (fun p h => ⟨(hp p (hd h)).1,(hp p (hd h)).2.1⟩)
    hi (fun p h => (hp p (hd h)).2.2) (by linarith) r

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

def Rough (L : ℝ) (I : Idl) : Prop :=
  I ≠ 0 ∧ ∀ p : Idl, Prime p → p ∣ I → L < ell p

variable {z : R} {B L : ℝ} {I J : Idl}

theorem coprime_test (hi : I ≠ 0)
    (hc : ∀ p : Idl, Prime p → p ∣ I → p ∣ J → False) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hn
  have h₁ := Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)
  have hnz := ne_zero_of_dvd_ne_zero hi h₁
  exact hc p ((Ideal.prime_iff_isPrime hnz).mpr hp.isPrime) h₁
    (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))

theorem Rough.coprime (hi : Rough L I) (hj : Prime J) (hw : ell J ≤ L) : IsCoprime I J := by
  refine coprime_test hi.1 ?_
  intro p hp hd he
  exact (hi.2 p hp hd).not_ge ((ell_mono he hj.ne_zero).trans hw)

theorem g_pos (hp : Prime I) : 0 < g I := mul_pos (by norm_num) (invN_pos hp.ne_zero)

theorem g_lt (h : 2 ≤ ell I) : g I < 1 := by
  have hn : I ≠ 0 := by
    rintro rfl
    norm_num [ell,mass] at h
  have hm : 2 < mass I := by
    rw [← exp_ell hn]
    exact lt_of_lt_of_le (by linarith [exp_one_gt_d9] : 2 < exp 1) (exp_le_exp.mpr (by linarith))
  rw [g,invN,← div_eq_mul_inv,div_lt_iff₀ (mass_pos hn),one_mul]
  exact hm

namespace Setup

variable (S : Setup z B)
def x (L : ℝ) := pool L S.H S.r
def y (L : ℝ) := mean L S.H

theorem big {p : Idl} (hp : p ∈ band B L) :
    Prime p ∧ red p z ≠ 0 ∧ IsCoprime S.H p := by
  obtain ⟨ha,hb,_⟩ := mem_band.mp hp
  refine ⟨ha,fun he => ?_,S.free p ha hb⟩
  exact hb.not_ge ((ell_mono ((red_iff_dvd _ _).mp he) S.nonzero).trans S.bound)

def Ready (L : ℝ) : Prop := 100000 ≤ L ∧ B ≤ L ∧ ell S.H ≤ 1/100*L

theorem ready : ∀ᶠ L in atTop, S.Ready L := by
  filter_upwards [eventually_ge_atTop (100000:ℝ),eventually_ge_atTop B,
    eventually_ge_atTop (100 * ell S.H)] with L ha hb hc
  exact ⟨ha,hb,by linarith⟩

theorem level (hl : S.Ready L) :
    Level (S.x L) (mark z) ell g (band B L) (S.y L) (precision L) (791/100*L) :=
  level_pool hl.1 S.pos S.r (fun _ => S.big) (by linarith [hl.2.2])

theorem large_coprime (hl : S.Ready L) (hi : Rough L I) : IsCoprime S.H I := by
  refine coprime_test S.pos fun p hp hd hd' => hp.not_isUnit ?_
  exact (S.free p hp (hl.2.1.trans_lt (hi.2 p hp hd'))).symm.isUnit_of_dvd hd

end Setup

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real
variable {z : R} {B L : ℝ} {I : Idl}

namespace Setup

variable (S : Setup z B)

def along (L : ℝ) (I : Idl) (c : R) :=
  (S.x L).filter (fun a => red I a = red I c)

theorem level_along (hl : S.Ready L) (hi : Rough L I) (c : R) :
    Level (S.along L I c) (mark z) ell g (band B L)
      (S.y L * invN I) (precision L) (791/100*L - ell I) := by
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

end Setup

end Disc164
end
