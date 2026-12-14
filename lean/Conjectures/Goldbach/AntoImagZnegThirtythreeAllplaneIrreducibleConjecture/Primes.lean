import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Presieve
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Distribution
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Discrete
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Abel
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYClassPrimeTheorem
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Oscillation

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Generators.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

open NumberField

instance domR : IsDomain R := Function.Injective.isDomain iso iso.injective

variable {a b c r x : R} {I J : Idl}

theorem prin_mul (a b : R) : prin (a*b) = prin a * prin b := by
  rw [prin,prin,prin,map_mul,Ideal.span_singleton_mul_span_singleton]

theorem prin_neg (a : R) : prin (-a) = prin a := by
  rw [prin,prin,map_neg,Ideal.span_singleton_neg]

theorem prin_nz (h : a ≠ 0) : prin a ≠ 0 := by
  rw [ne_eq,prin,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact (map_ne_zero_iff iso iso.injective).mpr h

theorem prin_zero : prin 0 = 0 := by simp [prin]

theorem ne_of_prin (h : prin a ≠ 0) : a ≠ 0 := by rintro rfl;exact h prin_zero

theorem prin_unit (a : R) : prin a = 1 ↔ IsUnit a := by
  rw [prin,Ideal.one_eq_top,Ideal.span_singleton_eq_top,isUnit_map_iff]

theorem prin_dvd : prin a ∣ prin b ↔ a ∣ b := by
  rw [prin,prin,Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  refine ⟨fun h => ?_,fun h => map_dvd iso h⟩
  simpa only [RingEquiv.symm_apply_apply] using map_dvd iso.symm h

theorem units (hu : IsUnit a) : a = 1 ∨ a = -1 := by
  have ht := norm_prin a
  rw [(prin_unit a).mpr hu,map_one,Nat.cast_one] at ht
  have hi : a.im = 0 := by nlinarith [sq_nonneg a.re]
  rw [hi] at ht
  have hr : a.re = 1 ∨ a.re = -1 := by
    have h := mul_eq_zero.mp (show (a.re-1)*(a.re+1) = 0 by nlinarith)
    omega
  rcases hr with h|h
  · exact Or.inl (Zsqrtd.ext h hi)
  · exact Or.inr (Zsqrtd.ext h (by simpa))

theorem pair_sign (h : prin a = prin b) : b = a ∨ b = -a := by
  obtain ⟨u,rfl⟩ := dvd_dvd_iff_associated.mp
    (show a ∣ b ∧ b ∣ a from ⟨prin_dvd.mp h.dvd,prin_dvd.mp h.symm.dvd⟩)
  rcases units u.isUnit with he|he
  · left;rw [he,mul_one]
  · right;rw [he,mul_neg_one]

def hasGen (I : Idl) := ∃ a : R, prin a = I

def chosen (I : Idl) : R := if h : hasGen I then Classical.choose h else 0

theorem chosen_eq (h : hasGen I) : prin (chosen I) = I := by
  rw [chosen,dite_eq_left h]
  exact Classical.choose_spec h

def gens (I : Idl) : Finset R := if hasGen I then {chosen I, -chosen I} else ∅

theorem mem_gens : a ∈ gens I ↔ prin a = I := by
  rw [gens]
  by_cases h : hasGen I
  · rw [ite_eq_left h,mem_insert,mem_singleton]
    exact ⟨fun e => e.elim (fun he => he ▸ chosen_eq h)
      (fun he => by rw [he,prin_neg,chosen_eq h]),fun e => pair_sign ((chosen_eq h).trans e.symm)⟩
  rw [ite_eq_right h]
  exact iff_of_false (notMem_empty _) fun e => h ⟨_,e⟩

theorem gens_card (I : Idl) : (gens I).card ≤ 2 := by
  rw [gens]
  split
  · exact (card_insert_le ..).trans (by simp)
  simp

theorem gens_equiv (h : prin x * I = prin c * J) (hc : c ≠ 0)
    (ha : a ∈ gens I) : ∃ b ∈ gens J, x*a = c*b := by
  have he : prin (x*a) = prin c * J := by rw [prin_mul,mem_gens.mp ha,h]
  obtain ⟨b,hb⟩ := prin_dvd.mp (show prin c ∣ prin (x*a) from ⟨_,he⟩)
  rw [hb,prin_mul] at he
  exact ⟨b,mem_gens.mpr (mul_left_cancel₀ (prin_nz hc) he),hb⟩

theorem gens_swap (h : prin x * I = prin c * J) (hx : x ≠ 0) (hc : c ≠ 0)
    (f g : R → ℝ) (hf : ∀ a ∈ gens I, ∀ b ∈ gens J, x*a = c*b → f a = g b) :
    ∑ a ∈ gens I, f a = ∑ b ∈ gens J, g b := by
  choose v hv he using fun a ha => gens_equiv h hc (a:=a) ha
  refine sum_bij v hv ?_ ?_ (fun a ha => hf a ha _ (hv a ha) (he a ha))
  · intro a ha b hb h'
    apply mul_left_cancel₀ hx
    rw [he a ha,he b hb,h']
  · intro b hb
    obtain ⟨a,ha,e⟩ := gens_equiv h.symm hx hb
    exact ⟨a,ha,mul_left_cancel₀ hc ((he a ha).symm.trans e.symm)⟩

theorem prin_diff (I : Idl) (x y : R) :
    red I x = red I y ↔ I ∣ prin (x-y) := by
  rw [← red_iff_dvd,map_sub, sub_eq_zero]

theorem coords_bound (a : R) {m : ℝ} (hm : 0 ≤ m) (h : mass (prin a) ≤ m^2) :
    |(a.re:ℝ)| ≤ m ∧ |(a.im:ℝ)| ≤ m := by
  rw [mass,norm_cast] at h
  exact ⟨le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (a.im:ℝ)]) hm,
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (a.im:ℝ),sq_nonneg (a.re:ℝ)]) hm⟩

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Distribution.lean.
open Finset Filter Topology
noncomputable section
namespace Irred33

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

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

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

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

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

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, PrimeClasses.lean.
open Finset Filter Topology
noncomputable section
namespace AllIdealPrimes

open NumberField CMGold MaynardClassOrbit MaynardHeckeBoundary MaynardClassChar
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

-- Apache-2.0. The character average and inversion follow the argument of ji-jia
-- in MAYClassPrimeTheorem, based on sudaoer. Here all prime ideals are retained.

def pr (K : Type) [Field K] [NumberField K] (x : ℝ) :=
  (idealBall K ⌊x⌋₊).filter Prime

theorem char_theta (χ : Character K) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ pr K x, (Real.log (J.absNorm:ℝ):ℂ) * χ (idealClass J)) / (x:ℂ))
        atTop (𝓝 (mainValue χ)) := by
  have h := weighted_prime_average (norm_idealTwist χ) Prime
    (fun _ h => (Ideal.prime_iff_isPrime (by
      intro he
      rw [he,← Ideal.zero_eq_bot,map_zero] at h
      exact Nat.not_prime_zero h)).mpr (Ideal.isPrime_of_irreducible_absNorm h))
    (fun _ h => h) (class_weighted_average χ)
  apply h.congr
  intro x
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [idealTwist_apply _ (mem_filter.mp hJ).2.ne_zero]

def theta (C : ClassGroup (𝓞 K)) (x : ℝ) :=
  ∑ J ∈ pr K x with idealClass J = C, Real.log (J.absNorm:ℝ)

theorem fourier (C : ClassGroup (𝓞 K)) (x : ℝ) :
    (∑ D, dual K D C⁻¹ *
      ∑ J ∈ pr K x, (Real.log (J.absNorm:ℝ):ℂ) * dual K D (idealClass J)) =
      (classNumber K:ℂ) * theta C x := by
  simp only [mul_sum]
  rw [sum_comm,theta,Complex.ofReal_sum,sum_filter,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hh (D : ClassGroup (𝓞 K)) :
      dual K D C⁻¹ * ((Real.log (J.absNorm:ℝ):ℂ) * dual K D (idealClass J)) =
        (Real.log (J.absNorm:ℝ):ℂ) * dual K D (C⁻¹ * idealClass J) := by
    rw [map_mul,mul_left_comm]
  simp_rw [hh]
  rw [← mul_sum,sum_dual,inv_mul_eq_one]
  by_cases hj : idealClass J = C
  · simp [hj,mul_comm]
  simp [hj,Ne.symm hj]

end AllIdealPrimes
end

open Finset Filter Topology
noncomputable section
namespace AllIdealPrimes

open NumberField CMGold MaynardClassOrbit MaynardHeckeBoundary MaynardClassChar
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem complex_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => (theta C x:ℂ) / (x:ℂ)) atTop (𝓝 (classMain C)) := by
  have h := (tendsto_finsetSum univ (fun D _ =>
    (char_theta (dual K D)).const_mul (dual K D C⁻¹))).div_const (classNumber K:ℂ)
  apply h.congr
  intro x
  have hn : (classNumber K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  simp_rw [← mul_div_assoc,← sum_div,fourier]
  rw [div_right_comm,mul_div_cancel_left₀ _ hn]

theorem theta_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => theta C x / x)
      atTop (𝓝 ((classNumber K:ℝ)⁻¹)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (complex_limit C)
  rw [main_without_exception C no_class_exception] at h
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.one_re,one_div] at h
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.ofReal_re] using h

end AllIdealPrimes
end

open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

abbrev Cl := ClassGroup O
def oneClass (C : Cl) (x : ℝ) :=
  (ball x).filter (fun J => Prime J ∧ cl J = C)

def classPrimes (C : Cl) (L : ℝ) :=
  (primes L).filter (fun J => cl J = C)

theorem mem_classPrimes {C : Cl} {I : Idl} {L : ℝ} :
    I ∈ classPrimes C L ↔ Prime I ∧ ell I ≤ L ∧ cl I = C := by
  rw [classPrimes,mem_filter,mem_primes,and_assoc]

theorem oneClass_nested (C : Cl) : Nested (oneClass C) mass := by
  intro x y hx hxy
  ext J
  simp only [oneClass,mem_filter,mem_ball hx.le,mem_ball (hx.le.trans hxy)]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.trans hxy⟩,h.2⟩,h.1.2⟩⟩

theorem class_nested (C : Cl) : Nested (classPrimes C) ell := by
  intro x y hx hxy
  ext J
  rw [mem_filter,mem_classPrimes,mem_classPrimes]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hxy,h.2.2⟩,h.2.1⟩⟩

theorem oneClass_eq (C : Cl) (L : ℝ) : oneClass C (exp L) = classPrimes C L := by
  ext J
  rw [oneClass,mem_filter,mem_ball (exp_pos _).le,mem_classPrimes]
  exact ⟨fun h => ⟨h.2.1,(ell_le h.1.1).mpr h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2.1⟩,h.1,h.2.2⟩⟩

def density : ℝ := (classNumber K:ℝ)⁻¹

theorem class_theta (C : Cl) :
    Tendsto (fun x => total (oneClass C) ell x / x) atTop (𝓝 density) := by
  apply (AllIdealPrimes.theta_limit C).congr
  intro x
  rw [AllIdealPrimes.theta,AllIdealPrimes.pr,filter_filter]
  rfl

theorem class_weighted (C : Cl) :
    Tendsto (fun L => total (classPrimes C) (fun p => ell p * invN p) L / L)
      atTop (𝓝 density) := by
  apply ((oneClass_nested C).log_limit (class_theta C)).congr
  intro L
  rw [recip,oneClass_eq,total]
  simp only [invN,div_eq_mul_inv]

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

theorem class_interval (C : Cl) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    recip (classPrimes C) ell (fun p => ell p * invN p) y -
        recip (classPrimes C) ell (fun p => ell p * invN p) x =
      ∑ p ∈ band x y with cl p = C, invN p := by
  have he (r : ℝ) : recip (classPrimes C) ell (fun p => ell p * invN p) r =
      ∑ p ∈ classPrimes C r, invN p :=
    sum_congr rfl fun p hp =>
      mul_div_cancel_left₀ _ (ell_pos (mem_classPrimes.mp hp).1).ne'
  rw [he,he,sub_eq_iff_eq_add',← class_nested C hx hxy]
  have hh : (band x y).filter (fun p => cl p = C) =
      (classPrimes C y).filter (fun p => ¬ell p ≤ x) := by
    ext p
    rw [mem_filter,mem_band,mem_filter,mem_classPrimes,not_le]
    tauto
  rw [hh,sum_filter_add_sum_filter_not]

theorem class_band (C : Cl) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L) with cl p = C, invN p)
      atTop (𝓝 (density * log (b/a))) := by
  apply ((class_nested C).local_limit (class_weighted C) ha hab).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact class_interval C (mul_pos ha hl) (mul_le_mul_of_nonneg_right hab hl.le)

theorem density_pos : 0 < density := by
  unfold density
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (classNumber_ne_zero K)))

theorem density_le : density ≤ 1/4 := by
  rw [density,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast class_lower)

theorem total_density : (∑ _C : Cl, density) = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))

theorem total_by_class (s : Finset Idl) (f : Idl → ℝ) :
    (∑ C : Cl, ∑ p ∈ s with cl p = C, f p) = ∑ p ∈ s, f p :=
  Mine41.sum_fibers_eq s univ cl f (fun _ _ => mem_univ _)

theorem prime_weighted :
    Tendsto (fun L => (∑ p ∈ primes L, ell p * invN p) / L) atTop (𝓝 1) := by
  have h := tendsto_finsetSum univ (fun C _ => class_weighted C)
  rw [total_density] at h
  apply h.congr
  intro L
  simp only [total,classPrimes,← sum_div,total_by_class]

theorem prime_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), invN p) atTop (𝓝 (log (b/a))) := by
  have h := tendsto_finsetSum univ (fun C _ => class_band C ha hab)
  rw [← sum_mul,total_density,one_mul] at h
  exact h.congr fun L => total_by_class _ _

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, EulerProduct.lean.
open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

def factor (B L : ℝ) := V g (band B L)

theorem g_eq (p : Idl) (hp : p ≠ 0) : g p = 2 * exp (-ell p) := by
  rw [g,invN,exp_neg,exp_ell hp]

theorem max_g (h : p ∈ band B L) : g p ≤ 2 * exp (-B) := by
  obtain ⟨hp,hb,_⟩ := mem_band.mp h
  rw [g_eq p hp.ne_zero]
  gcongr

theorem reg (hb : 2 ≤ B) (L : ℝ) : Regular g (band B L) := by
  intro i hi
  refine ⟨(g_pos (mem_band.mp hi).1).le,(max_g hi).trans ?_⟩
  have h : 4 ≤ exp B := by
    have ht : 2*2 ≤ exp 1 * exp 1 :=
      mul_self_le_mul_self (by norm_num) (by linarith [exp_one_gt_d9])
    rw [← exp_add] at ht
    exact le_trans (by linarith : (4:ℝ) ≤ exp (1+1)) (exp_le_exp.mpr (by linarith))
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (exp_pos B) (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

theorem weights_nn (B L : ℝ) : ∀ i ∈ band B L, 0 ≤ ell i :=
  fun _ hi => (ell_pos (mem_band.mp hi).1).le

theorem band_subset {B' L' : ℝ} (hb : B ≤ B') (hl : L' ≤ L) :
    band B' L' ⊆ band B L := by
  intro p hp
  obtain ⟨pp,h₁,h₂⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨pp,hb.trans_lt h₁,h₂.trans hl⟩

theorem band_empty (h : L ≤ B) : band B L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hx := mem_band.mp hp
  exact hx.2.1.not_ge (hx.2.2.trans h)

theorem factor_pos (hb : 2 ≤ B) (L : ℝ) : 0 < factor B L := (reg hb L).V_pos

theorem factor_le_one (hb : 2 ≤ B) (L : ℝ) : factor B L ≤ 1 := (reg hb L).V_le_one

theorem factor_anti (hb : 2 ≤ B) (h : M ≤ L) : factor B L ≤ factor B M :=
  (reg hb L).V_le (band_subset le_rfl h)

theorem factor_mul (h : B ≤ M) (h' : M ≤ L) :
    factor B M * factor M L = factor B L := by
  have he : band B M ∪ band M L = band B L := by
    ext p
    simp only [mem_union,mem_band]
    grind
  have hd : Disjoint (band B M) (band M L) := by
    rw [disjoint_left]
    exact fun p hp hp' => (mem_band.mp hp').2.1.not_ge (mem_band.mp hp).2.2
  unfold factor V
  rw [← prod_union hd,he]

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem log_local {x : ℝ} (h : x ≤ 1/2) :
    x ≤ -log (1-x) ∧ -log (1-x) ≤ (1+2*x)*x := by
  have hp : 0 < 1-x := by linarith
  have hb := one_sub_inv_le_log_of_pos hp
  have hu : (1-x)⁻¹ ≤ 1+(1+2*x)*x := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

theorem log_band (hb : 2 ≤ B) (L : ℝ) {δ : ℝ} (hd : ∀ i ∈ band B L, g i ≤ δ) :
    (∑ i ∈ band B L, g i) ≤ -log (factor B L) ∧
    -log (factor B L) ≤ (1+2*δ)*(∑ i ∈ band B L, g i) := by
  rw [factor,V,log_prod (fun _ hi => ((reg hb L).pos hi).ne'),← sum_neg_distrib,mul_sum]
  have h := reg hb L
  constructor
  · exact sum_le_sum fun i hi => (log_local (h i hi).2).1
  exact sum_le_sum fun i hi => (log_local (h i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [hd i hi]) (h i hi).1)

theorem g_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), g p) atTop (𝓝 (2*log (b/a))) := by
  simpa only [g,mul_sum] using (prime_band ha hab).const_mul 2

theorem shrink {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => 2*exp (-(a*L))) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_def,id_eq] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul 2

theorem log_band_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (factor (a*L) (b*L))) atTop (𝓝 (2*log (b/a))) := by
  have h := g_band ha hab
  have ht := (((shrink ha).const_mul 2).const_add 1).mul h
  rw [mul_zero,add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h ht
  · exact he.mono fun L hl => (log_band hl (b*L) (fun i hi => max_g hi)).1
  exact he.mono fun L hl => (log_band hl (b*L) (fun i hi => max_g hi)).2

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem factor_empty (h : L ≤ B) : factor B L = 1 := by
  rw [factor,band_empty h,V,prod_empty]

theorem inv_factor_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => (factor (a*L) (b*L))⁻¹) atTop (𝓝 ((b/a)^2)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (log_band_limit ha hab)
  simp only [Function.comp_def] at ht
  rw [two_mul,exp_add,exp_log (div_pos (ha.trans_le hab) ha),← sq] at ht
  apply ht.congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2:ℝ))] with L hl
  change 2 ≤ a*L at hl
  rw [exp_neg,exp_log (factor_pos hl (b*L))]

theorem ratio_limit (hb : 2 ≤ B) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (fun L => factor B (a*L) / factor B L) atTop (𝓝 ((1/a)^2)) := by
  apply (inv_factor_limit ha ha').congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop B),eventually_ge_atTop (0:ℝ)] with L hl hv
  have hx : a*L ≤ L := mul_le_of_le_one_left hv ha'
  rw [one_mul,← factor_mul (show B ≤ a*L from hl) hx,
    div_mul_eq_div_div,div_self (factor_pos hb _).ne',one_div]

theorem step_threshold :
    ∀ᶠ B in atTop, ∀ M L, 5/6*L ≤ M → M ≤ L → factor B M ≤ 3/2*factor B L := by
  have ht := inv_factor_limit (by norm_num : (0:ℝ) < 5/6) (by norm_num : (5:ℝ)/6 ≤ 1)
  obtain ⟨y,hy⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num :
    ((1:ℝ)/(5/6))^2 < 3/2))
  filter_upwards [eventually_ge_atTop y,eventually_ge_atTop (3:ℝ)] with B hb hb'
  intro M L h₁ h₂
  by_cases h : L ≤ B
  · rw [factor_empty (h₂.trans h),factor_empty h]
    norm_num
  have hu := hy L (by linarith)
  rw [one_mul,← one_div,div_lt_iff₀ (factor_pos (by linarith) L)] at hu
  by_cases hm : B ≤ M
  · have hcmp : factor (5/6*L) L ≤ factor M L :=
      (reg (by linarith : 2 ≤ 5/6*L) L).V_le (band_subset h₁ le_rfl)
    rw [← factor_mul hm h₂]
    have hstep : 1 ≤ 3/2 * factor M L := by linarith
    have hp := factor_pos (by linarith : 2 ≤ B) M
    linarith [mul_le_mul_of_nonneg_left hstep hp.le]
  have hcmp : factor (5/6*L) L ≤ factor B L :=
    (reg (by linarith : 2 ≤ 5/6*L) L).V_le (band_subset (by linarith) le_rfl)
  rw [factor_empty (le_of_not_ge hm)]
  linarith

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem weighted_band (B : ℝ) :
    ∀ᶠ L in atTop, (∑ p ∈ band B L, ell p * g p) ≤ 201/100*L := by
  filter_upwards [prime_weighted.eventually_lt_const
    (by norm_num : (1:ℝ) < 201/200),eventually_gt_atTop (0:ℝ)] with L h hp
  rw [div_lt_iff₀ hp] at h
  calc
    _ ≤ ∑ p ∈ primes L, ell p * g p := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hm _ => ?_
      have hq := (mem_primes.mp hm).1
      exact mul_nonneg (ell_pos hq).le (g_pos hq).le
    _ = 2 * ∑ p ∈ primes L, ell p * invN p := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => mul_left_comm _ _ _
    _ ≤ _ := by linarith

theorem weighted_all :
    ∀ᶠ B in atTop, ∀ L, (∑ p ∈ band B L, ell p * g p) ≤ 201/100 * max L 0 := by
  obtain ⟨X,hx⟩ := eventually_atTop.1 (weighted_band 2)
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (2:ℝ)] with B hb hb'
  intro L
  by_cases h : L ≤ B
  · rw [band_empty h,sum_empty]
    positivity
  refine le_trans ?_ ((hx L (by linarith)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  exact sum_le_sum_of_subset_of_nonneg (band_subset hb' le_rfl) fun p hp _ =>
    mul_nonneg (weights_nn _ _ p hp) (reg le_rfl L p hp).1

theorem factor_growth (hb : 100000 ≤ B) :
    ∀ᶠ L in atTop, -log (factor B L) ≤ L / 20000 := by
  filter_upwards [weighted_band B,eventually_ge_atTop (0:ℝ)] with L h hp
  have h₂ : 2 ≤ B := by linarith
  have he := (log_band h₂ L (fun i hi => (reg h₂ L i hi).2)).2
  have hx : 100000 * (∑ i ∈ band B L, g i) ≤ ∑ i ∈ band B L, ell i * g i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hb.trans (mem_band.mp hi).2.1.le) (reg h₂ L i hi).1
  linarith

end Irred33
end

open Finset Filter Topology
noncomputable section
namespace Irred33

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem remainder (hb : 100000 ≤ B) :
    ∀ᶠ L in atTop, precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L := by
  filter_upwards [factor_growth hb,eventually_ge_atTop (100000:ℝ)] with L hl hx
  have hp := factor_pos (by linarith : 2 ≤ B) L
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hp)).mp
  rw [mul_assoc, mul_assoc (1/10000:ℝ),mul_inv_cancel₀ hp.ne',mul_one,← pow_succ]
  have eq : (factor B L)⁻¹ = exp (-log (factor B L)) := by
    rw [exp_neg, exp_log hp]
  rw [eq,← exp_nat_mul,precision,← exp_add]
  apply le_trans (exp_le_exp.mpr (show -L/200 + (10+1:ℕ)* -log (factor B L) ≤ -(10:ℝ) by
    push_cast; linarith))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 10
  linarith

theorem sub_remainder (hb : 2 ≤ B) (M : ℝ) (hm : M ≤ L)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L) :
    precision L * (factor B M)⁻¹^10 ≤ 1/10000 * factor B L := by
  have h := one_div_le_one_div_of_le (factor_pos hb L) (factor_anti hb hm)
  simp only [one_div] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (inv_nonneg.mpr (factor_pos hb M).le) h _) (exp_pos _).le) he

theorem total_remainder (hb : 2 ≤ B)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L) :
    precision L ≤ 1/10000 * factor B L := by
  have hv : 1 ≤ (factor B L)⁻¹ := by
    rw [← one_div,le_div_iff₀ (factor_pos hb L),one_mul]
    exact factor_le_one hb L
  exact (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hv (n := 10))).trans he

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Dimension.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}


structure Dimension (f : Idl → ℝ) (k : ℕ) : Prop where
  bounds : ∀ M, ∀ p ∈ band 2 M, 0 ≤ f p ∧ f p ≤ g p
  total : ∀ {a b : ℝ}, 0 < a → a ≤ b →
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), f p) atTop (𝓝 (k*log (b/a)))

theorem double_dim : Dimension g 2 := by
  exact ⟨fun _ _ hp => ⟨(g_pos (mem_band.mp hp).1).le,le_rfl⟩,fun ha hab => by
    push_cast; exact g_band ha hab⟩

theorem half_dim : Dimension invN 1 := by
  constructor
  · intro M p hp
    have h := (invN_pos (mem_band.mp hp).1.ne_zero).le
    exact ⟨h,le_mul_of_one_le_left h (by norm_num : (1:ℝ) ≤ 2)⟩
  intro a b ha hab
  rw [Nat.cast_one,one_mul]
  exact prime_band ha hab

theorem freq_id {p : Idl} (hp : Prime p) : (1-invN p)*freq p = invN p := by
  have hn := mass_pos hp.ne_zero
  have hq : 0 < mass p - 1 := sub_pos.mpr (prime_mass hp)
  unfold freq invN
  field_simp

theorem freq_bounds {p : Idl} (hp : p ∈ band 2 M) :
    0 ≤ freq p ∧ freq p ≤ g p := by
  have hq := (mem_band.mp hp).1
  have hn := freq_pos hq
  have hh := (reg le_rfl M _ hp).2
  rw [g] at hh ⊢
  exact ⟨hn.le,by nlinarith [freq_id hq]⟩

theorem switched_dim : Dimension freq 1 := by
  refine ⟨fun _ _ hp => freq_bounds hp,?_⟩
  intro a b ha hab
  have h := half_dim.total ha hab
  have ht := ((shrink ha).const_add 1).mul h
  rw [add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h ht
  · refine Eventually.of_forall fun L => sum_le_sum fun p hp => ?_
    have hq := (mem_band.mp hp).1
    unfold invN freq
    exact inv_anti₀ (sub_pos.mpr (prime_mass hq)) (sub_le_self _ zero_le_one)
  filter_upwards [he] with L hl
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hq := (mem_band.mp hp).1
  have hx := (freq_bounds (band_subset hl le_rfl hp)).2.trans (max_g hp)
  linarith [freq_id hq,mul_le_mul_of_nonneg_left hx (invN_pos hq.ne_zero).le]

theorem v_ident (s : Finset Idl) (hs : ∀ p ∈ s, Prime p) :
    V invN s * V freq s = V g s := by
  rw [V,V,V,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [g]
  linarith [freq_id (hs i hi)]

namespace Dimension

theorem dominated (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) (p : Idl) (hp : p ∈ band B L) :
    0 ≤ f p ∧ f p ≤ g p := h.bounds L p (band_subset hb le_rfl hp)

theorem regular (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) : Regular f (band B L) :=
  fun _ hi => ⟨(h.dominated hb L _ hi).1, (h.dominated hb L _ hi).2.trans (reg hb L _ hi).2⟩

theorem compare (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) :
    factor B L ≤ V f (band B L) := by
  apply prod_le_prod₀ (fun _ hi => ((reg hb L).pos hi).le)
  exact fun p hp => sub_le_sub_left (h.dominated hb L _ hp).2 _

theorem log_est (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) :
    (∑ i ∈ band B L, f i) ≤ -log (V f (band B L)) ∧
    -log (V f (band B L)) ≤ (1+2*(2*exp (-B)))*(∑ i ∈ band B L, f i) := by
  have hg := h.regular hb L
  rw [V,log_prod (fun _ hi => (hg.pos hi).ne'),← sum_neg_distrib,mul_sum]
  constructor
  · exact sum_le_sum fun i hi => (log_local (hg i hi).2).1
  exact sum_le_sum fun i hi => (log_local (hg i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [((h.dominated hb L i hi).2).trans (max_g hi)])
      (hg i hi).1)

theorem log_limit (h : Dimension f k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (V f (band (a*L) (b*L)))) atTop (𝓝 (k*log (b/a))) := by
  have hl := h.total ha hab
  have ht := (((shrink ha).const_mul 2).const_add 1).mul hl
  rw [mul_zero,add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
  · exact he.mono fun _ hu => (h.log_est hu _).1
  exact he.mono fun _ hu => (h.log_est hu _).2

theorem ratio (h : Dimension f k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (fun L => (V f (band (a*L) L))⁻¹) atTop (𝓝 ((1/a)^k)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (h.log_limit ha ha')
  simp only [Function.comp_def,one_mul,exp_nat_mul,exp_log (div_pos zero_lt_one ha)] at ht
  apply ht.congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2:ℝ))] with L hl
  change 2 ≤ a*L at hl
  rw [exp_neg,exp_log (h.regular hl L).V_pos]

end Dimension

end Sieve
end Irred33
end
end
