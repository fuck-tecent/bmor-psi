import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared17
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Mathlib

section

namespace B33FullZeroFrequency

open Finset B33FinePairFactor B33FineZeroFrequency B33SharedZeroFrequency
open scoped Classical
noncomputable section

def centeredCongruence (c u v : ℕ) : ℂ :=
  (if u ≡ v [MOD c] then 1 else 0)-(c.totient:ℂ)⁻¹

def commonKernel (q s u v : ℕ) : ℂ :=
  (if u ≡ v [MOD q] then 1 else 0)*centeredCongruence s u v

theorem commonKernel_split {q s u v : ℕ} (hqs : q.Coprime s) :
    commonKernel q s u v =
      centeredCongruence (q*s) u v-centeredCongruence q u v/(s.totient:ℂ) := by
  have hm : (u ≡ v [MOD q*s]) ↔ (u ≡ v [MOD q]) ∧ (u ≡ v [MOD s]) := by
    rw [Nat.modEq_and_modEq_iff_modEq_lcm,hqs.lcm_eq_mul]
  unfold commonKernel centeredCongruence
  simp only [hm,Nat.totient_mul hqs,Nat.cast_mul]
  by_cases hq : u ≡ v [MOD q] <;> by_cases hs : u ≡ v [MOD s] <;> simp [hq,hs,div_eq_mul_inv] <;> ring

private theorem fixed_hit_sum {q a u : ℕ} [NeZero q] (ha : a.Coprime q) (hu : u.Coprime q) :
    (∑ p : (ZMod q)ˣ,hit q a p.val.val u) = 1 := by
  let b := ZMod.unitOfCoprime a ha * (ZMod.unitOfCoprime u hu)⁻¹
  have hb (p : (ZMod q)ˣ) : p.val.val*u ≡ a [MOD q] ↔ p=b := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [eq_mul_inv_iff_mul_eq,←Units.val_inj,Units.val_mul]
    rfl
  unfold hit
  simp [hb]

private theorem unitCRT_modEq {q l : ℕ} [NeZero q] [NeZero l] [NeZero (q*l)]
    (hql : q.Coprime l) (p : (ZMod (q*l))ˣ) :
    (unitCRT hql p).1.val.val ≡ p.val.val [MOD q] ∧
      (unitCRT hql p).2.val.val ≡ p.val.val [MOD l] := by
  have hp : (p.val.val:ZMod (q*l))=p.val := ZMod.natCast_zmod_val _
  have hmap : ZMod.chineseRemainder hql (p.val) = ((p.val.val:ZMod q),(p.val.val:ZMod l)) := by
    calc
      _ = ZMod.chineseRemainder hql (p.val.val:ZMod (q*l)) := congrArg _ hp.symm
      _ = _ := by rw [map_natCast]; rfl
  constructor
  · rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    change (ZMod.chineseRemainder hql p.val).1=_
    exact congrArg Prod.fst hmap
  · rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    change (ZMod.chineseRemainder hql p.val).2=_
    exact congrArg Prod.snd hmap

private theorem hit_congr {m a p p' u : ℕ} (h : p ≡ p' [MOD m]) :
    hit m a p u=hit m a p' u := by
  unfold hit
  exact if_congr ⟨fun hu => (h.mul_right u).symm.trans hu,fun hu => (h.mul_right u).trans hu⟩ rfl rfl

private theorem shared_sum {d e a u v : ℕ} [NeZero d] [NeZero e] [NeZero (d.lcm e)]
    (ha : a.Coprime (d.lcm e)) (hu : u.Coprime d) (hv : v.Coprime e) :
    (∑ p : (ZMod (d.lcm e))ˣ,
      (hit d a p.val.val u-unitMass d u)*star (hit e a p.val.val v-unitMass e v)) =
      centeredCongruence (d.gcd e) u v := by
  have hL : ((d.lcm e).totient:ℂ)≠0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (d.lcm e))).ne'
  have hG : ((d.gcd e).totient:ℂ)≠0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left e (NeZero.pos d))).ne'
  have hprod : ((d.gcd e).totient:ℂ)*(d.lcm e).totient=(d.totient:ℂ)*e.totient := by
    exact_mod_cast totient_gcd_lcm (NeZero.pos d) (e:=e)
  have hz := shared_zero_frequency ha hu hv
  apply (div_left_inj₀ hL).mp
  rw [hz,←hprod]
  unfold centeredCongruence
  field_simp

theorem complete_fine_pair_sum {q d e a u v : ℕ} [NeZero q] [NeZero d] [NeZero e]
    [NeZero (d.lcm e)] [NeZero (q*(d.lcm e))]
    (hql : q.Coprime (d.lcm e)) (ha : a.Coprime (q*(d.lcm e)))
    (huq : u.Coprime q) (hud : u.Coprime d) (hve : v.Coprime e) :
    (∑ p : (ZMod (q*(d.lcm e)))ˣ,
      B33CoarseProjection.fine q d a (p.val.val:ℕ) (u:ℤ)*
        star (B33CoarseProjection.fine q e a (p.val.val:ℕ) (v:ℤ))) =
      commonKernel q (d.gcd e) u v := by
  let l := d.lcm e
  let Pq := (ZMod q)ˣ
  let Pl := (ZMod l)ˣ
  let fq (p : Pq) := if u ≡ v [MOD q] then hit q a p.val.val u else 0
  let fl (p : Pl) :=
    (hit d a p.val.val u-unitMass d u)*star (hit e a p.val.val v-unitMass e v)
  let f (p : Pq×Pl) := fq p.1*fl p.2
  have hd : d ∣ l := Nat.dvd_lcm_left d e
  have he : e ∣ l := Nat.dvd_lcm_right d e
  calc
    _ = ∑ p : Pq×Pl,f p := by
      apply Fintype.sum_equiv (unitCRT hql).toEquiv _ _
      intro p
      have hp := (ZMod.val_coe_unit_coprime p).coprime_dvd_right (dvd_mul_right q l)
      have h := unitCRT_modEq hql p
      have hq' : hit q a (unitCRT hql p).1.val.val u = hit q a p.val.val u := hit_congr h.1
      have hd' : hit d a (unitCRT hql p).2.val.val u = hit d a p.val.val u := hit_congr (h.2.of_dvd hd)
      have he' : hit e a (unitCRT hql p).2.val.val v = hit e a p.val.val v := hit_congr (h.2.of_dvd he)
      rw [fine_pair_factor (hql.coprime_dvd_right hd) (hql.coprime_dvd_right he) hp]
      change _ = f (unitCRT hql p)
      simp only [f,fq,fl,hq',hd',he']
    _ = (∑ p : Pq,fq p)*(∑ p : Pl,fl p) := by
      rw [Fintype.sum_prod_type]
      simp only [f,←mul_sum,←sum_mul]
    _ = _ := by
      have hsum : (∑ p : Pq,fq p) = if u ≡ v [MOD q] then (1:ℂ) else 0 := by
        by_cases h : u ≡ v [MOD q]
        · simpa only [fq,ite_eq_left h] using fixed_hit_sum (ha.coprime_dvd_right (dvd_mul_right q l)) huq
        · simp [fq,h]
      rw [hsum,shared_sum (ha.coprime_dvd_right (dvd_mul_left l q)) hud hve]
      rfl

end
end B33FullZeroFrequency

end

section

namespace B33ZeroVariance

open Finset B33FineZeroFrequency B33FullZeroFrequency
open scoped Classical
noncomputable section

def residueUnit (c u : ℕ) : (ZMod c)ˣ :=
  if hu : u.Coprime c then ZMod.unitOfCoprime u hu else 1

def discrepancy {c : ℕ} (A : Finset ℕ) (x : ℕ → ℂ) (b : (ZMod c)ˣ) : ℂ :=
  ∑ u ∈ A,x u*unitError (residueUnit c u) b

def variance (c : ℕ) [NeZero c] (A : Finset ℕ) (x : ℕ → ℂ) : ℝ :=
  ∑ b : (ZMod c)ˣ,‖discrepancy A x b‖^2

def covariance (c : ℕ) [NeZero c] (A B : Finset ℕ) (x y : ℕ → ℂ) : ℂ :=
  ∑ b : (ZMod c)ˣ,discrepancy A x b*star (discrepancy B y b)

private theorem residueUnit_eq {c u v : ℕ} (hu : u.Coprime c) (hv : v.Coprime c) :
    residueUnit c u=residueUnit c v ↔ u ≡ v [MOD c] := by
  unfold residueUnit
  rw [dite_eq_left hu,dite_eq_left hv,←Units.val_inj]
  exact ZMod.natCast_eq_natCast_iff u v c

private theorem unit_error_inner {c : ℕ} [NeZero c] (s t : (ZMod c)ˣ) :
    (∑ b : (ZMod c)ˣ,unitError s b*star (unitError t b)) =
      (if s=t then 1 else 0)-(c.totient:ℂ)⁻¹ := by
  have hs (b : (ZMod c)ˣ) : star (unitError t b)=unitError t b := by
    unfold unitError
    split_ifs <;> simp
  have hX (b : (ZMod c)ˣ) : unitError s b=(if b=s then 1 else 0)-(c.totient:ℂ)⁻¹ := rfl
  simp_rw [hs,hX,sub_mul,sum_sub_distrib,←mul_sum]
  rw [unitError_sum,mul_zero,sub_zero,sum_eq_single s]
  · simp [unitError]
  · intro b _ hb
    rw [ite_eq_right hb,zero_mul]
  · simp

private theorem nat_error_inner {c u v : ℕ} [NeZero c] (hu : u.Coprime c) (hv : v.Coprime c) :
    (∑ b : (ZMod c)ˣ,unitError (residueUnit c u) b*star (unitError (residueUnit c v) b)) =
      centeredCongruence c u v := by
  rw [unit_error_inner]
  unfold centeredCongruence
  exact congrArg (fun z : ℂ => z-(c.totient:ℂ)⁻¹) (if_congr (residueUnit_eq hu hv) rfl rfl)

theorem covariance_eq {c : ℕ} [NeZero c] (A B : Finset ℕ) (x y : ℕ → ℂ)
    (hA : ∀ u ∈ A,u.Coprime c) (hB : ∀ v ∈ B,v.Coprime c) :
    covariance c A B x y =
      ∑ u ∈ A,∑ v ∈ B,x u*star (y v)*centeredCongruence c u v := by
  unfold covariance discrepancy
  simp_rw [star_sum,star_mul,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  calc
    _ = ∑ b : (ZMod c)ˣ,x u*star (y v)*
      (unitError (residueUnit c u) b*star (unitError (residueUnit c v) b)) := by
      exact sum_congr rfl (fun b _ => by ring)
    _ = _ := by rw [←mul_sum,nat_error_inner (hA u hu) (hB v hv)]

theorem covariance_bound {c : ℕ} [NeZero c] (A B : Finset ℕ) (x y : ℕ → ℂ) :
    ‖covariance c A B x y‖ ≤ Real.sqrt (variance c A x)*Real.sqrt (variance c B y) := by
  unfold covariance variance
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem common_covariance {q s : ℕ} [NeZero q] [NeZero (q*s)]
    (hqs : q.Coprime s) (A B : Finset ℕ) (x y : ℕ → ℂ)
    (hA : ∀ u ∈ A,u.Coprime (q*s)) (hB : ∀ v ∈ B,v.Coprime (q*s)) :
    (∑ u ∈ A,∑ v ∈ B,x u*star (y v)*commonKernel q s u v) =
      covariance (q*s) A B x y-covariance q A B x y/(s.totient:ℂ) := by
  rw [covariance_eq A B x y hA hB,
    covariance_eq A B x y (fun u hu => (hA u hu).coprime_dvd_right (dvd_mul_right q s))
      (fun v hv => (hB v hv).coprime_dvd_right (dvd_mul_right q s))]
  simp_rw [commonKernel_split hqs,mul_sub,←mul_div_assoc,sum_sub_distrib,←sum_div]

end
end B33ZeroVariance

end

section

namespace B33ShiftedUnitDensity

open Finset ArithmeticFunction B33ResidueMultiples B33LatticeCount
open B33CoprimeProgressionCount (span moebius_density)
open scoped Classical ArithmeticFunction.zeta
noncomputable section

def unitCount {m : ℕ} (l h : ℤ) (c : ℕ) (a : ZMod m) : ℕ :=
  ((Ioc l h).filter (fun (u : ℤ) => (u:ZMod m)=a ∧ u.natAbs.Coprime c)).card

private theorem indicator {c : ℕ} (hc : 0<c) (u : ℤ) :
    (∑ d ∈ c.divisors,if (d:ℤ)∣u then (moebius d:ℝ) else 0) =
      if u.natAbs.Coprime c then 1 else 0 := by
  simp only [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact B33CoprimeProgressionCount.moebius_unit_indicator hc _

theorem expansion {m c : ℕ} (hc : 0<c) (l h : ℤ) (a : ZMod m) :
    (unitCount l h c a:ℝ) = ∑ d ∈ c.divisors,(moebius d:ℝ)*(classCount l h d a:ℝ) := by
  let I := (Ioc l h).filter (fun u : ℤ => (u:ZMod m)=a)
  have h₀ : unitCount l h c a = (I.filter (fun u => u.natAbs.Coprime c)).card := by
    unfold unitCount
    apply congrArg Finset.card
    ext u
    simp [I,and_assoc]
  calc
    _ = ∑ u ∈ I,(if u.natAbs.Coprime c then (1:ℝ) else 0) := by
      rw [h₀,card_eq_sum_ones,Nat.cast_sum,sum_filter]
      simp
    _ = ∑ d ∈ c.divisors,∑ u ∈ I,(if (d:ℤ)∣u then (moebius d:ℝ) else 0) := by
      simp_rw [←indicator hc]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      congr 2
      unfold classCount
      congr 1
      ext u
      simp only [I,mem_filter]
      tauto

theorem count_error {m c : ℕ} [NeZero m] (hc : 0<c) (hmc : m.Coprime c)
    (l h : ℤ) (a : ZMod m) :
    |(unitCount l h c a:ℝ)-span l h*(c.totient:ℝ)/((m:ℝ)*c)|≤c.divisors.card := by
  have hmain : (∑ d ∈ c.divisors,(moebius d:ℝ)*(span l h/((d*m:ℕ):ℝ))) =
      span l h*(c.totient:ℝ)/((m:ℝ)*c) := by
    calc
      _ = (span l h/(m:ℝ))*(∑ d ∈ c.divisors,(moebius d:ℝ)/(d:ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun d _ => by push_cast; ring)
      _ = _ := by rw [moebius_density hc]; ring
  rw [expansion hc,←hmain,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ c.divisors,(1:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdm := (hmc.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)).symm
      obtain ⟨r,hr⟩ := classCount_progression hdm l h a
      have h := apCount_bound l h r (d*m) (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (NeZero.pos m))
      rw [hr,←mul_sub,abs_mul]
      exact (mul_le_mul (B33Kernel.moebius_abs_le d) h (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    _ = _ := by simp

end
end B33ShiftedUnitDensity

end

section

namespace B33ShiftedDivisorPairs

open Finset B33ShiftedUnitDensity
open B33CoprimeProgressionCount (span)
open scoped Classical
noncomputable section

def fixedDifferenceCount (l h k : ℤ) (d e c : ℕ) : ℕ :=
  ((Ioc l h).filter (fun u =>
    u-k ∈ Ioc l h ∧ (d:ℤ)∣u ∧ (e:ℤ)∣u-k ∧ u.natAbs.Coprime c)).card

theorem overlap_span (l h k : ℤ) :
    span (max l (l+k)) (min h (h+k))=max (((h:ℝ)-(l:ℝ))-|((k:ℝ))|) 0 := by
  unfold span
  by_cases hk : 0≤k
  · have hkR : (0:ℝ)≤k := by exact_mod_cast hk
    rw [max_eq_right (show l≤l+k by omega),min_eq_left (show h≤h+k by omega),abs_of_nonneg hkR]
    push_cast
    ring_nf
  · have hkR : (k:ℝ)≤0 := by exact_mod_cast le_of_not_ge hk
    rw [max_eq_left (show l+k≤l by omega),min_eq_right (show h+k≤h by omega),abs_of_nonpos hkR]
    push_cast
    ring_nf

private theorem crt_shift {d e : ℕ} {k : ℤ} (hdv : ((d.gcd e:ℕ):ℤ)∣k) :
    ∃ r : ℤ,∀ u : ℤ, (d:ℤ)∣u ∧ (e:ℤ)∣u-k ↔
      (u:ZMod (d.lcm e))=(r:ZMod (d.lcm e)) := by
  obtain ⟨b,hb⟩ := hdv
  let r := (d:ℤ)*(Nat.gcdA d e)*b
  have hx : ((d.gcd e:ℕ):ℤ)=(d:ℤ)*(Nat.gcdA d e)+(e:ℤ)*(Nat.gcdB d e) :=
    Nat.gcd_eq_gcd_ab d e
  have hr : (d:ℤ)∣r := ⟨Nat.gcdA d e*b,by unfold r; ring⟩
  have hr' : (e:ℤ)∣r-k := by
    refine ⟨-(Nat.gcdB d e*b),?_⟩
    unfold r
    rw [hb,hx]
    ring
  refine ⟨r,?_⟩
  intro u
  rw [←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hd : (d:ℤ)∣u ↔ (d:ℤ)∣u-r := ⟨fun hp => dvd_sub hp hr,fun hp => by
    convert dvd_add hp hr using 1
    ring⟩
  have he : (e:ℤ)∣u-k ↔ (e:ℤ)∣u-r := ⟨fun hp => by
    convert dvd_sub hp hr' using 1
    ring,fun hp => by
    convert dvd_add hp hr' using 1
    ring⟩
  rw [hd,he]
  simp only [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.lcm_dvd_iff]

private theorem compatible {d e : ℕ} {u k : ℤ} (hd : (d:ℤ)∣u) (he : (e:ℤ)∣u-k) :
    ((d.gcd e:ℕ):ℤ)∣k := by
  have hD : ((d.gcd e:ℕ):ℤ)∣(d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d e
  have hE : ((d.gcd e:ℕ):ℤ)∣(e:ℤ) := by exact_mod_cast Nat.gcd_dvd_right d e
  convert dvd_sub (hD.trans hd) (hE.trans he) using 1
  ring

theorem fixed_difference_error {d e c : ℕ} (hd : 0<d) (he : 0<e) (hc : 0<c)
    (hD : d.Coprime c) (hE : e.Coprime c) (l h k : ℤ) :
    |(fixedDifferenceCount l h k d e c:ℝ)-
      (if ((d.gcd e:ℕ):ℤ)∣k then
        max (((h:ℝ)-(l:ℝ))-|((k:ℝ))|) 0*(c.totient:ℝ)/((d.lcm e:ℝ)*c) else 0)| ≤ c.divisors.card := by
  by_cases hk : ((d.gcd e:ℕ):ℤ)∣k
  · obtain ⟨r,hr⟩ := crt_shift hk
    let : NeZero (d.lcm e) := ⟨(Nat.lcm_pos hd he).ne'⟩
    have hL : (d.lcm e).Coprime c := ((hD.symm.mul_right hE.symm).coprime_dvd_right
      (Nat.lcm_dvd_mul d e)).symm
    have ht : fixedDifferenceCount l h k d e c =
        unitCount (max l (l+k)) (min h (h+k)) c (r:ZMod (d.lcm e)) := by
      unfold fixedDifferenceCount unitCount
      congr 1
      ext u
      simp only [mem_filter,mem_Ioc,max_lt_iff,le_min_iff,←hr]
      constructor
      · rintro ⟨⟨hl₁,hh₁⟩,⟨hl₂,hh₂⟩,hd,he,hu⟩
        exact ⟨⟨⟨hl₁,by omega⟩,⟨hh₁,by omega⟩⟩,⟨hd,he⟩,hu⟩
      · rintro ⟨⟨⟨hl₁,hl₂⟩,⟨hh₁,hh₂⟩⟩,⟨hd,he⟩,hu⟩
        exact ⟨⟨hl₁,hh₁⟩,⟨by omega,by omega⟩,hd,he,hu⟩
    rw [ht,ite_eq_left hk,←overlap_span]
    exact count_error hc hL _ _ _
  · have hz : fixedDifferenceCount l h k d e c=0 := by
      unfold fixedDifferenceCount
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro u _ hu
      exact hk (compatible hu.2.1 hu.2.2.1)
    rw [hz,ite_eq_right hk]
    norm_num

end
end B33ShiftedDivisorPairs

end

section

namespace B33ShiftedCorrelationCount

open Finset B33ShiftedDivisorPairs
open scoped Classical
noncomputable section

def jointPairs (l h : ℤ) (d e c : ℕ) : Finset (ℤ×ℤ) :=
  ((Ioc l h).product (Ioc l h)).filter (fun uv =>
    (d:ℤ)∣uv.1 ∧ (e:ℤ)∣uv.2 ∧ (c:ℤ)∣uv.1-uv.2 ∧ uv.1.natAbs.Coprime c)

theorem joint_pairs_shift_sum (l h : ℤ) {d e c : ℕ}
    (hd : 0<d) (hc : 0<c) (hcop : c.Coprime (d.gcd e)) :
    (jointPairs l h d e c).card =
      ∑ j ∈ Icc (-((h-l)/((c*d.gcd e:ℕ):ℤ))) ((h-l)/((c*d.gcd e:ℕ):ℤ)),
        fixedDifferenceCount l h (j*((c*d.gcd e:ℕ):ℤ)) d e c := by
  let P := jointPairs l h d e c
  let D : ℤ := ((c*d.gcd e:ℕ):ℤ)
  let K : ℤ := (h-l)/D
  let J := Icc (-K) K
  let f (uv : ℤ×ℤ) := (uv.1-uv.2)/D
  have hD : 0<D := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos hc (Nat.gcd_pos_of_pos_left e hd)
  have hcd (uv : ℤ×ℤ) (huv : uv ∈ P) : D ∣ uv.1-uv.2 := by
    have hh := (mem_filter.mp huv).2
    have hd₀ : ((d.gcd e:ℕ):ℤ)∣(d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d e
    have he₀ : ((d.gcd e:ℕ):ℤ)∣(e:ℤ) := by exact_mod_cast Nat.gcd_dvd_right d e
    have hG := dvd_sub (hd₀.trans hh.1) (he₀.trans hh.2.1)
    have hC' : c∣(uv.1-uv.2).natAbs := by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.2 hh.2.2.1)
    have hG' : d.gcd e∣(uv.1-uv.2).natAbs := by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.2 hG)
    exact Int.natAbs_dvd_natAbs.1 (by
      simpa only [D,Int.natAbs_natCast] using hcop.mul_dvd_of_dvd_of_dvd hC' hG')
  have hsplit (uv : ℤ×ℤ) (huv : uv ∈ P) : f uv*D=uv.1-uv.2 :=
    Int.ediv_mul_cancel (hcd uv huv)
  have hmap (uv : ℤ×ℤ) (huv : uv ∈ P) : f uv ∈ J := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_Ioc.mp hv
    have h₁ : f uv≤K := (Int.le_ediv_iff_mul_le hD).2 (by rw [hsplit uv huv]; omega)
    have h₂ : -(f uv)≤K := (Int.le_ediv_iff_mul_le hD).2 (by
      rw [neg_mul,hsplit uv huv]
      omega)
    exact mem_Icc.mpr ⟨by omega,h₁⟩
  change P.card=∑ j ∈ J,fixedDifferenceCount l h (j*D) d e c
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro j hj
  unfold fixedDifferenceCount
  apply card_bij (fun uv _ => uv.1)
  · intro uv huv
    obtain ⟨hm,hj⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hm).1
    have hw := (mem_filter.mp hm).2
    have hV : uv.2=uv.1-j*D := by
      have h := hsplit uv hm
      rw [hj] at h
      omega
    exact mem_filter.mpr ⟨hu,hV ▸ hv,hw.1,hV ▸ hw.2.1,hw.2.2.2⟩
  · intro uv huv xy hxy h
    obtain ⟨hm,hj₁⟩ := mem_filter.mp huv
    obtain ⟨hn,hj₂⟩ := mem_filter.mp hxy
    have h₁ := hsplit uv hm
    have h₂ := hsplit xy hn
    rw [hj₁] at h₁
    rw [hj₂] at h₂
    exact Prod.ext h (by omega)
  · intro u hu
    obtain ⟨huI,hvI,huD,hvE,huC⟩ := mem_filter.mp hu
    let uv := (u,u-j*D)
    have hDC : (c:ℤ)∣D := by dsimp [D]; exact_mod_cast dvd_mul_right c (d.gcd e)
    have hmem : uv ∈ P := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨huI,hvI⟩,huD,hvE,?_,huC⟩
      change (c:ℤ)∣u-(u-j*D)
      rw [show u-(u-j*D)=j*D by ring]
      exact hDC.trans (dvd_mul_left D j)
    have hf : f uv=j := by
      change (u-(u-j*D))/D=j
      rw [show u-(u-j*D)=j*D by ring,Int.mul_ediv_cancel _ hD.ne']
    exact ⟨uv,mem_filter.mpr ⟨hmem,hf⟩,rfl⟩

end
end B33ShiftedCorrelationCount

end

section

namespace B33ShiftOverlapSum

open Finset

private theorem arithmetic_sum (n : ℕ) :
    (∑ i ∈ Ioc 0 n,(i:ℝ)) = (n:ℝ)*((n:ℝ)+1)/2 := by
  induction n with
  | zero => norm_num [Finset.Ioc_self]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,Nat.cast_succ]
    ring

noncomputable def overlapTotal (H D : ℕ) : ℝ :=
  (H:ℝ)+2*(∑ k ∈ Ioc 0 (H/D),((H:ℝ)-(k:ℝ)*D))

theorem exact_mass (H D : ℕ) (hD : 0<D) :
    overlapTotal H D=(H:ℝ)^2/D+((H % D:ℕ):ℝ)*(1-((H % D:ℕ):ℝ)/D) := by
  have hD₀ : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have hH : (H:ℝ)=(D:ℝ)*((H/D:ℕ):ℝ)+((H % D:ℕ):ℝ) := by
    exact_mod_cast (by simpa only [add_comm] using (Nat.mod_add_div H D).symm :
      H=D*(H/D)+H % D)
  unfold overlapTotal
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,←sum_mul,arithmetic_sum]
  rw [hH]
  field_simp
  ring

theorem mass_error (H D : ℕ) (hD : 0<D) :
    |overlapTotal H D-(H:ℝ)^2/D|≤(H:ℝ) := by
  rw [exact_mass H D hD,add_sub_cancel_left]
  have hD₀ : (0:ℝ)<D := by exact_mod_cast hD
  have hr : (0:ℝ)≤((H % D:ℕ):ℝ) := Nat.cast_nonneg _
  have hfrac : ((H % D:ℕ):ℝ)/D≤1 := (div_le_one hD₀).2 (by exact_mod_cast (Nat.mod_lt H hD).le)
  have hpos : 0≤((H % D:ℕ):ℝ)*(1-((H % D:ℕ):ℝ)/D) := mul_nonneg hr (sub_nonneg.mpr hfrac)
  rw [abs_of_nonneg hpos]
  calc
    _ ≤ ((H % D:ℕ):ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith [div_nonneg hr hD₀.le]) hr
    _ ≤ _ := by simpa using (show ((H % D:ℕ):ℝ)≤(H:ℝ) by exact_mod_cast Nat.mod_le H D)

private theorem signed_sum (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Icc (-(n:ℤ)) (n:ℤ),f j.natAbs) = f 0+2*(∑ k ∈ Ioc 0 n,f k) := by
  classical
  induction n with
  | zero => simp [Finset.Ioc_self]
  | succ n ih =>
    have hset : Icc (-(n.succ:ℤ)) (n.succ:ℤ) =
        insert (-(n.succ:ℤ)) (insert (n.succ:ℤ) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext j
      simp only [mem_Icc,mem_insert,Nat.cast_succ]
      omega
    have h₁ : -(n.succ:ℤ) ∉ insert (n.succ:ℤ) (Icc (-(n:ℤ)) (n:ℤ)) := by
      simp only [mem_insert,mem_Icc,Nat.cast_succ]
      omega
    have h₂ : (n.succ:ℤ) ∉ Icc (-(n:ℤ)) (n:ℤ) := by
      simp only [mem_Icc,Nat.cast_succ]
      omega
    rw [hset,sum_insert h₁,sum_insert h₂,ih,sum_Ioc_succ_top (Nat.zero_le n),Int.natAbs_neg,Int.natAbs_natCast]
    ring

theorem overlap_signed (H D : ℕ) (hD : 0<D) :
    (∑ j ∈ Icc (-((H/D:ℕ):ℤ)) ((H/D:ℕ):ℤ),max ((H:ℝ)-|(((j*(D:ℤ)):ℤ):ℝ)|) 0) =
      overlapTotal H D := by
  let f (k : ℕ) := max ((H:ℝ)-(k:ℝ)*D) 0
  calc
    _ = ∑ j ∈ Icc (-((H/D:ℕ):ℤ)) ((H/D:ℕ):ℤ),f j.natAbs := by
      apply sum_congr rfl
      intro j _
      have hj := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs j)
      simp only [Int.cast_natCast,Int.cast_abs] at hj
      simp only [f,Int.cast_mul,Int.cast_natCast,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ)≤D),←hj]
    _ = f 0+2*(∑ k ∈ Ioc 0 (H/D),f k) := signed_sum _ _
    _ = _ := by
      unfold overlapTotal
      have hz : f 0=(H:ℝ) := by simp [f]
      rw [hz]
      congr 2
      apply sum_congr rfl
      intro k hk
      have hk' : k*D≤H := (Nat.le_div_iff_mul_le hD).1 (mem_Ioc.mp hk).2
      have h : (k:ℝ)*D≤H := by exact_mod_cast hk'
      exact max_eq_left (sub_nonneg.mpr h)

end B33ShiftOverlapSum

end

section

namespace B33ShiftedCorrelationBudget

open Finset B33ShiftedDivisorPairs B33ShiftedCorrelationCount B33ShiftOverlapSum
open scoped Classical
noncomputable section

theorem joint_error (l : ℤ) (H : ℕ) {d e c : ℕ}
    (hd : 0<d) (he : 0<e) (hc : 0<c) (hD : d.Coprime c) (hE : e.Coprime c) :
    |((jointPairs l (l+(H:ℤ)) d e c).card:ℝ)-
      (H:ℝ)^2*(c.totient:ℝ)/((c:ℝ)^2*d*e)| ≤
      ((2*(H/(c*d.gcd e):ℕ)+1:ℕ):ℝ)*(c.divisors.card:ℝ)+
        (H:ℝ)*(c.totient:ℝ)/((d.lcm e:ℝ)*c) := by
  let D := c*d.gcd e
  let K := H/D
  let J := Icc (-(K:ℤ)) (K:ℤ)
  let G := (c.totient:ℝ)/((d.lcm e:ℝ)*c)
  let mass (j : ℤ) := max ((H:ℝ)-|((j*(D:ℤ):ℤ):ℝ)|) 0
  let hit (j : ℤ) := (fixedDifferenceCount l (l+(H:ℤ)) (j*(D:ℤ)) d e c:ℝ)
  have hdg := Nat.gcd_pos_of_pos_left e hd
  have hd₀ : 0<D := Nat.mul_pos hc hdg
  have hcG : c.Coprime (d.gcd e) := hD.symm.coprime_dvd_right (Nat.gcd_dvd_left d e)
  have hSum : ((jointPairs l (l+(H:ℤ)) d e c).card:ℝ)=∑ j ∈ J,hit j := by
    rw [joint_pairs_shift_sum l _ hd hc hcG,add_sub_cancel_left,←Int.natCast_ediv,Nat.cast_sum]
  have hCard : J.card=2*K+1 := by unfold J; rw [Int.card_Icc]; omega
  have hEach (j : ℤ) : |hit j-mass j*G|≤c.divisors.card := by
    have hdj : ((d.gcd e:ℕ):ℤ)∣j*(D:ℤ) := by
      apply dvd_trans _ (dvd_mul_left (D:ℤ) j)
      unfold D
      exact_mod_cast dvd_mul_left (d.gcd e) c
    have h := fixed_difference_error hd he hc hD hE l (l+(H:ℤ)) (j*(D:ℤ))
    rw [ite_eq_left hdj] at h
    push_cast [Int.cast_add,Int.cast_natCast] at h
    simpa only [hit,mass,G,Int.cast_mul,Int.cast_natCast,add_sub_cancel_left,mul_div_assoc] using h
  have hG : 0≤G := by unfold G; positivity
  have hErr : |(∑ j ∈ J,hit j)-overlapTotal H D*G|≤(J.card:ℝ)*(c.divisors.card:ℝ) := by
    have hh : (∑ j ∈ J,mass j)=overlapTotal H D := overlap_signed H D hd₀
    rw [←hh,sum_mul,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ J,(c.divisors.card:ℝ) := sum_le_sum (fun j _ => hEach j)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hMain : ((H:ℝ)^2/(D:ℝ))*G=(H:ℝ)^2*(c.totient:ℝ)/((c:ℝ)^2*d*e) := by
    unfold G
    rw [div_mul_div_comm]
    have hm : ((D:ℝ)*(d.lcm e:ℝ)*c)=(c:ℝ)^2*d*e := calc
      _ = (c:ℝ)^2*((d.gcd e:ℝ)*(d.lcm e:ℝ)) := by unfold D; push_cast; ring
      _ = _ := by
        have hr : ((d.gcd e:ℕ):ℝ)*(d.lcm e:ℝ)=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
        rw [hr]
        ring
    rw [←mul_assoc,hm]
  rw [hSum,←hMain,show (∑ j ∈ J,hit j)-(H:ℝ)^2/(D:ℝ)*G=
    ((∑ j ∈ J,hit j)-overlapTotal H D*G)+(overlapTotal H D-(H:ℝ)^2/(D:ℝ))*G by ring]
  apply (abs_add_le _ _).trans
  have hContinuous : |(overlapTotal H D - (H:ℝ)^2/D)*G|≤(H:ℝ)*G := by
    rw [abs_mul,abs_of_nonneg hG]
    exact mul_le_mul_of_nonneg_right (mass_error H D hd₀) hG
  have hh := add_le_add hErr hContinuous
  rw [hCard] at hh
  simpa only [K,D,G,mul_div_assoc] using hh

end
end B33ShiftedCorrelationBudget

end

section

namespace B33DivisorIndicatorCovariance

open B33ShiftedCorrelationCount B33ShiftedCorrelationBudget
open B33CoprimeProgressionCount (count count_error span)
open scoped Classical
noncomputable section

def covariance (l h : ℤ) (d e c : ℕ) : ℝ :=
  ((jointPairs l h d e c).card:ℝ)-(count l h d c:ℝ)*(count l h e c:ℝ)/(c.totient:ℝ)

set_option maxHeartbeats 900000 in

theorem covariance_error (l : ℤ) (H : ℕ) {d e c : ℕ}
    (hd : 0<d) (he : 0<e) (hc : 0<c) (hD : d.Coprime c) (hE : e.Coprime c) :
    |covariance l (l+(H:ℤ)) d e c|≤
      ((2*(H/(c*d.gcd e):ℕ)+1:ℕ):ℝ)*(c.divisors.card:ℝ)+
        (H:ℝ)*(c.totient:ℝ)/((d.lcm e:ℝ)*c)+
        (H:ℝ)*(c.divisors.card:ℝ)/(c:ℝ)*((d:ℝ)⁻¹+(e:ℝ)⁻¹)+
        ((c.divisors.card:ℝ)^2)/(c.totient:ℝ) := by
  let θ := (c.totient:ℝ)
  let T := (c.divisors.card:ℝ)
  let A := (H:ℝ)*θ/((d:ℝ)*c)
  let B := (H:ℝ)*θ/((e:ℝ)*c)
  let a := (count l (l+(H:ℤ)) d c:ℝ)
  let b := (count l (l+(H:ℤ)) e c:ℝ)
  let C := ((jointPairs l (l+(H:ℤ)) d e c).card:ℝ)
  have hθ : 0<θ := by unfold θ; exact_mod_cast Nat.totient_pos.mpr hc
  have hA : 0≤A := by unfold A θ; positivity
  have hB : 0≤B := by unfold B θ; positivity
  have hT : 0≤T := Nat.cast_nonneg _
  have hspan : span l (l+(H:ℤ)) = H := by
    unfold span
    rw [Int.cast_add,Int.cast_natCast,add_sub_cancel_left,max_eq_left (Nat.cast_nonneg H)]
  have ha : |a-A|≤T := by simpa only [hspan] using count_error l (l+(H:ℤ)) hd hc hD
  have hb : |b-B|≤T := by simpa only [hspan] using count_error l (l+(H:ℤ)) he hc hE
  have hprod : A*B/θ=(H:ℝ)^2*θ/((c:ℝ)^2*d*e) := by
    unfold A B
    have hc' : (c:ℝ)≠0 := by exact_mod_cast hc.ne'
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    have he' : (e:ℝ)≠0 := by exact_mod_cast he.ne'
    field_simp
  have hterm : (T*B+A*T)/θ=(H:ℝ)*T/(c:ℝ)*((d:ℝ)⁻¹+(e:ℝ)⁻¹) := by
    unfold A B
    have hc' : (c:ℝ)≠0 := by exact_mod_cast hc.ne'
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    have he' : (e:ℝ)≠0 := by exact_mod_cast he.ne'
    field_simp <;> ring
  have hm : |a*b/θ-A*B/θ|≤(T*B+A*T)/θ+T^2/θ := by
    rw [←sub_div,abs_div,abs_of_pos hθ,←add_div]
    apply div_le_div_of_nonneg_right _ hθ.le
    rw [show a*b-A*B=(a-A)*B+A*(b-B)+(a-A)*(b-B) by ring,sq]
    have h₁ : |(a-A)*B+A*(b-B)+(a-A)*(b-B)| ≤
        |(a-A)*B|+|A*(b-B)|+|(a-A)*(b-B)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine h₁.trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha hB) (mul_le_mul_of_nonneg_left hb hA))
      (mul_le_mul ha hb (abs_nonneg _) hT)
  have hC := joint_error l H hd he hc hD hE
  change |C-(H:ℝ)^2*θ/((c:ℝ)^2*d*e)|≤_ at hC
  rw [←hprod] at hC
  change |C-a*b/θ|≤_
  rw [show C-a*b/θ=(C-A*B/θ)-(a*b/θ-A*B/θ) by ring]
  apply (abs_sub _ _).trans
  have hh := add_le_add hC hm
  rw [hterm] at hh
  simpa only [add_assoc,T,θ] using hh

end
end B33DivisorIndicatorCovariance

end

section

namespace B33DivisorClassVariance

open Finset B33ZeroVariance B33FullZeroFrequency
open B33ShiftedCorrelationCount (jointPairs)
open scoped Classical
noncomputable section

def cofactorWindow (l H c : ℕ) : Finset ℕ :=
  (Ioc l (l+H)).filter (fun u => u.Coprime c)

def divisorWindow (l H c d : ℕ) : Finset ℕ :=
  (cofactorWindow l H c).filter (fun u => d∣u)

def indicator (d u : ℕ) : ℂ := if d∣u then 1 else 0

theorem discrepancy_indicator {c : ℕ} (l H d : ℕ) (b : (ZMod c)ˣ) :
    discrepancy (cofactorWindow l H c) (indicator d) b =
      discrepancy (divisorWindow l H c d) (fun _ => 1) b := by
  unfold discrepancy divisorWindow indicator
  rw [sum_filter]
  exact sum_congr rfl (fun i _ => by split_ifs <;> simp)

private theorem int_cast_window (l H u : ℕ) :
    (u:ℤ) ∈ Ioc (l:ℤ) (l+(H:ℤ)) ↔ u ∈ Ioc l (l+H) := by
  rw [←Int.natCast_add,mem_Ioc,mem_Ioc]
  omega

private theorem nat_unit_window (l H c d u : ℕ) :
    u ∈ divisorWindow l H c d ↔
      (u:ℤ) ∈ Ioc (l:ℤ) (l+(H:ℤ)) ∧ (d:ℤ) ∣ (u:ℤ) ∧ u.Coprime c := by
  simp only [divisorWindow,cofactorWindow,mem_filter,int_cast_window,Int.natCast_dvd_natCast]
  tauto

private theorem count_agrees (l H c d : ℕ) :
    (divisorWindow l H c d).card=B33CoprimeProgressionCount.count (l:ℤ) (l+(H:ℤ)) d c := by
  unfold B33CoprimeProgressionCount.count
  apply card_bij (fun (u : ℕ) _ => (u:ℤ))
  · intro u hu
    have hp := (nat_unit_window l H c d u).1 hu
    exact mem_filter.mpr ⟨hp.1,hp.2.1,by simpa only [Int.natAbs_natCast] using hp.2.2⟩
  · intro u _ v _ h
    exact Int.ofNat.inj h
  · intro z hz
    obtain ⟨hzI,hzD,hzC⟩ := mem_filter.mp hz
    have hzN : 0≤z := (Int.natCast_nonneg l).trans (mem_Ioc.mp hzI).1.le
    have hEq : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hzN
    refine ⟨z.toNat,(nat_unit_window l H c d _).2 ⟨hEq ▸ hzI,hEq ▸ hzD,?_⟩,hEq⟩
    rw [←hEq,Int.natAbs_natCast] at hzC
    exact hzC

private theorem modEq_dvd {u v c : ℕ} :
    (u ≡ v [MOD c]) ↔ (c:ℤ)∣(u:ℤ)-(v:ℤ) := by
  rw [Nat.modEq_iff_dvd,←dvd_neg]
  ring_nf

private theorem joint_agrees (l H c d e : ℕ) :
    (((divisorWindow l H c d).product (divisorWindow l H c e)).filter (fun uv =>
      uv.1 ≡ uv.2 [MOD c])).card = (jointPairs (l:ℤ) (l+(H:ℤ)) d e c).card := by
  unfold jointPairs
  apply card_bij (fun uv _ => ((uv.1:ℤ),(uv.2:ℤ)))
  · intro uv huv
    obtain ⟨hI,hm⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hI
    have hu := (nat_unit_window l H c d _).1 hu
    have hv := (nat_unit_window l H c e _).1 hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu.1,hv.1⟩,hu.2.1,hv.2.1,
      modEq_dvd.1 hm,by simpa only [Int.natAbs_natCast] using hu.2.2⟩
  · intro uv _ xy _ hh
    exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst hh)) (Int.ofNat.inj (congrArg Prod.snd hh))
  · rintro ⟨u,v⟩ huv
    obtain ⟨hm,hd,he,hc,hunit⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    have hu₀ : 0≤u := (Int.natCast_nonneg l).trans (mem_Ioc.mp hu).1.le
    have hv₀ : 0≤v := (Int.natCast_nonneg l).trans (mem_Ioc.mp hv).1.le
    have hu' : (u.toNat:ℤ)=u := Int.toNat_of_nonneg hu₀
    have hv' : (v.toNat:ℤ)=v := Int.toNat_of_nonneg hv₀
    have hmod : u.toNat ≡ v.toNat [MOD c] := modEq_dvd.2 (by rwa [hu',hv'])
    have hUC : u.toNat.Coprime c := by rwa [←hu',Int.natAbs_natCast] at hunit
    have hVC : v.toNat.Coprime c := hmod.gcd_eq.symm.trans hUC
    have hU := (nat_unit_window l H c d u.toNat).2 ⟨hu' ▸ hu,hu' ▸ hd,hUC⟩
    have hV := (nat_unit_window l H c e v.toNat).2 ⟨hv' ▸ hv,hv' ▸ he,hVC⟩
    exact ⟨(u.toNat,v.toNat),mem_filter.mpr ⟨mem_product.mpr ⟨hU,hV⟩,hmod⟩,Prod.ext hu' hv'⟩

theorem indicator_covariance {c : ℕ} [NeZero c] (l H d e : ℕ) :
    B33ZeroVariance.covariance c (cofactorWindow l H c) (cofactorWindow l H c) (indicator d) (indicator e) =
      (B33DivisorIndicatorCovariance.covariance (l:ℤ) (l+(H:ℤ)) d e c:ℂ) := by
  let A := divisorWindow l H c d
  let B := divisorWindow l H c e
  let M := (A.product B).filter (fun uv => uv.1 ≡ uv.2 [MOD c])
  have hA (u : ℕ) (hu : u ∈ A) : u.Coprime c := ((nat_unit_window l H c d u).1 hu).2.2
  have hB (v : ℕ) (hv : v ∈ B) : v.Coprime c := ((nat_unit_window l H c e v).1 hv).2.2
  calc
    _ = B33ZeroVariance.covariance c A B (fun _ => 1) (fun _ => 1) := by
      unfold B33ZeroVariance.covariance
      simp_rw [discrepancy_indicator]
      rfl
    _ = (M.card:ℂ)-((A.card:ℂ)*(B.card:ℂ))/(c.totient:ℂ) := by
      rw [covariance_eq _ _ _ _ hA hB]
      simp only [star_one,mul_one,one_mul,centeredCongruence,sum_sub_distrib]
      have hJ : (∑ u ∈ A,∑ v ∈ B,if u ≡ v [MOD c] then (1:ℂ) else 0)=(M.card:ℂ) := by
        rw [←Finset.sum_product A B (fun uv : ℕ×ℕ => if uv.1 ≡ uv.2 [MOD c] then (1:ℂ) else 0)]
        simp only [M,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
        rfl
      rw [hJ,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
      ring
    _ = _ := by
      rw [show M.card=(jointPairs (l:ℤ) (l+(H:ℤ)) d e c).card from joint_agrees l H c d e,
        show A.card=_ from count_agrees l H c d,show B.card=_ from count_agrees l H c e]
      unfold B33DivisorIndicatorCovariance.covariance
      push_cast <;> rfl

theorem divisorWindow_empty {l H c d : ℕ} (hn : ¬d.Coprime c) :
    divisorWindow l H c d=∅ := by
  apply filter_eq_empty_iff.mpr
  intro u hu hd
  exact hn ((mem_filter.mp hu).2.coprime_dvd_left hd)

end
end B33DivisorClassVariance

end

section

namespace B33ShortDivisorCoefficients

open Finset ArithmeticFunction
open B33MovingBoundaryMass (tau)
open B33DivisorClassVariance (indicator)
open scoped Classical ArithmeticFunction.zeta
noncomputable section

def tag (g U t : ℕ) : ℝ :=
  (∑ b ∈ g.divisors,if t.Coprime g ∧ b*t≤U then (moebius b:ℝ)*(moebius t:ℝ) else 0)/tau g

theorem abs_tag_le_one {g : ℕ} (hg : 0<g) (U t : ℕ) : |tag g U t|≤1 := by
  have hτ : 0<tau g := by
    unfold tau
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hg.ne'⟩⟩ : 0<g.divisors.card)
  unfold tag
  rw [abs_div,abs_of_pos hτ]
  apply (div_le_iff₀ hτ).2
  rw [one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ g.divisors,(1:ℝ) := by
      apply sum_le_sum
      intro b _
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (B33Kernel.moebius_abs_le b) (B33Kernel.moebius_abs_le t)
          (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      · norm_num
    _ = _ := by simp [tau]

theorem trunc_eq_tags {g u : ℕ} (hg : 0<g) (hu : 0<u) (U : ℕ) :
    B33TrueShift.trunc U ((g*u:ℕ):ℤ)/tau g =
      ∑ t ∈ Ioc 0 U,tag g U t*(if t∣u then (1:ℝ) else 0) := by
  have hInner (b : ℕ) (hb : b ∈ g.divisors) :
      (∑ t ∈ u.divisors,if t.Coprime g ∧ b*t≤U then (moebius t:ℝ) else 0) =
        ∑ t ∈ (Ioc 0 U).filter (fun t => t∣u),if t.Coprime g ∧ b*t≤U then (moebius t:ℝ) else 0 := by
    symm
    apply sum_subset
    · intro t ht
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hu.ne'⟩
    · intro t ht ht'
      have hb₀ := Nat.pos_of_mem_divisors hb
      have hn : ¬(t.Coprime g ∧ b*t≤U) := fun hh => ht'
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors ht,
          (Nat.le_mul_of_pos_left _ hb₀).trans hh.2⟩,Nat.dvd_of_mem_divisors ht⟩)
      exact ite_eq_right hn
  rw [B33ShortFactorSplit.trunc_mul hg hu]
  rw [sum_congr rfl (fun b hb => congrArg ((moebius b:ℝ)*·) (hInner b hb))]
  simp_rw [mul_sum]
  rw [sum_comm,sum_div]
  unfold tag
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : t∣u
  · simp only [ite_eq_left ht,mul_one]
    apply congrArg (fun z : ℝ => z/tau g)
    apply sum_congr rfl
    intro b _
    split_ifs <;> simp
  · rw [ite_eq_right ht,ite_eq_right ht,mul_zero]

def labels (U r : ℕ) : Finset (ℕ×ℕ) := Ioc 0 U ×ˢ r.divisors

def coefficient (g U : ℕ) (i : ℕ×ℕ) : ℂ := (tag g U i.1:ℂ)*(moebius i.2:ℂ)

def shortCoefficient (g U r u : ℕ) : ℂ :=
  if u.Coprime r then (B33TrueShift.trunc U ((g*u:ℕ):ℤ)/tau g:ℝ) else 0

theorem norm_coefficient {g : ℕ} (hg : 0<g) (U : ℕ) (i : ℕ×ℕ) :
    ‖coefficient g U i‖≤1 := by
  unfold coefficient
  rw [norm_mul,←Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul (abs_tag_le_one hg U i.1) (B33Kernel.moebius_abs_le i.2) (abs_nonneg _)
    zero_le_one).trans_eq (by norm_num)

theorem shortCoefficient_eq {g r u : ℕ} (hg : 0<g) (hr : 0<r) (hu : 0<u) (U : ℕ) :
    shortCoefficient g U r u =
      ∑ i ∈ labels U r,coefficient g U i*indicator (i.1.lcm i.2) u := by
  have hU : shortCoefficient g U r u =
      ((B33TrueShift.trunc U ((g*u:ℕ):ℤ)/tau g:ℝ):ℂ)*(if u.Coprime r then (1:ℂ) else 0) := by
    unfold shortCoefficient
    split_ifs <;> simp
  have hr' : (if u.Coprime r then (1:ℂ) else 0) =
      ∑ s ∈ r.divisors,if s∣u then (moebius s:ℂ) else 0 := by
    exact_mod_cast (B33CoprimeProgressionCount.moebius_unit_indicator hr u).symm
  rw [hU,hr',trunc_eq_tags hg hu]
  push_cast
  rw [sum_mul_sum]
  unfold labels
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  unfold coefficient indicator
  simp only [Nat.lcm_dvd_iff]
  by_cases ht : t∣u <;> by_cases hs : s∣u <;> simp [ht,hs]

end
end B33ShortDivisorCoefficients

end

section

namespace B33DivisorVarianceBudget

open Finset B33DivisorClassVariance B33ZeroVariance B33DivisorHarmonicBudget
open B33DivisorMoment (real_harmonic_eq_sum real_harmonic_nonneg)
open scoped Classical
noncomputable section

def pairBudget (H c t v : ℕ) : ℝ :=
  (1+2*(H:ℝ)/c)*(c.divisors.card:ℝ)+(H:ℝ)*((t.lcm v:ℕ):ℝ)⁻¹+
    (H:ℝ)*(c.divisors.card:ℝ)/c*((t:ℝ)⁻¹+(v:ℝ)⁻¹)+
    (c.divisors.card:ℝ)^2/(c.totient:ℝ)

theorem indicator_bound {c : ℕ} [NeZero c] {t v d e : ℕ}
    (l H : ℕ) (ht : 0<t) (hv : 0<v) (htd : t∣d) (hve : v∣e) (hd : 0<d) (he : 0<e) :
    ‖B33ZeroVariance.covariance c (cofactorWindow l H c) (cofactorWindow l H c) (indicator d) (indicator e)‖ ≤
      pairBudget H c t v := by
  by_cases hD : d.Coprime c
  swap
  · unfold B33ZeroVariance.covariance
    simp_rw [discrepancy_indicator]
    simp [divisorWindow_empty hD,discrepancy]
    unfold pairBudget
    positivity
  by_cases hE : e.Coprime c
  swap
  · unfold B33ZeroVariance.covariance
    simp_rw [discrepancy_indicator]
    simp [divisorWindow_empty hE,discrepancy]
    unfold pairBudget
    positivity
  rw [indicator_covariance,Complex.norm_real,Real.norm_eq_abs]
  apply (B33DivisorIndicatorCovariance.covariance_error (l:ℤ) H hd he (NeZero.pos c) hD hE).trans
  have hc : (0:ℝ)<c := by exact_mod_cast NeZero.pos c
  have hg : (1:ℝ)≤d.gcd e := by exact_mod_cast Nat.gcd_pos_of_pos_left e hd
  have hcd : (c:ℝ)≤(c:ℝ)*d.gcd e := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg hc.le
  have hH : ((H/(c*d.gcd e):ℕ):ℝ)≤(H:ℝ)/c := calc
    _ ≤ (H:ℝ)/((c*d.gcd e:ℕ):ℝ) := Nat.cast_div_le
    _ ≤ _ := by rw [Nat.cast_mul]; exact div_le_div_of_nonneg_left (by positivity) hc hcd
  have hfirst : ((2*(H/(c*d.gcd e):ℕ)+1:ℕ):ℝ)≤1+2*(H:ℝ)/c := by
    push_cast
    rw [mul_div_assoc]
    linarith only [hH]
  have hφ : (c.totient:ℝ)/c≤1 := (div_le_one hc).2 (by exact_mod_cast Nat.totient_le c)
  have hL : t.lcm v∣d.lcm e := Nat.lcm_dvd (htd.trans (Nat.dvd_lcm_left d e)) (hve.trans (Nat.dvd_lcm_right d e))
  have hL₀ : (0:ℝ)<t.lcm v := by exact_mod_cast Nat.lcm_pos ht hv
  have hLe : (t.lcm v:ℝ)≤d.lcm e := by exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos hd he) hL
  have hsecond : (H:ℝ)*(c.totient:ℝ)/((d.lcm e:ℝ)*c)≤(H:ℝ)*(t.lcm v:ℝ)⁻¹ := calc
    _ = ((H:ℝ)*(d.lcm e:ℝ)⁻¹)*((c.totient:ℝ)/c) := by ring
    _ ≤ ((H:ℝ)*(d.lcm e:ℝ)⁻¹)*1 := mul_le_mul_of_nonneg_left hφ (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hL₀ hLe) (by positivity)
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hvR : (0:ℝ)<v := by exact_mod_cast hv
  have hdt : (t:ℝ)≤d := by exact_mod_cast Nat.le_of_dvd hd htd
  have hev : (v:ℝ)≤e := by exact_mod_cast Nat.le_of_dvd he hve
  unfold pairBudget
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfirst (by positivity)) hsecond)
    (mul_le_mul_of_nonneg_left (add_le_add (inv_anti₀ htR hdt) (inv_anti₀ hvR hev)) (by positivity))) le_rfl

def combination {ι : Type*} (S : Finset ι) (w : ι → ℂ) (d : ι → ℕ) (u : ℕ) : ℂ :=
  ∑ i ∈ S,w i*indicator (d i) u

private theorem variance_norm {c : ℕ} [NeZero c] (A : Finset ℕ) (x : ℕ → ℂ) :
    variance c A x=‖B33ZeroVariance.covariance c A A x x‖ := by
  have h : (variance c A x:ℂ)=B33ZeroVariance.covariance c A A x x := by
    unfold variance B33ZeroVariance.covariance
    push_cast
    exact sum_congr rfl (fun a _ => (Complex.mul_conj' (discrepancy A x a)).symm)
  rw [←h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold variance
  positivity

private theorem discrepancy_combination {ι : Type*} {c : ℕ} (S : Finset ι) (w : ι → ℂ) (d : ι → ℕ)
    (A : Finset ℕ) (a : (ZMod c)ˣ) :
    discrepancy A (combination S w d) a=∑ i ∈ S,w i*discrepancy A (indicator (d i)) a := by
  unfold discrepancy combination
  simp_rw [sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem combination_variance {ι : Type*} {c : ℕ} [NeZero c] (l H : ℕ)
    (S : Finset ι) (w : ι → ℂ) (t d : ι → ℕ)
    (hw : ∀ i ∈ S,‖w i‖≤1) (ht : ∀ i ∈ S,0<t i)
    (hd : ∀ i ∈ S,0<d i) (hm : ∀ i ∈ S,t i∣d i) :
    variance c (cofactorWindow l H c) (combination S w d)≤
      ∑ i ∈ S,∑ j ∈ S,pairBudget H c (t i) (t j) := by
  let A := cofactorWindow l H c
  have h : B33ZeroVariance.covariance c A A (combination S w d) (combination S w d) =
      ∑ i ∈ S,∑ j ∈ S,w i*star (w j)*
        B33ZeroVariance.covariance c A A (indicator (d i)) (indicator (d j)) := by
    unfold B33ZeroVariance.covariance
    simp_rw [discrepancy_combination,star_sum,star_mul,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl (fun a _ => by ring)
  rw [variance_norm,h]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [norm_mul,norm_mul,norm_star]
  have hcoeff : ‖w i‖*‖w j‖≤1 := (mul_le_mul (hw i hi) (hw j hj) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  exact (mul_le_mul hcoeff (indicator_bound l H (ht i hi) (ht j hj) (hm i hi) (hm j hj) (hd i hi) (hd j hj))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end B33DivisorVarianceBudget

end

section

namespace B33ShortMobiusVariance

open Finset B33DivisorClassVariance B33ShortDivisorCoefficients B33ZeroVariance
open B33DivisorVarianceBudget B33DivisorHarmonicBudget
open B33DivisorMoment (real_harmonic_eq_sum real_harmonic_nonneg)
open scoped Classical
noncomputable section

def shortVariance (l H c g U r : ℕ) : ℝ :=
  if hc : 0<c then
    letI : NeZero c := ⟨hc.ne'⟩
    variance c (cofactorWindow l H c) (shortCoefficient g U r)
  else 0

private theorem sum_labels (U r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ labels U r,f i.1)=(r.divisors.card:ℝ)*∑ t ∈ Ioc 0 U,f t := by
  rw [labels,Finset.sum_product]
  simp only [sum_const,nsmul_eq_mul,mul_sum]

private theorem variance_budget {c g r : ℕ} (hc : 0<c) (hg : 0<g) (hr : 0<r)
    (l H U : ℕ) :
    shortVariance l H c g U r≤
      (r.divisors.card:ℝ)^2*∑ t ∈ Ioc 0 U,∑ v ∈ Ioc 0 U,pairBudget H c t v := by
  letI : NeZero c := ⟨hc.ne'⟩
  unfold shortVariance
  rw [dite_eq_left hc]
  have hcongr :
      variance c (cofactorWindow l H c) (shortCoefficient g U r) =
      variance c (cofactorWindow l H c)
        (combination (labels U r) (coefficient g U) (fun i => i.1.lcm i.2)) := by
    unfold variance
    apply sum_congr rfl
    intro a _
    congr 2
    unfold discrepancy
    apply sum_congr rfl
    intro u hu
    have hpos : 0<u := Nat.zero_le l |>.trans_lt (mem_Ioc.mp (mem_filter.mp hu).1).1
    rw [shortCoefficient_eq hg hr hpos]
    rfl
  rw [hcongr]
  have ht (i : ℕ×ℕ) (hi : i ∈ labels U r) : 0 < i.1 :=
    (mem_Ioc.mp (mem_product.mp hi).1).1
  have hd (i : ℕ×ℕ) (hi : i ∈ labels U r) : 0 < i.1.lcm i.2 :=
    Nat.lcm_pos (ht i hi) (Nat.pos_of_mem_divisors (mem_product.mp hi).2)
  apply (combination_variance l H (labels U r) (coefficient g U) Prod.fst
    (fun i => i.1.lcm i.2) (fun i _ => norm_coefficient hg U i) ht hd
    (fun i _ => Nat.dvd_lcm_left i.1 i.2)).trans
  apply le_of_eq
  simp_rw [sum_labels,←mul_sum]
  rw [sum_labels U r (fun t => ∑ v ∈ Ioc 0 U,pairBudget H c t v)]
  ring

private theorem sum_pair_budget (H c U : ℕ) :
    (∑ t ∈ Ioc 0 U,∑ v ∈ Ioc 0 U,pairBudget H c t v)≤
      (U:ℝ)^2*((1+2*(H:ℝ)/c)*(c.divisors.card:ℝ)+(c.divisors.card:ℝ)^2/(c.totient:ℝ))+
      (H:ℝ)*(harmonic U:ℝ)^3+
      2*(H:ℝ)*U*(harmonic U:ℝ)*((c.divisors.card:ℝ)*(c:ℝ)⁻¹) := by
  unfold pairBudget
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
    ← real_harmonic_eq_sum,div_eq_mul_inv]
  have h := mul_le_mul_of_nonneg_left (reciprocal_lcm U) (Nat.cast_nonneg (α := ℝ) H)
  nlinarith only [h]

theorem variance_sum {g r : ℕ} (hg : 0<g) (hr : 0<r) (l H U C : ℕ) :
    (∑ c ∈ Ioc 0 C,shortVariance l H c g U r)≤
      (r.divisors.card:ℝ)^2*
        ((U:ℝ)^2*((C:ℝ)*(harmonic C:ℝ)+2*H*(harmonic C:ℝ)^2+(harmonic C:ℝ)^16)+
          (H:ℝ)*C*(harmonic U:ℝ)^3+2*(H:ℝ)*U*(harmonic U:ℝ)*(harmonic C:ℝ)^2) := by
  let b (c : ℕ) : ℝ :=
    (U:ℝ)^2*((1+2*(H:ℝ)/c)*(c.divisors.card:ℝ)+(c.divisors.card:ℝ)^2/(c.totient:ℝ))+
      (H:ℝ)*(harmonic U:ℝ)^3+2*(H:ℝ)*U*(harmonic U:ℝ)*((c.divisors.card:ℝ)*(c:ℝ)⁻¹)
  calc
    _ ≤ ∑ c ∈ Ioc 0 C,(r.divisors.card:ℝ)^2*b c := by
      apply sum_le_sum
      intro c hc
      exact (variance_budget (mem_Ioc.mp hc).1 hg hr l H U).trans
        (mul_le_mul_of_nonneg_left (sum_pair_budget H c U) (sq_nonneg _))
    _ = (r.divisors.card:ℝ)^2 *
        ((U:ℝ)^2*((∑ c ∈ Ioc 0 C,(c.divisors.card:ℝ))+
          (2*(H:ℝ))*(∑ c ∈ Ioc 0 C,(c.divisors.card:ℝ)*(c:ℝ)⁻¹)+
          (∑ c ∈ Ioc 0 C,(c.divisors.card:ℝ)^2/(c.totient:ℝ)))+
          (H:ℝ)*C*(harmonic U:ℝ)^3+
          2*(H:ℝ)*U*(harmonic U:ℝ)*(∑ c ∈ Ioc 0 C,(c.divisors.card:ℝ)*(c:ℝ)⁻¹)) := by
      rw [←mul_sum]
      have hcore (c : ℕ) : (1+2*(H:ℝ)/c)*(c.divisors.card:ℝ)=
          (c.divisors.card:ℝ)+2*(H:ℝ)*((c.divisors.card:ℝ)*(c:ℝ)⁻¹) := by
        simp only [div_eq_mul_inv]
        ring
      simp only [b,hcore,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      ring
    _ ≤ _ := by
      gcongr
      · exact divisor_mass C
      · exact divisor_harmonic C
      · exact totient_harmonic C
      · exact mul_nonneg (by positivity) (real_harmonic_nonneg U)
      · exact divisor_harmonic C

end
end B33ShortMobiusVariance

end

section

namespace B33SharedZeroProjection

open Finset B33FineZeroFrequency B33FullZeroFrequency B33ZeroVariance
open scoped Classical
noncomputable section

private def rowKernel {q s : ℕ} (u : ℕ) (a : (ZMod q)ˣ × (ZMod s)ˣ) : ℂ :=
  (if a.1=residueUnit q u then 1 else 0)*unitError (residueUnit s u) a.2

private def row {q s : ℕ} (A : Finset ℕ) (x : ℕ → ℂ)
    (a : (ZMod q)ˣ × (ZMod s)ˣ) : ℂ :=
  ∑ u ∈ A,x u*rowKernel u a

private theorem kernel_inner {q s u v : ℕ} [NeZero q] [NeZero s]
    (hu : u.Coprime (q*s)) (hv : v.Coprime (q*s)) :
    (∑ a : (ZMod q)ˣ × (ZMod s)ˣ,rowKernel u a*star (rowKernel v a)) =
      commonKernel q s u v := by
  have huq := hu.coprime_dvd_right (dvd_mul_right q s)
  have hvq := hv.coprime_dvd_right (dvd_mul_right q s)
  have hus := hu.coprime_dvd_right (dvd_mul_left s q)
  have hvs := hv.coprime_dvd_right (dvd_mul_left s q)
  have hq : residueUnit q u=residueUnit q v ↔ u ≡ v [MOD q] := by
    unfold residueUnit
    rw [dite_eq_left huq,dite_eq_left hvq,←Units.val_inj]
    exact ZMod.natCast_eq_natCast_iff u v q
  have hs : (∑ b : (ZMod s)ˣ,unitError (residueUnit s u) b*star (unitError (residueUnit s v) b)) =
      centeredCongruence s u v := by
    simpa only [covariance,discrepancy,sum_singleton,star_one,one_mul] using
      (covariance_eq {u} {v} (fun _ => 1) (fun _ => 1) (c:=s)
        (fun _ hk => (mem_singleton.mp hk).symm ▸ hus)
        (fun _ hk => (mem_singleton.mp hk).symm ▸ hvs))
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single (residueUnit q u)]
  · unfold commonKernel
    rw [←hs]
    by_cases h : residueUnit q u=residueUnit q v
    · simp [rowKernel,h,hq.1 h]
    · simp [rowKernel,h,hq.not.1 h]
  · intro a _ ha
    simp [rowKernel,ha]
  · simp

private theorem row_inner {q s : ℕ} [NeZero q] [NeZero s] (A B : Finset ℕ) (x y : ℕ → ℂ)
    (hA : ∀ u ∈ A,u.Coprime (q*s)) (hB : ∀ v ∈ B,v.Coprime (q*s)) :
    (∑ a : (ZMod q)ˣ × (ZMod s)ˣ,row A x a*star (row B y a)) =
      ∑ u ∈ A,∑ v ∈ B,x u*star (y v)*commonKernel q s u v := by
  unfold row
  simp_rw [star_sum,star_mul,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  calc
    _ = ∑ a : (ZMod q)ˣ × (ZMod s)ˣ,x u*star (y v)*(rowKernel u a*star (rowKernel v a)) :=
      sum_congr rfl (fun a _ => by ring)
    _ = _ := by rw [←mul_sum,kernel_inner (hA u hu) (hB v hv)]

private theorem variance_cast {c : ℕ} [NeZero c] (A : Finset ℕ) (x : ℕ → ℂ) :
    (variance c A x:ℂ)=covariance c A A x x := by
  unfold variance covariance
  push_cast
  exact sum_congr rfl (fun a _ => (Complex.mul_conj' (discrepancy A x a)).symm)

private theorem row_mass {q s : ℕ} [NeZero q] [NeZero s] [NeZero (q*s)]
    (hqs : q.Coprime s) (A : Finset ℕ) (x : ℕ → ℂ) (hA : ∀ u ∈ A,u.Coprime (q*s)) :
    (∑ a : (ZMod q)ˣ × (ZMod s)ˣ,‖row A x a‖^2)≤variance (q*s) A x := by
  have hc :
      ((∑ a : (ZMod q)ˣ × (ZMod s)ˣ,‖row A x a‖^2:ℝ):ℂ) =
        covariance (q*s) A A x x-covariance q A A x x/(s.totient:ℂ) := by
    push_cast
    rw [←common_covariance hqs A A x x hA hA,←row_inner A A x x hA hA]
    exact sum_congr rfl (fun a _ => (Complex.mul_conj' (row A x a)).symm)
  rw [←variance_cast,←variance_cast,←Complex.ofReal_natCast,←Complex.ofReal_div,
    ←Complex.ofReal_sub] at hc
  have h := Complex.ofReal_injective hc
  rw [h]
  apply sub_le_self
  unfold variance
  positivity

theorem centered_slab_pair {q s : ℕ} [NeZero q] [NeZero s] [NeZero (q*s)]
    (hqs : q.Coprime s) (A B : Finset ℕ) (x y : ℕ → ℂ)
    (hA : ∀ u ∈ A,u.Coprime (q*s)) (hB : ∀ v ∈ B,v.Coprime (q*s)) :
    ‖∑ u ∈ A,∑ v ∈ B,x u*star (y v)*commonKernel q s u v‖ ≤
      Real.sqrt (variance (q*s) A x)*Real.sqrt (variance (q*s) B y) := by
  rw [←row_inner A B x y hA hB]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_star]
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (row_mass hqs A x hA))
    (Real.sqrt_le_sqrt (row_mass hqs B y hB)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end
end B33SharedZeroProjection

end

section

namespace B33ShortZeroSlab

open Finset B33DivisorClassVariance B33ShortDivisorCoefficients B33ShortMobiusVariance
open B33FullZeroFrequency B33SharedZeroProjection
open scoped Classical
noncomputable section

def normalizedTrunc (g U u : ℕ) : ℂ :=
  (B33TrueShift.trunc U ((g*u:ℕ):ℤ)/B33MovingBoundaryMass.tau g:ℝ)

def pair (l H g U q s t v : ℕ) : ℂ :=
  ∑ u ∈ cofactorWindow l H (q*(s*t)),∑ w ∈ cofactorWindow l H (q*(s*v)),
    normalizedTrunc g U u*star (normalizedTrunc g U w)*commonKernel q s u w

private theorem window_filter (l H q s t : ℕ) :
    cofactorWindow l H (q*(s*t))=(cofactorWindow l H (q*s)).filter (fun u => u.Coprime t) := by
  ext u
  simp only [cofactorWindow,mem_filter]
  rw [←Nat.mul_assoc,Nat.coprime_mul_iff_right,and_assoc]

theorem norm_pair_le {q s : ℕ} (hq : 0<q) (hs : 0<s) (hcop : q.Coprime s)
    (l H g U t v : ℕ) :
    ‖pair l H g U q s t v‖≤
      (shortVariance l H (q*s) g U t+shortVariance l H (q*s) g U v)/2 := by
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero s := ⟨hs.ne'⟩
  letI : NeZero (q*s) := ⟨(Nat.mul_pos hq hs).ne'⟩
  let I := cofactorWindow l H (q*s)
  have hI (u : ℕ) (hu : u ∈ I) : u.Coprime (q*s) := (mem_filter.mp hu).2
  have heq : pair l H g U q s t v =
      ∑ u ∈ I,∑ w ∈ I,shortCoefficient g U t u*star (shortCoefficient g U v w)*commonKernel q s u w := by
    simp only [pair,window_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases hu : u.Coprime t
    · rw [ite_eq_left hu]
      apply sum_congr rfl
      intro w _
      by_cases hw : w.Coprime v
      · rw [if_pos hw,shortCoefficient,if_pos hu,shortCoefficient,if_pos hw]
        rfl
      · rw [if_neg hw,shortCoefficient,if_pos hu,shortCoefficient,if_neg hw,star_zero,mul_zero,zero_mul]
    · simp [shortCoefficient,hu]
  rw [heq]
  apply (centered_slab_pair hcop I I _ _ hI hI).trans
  simp only [shortVariance,dite_eq_left (Nat.mul_pos hq hs)]
  have hn (r : ℕ) : 0≤B33ZeroVariance.variance (q*s) I (shortCoefficient g U r) := by
    unfold B33ZeroVariance.variance
    positivity
  have ht := Real.sq_sqrt (hn t)
  have hv := Real.sq_sqrt (hn v)
  change _ ≤ (B33ZeroVariance.variance (q*s) I (shortCoefficient g U t)+
    B33ZeroVariance.variance (q*s) I (shortCoefficient g U v))/2
  nlinarith only [ht,hv,sq_nonneg (Real.sqrt (B33ZeroVariance.variance (q*s) I (shortCoefficient g U t))-
    Real.sqrt (B33ZeroVariance.variance (q*s) I (shortCoefficient g U v)))]

private theorem shortVariance_nonneg (l H c g U r : ℕ) :
    0 ≤ shortVariance l H c g U r := by
  unfold shortVariance
  split_ifs
  · unfold B33ZeroVariance.variance
    positivity
  · rfl

private theorem modulus_injOn (Q S : Finset ℕ) (V : ℕ)
    (hQ : ∀ q ∈ Q,q.Prime ∧ V<q) (hS : ∀ s ∈ S,0<s ∧ s≤V) :
    Set.InjOn (fun a : ℕ×ℕ => a.1*a.2) ↑(Q ×ˢ S) := by
  intro a ha b hb hab
  have pa := hQ a.1 (mem_product.mp (Finset.mem_coe.mp ha)).1
  have pb := hQ b.1 (mem_product.mp (Finset.mem_coe.mp hb)).1
  have sb := hS b.2 (mem_product.mp (Finset.mem_coe.mp hb)).2
  change a.1*a.2=b.1*b.2 at hab
  have had : a.1∣b.1*b.2 := hab ▸ dvd_mul_right a.1 a.2
  have hd : a.1∣b.1 := (pa.1.dvd_mul.mp had).resolve_right (fun hd =>
    (not_le_of_gt (sb.2.trans_lt pa.2)) (Nat.le_of_dvd sb.1 hd))
  have heq := (Nat.dvd_prime_two_le pb.1 pa.1.two_le).1 hd
  exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left pa.1.pos (by simpa only [←heq] using hab))

private theorem modulus_variance_sum (Q S : Finset ℕ) (V C l H g U r : ℕ)
    (hQ : ∀ q ∈ Q,q.Prime ∧ V<q) (hS : ∀ s ∈ S,0<s ∧ s≤V)
    (hC : ∀ q ∈ Q,∀ s ∈ S,q*s≤C) :
    (∑ q ∈ Q,∑ s ∈ S,shortVariance l H (q*s) g U r) ≤
      ∑ c ∈ Ioc 0 C,shortVariance l H c g U r := by
  let f (a : ℕ×ℕ) := a.1*a.2
  rw [←Finset.sum_product' (f := fun q s => shortVariance l H (q*s) g U r)]
  change (∑ a ∈ Q ×ˢ S,shortVariance l H (f a) g U r)≤_
  rw [←sum_image (f := fun c => shortVariance l H c g U r) (modulus_injOn Q S V hQ hS)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro c hc
    obtain ⟨a,ha,hab⟩ := mem_image.mp hc
    have ha' := mem_product.mp ha
    rw [←hab]
    exact mem_Ioc.mpr ⟨Nat.mul_pos (hQ _ ha'.1).1.pos (hS _ ha'.2).1,hC _ ha'.1 _ ha'.2⟩
  · intro c _ _
    exact shortVariance_nonneg l H c g U r

theorem absolute_box_bound (Q S T : Finset ℕ) (V C l H g U : ℕ)
    (hQ : ∀ q ∈ Q,q.Prime ∧ V<q) (hS : ∀ s ∈ S,0<s ∧ s≤V)
    (hC : ∀ q ∈ Q,∀ s ∈ S,q*s≤C) :
    (∑ q ∈ Q,∑ s ∈ S,∑ t ∈ T,∑ v ∈ T,‖pair l H g U q s t v‖) ≤
      (T.card:ℝ)*∑ t ∈ T,∑ c ∈ Ioc 0 C,shortVariance l H c g U t := by
  have hpair (q s : ℕ) (hq : q∈Q) (hs : s∈S) (t v : ℕ) := norm_pair_le
    (hQ q hq).1.pos (hS s hs).1
    ((hQ q hq).1.coprime_iff_not_dvd.2
      (fun hd => (not_le_of_gt ((hS s hs).2.trans_lt (hQ q hq).2)) (Nat.le_of_dvd (hS s hs).1 hd)))
    l H g U t v
  have hsums (c : ℕ) :
      (∑ t ∈ T,∑ v ∈ T,(shortVariance l H c g U t+shortVariance l H c g U v)/2) =
        (T.card:ℝ)*∑ t ∈ T,shortVariance l H c g U t := by
    simp only [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    ring
  calc
    _ ≤ ∑ q ∈ Q,∑ s ∈ S,∑ t ∈ T,∑ v ∈ T,
        (shortVariance l H (q*s) g U t+shortVariance l H (q*s) g U v)/2 :=
      sum_le_sum (fun q hq => sum_le_sum (fun s hs =>
        sum_le_sum (fun t _ => sum_le_sum (fun v _ => hpair q s hq hs t v))))
    _ = (T.card:ℝ)*∑ t ∈ T,∑ q ∈ Q,∑ s ∈ S,shortVariance l H (q*s) g U t := by
      simp only [hsums,←mul_sum]
      congr 1
      calc
        _ = ∑ q ∈ Q,∑ t ∈ T,∑ s ∈ S,shortVariance l H (q*s) g U t :=
          sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun t _ => modulus_variance_sum Q S V C l H g U t hQ hS hC)) (by positivity)

end
end B33ShortZeroSlab

end

section

namespace B33ShortZeroBudget

open Finset B33ShortMobiusVariance
open B33DivisorMoment (real_harmonic_nonneg)
open scoped Classical
noncomputable section

theorem variance_scale {g r : ℕ} (hg : 0<g) (hr : 0<r) (l H U C : ℕ)
    {Y L : ℝ} (hH : (H:ℝ)≤Y) (hU : (U:ℝ)^2≤Y) (hL : 1≤L)
    (hLC : (harmonic C:ℝ)≤L) (hLU : (harmonic U:ℝ)≤L) :
    (∑ c ∈ Ioc 0 C,shortVariance l H c g U r) ≤
      (r.divisors.card:ℝ)^2*(7*L^16*Y*((C:ℝ)+(U:ℝ)^2)) := by
  apply (variance_sum hg hr l H U C).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hY := (Nat.cast_nonneg (α:=ℝ) H).trans hH
  have hHC := real_harmonic_nonneg C
  have hHU := real_harmonic_nonneg U
  have hp (k : ℕ) (hk : k≤16) : L^k≤L^16 := pow_le_pow_right₀ hL hk
  have hc₁ := hLC.trans (by simpa only [pow_one] using hp 1 (by decide))
  have hL₀ := zero_le_one.trans hL
  have hc₂ : (harmonic C:ℝ)^2≤L^16 :=
    (pow_le_pow_left₀ (real_harmonic_nonneg C) hLC _).trans (hp 2 (by decide))
  have hc₁₆ : (harmonic C:ℝ)^16≤L^16 :=
    pow_le_pow_left₀ (real_harmonic_nonneg C) hLC _
  have hu₃ : (harmonic U:ℝ)^3≤L^16 :=
    (pow_le_pow_left₀ (real_harmonic_nonneg U) hLU _).trans (hp 3 (by decide))
  have hcu : (harmonic U:ℝ)*(harmonic C:ℝ)^2≤L^16 := by
    apply le_trans _ (hp 3 (by decide))
    rw [show L^3=L*L^2 by ring]
    exact mul_le_mul hLU (pow_le_pow_left₀ (real_harmonic_nonneg C) hLC _)
      (by positivity) hL₀
  have hu : (U:ℝ)≤(U:ℝ)^2 := by
    exact_mod_cast (show U≤U^2 by cases U <;> nlinarith)
  have h₁ : (U:ℝ)^2*((C:ℝ)*(harmonic C:ℝ))≤Y*((C:ℝ)*L^16) := by gcongr
  have h₂ : 2*(H:ℝ)*(harmonic C:ℝ)^2≤2*Y*L^16 := by gcongr
  have h₄ : (H:ℝ)*C*(harmonic U:ℝ)^3≤Y*C*L^16 := by gcongr
  have h₅ : 2*(H:ℝ)*U*((harmonic U:ℝ)*(harmonic C:ℝ)^2)≤2*Y*(U:ℝ)^2*L^16 := by
    gcongr
  have h₆ : (U:ℝ)^2*(harmonic C:ℝ)^16≤(U:ℝ)^2*(Y*L^16) := by
    by_cases hU₀ : U=0
    · simp [hU₀]
    · have hY₁ : 1≤Y := by
        apply le_trans _ hU
        exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hU₀)
      exact mul_le_mul_of_nonneg_left (hc₁₆.trans (le_mul_of_one_le_left (by positivity) hY₁))
        (sq_nonneg _)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (U:ℝ))
  have hpad : 0≤L^16*Y*((5:ℝ)*C+2*(U:ℝ)^2) := by positivity
  nlinarith only [h₁,h₂',h₄,h₅,h₆,hpad]

end
end B33ShortZeroBudget

end

section

namespace B33ShortZeroWeighted

open Finset B33ShortZeroSlab B33ShortZeroBudget B33ShortMobiusVariance
open scoped Classical
noncomputable section

private theorem period_le {q d e s : ℕ} {P Q R S : ℝ}
    (hP : 0≤P) (hQ : 0<Q) (hR : 0<R) (hS : 0<S)
    (hq : Q≤q) (hd : R≤d) (he : R≤e) (hs : (s:ℝ)≤2*S)
    (hG : d.gcd e=s) :
    P/((q:ℝ)*d.lcm e)≤2*P*S/(Q*R^2) := by
  have hd₀ : 0<d := by exact_mod_cast hR.trans_le hd
  have he₀ : 0<e := by exact_mod_cast hR.trans_le he
  have hGL : (s:ℝ)*(d.lcm e:ℝ)=(d:ℝ)*e := by
    rw [←hG]
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hq₀ := hQ.trans_le hq
  have hl₀ : (0:ℝ)<d.lcm e := by exact_mod_cast Nat.lcm_pos hd₀ he₀
  calc
    _ = P*(s:ℝ)/((q:ℝ)*d*e) := by
      field_simp
      linear_combination -P*hGL
    _ ≤ P*(2*S)/(Q*R^2) := by
      have hh : Q*R^2≤(q:ℝ)*d*e := by
        rw [pow_two,←mul_assoc]
        gcongr
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hP) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hh)
    _ = _ := by ring

theorem weighted_bound (Qidx Sidx T : Finset ℕ) (V C l H g U : ℕ)
    (hg : 0<g)
    (hQidx : ∀ q ∈ Qidx,q.Prime ∧ V<q) (hSidx : ∀ s ∈ Sidx,0<s ∧ s≤V)
    (hC : ∀ q ∈ Qidx,∀ s ∈ Sidx,q*s≤C) (hT : ∀ t ∈ T,0<t)
    {P Q R S Y L F G : ℝ}
    (hP : 0≤P) (hQ : 0<Q) (hR : 0<R) (hS : 0<S) (hG₀ : 0≤G)
    (hH : (H:ℝ)≤Y) (hU : (U:ℝ)^2≤Y) (hL : 1≤L)
    (hLC : (harmonic C:ℝ)≤L) (hLU : (harmonic U:ℝ)≤L)
    (hQmin : ∀ q ∈ Qidx,Q≤q) (hSmax : ∀ s ∈ Sidx,(s:ℝ)≤2*S)
    (hTcard : (T.card:ℝ)≤2*R/S) (hF : ∀ t ∈ T,(t.divisors.card:ℝ)≤F)
    (w : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hw : ∀ q ∈ Qidx,∀ s ∈ Sidx,∀ t ∈ T,∀ v ∈ T,
      w q s t v=0 ∨
      (R≤(s*t:ℕ) ∧ R≤(s*v:ℕ) ∧ (s*t).gcd (s*v)=s ∧
        ‖w q s t v‖≤G*(P/((q:ℝ)*((s*t).lcm (s*v):ℕ))))) :
    ‖∑ q ∈ Qidx,∑ s ∈ Sidx,∑ t ∈ T,∑ v ∈ T,w q s t v*pair l H g U q s t v‖ ≤
      56*G*F^2*L^16*(P*Y)/(Q*S)*((C:ℝ)+(U:ℝ)^2) := by
  let K := G*(2*P*S/(Q*R^2))
  let B := F^2*(7*L^16*Y*((C:ℝ)+(U:ℝ)^2))
  have hY := (Nat.cast_nonneg (α:=ℝ) H).trans hH
  have hK : 0≤K := by dsimp [K]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hwt (q s t v : ℕ) (hq : q∈Qidx) (hs : s∈Sidx) (ht : t∈T) (hv : v∈T) :
      ‖w q s t v‖≤K := by
    rcases hw q hq s hs t ht v hv with hz | ⟨hd,he,hgcd,hw⟩
    · rwa [hz,norm_zero]
    · exact hw.trans (mul_le_mul_of_nonneg_left
        (period_le hP hQ hR hS (hQmin q hq) hd he (hSmax s hs) hgcd) hG₀)
  have hv (t : ℕ) (ht : t ∈ T) :
      (∑ c ∈ Ioc 0 C,shortVariance l H c g U t)≤B :=
    (variance_scale hg (hT t ht) l H U C hH hU hL hLC hLU).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hF t ht) 2) (by positivity))
  calc
    _ ≤ K * ∑ q ∈ Qidx,∑ s ∈ Sidx,∑ t ∈ T,∑ v ∈ T,‖pair l H g U q s t v‖ := by
      simp_rw [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro q hq
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro s hs
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro t ht
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hvi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hwt q s t v hq hs ht hvi) (norm_nonneg _)
    _ ≤ K*((T.card:ℝ)*∑ t ∈ T,∑ c ∈ Ioc 0 C,shortVariance l H c g U t) :=
      mul_le_mul_of_nonneg_left (absolute_box_bound Qidx Sidx T V C l H g U hQidx hSidx hC) hK
    _ ≤ K*((T.card:ℝ)^2*B) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [pow_two,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _t ∈ T,B := sum_le_sum hv
        _ = _ := by simp
    _ ≤ K*((2*R/S)^2*B) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hTcard 2) hB) hK
    _ = _ := by
      dsimp [K,B]
      field_simp
      ring

theorem relative_budget {P Q S Y L F G Z : ℝ}
    (hP : 0≤P) (hQ : 0<Q) (hS : 1≤S) (hY : 0<Y)
    (hG : 0≤G) (hZ : 0≤Z) {C : ℝ} (hC : C≤4*Q*S) :
    56*G*F^2*L^16*(P*Y)/(Q*S)*(C+Z) ≤
      224*G*F^2*L^16*(P*Y^2/Q)*(Q/Y+Z/Y) := by
  have hs := zero_lt_one.trans_le hS
  calc
    _ ≤ 56*G*F^2*L^16*(P*Y)/(Q*S)*(4*Q*S+Z) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hC Z) (by positivity)
    _ = 56*G*F^2*L^16*(P*Y^2/Q)*(4*(Q/Y)+Z/(S*Y)) := by
      field_simp
    _ ≤ 56*G*F^2*L^16*(P*Y^2/Q)*(4*(Q/Y)+4*(Z/Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      have hsy : Y≤S*Y := le_mul_of_one_le_left hY.le hS
      exact (div_le_div_of_nonneg_left hZ hY hsy).trans (by linarith [div_nonneg hZ hY.le])
    _ = _ := by ring

end
end B33ShortZeroWeighted

end

section

namespace B33BoxGcdSplit
open Finset ArithmeticFunction B33BoxCount B33BoxDensity B33BoxSymmetry
noncomputable section

def support (n U G : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 U).product (Ioc 0 U)).filter fun de =>
    G ≤ de.1.gcd de.2 ∧ de.1.gcd de.2 ∣ n

def multiples (U k : ℕ) := (Ioc 0 U).filter fun j => k ∣ j

theorem support_card (n U G : ℕ) (hn : n ≠ 0) (hG : 0 < G) :
    (support n U G).card ≤ n.divisors.card * (U/G)^2 := by
  classical
  let gs := n.divisors.filter fun k => G ≤ k
  let slab := fun k => (multiples U k).product (multiples U k)
  have hs : support n U G ⊆ gs.biUnion slab := by
    intro x hx
    obtain ⟨hx',hg,hd⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx'
    exact mem_biUnion.mpr ⟨x.1.gcd x.2,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩,hg⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨ha,Nat.gcd_dvd_left _ _⟩,
        mem_filter.mpr ⟨hb,Nat.gcd_dvd_right _ _⟩⟩⟩
  calc
    _ ≤ (gs.biUnion slab).card := card_le_card hs
    _ ≤ ∑ k ∈ gs, (slab k).card := card_biUnion_le
    _ ≤ ∑ k ∈ gs, (U/G)^2 := by
      apply sum_le_sum
      intro k hk
      dsimp [slab,multiples]
      rw [card_product,Nat.Ioc_filter_dvd_card_eq_div]
      have hg := (mem_filter.mp hk).2
      have h : U/k ≤ U/G := (Nat.le_div_iff_mul_le hG).mpr <|
        (Nat.mul_le_mul_left (U/k) hg).trans (Nat.div_mul_le_self U k)
      simpa only [sq] using Nat.mul_le_mul h h
    _ = gs.card * (U/G)^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

theorem incompatible_zero (n p q d e : ℕ) (l h : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hd : 0 < d) (hn : ¬ (p*d).gcd (q*e) ∣ n) :
    discrepancy n p q d e l h l h = 0 := by
  unfold discrepancy density
  rw [if_neg hn,box_card_eq _ _ _ _ _ _ _ _ _ hp hq hd]
  have hc : B33LatticeCount.linearCount (p*d) (q*e) n (loIndex n p q d l h)
      (hiIndex n p q d h l) = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    exact fun _ _ hx => hn (B33LatticeCount.compatible_of_solution hx)
  simp [hc]

theorem large_gcd_row (n U G p q : ℕ) (l h : ℤ) (hn : n ≠ 0) (hG : 0 < G)
    (hp : 0 < p) (hq : 0 < q) :
    |∑ de ∈ support n U G, (moebius de.1:ℝ)*(moebius de.2:ℝ)*
       discrepancy n p q de.1 de.2 l h l h| ≤
       (n.divisors.card:ℝ)*(U/G:ℕ)^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _de ∈ support n U G, (1:ℝ) := by
      apply sum_le_sum
      intro de hde
      obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hde).1
      have hh := box_density_sharp n p q de.1 de.2 l h l h hp hq
        (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
      rw [span_to_mass _ _ _ _ _ _ _ hp] at hh
      have hsame (v g : ℝ) : v / p * g / ((de.1:ℝ)*q*de.2) = v*g/((p:ℝ)*de.1*q*de.2) := by ring
      rw [hsame] at hh
      change |discrepancy n p q de.1 de.2 l h l h| ≤ 1 at hh
      rw [abs_mul,abs_mul]
      have hm := mul_le_mul (B33Kernel.moebius_abs_le de.1) (B33Kernel.moebius_abs_le de.2)
        (abs_nonneg _) zero_le_one
      simpa using mul_le_mul hm hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)
    _ = ((support n U G).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast support_card n U G hn hG

end
end B33BoxGcdSplit

end

section

namespace B33LargeSharedMass

open Finset
open scoped Classical
noncomputable section

def pairs (R S : ℕ) : Finset (ℕ×ℕ) :=
  ((Ico R (2*R)).product (Ico R (2*R))).filter (fun de => de.1.gcd de.2 ∈ Ico S (2*S))

theorem pairs_card {R S : ℕ} (hR : 0 < R) (hS : 0<S) :
    ((pairs R S).card:ℝ) ≤ 4*(R:ℝ)^2/(S:ℝ) := by
  let F := Ico S (2*S)
  let M := fun s => B33BoxGcdSplit.multiples (2*R) s
  let E := fun s => (M s).product (M s)
  have hsub : pairs R S ⊆ F.biUnion E := by
    intro de h
    obtain ⟨hi,hg⟩ := mem_filter.mp h
    obtain ⟨hd,he⟩ := mem_product.mp hi
    have hm (j : ℕ) (hj : j ∈ Ico R (2*R)) (hs : de.1.gcd de.2 ∣ j) :
        j ∈ M (de.1.gcd de.2) := by
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hR.trans_le h₁,h₂.le⟩,hs⟩
    exact mem_biUnion.mpr ⟨de.1.gcd de.2,hg,mem_product.mpr
      ⟨hm _ hd (Nat.gcd_dvd_left _ _),hm _ he (Nat.gcd_dvd_right _ _)⟩⟩
  have hcard : F.card=S := by simp [F,Nat.card_Ico]; omega
  have ht : (pairs R S).card ≤ S*((2*R/S)^2) := calc
    _ ≤ (F.biUnion E).card := card_le_card hsub
    _ ≤ ∑ s ∈ F,(E s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ F,(2*R/S)^2 := by
      apply sum_le_sum
      intro s hs
      dsimp [E,M,B33BoxGcdSplit.multiples]
      rw [card_product,Nat.Ioc_filter_dvd_card_eq_div]
      have hdiv : 2*R/s≤2*R/S := Nat.div_le_div_left (mem_Ico.mp hs).1 hS
      simpa only [sq] using Nat.mul_le_mul hdiv hdiv
    _ = _ := by simp [hcard]
  have hr : (0:ℝ)<S := by exact_mod_cast hS
  have hdiv : ((2*R/S:ℕ):ℝ)≤(2*(R:ℝ))/S := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (α:=ℝ) (m:=2*R) (n:=S))
  calc
    _ ≤ (S:ℝ)*(((2*R/S:ℕ):ℝ)^2) := by exact_mod_cast ht
    _ ≤ (S:ℝ)*((2*(R:ℝ))/S)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv _) hr.le
    _ = _ := by field_simp <;> ring

theorem slab_budget {P Y Q R S W F : ℝ}
    (hP : 0<P) (hY : 0<Y) (hQ : 0<Q) (hR : 1≤R) (hS : 1≤S)
    (hW : 1≤W) (hF : 1≤F) (hQY : Q≤Y)
    (hShared : Y ≤ Q*S*W) (hNear : (Q*R)^2≤P*Y*W) :
    (8*Q*R^2/S)*Y*
      ((1+Y/(Q*S))*(1+2*P*S/(Q*R^2))+
        (3*F^2/R)*(1+Y/Q)*(1+P/(Q*R))) ≤
      96*F^2*W^3*(P*Y^2/Q)*(Q/Y+(Q^2*R)/(P*Y)) := by
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  have hS₀ : 0<S := zero_lt_one.trans_le hS
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hF₀ : 0<F := zero_lt_one.trans_le hF
  have hRatio : Y/(Q*S)≤W := (div_le_iff₀ (mul_pos hQ hS₀)).2 (by simpa [mul_assoc,mul_comm,mul_left_comm] using hShared)
  have hRatio₁ : Y/Q/S≤W := by rwa [div_div]
  have hZ : (8*Q*R^2/S)*Y ≤ 8*W^2*(P*Y) := calc
    _ = 8*(Q*R)^2*(Y/(Q*S)) := by field_simp <;> ring
    _ ≤ 8*(P*Y*W)*W := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hNear (by norm_num)) hRatio (by positivity) (by positivity)
    _ = _ := by ring
  have hH : (8*Q*R^2/S)*Y*((1+Y/(Q*S))*(1+2*P*S/(Q*R^2))) ≤
      (16*W^3+32*W)*(P*Y) := calc
    _ = (1+Y/(Q*S))*((8*Q*R^2/S)*Y+16*(P*Y)) := by field_simp <;> ring
    _ ≤ (2*W)*(8*W^2*(P*Y)+16*(P*Y)) := by
      apply mul_le_mul (by linarith only [hW,hRatio]) (add_le_add hZ le_rfl) (by positivity) (by positivity)
    _ = _ := by ring
  have hU : 1+Y/Q≤2*(Y/Q) := by
    have h := (le_div_iff₀ hQ).2 (by simpa using hQY : (1:ℝ)*Q≤Y)
    linarith
  have hMix : (8*Q*R^2/S)*Y*((3*F^2/R)*(1+Y/Q)*(1+P/(Q*R))) ≤
      48*F^2*W*((Q*R)*Y+P*Y) := calc
    _ ≤ (8*Q*R^2/S)*Y*((3*F^2/R)*(2*(Y/Q))*(1+P/(Q*R))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by positivity)) (by positivity)
    _ = 48*F^2*(Y/Q/S)*((Q*R)*Y+P*Y) := by field_simp <;> ring
    _ ≤ _ := by
      gcongr
  have hw₃ : W≤W^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hW (show 1≤3 by decide))
  have hf₂ : 1≤F^2 := one_le_pow₀ hF
  have hHa : 16*W^3+32*W ≤ 48*(F^2*W^3) := calc
    _ ≤ 48*W^3 := by linarith only [hw₃]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hf₂ (pow_nonneg hW₀.le 3)
      linarith only [hh]
  have hMix₀ : 48*F^2*W≤48*(F^2*W^3) := by
    nlinarith only [mul_le_mul_of_nonneg_left hw₃ (sq_nonneg F)]
  rw [mul_add]
  calc
    _ ≤ (16*W^3+32*W)*(P*Y)+48*F^2*W*((Q*R)*Y+P*Y) := add_le_add hH hMix
    _ ≤ 96*F^2*W^3*(P*Y+(Q*R)*Y) := by
      have hh := mul_le_mul_of_nonneg_right hHa (mul_nonneg hP.le hY.le)
      have hm := mul_le_mul_of_nonneg_right hMix₀
        (show 0≤(Q*R)*Y+P*Y by positivity)
      nlinarith only [hh,hm,show 0≤F^2*W^3*((Q*R)*Y) by positivity]
    _ = _ := by field_simp <;> ring

end
end B33LargeSharedMass

end

section

namespace B33MiddleSharedPower

open Real

theorem middle_ratios {x P Y Q R : ℝ} (hx : 1<x) (hP : 0<P) (hY : 0<Y)
    (hQ : 0<Q) (hR : 0<R) (hprod : P*Y=x)
    (hpMax : P≤x^(9/16-1/256+1/4096:ℝ))
    (hqMax : Q≤x^(7/16+1/4096:ℝ)) (hrMax : R≤x^(1/16+1/4096:ℝ)) :
    Q/Y≤x^(-1/512:ℝ) ∧ (Q^2*R)/x≤x^(-1/512:ℝ) := by
  have hx₀ : 0<x := zero_lt_one.trans hx
  have hdiv : x^(1-1/512:ℝ)/x=x^(-1/512:ℝ) := calc
    _ = x^(1-1/512:ℝ)/x^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_sub hx₀,show (1-1/512:ℝ)-1= -1/512 by norm_num]
  constructor
  · have hQP : Q*P≤x^(1-1/512:ℝ) := calc
      _ ≤ x^(7/16+1/4096:ℝ)*x^(9/16-1/256+1/4096:ℝ) :=
        mul_le_mul hqMax hpMax hP.le (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add hx₀]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    calc
      _ = (Q*P)/x := by rw [←hprod]; field_simp <;> ring
      _ ≤ x^(1-1/512:ℝ)/x := div_le_div_of_nonneg_right hQP hx₀.le
      _ = _ := hdiv
  · have hQR : Q^2*R≤x^(1-1/512:ℝ) := calc
      _ ≤ (x^(7/16+1/4096:ℝ))^2*x^(1/16+1/4096:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ hQ.le hqMax 2) hrMax hR.le (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    exact (div_le_div_of_nonneg_right hQR hx₀.le).trans_eq hdiv

theorem slab_power_saving {x P Y Q R S W F : ℝ}
    (hx : 1<x) (hP : 0<P) (hY : 0<Y) (hQ : 0<Q) (hR : 1≤R) (hS : 1≤S)
    (hW : 1≤W) (hF : 1≤F) (hprod : P*Y=x)
    (hpMax : P≤x^(9/16-1/256+1/4096:ℝ))
    (hqMax : Q≤x^(7/16+1/4096:ℝ)) (hrMax : R≤x^(1/16+1/4096:ℝ))
    (hShared : Y≤Q*S*W) (hNear : (Q*R)^2≤x*W) :
    (8*Q*R^2/S)*Y*
      ((1+Y/(Q*S))*(1+2*P*S/(Q*R^2))+
        (3*F^2/R)*(1+Y/Q)*(1+P/(Q*R))) ≤
      192*F^2*W^3*(P*Y^2/Q)*x^(-1/512:ℝ) := by
  obtain ⟨hq,hr⟩ := middle_ratios hx hP hY hQ (zero_lt_one.trans_le hR) hprod hpMax hqMax hrMax
  have hQY : Q≤Y := by
    have h := Real.rpow_le_rpow_of_exponent_le hx.le (show (-1/512:ℝ)≤0 by norm_num)
    rw [Real.rpow_zero] at h
    simpa only [one_mul] using (div_le_iff₀ hY).1 (hq.trans h)
  have hRatio : Q/Y+(Q^2*R)/(P*Y) ≤ 2*x^(-1/512:ℝ) := by
    rw [hprod,two_mul]
    exact add_le_add hq hr
  calc
    _ ≤ 96*F^2*W^3*(P*Y^2/Q)*(Q/Y+(Q^2*R)/(P*Y)) :=
      B33LargeSharedMass.slab_budget hP hY hQ hR hS hW hF hQY hShared (hprod ▸ hNear)
    _ ≤ 96*F^2*W^3*(P*Y^2/Q)*(2*x^(-1/512:ℝ)) := mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := by ring

end B33MiddleSharedPower

end

section

namespace B33ShortZeroComplete

open Finset B33ShortZeroSlab B33ShortZeroWeighted B33DivisorClassVariance B33FullZeroFrequency
open scoped Classical
noncomputable section

theorem complete_weighted_pair {q s t v a : ℕ}
    [NeZero q] [NeZero (s*t)] [NeZero (s*v)]
    [NeZero ((s*t).lcm (s*v))] [NeZero (q*((s*t).lcm (s*v)))]
    (hql : q.Coprime ((s*t).lcm (s*v))) (ha : a.Coprime (q*((s*t).lcm (s*v))))
    (hG : (s*t).gcd (s*v)=s) (l H g U : ℕ) :
    (∑ u ∈ cofactorWindow l H (q*(s*t)),∑ w ∈ cofactorWindow l H (q*(s*v)),
      normalizedTrunc g U u*star (normalizedTrunc g U w)*
        (∑ p : (ZMod (q*((s*t).lcm (s*v))))ˣ,
          B33CoarseProjection.fine q (s*t) a (p.val.val:ℕ) (u:ℤ)*
            star (B33CoarseProjection.fine q (s*v) a (p.val.val:ℕ) (w:ℤ)))) =
      pair l H g U q s t v := by
  unfold pair
  apply sum_congr rfl
  intro u hu
  have hu' : u.Coprime (q*(s*t)) := (mem_filter.mp hu).2
  apply sum_congr rfl
  intro w hw
  have hw' : w.Coprime (q*(s*v)) := (mem_filter.mp hw).2
  rw [complete_fine_pair_sum hql ha
    (hu'.coprime_dvd_right (dvd_mul_right _ _)) (hu'.coprime_dvd_right (dvd_mul_left _ _))
    (hw'.coprime_dvd_right (dvd_mul_left _ _)),hG]

theorem middle_power_saving {x P Q R S Y L F G Z C : ℝ}
    (hx : 1<x) (hP : 0<P) (hQ : 0<Q) (hR : 0<R) (hS : 1≤S)
    (hY : 0<Y) (hG : 0≤G) (hZ : 0≤Z)
    (hC : C≤4*Q*S) (hprod : P*Y=x)
    (hpMax : P≤x^(9/16-1/256+1/4096:ℝ))
    (hqMax : Q≤x^(7/16+1/4096:ℝ)) (hrMax : R≤x^(1/16+1/4096:ℝ))
    (hShort : Z/Y≤x^(-1/8:ℝ)) :
    56*G*F^2*L^16*(P*Y)/(Q*S)*(C+Z)≤
      448*G*F^2*L^16*(P*Y^2/Q)*x^(-1/512:ℝ) := by
  have hQY := (B33MiddleSharedPower.middle_ratios hx hP hY hQ hR hprod hpMax hqMax hrMax).1
  have hZY := hShort.trans (Real.rpow_le_rpow_of_exponent_le hx.le
    (show (-1/8:ℝ)≤ -1/512 by norm_num))
  calc
    _ ≤ 224*G*F^2*L^16*(P*Y^2/Q)*(Q/Y+Z/Y) :=
      relative_budget hP.le hQ hS hY hG hZ hC
    _ ≤ 224*G*F^2*L^16*(P*Y^2/Q)*(x^(-1/512:ℝ)+x^(-1/512:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hQY hZY) (by positivity)
    _ = _ := by ring

end
end B33ShortZeroComplete

end
