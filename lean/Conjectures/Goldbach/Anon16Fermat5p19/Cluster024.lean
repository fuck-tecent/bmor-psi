import Conjectures.Goldbach.Anon16Fermat5p19.Cluster016
import Mathlib.Data.Fintype.Prod
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster022
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster023

section
namespace Fermat519.C19
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}
theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat519.C19

namespace Fermat519.UnitCert
open Fermat519.C19

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

set_option maxHeartbeats 2000000 in
theorem generator0 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 0 (u:R) := by
  let z := (b^11 + b^10 + b^2 + b + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^17 + b^15 - b^11 - b^9 - b^7 - b^6 - b^4 + b^3 + b + 1,?_⟩
    unfold z
    linear_combination (b^9 + b^8 + b^7 + b^6 - b^3 - b^2 - b) * he
  refine ⟨hz.unit,1,1+b*(b^9 + b^8 + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (0) * he

set_option maxHeartbeats 2000000 in
theorem generator1 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 1 (u:R) := by
  let z := (b^17 + b^16 - b^14 - b^13 + b^11 - b^9 + b^7 + b^6 - b^4 - b^3 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^18 - b^14 - b^10 + b^8 - b^7 + b^4 - b^3 + 1,?_⟩
    unfold z
    linear_combination (-b^16 - b^15 + b^13 - b^11 - b^10 + b^9 + b^8 - b^7 - b^6 + b^4 + 1) * he
  refine ⟨hz.unit,1,1+b*(-b^18 - b^15 + b^13 + b^12 - b^10 - b^9 + b^7 - b^5 + b^3 + b^2 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^3 + 1) * he

set_option maxHeartbeats 2000000 in
theorem generator2 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 2 (u:R) := by
  let z := (-b^17 - b^16 + b^14 - b^13 - b^12 - b^11 + b^10 - 2*b^7 + b^5 + b^4 - 2*b^3 - b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^18 + b^17 - b^13 - b^12 - b^11 + b^9 + b^8 + 2*b^7 + b^6 - b^5 - 2*b^4 - 2*b^3 - b^2 + 1,?_⟩
    unfold z
    linear_combination (-b^16 - 2*b^15 - b^14 + b^13 - b^11 + 2*b^9 + b^8 - b^7 - 3*b^6 - 2*b^5 + 2*b^3 + b^2) * he
  refine ⟨hz.unit,b^2 + b + 1,1+b*(-2*b^16 - 2*b^15 - b^14 - b^11 - b^10 + b^8 - b^7 - b^6 - b^5 + b^4 - 2*b),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (2*b^3 + 2*b^2 + b) * he

set_option maxHeartbeats 2000000 in
theorem generator3 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 3 (u:R) := by
  let z := (b^18 + b^16 + b^15 - b^14 + b^12 - b^8 - b^7 + b^6 + 2*b^5 - b^2 - 4*b - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-2*b^18 - 2*b^17 + 4*b^16 - b^14 - 2*b^13 + 4*b^12 + b^11 - 4*b^10 + 2*b^9 + 2*b^8 + b^7 - 4*b^6 + 2*b^5 + 5*b^4 - 4*b^3 - b^2 + 2*b + 5,?_⟩
    unfold z
    linear_combination (-2*b^17 - 2*b^16 + 2*b^15 - 4*b^14 + 3*b^13 + 4*b^12 - 3*b^11 - 4*b^10 + 3*b^9 + 9*b^8 - 4*b^7 + 4*b^5 - 6*b^4 - 3*b^3 + 6*b^2 + 11*b + 3) * he
  refine ⟨hz.unit,b^3 + b + 1,1+b*(-b^18 + b^16 - b^15 - b^14 - b^13 - 3*b^12 - b^11 + b^10 + b^8 + b^7 - b^6 + b^4 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^7 - b^5 + b^4 + b^3 + b^2 + 3*b + 1) * he

set_option maxHeartbeats 2000000 in
theorem generator4 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 4 (u:R) := by
  let z := (-2*b^18 + 4*b^17 + 2*b^16 - b^15 - 4*b^14 - b^13 + 3*b^12 + b^11 - 3*b^9 + 3*b^8 + 2*b^6 - 6*b^5 + b^4 + 7*b^2 - 4*b - 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-3*b^18 + b^17 - 4*b^16 - b^14 - 2*b^13 - b^12 - b^11 - 2*b^10 - 3*b^9 - 6*b^7 - b^6 - 4*b^5 - 6*b^4 - 9*b^2 - 5,?_⟩
    unfold z
    linear_combination (6*b^17 - 14*b^16 + 6*b^15 - 11*b^14 + 5*b^13 + 3*b^12 - 2*b^11 - b^10 - 7*b^9 + 11*b^8 - 24*b^7 + 21*b^6 - 33*b^5 + 25*b^4 - 18*b^3 + 4*b^2 - 10*b - 7) * he
  refine ⟨hz.unit,b^4 + b^2 + b + 1,1+b*(-2*b^18 + b^17 - 4*b^14 - b^13 - b^12 + 2*b^11 - 3*b^10 - 2*b^9 - 2*b^8 + 4*b^7 + 2*b^6 - b^5 - 4*b^4 - b^3 + 3*b^2 + b),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (2*b^9 - b^8 + 4*b^5 + b^4 + b^3 - 2*b^2 + 3*b + 2) * he

set_option maxHeartbeats 2000000 in
theorem generator5 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 5 (u:R) := by
  let z := (b^11 - b^10 + b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^16 + b^15 + b^12 + b^11 + b^8 - b^6 + b^4 - b^2 + 1,?_⟩
    unfold z
    linear_combination (b^8 - b^6 + b^4 - b^2 + 1) * he
  refine ⟨hz.unit,b^5 + b + 1,1+b*(-b^17 - b^13 - b^12 - b^8 - b^7),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^10 + b^6 + b^5 + b + 1) * he

set_option maxHeartbeats 2000000 in
theorem generator6 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 6 (u:R) := by
  let z := (b^17 + b^16 - b^14 - b^13 - b^10 + 2*b^8 + 2*b^7 - 2*b^5 - 2*b^4 + b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^18 - 2*b^15 + b^14 - 3*b^13 + b^12 - 2*b^11 - b^8 + 2*b^7 - b^6 + 2*b^5 + b^4 + 3*b^2 - 2*b + 3,?_⟩
    unfold z
    linear_combination (-b^16 - b^15 - b^13 - 2*b^11 + b^9 + 2*b^5 + 2*b^4 + b^3 - b + 2) * he
  refine ⟨hz.unit,b^5 + b + 1,1+b*(-b^18 - b^15 + b^13 + b^12 - b^11 - 2*b^10 - b^9 - b^6 - b^5 + b^3 + b^2 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^13 + b^10 - b^8 - b^7 + b^6 + 2*b^5 + b^4 + b + 1) * he

set_option maxHeartbeats 2000000 in
theorem generator7 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 7 (u:R) := by
  let z := (-2*b^18 + b^17 + 4*b^16 - b^15 - 2*b^14 + b^12 + 4*b^11 - b^10 - 4*b^9 + 2*b^8 + 2*b^7 + 2*b^6 - 5*b^4 + 2*b^3 + 5*b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^18 - b^17 - b^16 + b^15 + 2*b^14 + 2*b^13 - 2*b^11 - 3*b^10 - 2*b^9 + b^8 + 2*b^7 + 3*b^6 - 2*b^3 + b^2 + 1,?_⟩
    unfold z
    linear_combination (2*b^17 + b^16 - 3*b^15 - 6*b^14 - 4*b^13 + 5*b^12 + 10*b^11 + 3*b^10 - 6*b^9 - 9*b^8 - 5*b^7 + 5*b^6 + 4*b^5 - 2*b^3 - 2*b^2 + 1) * he
  refine ⟨hz.unit,b^6 + b^5 + b^2 + b + 1,1+b*(-b^18 - b^17 + b^14 - b^13 - 2*b^12 - b^10 - b^9 - b^8 - 3*b^7 + b^5 - b^4 - b^3 - 2*b^2 + b + 4),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^15 + b^14 - b^11 + b^10 + 2*b^9 + b^7 + b^6 + b^5 + 3*b^4 - b^2 + b + 1) * he

set_option maxHeartbeats 2000000 in
theorem generator9 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 9 (u:R) := by
  let z := (-1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * he
  refine ⟨hz.unit,1,1+b*(-b^18),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^19 + 1) * he

set_option maxHeartbeats 2000000 in
theorem generator10 (hb : Prime b) (he : b^19=2) :
    ∃ u : Rˣ, Gap b 10 (u:R) ∧ Patch b (u:R) := by
  let z := (26*b^18 + 18*b^17 - 18*b^16 - 28*b^15 + 6*b^14 + 34*b^13 + 11*b^12 - 30*b^11 - 26*b^10 + 20*b^9 + 39*b^8 - 41*b^6 - 20*b^5 + 35*b^4 + 40*b^3 - 16*b^2 - 50*b - 7 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-59*b^18 + 64*b^17 + 136*b^16 + 86*b^15 - 49*b^14 - 148*b^13 - 115*b^12 + 28*b^11 + 156*b^10 + 146*b^9 - 2*b^8 - 160*b^7 - 179*b^6 - 32*b^5 + 157*b^4 + 212*b^3 + 72*b^2 - 146*b - 243,?_⟩
    unfold z
    linear_combination (-1534*b^17 + 602*b^16 + 5750*b^15 + 5184*b^14 - 4320*b^13 - 11708*b^12 - 4837*b^11 + 10308*b^10 + 14514*b^9 + 788*b^8 - 14414*b^7 - 12112*b^6 + 4194*b^5 + 13598*b^4 + 6234*b^3 - 5342*b^2 - 6586*b - 850) * he
  have heq : (hz.unit : R) = U b := by
    rw [IsUnit.unit_spec]
    unfold z U
    ring
  have hpatch : Patch b (hz.unit : R) := by rw [heq]; exact patch_U he
  exact ⟨hz.unit, hpatch.gap hb he (unit_not_dvd hb _), hpatch⟩

end Fermat519.UnitCert
end

section
namespace Fermat519.UnitCert
open Fermat519.C19 NumberField
section
variable {R : Type*} [CommRing R] {b : R} {r s k : ℕ}
variable {I : Type*} [Fintype I]

def Pivot (b : R) (r : ℕ) (z : R) : Prop :=
  Gap b r z ∧ r ≤ 10 ∧ r ≠ 8 ∧ (r=10 → Patch b z)

theorem Pivot.square {z : R} (h : Pivot b r z) (hp : Prime b) (u : Rˣ) :
    Pivot b r (z*(u:R)^2) :=
  ⟨h.1.mul_square hp (unit_not_dvd hp _),h.2.1,h.2.2.1,
    fun e => (h.2.2.2 e).mul_square _⟩

def Family (b : R) (r k : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ k ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ Pivot b n ((f i:R)*(f j:R))

theorem family_top (hb : Prime b) (he : b^19=2) : Family b 10 1 Bool := by
  obtain ⟨u,hu,hh⟩ := generator10 hb he
  refine ⟨by simp,fun i => if i then u else 1,⟨false,rfl⟩,?_⟩
  intro i j hij
  have hh' : Pivot b 10 (u:R) := ⟨hu,le_rfl,by decide,fun _ => hh⟩
  refine ⟨10,le_rfl,?_⟩
  cases i <;> cases j <;> simp_all

theorem family_add (hb : Prime b) (hr : r < s) (hr' : r < 10) (hr8 : r ≠ 8)
    (h : ∃ u : Rˣ, Gap b r (u:R)) (hf : Family b s k I) : Family b r (k+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : Pivot b r ((u:R)*((f i:R)*(f j:R))) := by
    refine ⟨?_,hr'.le,hr8,fun e => False.elim (by omega)⟩
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,g⟩ := hs i j he
    exact hu.mul_of_lt g.1 hb (unit_not_dvd hb (f i*f j)) (by omega)
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,←pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,g⟩
  · refine ⟨r,le_rfl,?_⟩
    change Pivot b r ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,?_⟩
    change Pivot b r ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,?_⟩
    change Pivot b n ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.square hb u

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

theorem family_full (hb : Prime b) (he : b^19=2) : Family b 0 10 Code := by
  apply family_add (s:=1) hb (by decide) (by decide) (by decide) (generator0 hb he)
  apply family_add (s:=2) hb (by decide) (by decide) (by decide) (generator1 hb he)
  apply family_add (s:=3) hb (by decide) (by decide) (by decide) (generator2 hb he)
  apply family_add (s:=4) hb (by decide) (by decide) (by decide) (generator3 hb he)
  apply family_add (s:=5) hb (by decide) (by decide) (by decide) (generator4 hb he)
  apply family_add (s:=6) hb (by decide) (by decide) (by decide) (generator5 hb he)
  apply family_add (s:=7) hb (by decide) (by decide) (by decide) (generator6 hb he)
  apply family_add (s:=9) hb (by decide) (by decide) (by decide) (generator7 hb he)
  apply family_add (s:=10) hb (by decide) (by decide) (by decide) (generator9 hb he)
  exact family_top hb he
end

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}
theorem prime_root (hd : Module.finrank ℚ K = 19) (he : b^19=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (19:ℕ))).injective
    change (Algebra.norm ℤ b)^19 = (2:ℤ)^19
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 19) (he : b^19=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, Pivot b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hx : (b:K)^19=2 := by
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full hb he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,g⟩ := hs i j hij
    apply g.1.no_square hb he (by have := g.2.1; omega) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd hx hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  refine Or.inr ⟨n,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.square hb v

end Fermat519.UnitCert
end

section
namespace F519Half.COverlap
open Polynomial CLocalTwo Fermat519.C19 Fermat519.UBase Fermat519.UnitCert F519CGood
open LocalTwo (B up upP down)
open NumberField IsDedekindDomain
noncomputable section
local instance : Fact (Irreducible c19f) := ⟨F519C19.irreducible_twisted⟩

private theorem map_patch_cert {A D : Type*} [CommRing A] [CommRing D] {a c : A}
    (h : Patch a c) (φ : A →+* D) : Patch (φ a) (φ c) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨φ t,?_⟩
  simpa only [map_sub,map_mul,map_pow,map_ofNat,map_add,map_one] using map_dvd φ ht

def BadInput : Prop := ∀ {b : 𝓞 T}, Module.finrank ℚ T = 19 → b^19=2 →
  ∀ z : T, z ≠ 0 → ¬ IsSquare z →
  (∀ v : HeightOneSpectrum (𝓞 T), (5:𝓞 T) ∉ v.asIdeal → IsSquare (v.valuation T z)) →
  IsSquare (Algebra.norm ℚ z) → Bad b z

theorem all_frontier_of_bad (hbad : BadInput) (L : Ideal Rational) (hL : Good L) (hhalf : ¬HasHalf L) : Frontier L := by
  obtain ⟨a,u,v,p,ha,hu,hdiv,hI,hp,hpin,heq⟩ := hL.normal
  obtain ⟨b,hb,hθ⟩ := pure_exists
  have hprime := prime_root cd hb
  let _ : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let D := RingAt b
  let φ := algebraMap (𝓞 T) D
  obtain ⟨alg,ι,ht,hcl,hd,hl,he,hunit,hn⟩ := dyadic_at_prime hb hprime
  have hθ' : (algebraMap D T (φ b))^2*θ= -5 := by
    unfold φ
    rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
    exact hθ
  have hz : signed p ≠ 0 := by
    rw [signed_eval,←he]
    exact signed_ne hd hl hθ' hp
  have hns : ¬IsSquare (signed p) := fun hs =>
    hhalf (halve_of_square F519C19.irreducible_twisted ha hu hdiv hI heq hz hs)
  obtain ⟨hv,hnm⟩ := signed_support ha hu hdiv heq
  obtain ⟨c,r,hg,hbc,hr,x,hx⟩ := hbad cd hb _ hz hns hv hnm
  apply hpin.frontier hp hd hl hθ' hunit
  refine ⟨φ c,r,mapped_gap hg φ hn,hn _ hbc,?_,x,?_⟩
  · rcases hr with h | ⟨h,hpatch⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h,map_patch_cert hpatch φ⟩)
    · exact Or.inr (Or.inr h)
  rw [he,←signed_eval]
  unfold φ
  rw [←IsScalarTower.algebraMap_apply (𝓞 T) D T]
  exact hx

theorem c19_of_bad (hbad : BadInput) {x y : ℚ} (hy : 5*y^2=4*x^19+1) : x=1 :=
  c19_of_frontier (all_frontier_of_bad hbad) hy

end
end F519Half.COverlap
end
