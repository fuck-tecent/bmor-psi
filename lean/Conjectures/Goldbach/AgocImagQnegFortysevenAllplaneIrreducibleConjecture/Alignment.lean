import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Split

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Alignment.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


def Aligned (H : Idl) (r : R) (B : ℝ) (u : Cl) : Prop :=
  ∃ F D : Idl, H=F*D ∧ Channel F D r ∧ Complete B D ∧ Mode u F

theorem Complete.not_two (h : Complete B D) (hb : 2 ≤ B) : ¬ D ∣ prin 2 := by
  let q := rootId (1 : ZMod 3) (by decide)
  have hn : q.absNorm = 3 := norm_rootId _ _
  have hp := prime_of_norm (show q.absNorm.Prime by rw [hn];decide)
  have he : ell q ≤ B := by
    rw [ell,mass,hn]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  intro hd
  have hs := Ideal.absNorm.map_dvd ((h q hp he).trans hd)
  change q.absNorm ∣ (prin 2).absNorm at hs
  rw [hn,prin,map_ofNat,show (Ideal.span {(2:O)}).absNorm = 4 by simpa using norm_int 2] at hs
  exact absurd hs (by decide)

theorem free_line (hn : H ≠ 0) (hb : 2 ≤ B) (ha : Below B H) (hc : Complete B H)
    (hr : ∀ p : Idl, Prime p → ell p ≤ B → ¬p ∣ prin r) (u : Cl) :
    Aligned H r B u := by
  refine ⟨1,H,(one_mul _).symm,⟨one_ne_zero,hn,one_dvd _,?_,hc.not_two hb⟩,
    hc,Or.inl rfl⟩
  intro p hp hd
  rw [one_mul]
  exact hr p hp (ha p hp hd)

theorem light (hf : F.absNorm = 2) : ell F < 1 := by
  rw [ell,mass,hf,← ram_norm]
  exact ell_ram

theorem small_class (hf : F.absNorm = 2) : cl F ≠ 1 := by
  intro he
  obtain ⟨a,ha⟩ := (cl_principal (I:=F) (nonzero_of_norm (by rw [hf];decide))).mp he
  have h : (2:ℕ)*1 = (prin a).absNorm := by rw [← ha,hf]
  exact (by decide : (2:ℕ) ≠ 1) (small_principal (by unfold small;omega)
    (by unfold small;omega) h).1

lemma one_side (hn : H ≠ 0) (hb : 2 ≤ B) (ha : Below B H) (hc : Complete B H)
    (hf : Prime F) (h₂ : F.absNorm = 2) (hs : F^2 ∣ H) (he : ¬ F^2 ∣ prin r)
    (hr : ∀ p : Idl, Prime p → ell p ≤ B → p ≠ F → ¬p ∣ prin r) :
    Aligned H r B (cl F)⁻¹ := by
  by_cases hx : F ∣ prin r
  · obtain ⟨A,hA⟩ := hs
    let D := F*A
    have eq : H = F*D := by rw [hA,sq,mul_assoc]
    have hd : D ∣ H := by rw [eq];exact dvd_mul_left ..
    have he' : Complete B D := by
      intro p hp ht
      have h := hc p hp ht
      rw [eq] at h
      exact (hp.dvd_or_dvd h).elim (fun h' => h'.trans (dvd_mul_right ..)) id
    refine ⟨F,D,eq,⟨hf.ne_zero,ne_zero_of_dvd_ne_zero hn hd,hx,?_,he'.not_two hb⟩,
      he',Or.inr ⟨hf,small_class h₂,rfl,(light h₂).le⟩⟩
    intro p hp hpd hdiv
    by_cases h : p = F
    · rw [h,← sq] at hdiv
      exact he hdiv
    exact hr p hp (ha p hp (hpd.trans hd)) h ((dvd_mul_left ..).trans hdiv)
  refine free_line hn hb ha hc ?_ _
  intro p hp ht
  by_cases h : p = F
  · rwa [h]
  exact hr p hp ht h

theorem pick (z : R) (hb : 2 ≤ B) :
    ∃ (H : Idl) (r : R), H ≠ 0 ∧ Below B H ∧
      Aligned H r B (cl ram)⁻¹ ∧ Aligned H (z-r) B (cl other)⁻¹ := by
  let s := ((primes B).erase ram).erase other
  let H := modulus s
  have hs : ∀ p ∈ s, Prime p ∧ p ≠ ram ∧ p ≠ other := by
    intro p hp
    obtain ⟨ho,hr⟩ := mem_erase.mp hp
    obtain ⟨hr,hp⟩ := mem_erase.mp hr
    exact ⟨(mem_primes.mp hp).1,hr,ho⟩
  have hq (p : Idl) (hp : Prime p) (he : ell p ≤ B) (hn : p ≠ ram) (ho : p ≠ other) :
      p ∈ s := mem_erase.mpr ⟨ho,mem_erase.mpr ⟨hn,mem_primes.mpr ⟨hp,he⟩⟩⟩
  have hn : H ≠ 0 := modulus_nz hs
  have hr : ram^2 ∣ H := (dvd_mul_right (ram^2) (other^2)).trans (dvd_mul_right ..)
  have ho : other^2 ∣ H := (dvd_mul_left (other^2) (ram^2)).trans (dvd_mul_right ..)
  have hc : Complete B H := by
    intro p hp hh
    by_cases h : p = ram
    · rw [h]; exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr
    by_cases h' : p = other
    · rw [h']; exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ho
    exact (dvd_prod_of_mem id (hq p hp hh h h')).trans (dvd_mul_left ..)
  have ht : Below B H := by
    intro p h hv
    by_contra! hx
    have hne : p ≠ ram := by rintro rfl; linarith [ell_ram]
    have hno : p ≠ other := by rintro rfl; linarith [light other_norm]
    have hu := modulus_coprime hs h hne hno (fun ha => hx.not_ge (mem_primes.mp
      (mem_erase.mp (mem_erase.mp ha).2).2).2)
    exact h.not_isUnit (hu.symm.isUnit_of_dvd hv)
  obtain ⟨w,hw⟩ := presieve z hs
  obtain ⟨r,he⟩ := red_surj H w
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ := hw r he
  refine ⟨H,r,hn,ht,one_side hn hb ht hc ram_prime ram_norm hr h₁ ?_,
    one_side hn hb ht hc other_prime other_norm ho h₃ ?_⟩
  · intro p h hh hne
    by_cases h' : p = other
    · rwa [h']
    exact (h₅ p (hq p h hh hne h')).1
  intro p h hh hne
  by_cases h' : p = ram
  · rwa [h']
  exact (h₅ p (hq p h hh h' hne)).2

theorem Aligned.bound (h : Aligned H r B u) (hb : Sieve.Base B)
    (hl : Below B H) (hz : prin z ≠ 0) (hz' : ell (prin z) ≤ B) :
    ∀ᶠ L in atTop, ((deficient H r z B L).card:ℝ) ≤
      (1029/1000*allowance u+2/10000) * jointTerm H B L := by
  obtain ⟨F,D,rfl,hf,hc,hm⟩ := h
  have h₁ : ell F ≤ 1 := by
    rcases hm with rfl|hh
    · rw [ell_one];norm_num
    exact hh.2.2.2
  filter_upwards [stage hf hb h₁ hl,Stage.budgeted F D] with L ha he
  exact ha.deficiency hc hm he (Avoid.of_small hz (fun p hp =>
    hz'.trans_lt (mem_band.mp hp).2.1)).good

end Disc47
