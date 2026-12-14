import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.BadSide

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Alignment.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def Aligned (H : Idl) (r : R) (B : ℝ) (u : Bool) : Prop :=
  ∃ F D : Idl, H=F*D ∧ Channel F D r ∧ Complete B D ∧ Mode u F

theorem Complete.not_two (h : Complete B D) (hb : 2 ≤ B) : ¬ D ∣ prin 2 := by
  let q := rootId (0 : ZMod 3) (by decide)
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
    (hr : ∀ p : Idl, Prime p → ell p ≤ B → ¬p ∣ prin r) (u : Bool) :
    Aligned H r B u := by
  refine ⟨1,H,(one_mul _).symm,⟨one_ne_zero,hn,one_dvd _,?_,hc.not_two hb⟩,
    hc,Or.inl rfl⟩
  intro p hp hd
  rw [one_mul]
  exact hr p hp (ha p hp hd)

theorem pick (z : R) (hb : 2 ≤ B) :
    ∃ (H : Idl) (r : R), H ≠ 0 ∧ Below B H ∧
      Aligned H r B false ∧ Aligned H (z-r) B true := by
  let s := (primes B).erase ram
  let H := modulus s
  let D := ram * md s
  have hs : ∀ p ∈ s, Prime p ∧ p ≠ ram :=
    fun _ hp => ⟨(mem_primes.mp (mem_erase.mp hp).2).1,(mem_erase.mp hp).1⟩
  have hq (p : Idl) (hp : Prime p) (he : ell p ≤ B) (hn : p ≠ ram) : p ∈ s :=
    mem_erase.mpr ⟨hn,mem_primes.mpr ⟨hp,he⟩⟩
  have hn : H ≠ 0 := modulus_nz hs
  have he : H = ram*D := by unfold H D modulus md;rw [sq,mul_assoc]
  have hd : D ∣ H := he.symm ▸ dvd_mul_left D ram
  have hp : Primes s := fun _ h => (hs _ h).1
  have hc : Complete B D := by
    intro p h ht
    by_cases ha : p = ram
    · rw [ha];exact dvd_mul_right ..
    exact ((hp.mem h).mpr (hq _ h ht ha)).trans (dvd_mul_left ..)
  have hc' : Complete B H := fun p h ht => (hc p h ht).trans hd
  have ht : Below B H := by
    intro p h hv
    by_contra! hx
    have hne : p ≠ ram := by rintro rfl; linarith [ell_ram]
    have hu := modulus_coprime hs h hne (fun hc => hx.not_ge (mem_primes.mp
      (mem_erase.mp hc).2).2)
    exact h.not_isUnit (hu.symm.isUnit_of_dvd hv)
  obtain ⟨w,hw⟩ := presieve z hs
  obtain ⟨r,hr⟩ := red_surj H w
  obtain ⟨h₁,h₂,h₃⟩ := hw r hr
  refine ⟨H,r,hn,ht,?_,free_line hn hb ht hc' ?_ true⟩
  · by_cases ha : ram ∣ prin r
    · refine ⟨ram,D,he,⟨ram_nz,ne_zero_of_dvd_ne_zero hn hd,ha,?_,hc.not_two hb⟩,
        hc,Or.inr ⟨rfl,rfl⟩⟩
      intro p h hv hj
      by_cases h' : p = ram
      · rw [h',← sq] at hj
        exact h₁ hj
      exact (h₃ p (hq p h (ht p h (hv.trans hd)) h')).1 ((dvd_mul_left ..).trans hj)
    refine free_line hn hb ht hc' ?_ false
    intro p h hh
    by_cases h' : p = ram
    · rwa [h']
    exact (h₃ p (hq p h hh h')).1
  intro p h hh
  by_cases h' : p = ram
  · rwa [h']
  exact (h₃ p (hq p h hh h')).2

theorem Aligned.bound (h : Aligned H r B u) (hb : Sieve.Base B)
    (hl : Below B H) (hz : prin z ≠ 0) (hz' : ell (prin z) ≤ B) :
    ∀ᶠ L in atTop, ((deficient H r z B L).card:ℝ) ≤
      (104/100*allowance u+2/1000) * jointTerm H B L := by
  obtain ⟨F,D,rfl,hf,hc,hm⟩ := h
  have h₁ : ell F ≤ 1 := by
    rcases hm with rfl|⟨_,rfl⟩
    · rw [ell_one];norm_num
    exact ell_ram.le
  filter_upwards [stage hf hb h₁ hl,Stage.budgeted F D] with L ha he
  exact ha.deficiency hc hm he (Avoid.of_small hz (fun p hp =>
    hz'.trans_lt (mem_band.mp hp).2.1)).good

end Irred21
