import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import New.Main

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts.CuResidueRaw.
For the positive translate we reverse the two frequencies of the pool variable.
The kernel acting on the difference of products keeps its original sign.
-/

open Finset MeasureTheory Complex
open scoped BigOperators Classical

noncomputable section
namespace ADouble.MA

def residueRaw (h : ℕ) (Y : ℝ) (q j_arc : ℕ) (ω : ℝ) (a b m n r s : ℕ) : ℂ :=
  if (b * m * n) % h = (a * r * s) % h then
    GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((b * m * n) / h) % q : ℕ) : ℝ)) *
    star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((a * r * s) / h) % q : ℕ) : ℝ))) *
    GoldbachVaughan.eC ((-(j_arc : ℝ) / (q : ℝ) + -ω / Y) * (b : ℝ)) *
    star (GoldbachVaughan.eC ((-(j_arc : ℝ) / (q : ℝ) + -ω / Y) * (a : ℝ))) *
    ((GoldbachMod8a.q5e ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) /
      ((h : ℝ) * Y)) : ℂ) *
      GoldbachVaughan.eC (-(ω / ((h : ℝ) * Y)) *
        (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ)))
  else 0

lemma residueRaw_continuous (h : ℕ) (Y : ℝ) (q j_arc a b m n r s : ℕ) :
    Continuous (fun ω => residueRaw h Y q j_arc ω a b m n r s) := by
  unfold residueRaw
  split_ifs
  · unfold GoldbachVaughan.eC
    fun_prop
  · exact continuous_const

private lemma eC_sub (x y : ℝ) : GoldbachVaughan.eC (x - y) = GoldbachVaughan.eC x * star (GoldbachVaughan.eC y) := by
  unfold GoldbachVaughan.eC
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

private lemma eC_int_add_eq (x : ℝ) (k : ℤ) : GoldbachVaughan.eC (x + (k : ℝ)) = GoldbachVaughan.eC x := by
  unfold GoldbachVaughan.eC
  have harg : 2 * Real.pi * Complex.I * ((x + (k : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]


set_option maxHeartbeats 1200000 in
theorem residue_q5f {h : ℕ} (hh : 1 ≤ h) {A0 L_maj Y : ℝ} (hY_pos : 0 < Y)
    (hd : ∀ K : ℤ,
    (∫ φ in GoldbachVaughan.q4r A0 L_maj Y, GoldbachVaughan.eC (φ * (K : ℝ))) =
      (Y : ℂ)⁻¹ *
        ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
          ∑ j ∈ (range q).filter (fun j => j.Coprime q),
            ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
              GoldbachVaughan.eC (((j : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ)))
    (a b m n r s : ℕ) :
    GoldbachMod8a.q5f h A0 L_maj Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) =
      (Y : ℂ)⁻¹ *
        ∑ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
          ∑ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
            ∫ ω in Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
              residueRaw h Y q j_arc ω a b m n r s := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  unfold residueRaw
  set u : ℕ := b * m * n
  set v : ℕ := a * r * s
  set t : ℤ := (u : ℤ) - (v : ℤ)
  have ht_eq : ((b * m * n : ℤ) - (a * r * s : ℤ)) = t := by dsimp [t, u, v]
  rw [ht_eq]
  unfold GoldbachMod8a.q5f
  have hqb7 := GoldbachVaughan.qb7 hh (GoldbachVaughan.q4r A0 L_maj Y)
    (GoldbachVaughan.q9j A0 L_maj Y) (GoldbachVaughan.q62 A0 L_maj Y) t (a : ℤ) (b : ℤ)
  have hqb7_lhs :
      (∫ θ in GoldbachVaughan.q8w h A0 L_maj Y, GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * ((b : ℝ) - (a : ℝ))))) =
      if (h : ℤ) ∣ t then
        ∫ φ in GoldbachVaughan.q4r A0 L_maj Y, GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - (b : ℝ) + (a : ℝ)))
      else 0 := by
    have harg : (fun θ : ℝ => GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * ((b : ℝ) - (a : ℝ))))) =
        fun θ : ℝ => GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * (((b : ℤ) : ℝ) - ((a : ℤ) : ℝ)))) := by
      funext θ; push_cast; rfl
    have harg2 : (fun φ : ℝ => GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - (b : ℝ) + (a : ℝ)))) =
        fun φ : ℝ => GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - ((b : ℤ) : ℝ) + ((a : ℤ) : ℝ))) := by
      funext φ; push_cast; rfl
    rw [harg, harg2]
    exact hqb7
  have hdvd_iff : (h : ℤ) ∣ t ↔ u % h = v % h := by
    dsimp only [t]
    constructor
    · intro hd
      have hmod : (u : ℤ) % (h : ℤ) = (v : ℤ) % (h : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
      have h1 : ((u % h : ℕ) : ℤ) = (u : ℤ) % (h : ℤ) := by norm_cast
      have h2 : ((v % h : ℕ) : ℤ) = (v : ℤ) % (h : ℤ) := by norm_cast
      exact_mod_cast h1.trans (hmod.trans h2.symm)
    · intro heq
      have hu := Nat.div_add_mod u h
      have hv := Nat.div_add_mod v h
      refine ⟨(u / h : ℕ) - (v / h : ℕ), ?_⟩
      have hu' : (h : ℤ) * ((u / h : ℕ) : ℤ) + ((u % h : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast hu
      have hv' : (h : ℤ) * ((v / h : ℕ) : ℤ) + ((v % h : ℕ) : ℤ) = (v : ℤ) := by exact_mod_cast hv
      have heq' : ((u % h : ℕ) : ℤ) = ((v % h : ℕ) : ℤ) := by exact_mod_cast heq
      linarith
  have hq5f_cast :
      (∫ θ in GoldbachVaughan.q8w h A0 L_maj Y,
        GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * (((b : ℤ) : ℝ) - ((a : ℤ) : ℝ))))) =
      (∫ θ in GoldbachVaughan.q8w h A0 L_maj Y,
        GoldbachVaughan.eC (θ * ((t : ℝ) + (h : ℝ) * ((b : ℝ) - (a : ℝ))))) := by
    simp only [Int.cast_natCast]
  rw [hq5f_cast, hqb7_lhs]
  by_cases hmod : u % h = v % h
  · have hdvd : (h : ℤ) ∣ t := hdvd_iff.mpr hmod
    simp only [hdvd, hmod, ↓reduceIte]
    let K : ℤ := -(t / (h : ℤ)) - (b : ℤ) + (a : ℤ)
    have hK_eq : (fun φ : ℝ => GoldbachVaughan.eC (φ * (-((t / (h : ℤ) : ℤ) : ℝ) - (b : ℝ) + (a : ℝ)))) =
        fun φ : ℝ => GoldbachVaughan.eC (φ * (K : ℝ)) := by
      funext φ; dsimp only [K]; push_cast; ring_nf
    rw [hK_eq, hd K]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j_arc _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
    have ht_div : (t / (h : ℤ) : ℤ) = ((u / h : ℕ) : ℤ) - ((v / h : ℕ) : ℤ) := by
      have hu := Nat.div_add_mod u h
      have hv := Nat.div_add_mod v h
      have hteq : t = (h : ℤ) * (((u / h : ℕ) : ℤ) - ((v / h : ℕ) : ℤ)) := by
        have hu' : (h : ℤ) * ((u / h : ℕ) : ℤ) + ((u % h : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast hu
        have hv' : (h : ℤ) * ((v / h : ℕ) : ℤ) + ((v % h : ℕ) : ℤ) = (v : ℤ) := by exact_mod_cast hv
        have heq' : ((u % h : ℕ) : ℤ) = ((v % h : ℕ) : ℤ) := by exact_mod_cast hmod
        dsimp only [t]; linarith
      rw [hteq, Int.mul_ediv_cancel_left _ (by omega : (h : ℤ) ≠ 0)]
    have ht_real : (t : ℝ) / (h : ℝ) = ((t / (h : ℤ) : ℤ) : ℝ) := by
      obtain ⟨k0, hk0⟩ := hdvd
      rw [hk0, Int.mul_ediv_cancel_left _ (by omega : (h : ℤ) ≠ 0)]
      push_cast; field_simp [hh_pos.ne']
    have heC_j :
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ)) * (-((t / (h : ℤ) : ℤ) : ℝ))) =
        GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((u / h) % q : ℕ) : ℝ))) *
        star (GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * ((((v / h) % q : ℕ) : ℝ)))) := by
      rw [← eC_sub, ht_div]
      have hu_div := Nat.div_add_mod (u / h) q
      have hv_div := Nat.div_add_mod (v / h) q
      let k_int : ℤ := -(j_arc : ℤ) * ((((u / h) / q : ℕ) : ℤ) - (((v / h) / q : ℕ) : ℤ))
      have hdiff : ((j_arc : ℝ) / (q : ℝ)) * (-((((u / h : ℕ) : ℤ) - ((v / h : ℕ) : ℤ) : ℤ) : ℝ)) =
          (-(j_arc : ℝ) / (q : ℝ) * (((u / h) % q : ℕ) : ℝ) -
            -(j_arc : ℝ) / (q : ℝ) * (((v / h) % q : ℕ) : ℝ)) + (k_int : ℝ) := by
        have huR : ((u / h : ℕ) : ℝ) = (q : ℝ) * (((u / h) / q : ℕ) : ℝ) + (((u / h) % q : ℕ) : ℝ) := by
          exact_mod_cast hu_div.symm
        have hvR : ((v / h : ℕ) : ℝ) = (q : ℝ) * (((v / h) / q : ℕ) : ℝ) + (((v / h) % q : ℕ) : ℝ) := by
          exact_mod_cast hv_div.symm
        dsimp only [k_int]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]; rw [huR, hvR]; field_simp [hq_pos.ne']; ring
      rw [hdiff, eC_int_add_eq]
    have harg_split :
        ((j_arc : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ) =
          ((j_arc : ℝ) / (q : ℝ)) * (-((t / (h : ℤ) : ℤ) : ℝ)) +
          ((-(j_arc : ℝ) / (q : ℝ) + -ω / Y) * (b : ℝ) - (-(j_arc : ℝ) / (q : ℝ) + -ω / Y) * (a : ℝ)) +
          (-(ω / ((h : ℝ) * Y)) * (t : ℝ)) := by
      dsimp only [K]; push_cast; rw [← ht_real]; field_simp [hh_pos.ne', hY_pos.ne']; ring
    rw [harg_split, GoldbachVaughan.qj1, GoldbachVaughan.qj1, heC_j, eC_sub]
    ring
  · have hndvd : ¬ ((h : ℤ) ∣ t) := mt hdvd_iff.mp hmod
    simp [hndvd, hmod]

end ADouble.MA
end
