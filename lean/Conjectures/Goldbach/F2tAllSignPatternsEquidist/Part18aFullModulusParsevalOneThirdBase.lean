import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part14SmoothFactorAndFourRegionAssembly
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part16EndToEndFullSpaceChowla
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17aPolyStratificationAndCounting
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17fGlobalPhaseClosure
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17gRegionIVAndTheorem11Final
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part17hUnconditionalTheorem11Closure
import Mathlib.Analysis.Complex.ExponentialBounds

-- Copyright (c) 2026 CappuChira. MIT License.
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Adapted from Char2Chowla.Part18aFullModulusParsevalOneThird.

open Polynomial Finset

namespace Char2Chowla.Part18a

theorem mem_degreeLT_zero_iff {p : (ZMod 2)[X]} :
    p ∈ Polynomial.degreeLT (ZMod 2) 0 ↔ p = 0 := by
  rw [Polynomial.mem_degreeLT]
  constructor
  · intro h
    by_contra hne
    rw [Polynomial.degree_eq_natDegree hne] at h
    exact not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)) h
  · rintro rfl
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe 0

open Classical in

theorem sum_resChar_full {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (c : Polynomial.degreeLT (ZMod 2) M.natDegree) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      Char2Chowla.Part17d.resChar M (v.1 * c.1)) =
      if c.1 = 0 then (2 : ℤ) ^ M.natDegree else 0 := by
  have hcomm : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      Char2Chowla.Part17d.resChar M (v.1 * c.1)) =
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        Char2Chowla.Part17d.resChar M (c.1 * v.1) :=
    Finset.sum_congr rfl (fun v _ => by rw [mul_comm])
  rw [hcomm, Char2Chowla.Part17g.sum_resChar_subgroup hM h1 (le_refl _) c]
  simp only [Nat.sub_self, mem_degreeLT_zero_iff]

theorem sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {M : Type*} [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

open Classical in

theorem sum_walsh2_sq {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (Char2Chowla.Part17g.walsh2 M G v.1 w.1) ^ 2) =
      (2 : ℤ) ^ (2 * M.natDegree) *
        ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
          ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree, (G a.1 b.1) ^ 2 := by
  set D := Polynomial.degreeLT (ZMod 2) M.natDegree
  set ψ : (ZMod 2)[X] → ℤ := fun X => Char2Chowla.Part17d.resChar M X
  set F : D → D → D → D → D → D → ℤ := fun v w b a b' a' =>
    (G a.1 b.1 * G a'.1 b'.1) * ψ (v.1 * (a.1 + a'.1)) * ψ (w.1 * (b.1 + b'.1))
  have hsq : ∀ v w : D,
      (Char2Chowla.Part17g.walsh2 M G v.1 w.1) ^ 2 =
        ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D, F v w b a b' a' := by
    intro v w
    have hw : Char2Chowla.Part17g.walsh2 M G v.1 w.1 =
        ∑ b : D, ∑ a : D, G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1) := rfl
    rw [hw, sq]
    have hmul : (∑ b : D, ∑ a : D, G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) *
        (∑ b : D, ∑ a : D, G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) =
        ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D,
          (G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) *
            (G a'.1 b'.1 * ψ (v.1 * a'.1) * ψ (w.1 * b'.1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b' _ => ?_)
      rw [Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ => ?_))))
    have hψv : ψ (v.1 * a.1) * ψ (v.1 * a'.1) = ψ (v.1 * (a.1 + a'.1)) := by
      dsimp only [ψ]
      rw [← Char2Chowla.Part17d.resChar_add]
      congr 1
      ring
    have hψw : ψ (w.1 * b.1) * ψ (w.1 * b'.1) = ψ (w.1 * (b.1 + b'.1)) := by
      dsimp only [ψ]
      rw [← Char2Chowla.Part17d.resChar_add]
      congr 1
      ring
    dsimp only [F]
    calc (G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) *
          (G a'.1 b'.1 * ψ (v.1 * a'.1) * ψ (w.1 * b'.1))
        = (G a.1 b.1 * G a'.1 b'.1) * (ψ (v.1 * a.1) * ψ (v.1 * a'.1)) *
            (ψ (w.1 * b.1) * ψ (w.1 * b'.1)) := by ring
      _ = (G a.1 b.1 * G a'.1 b'.1) * ψ (v.1 * (a.1 + a'.1)) *
            ψ (w.1 * (b.1 + b'.1)) := by rw [hψv, hψw]
  have hswap : (∑ v : D, ∑ w : D, ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D, F v w b a b' a') =
      ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D, ∑ v : D, ∑ w : D, F v w b a b' a' := by
    calc (∑ v : D, ∑ w : D, ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D, F v w b a b' a')
        = ∑ v : D, ∑ w : D, ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D, F v w b a b' a' :=
          Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ =>
            sum_swap4 (fun b a b' a' => F v w b a b' a')))
      _ = ∑ b' : D, ∑ a' : D, ∑ v : D, ∑ w : D, ∑ b : D, ∑ a : D, F v w b a b' a' :=
          sum_swap4 (fun v w b' a' => ∑ b : D, ∑ a : D, F v w b a b' a')
      _ = ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D, ∑ v : D, ∑ w : D, F v w b a b' a' :=
          Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ =>
            sum_swap4 (fun v w b a => F v w b a b' a')))
  have hinner : ∀ b a b' a' : D,
      (∑ v : D, ∑ w : D, F v w b a b' a') =
        (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) := by
    intro b a b' a'
    set cA : D := ⟨a.1 + a'.1, add_mem a.2 a'.2⟩
    set cB : D := ⟨b.1 + b'.1, add_mem b.2 b'.2⟩
    have hF : ∀ v w : D, F v w b a b' a' =
        (G a.1 b.1 * G a'.1 b'.1) * (ψ (v.1 * cA.1) * ψ (w.1 * cB.1)) := fun v w => by
      dsimp only [F, cA, cB]
      ring
    have h1' : (∑ v : D, ∑ w : D, F v w b a b' a') =
        (G a.1 b.1 * G a'.1 b'.1) *
          ((∑ v : D, ψ (v.1 * cA.1)) * (∑ w : D, ψ (w.1 * cB.1))) := by
      simp_rw [hF]
      have hA' : (∑ v : D, ∑ w : D,
          (G a.1 b.1 * G a'.1 b'.1) * (ψ (v.1 * cA.1) * ψ (w.1 * cB.1))) =
          (G a.1 b.1 * G a'.1 b'.1) *
            ∑ v : D, ∑ w : D, ψ (v.1 * cA.1) * ψ (w.1 * cB.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
      rw [hA']
      congr 1
      have hB' : (∑ v : D, ∑ w : D, ψ (v.1 * cA.1) * ψ (w.1 * cB.1)) =
          ∑ v : D, ψ (v.1 * cA.1) * ∑ w : D, ψ (w.1 * cB.1) :=
        Finset.sum_congr rfl (fun v _ =>
          (Finset.mul_sum Finset.univ (fun w : D => ψ (w.1 * cB.1)) (ψ (v.1 * cA.1))).symm)
      rw [hB', ← Finset.sum_mul]
    rw [h1']
    have hA : (∑ v : D, ψ (v.1 * cA.1)) =
        if cA.1 = 0 then (2 : ℤ) ^ M.natDegree else 0 := sum_resChar_full hM h1 cA
    have hB : (∑ w : D, ψ (w.1 * cB.1)) =
        if cB.1 = 0 then (2 : ℤ) ^ M.natDegree else 0 := sum_resChar_full hM h1 cB
    rw [hA, hB]
    dsimp only [cA, cB]
    ring
  have hstep : (∑ v : D, ∑ w : D,
      (Char2Chowla.Part17g.walsh2 M G v.1 w.1) ^ 2) =
      ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D,
        (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) := by
    simp_rw [hsq]
    rw [hswap]
    refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ =>
      Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => hinner b a b' a'))))
  rw [hstep]
  have hkill : ∀ b' a' : D,
      (∑ b : D, ∑ a : D,
        (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0)) =
      (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2 := by
    intro b' a'
    have hinner2 : ∀ b : D,
        (∑ a : D, (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0)) =
        (2 : ℤ) ^ M.natDegree * (G a'.1 b.1 * G a'.1 b'.1) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) := by
      intro b
      have hpt : ∀ a : D,
          (G a.1 b.1 * G a'.1 b'.1) *
            (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
            (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) =
          if a = a' then
            (2 : ℤ) ^ M.natDegree * (G a'.1 b.1 * G a'.1 b'.1) *
              (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0)
          else 0 := by
        intro a
        by_cases ha : a = a'
        · subst ha
          have hz : a.1 + a.1 = 0 := (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mpr rfl
          simp only [hz, ↓reduceIte]
          ring
        · have hz : a.1 + a'.1 ≠ 0 := by
            intro h
            exact ha (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h))
          simp only [hz, ha, ↓reduceIte]
          ring
      simp_rw [hpt]
      rw [Finset.sum_ite_eq' Finset.univ a']
      simp
    simp_rw [hinner2]
    have hpt2 : ∀ b : D,
        (2 : ℤ) ^ M.natDegree * (G a'.1 b.1 * G a'.1 b'.1) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) =
        if b = b' then (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2 else 0 := by
      intro b
      by_cases hb : b = b'
      · subst hb
        have hz : b.1 + b.1 = 0 := (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mpr rfl
        simp only [hz, ↓reduceIte]
        ring
      · have hz : b.1 + b'.1 ≠ 0 := by
          intro h
          exact hb (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h))
        simp only [hz, hb, ↓reduceIte]
        ring
    simp_rw [hpt2]
    rw [Finset.sum_ite_eq' Finset.univ b']
    simp
  simp_rw [hkill]
  have h5 : (∑ b' : D, ∑ a' : D, (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2) =
      (2 : ℤ) ^ (2 * M.natDegree) * ∑ a' : D, ∑ b' : D, (G a'.1 b'.1) ^ 2 := by
    have h6 : (∑ b' : D, ∑ a' : D, (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2) =
        (2 : ℤ) ^ (2 * M.natDegree) * ∑ b' : D, ∑ a' : D, (G a'.1 b'.1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b' _ => ?_)
      rw [Finset.mul_sum]
    rw [h6, Finset.sum_comm]
  exact h5

open Classical in

theorem localWalsh_eq_walsh2 (P : (ZMod 2)[X])
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (u t : (ZMod 2)[X]) :
    Char2Chowla.Part17e.localWalsh P χ u t = Char2Chowla.Part17g.walsh2 P (χ P) u t := rfl

open Classical in

theorem sum_abs_localWalsh_le_cube {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hsup : ∀ A B, |χ P A B| ≤ 1) :
    (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Char2Chowla.Part17e.localWalsh P χ u.1 t.1| : ℝ)) ≤
      (2 : ℝ) ^ (3 * P.natDegree) := by
  set D := Polynomial.degreeLT (ZMod 2) P.natDegree
  set n := P.natDegree
  have hchi : (∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2) ≤ (2 : ℤ) ^ (2 * n) := by
    calc (∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2)
        ≤ ∑ _a : D, ∑ _b : D, (1 : ℤ) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
          have hsq : (χ P a.1 b.1) ^ 2 = |χ P a.1 b.1| ^ 2 := (sq_abs _).symm
          rw [hsq]
          have h := hsup a.1 b.1
          nlinarith [abs_nonneg (χ P a.1 b.1)]
      _ = (2 : ℤ) ^ (2 * n) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
          push_cast
          rw [← pow_add, two_mul]
  have hsq : (∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2) ≤
      (2 : ℤ) ^ (4 * n) := by
    have h1' : (∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2) =
        (2 : ℤ) ^ (2 * n) * ∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2 := by
      simp_rw [localWalsh_eq_walsh2]
      exact sum_walsh2_sq hP h1 (χ P)
    rw [h1']
    have h2' : (2 : ℤ) ^ (2 * n) * (∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2) ≤
        (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) :=
      mul_le_mul_of_nonneg_left hchi (by positivity)
    have h3' : (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ (4 * n) := by
      rw [← pow_add]
      congr 1
      omega
    exact h2'.trans_eq h3'

  set S : ℝ := ∑ u : D, ∑ t : D, (|Char2Chowla.Part17e.localWalsh P χ u.1 t.1| : ℝ)
  have hflat : S = ∑ p : D × D,
      (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) :=
    (Fintype.sum_prod_type (fun p : D × D =>
      (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ))).symm
  have hSsq : S ^ 2 ≤ (2 : ℝ) ^ (6 * n) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (D × D))
      (fun p : D × D => (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ))
      (fun _ : D × D => (1 : ℝ))
    have hlhs : (∑ p : D × D,
        (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) * (1 : ℝ)) = S := by
      simp_rw [mul_one]
      exact hflat.symm
    have hrhs1 : (∑ p : D × D,
        (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) ^ 2) ≤ (2 : ℝ) ^ (4 * n) := by
      have hcast : (∑ p : D × D,
          (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) ^ 2) =
          ((∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2 : ℤ) : ℝ) := by
        rw [Fintype.sum_prod_type, Int.cast_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [sq_abs]
        exact (Int.cast_pow _ 2).symm
      rw [hcast]
      have hq : ((∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2 : ℤ) : ℝ) ≤
          (((2 : ℤ) ^ (4 * n) : ℤ) : ℝ) := by exact_mod_cast hsq
      have hq2 : (((2 : ℤ) ^ (4 * n) : ℤ) : ℝ) = (2 : ℝ) ^ (4 * n) := by push_cast; rfl
      exact hq.trans_eq hq2
    have hrhs2 : (∑ _p : D × D, (1 : ℝ) ^ 2) = (2 : ℝ) ^ (2 * n) := by
      simp only [Finset.sum_const, one_pow, nsmul_eq_mul, mul_one]
      rw [Finset.card_univ, Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2]
      push_cast
      rw [← pow_add, two_mul]
    rw [hlhs, hrhs2] at hcs
    have h6 : (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (6 * n) := by
      rw [← pow_add]
      congr 1
      omega
    calc S ^ 2 ≤ (∑ p : D × D,
            (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) ^ 2) * (2 : ℝ) ^ (2 * n) := hcs
      _ ≤ (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_right hrhs1 (by positivity)
      _ = (2 : ℝ) ^ (6 * n) := h6
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _))
  have hc : 0 ≤ (2 : ℝ) ^ (3 * n) := by positivity
  have h6' : (2 : ℝ) ^ (6 * n) = ((2 : ℝ) ^ (3 * n)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [h6'] at hSsq
  by_contra hlt
  have hlt' : (2 : ℝ) ^ (3 * n) < S := lt_of_not_ge hlt
  have hpos : 0 < S - (2 : ℝ) ^ (3 * n) := by linarith
  have hpos2 : 0 < S + (2 : ℝ) ^ (3 * n) := by linarith
  have hmul : 0 < (S - (2 : ℝ) ^ (3 * n)) * (S + (2 : ℝ) ^ (3 * n)) := mul_pos hpos hpos2
  have hexp : (S - (2 : ℝ) ^ (3 * n)) * (S + (2 : ℝ) ^ (3 * n)) =
      S ^ 2 - ((2 : ℝ) ^ (3 * n)) ^ 2 := by ring
  linarith

open Classical in

theorem sum_degreeLT_zero_single (f : Polynomial.degreeLT (ZMod 2) 0 → ℤ) :
    (∑ z : Polynomial.degreeLT (ZMod 2) 0, f z) = f ⟨0, Submodule.zero_mem _⟩ := by
  have huniq : ∀ z : Polynomial.degreeLT (ZMod 2) 0, z = ⟨0, Submodule.zero_mem _⟩ :=
    fun z => Subtype.ext (mem_degreeLT_zero_iff.mp z.2)
  have h : (∑ z : Polynomial.degreeLT (ZMod 2) 0, f z) =
      ∑ _z : Polynomial.degreeLT (ZMod 2) 0, f ⟨0, Submodule.zero_mem _⟩ :=
    Finset.sum_congr rfl (fun z _ => congrArg f (huniq z))
  rw [h, Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
  simp

open Classical in

theorem abs_localWalsh_one (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (x y : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh 1 χ x y| = |χ 1 0 0| := by
  unfold Char2Chowla.Part17e.localWalsh
  rw [Polynomial.natDegree_one]
  simp_rw [sum_degreeLT_zero_single]
  simp only [mul_zero]
  rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]

set_option maxHeartbeats 4000000 in
open Classical in

theorem region_IV_fiber_plancherel_bound_fullModulus
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y)
    (F₁ : Polynomial.degreeLT (ZMod 2) m) (hF₁0 : F₁.1 ≠ 0)
    (hK : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree ≤ m / 2)
    (hmA : (m + 1) / 2 ≤ F₁.1.natDegree)
    (hD₁H : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree +
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ F₁.1.natDegree - (m + 1) / 2)
    (hfrob : Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1) :
    |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      (2 : ℝ) ^ (F₁.1.natDegree + h₀.natDegree) *
        (4 : ℝ) ^ (m / (y + 1)) *
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
  set d : ℕ := F₁.1.natDegree
  set H : (ZMod 2)[X] := Char2Chowla.Part17a.sqfullPart F₁.1
  set M : (ZMod 2)[X] := Char2Chowla.Part17a.sqfreePart F₁.1
  set S' : Finset (ZMod 2)[X] := Char2Chowla.Part17a.irredSupp M
  set mA : ℕ := (m + 1) / 2
  set mB : ℕ := m / 2
  set nA : ℕ := d - mA
  set nB : ℕ := d - mB
  have hmAB : mA + mB = m := by omega
  have hd1 : 1 ≤ d := by omega
  have hF₁monic : F₁.1.Monic := Char2Chowla.Part17a.monic_of_ne_zero hF₁0
  have hM0 : M ≠ 0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1
  have hH0 : H ≠ 0 := Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1
  have hHmonic : H.Monic := Char2Chowla.Part17a.monic_of_ne_zero hH0
  have hfacF : F₁.1 = M * H := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
  have hdegF : d = M.natDegree + H.natDegree := by
    change F₁.1.natDegree = M.natDegree + H.natDegree
    rw [hfacF, Polynomial.natDegree_mul hM0 hH0]
  have hdlt : d < m := Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
  have hK' : H.natDegree ≤ m / 2 := by omega
  have hy1 : 0 < y + 1 := by omega
  have hS'eq : S' = (Char2Chowla.Part17a.irredSupp F₁.1).filter
      (fun P => Char2Chowla.Part17a.mult F₁.1 P = 1) := by
    ext P
    simp only [Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hF₁0]
    constructor
    · rintro ⟨hP, hdvdM⟩
      have hm1 : Char2Chowla.Part17a.mult F₁.1 P = 1 :=
        (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mp hdvdM
      exact ⟨⟨hP, (Char2Chowla.Part17a.dvd_iff_mult_pos hP hF₁0).mpr (by omega)⟩, hm1⟩
    · rintro ⟨⟨hP, _⟩, hm1⟩
      exact ⟨hP, (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mpr hm1⟩
  have hMprod : M = ∏ P ∈ S', P := by
    rw [hS'eq]
    exact Char2Chowla.Part17a.sqfreePart_eq_prod_filter F₁.1
  have hS'prime : ∀ P ∈ S', Prime P := fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'monic : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  have hS'deg : ∀ P ∈ S', 1 ≤ P.natDegree := fun P hP => by
    have := Irreducible.natDegree_pos (hS'prime P hP).irreducible
    omega
  have hS'cop : ∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q := by
    intro P hP Q hQ hne
    have hP0 : P ≠ 0 := (hS'prime P hP).ne_zero
    have hQ0 : Q ≠ 0 := (hS'prime Q hQ).ne_zero
    have hrel : IsRelPrime P Q := by
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hP0]
      intro D hD1 hD2 hDprime
      have heq1 : D = P := Char2Chowla.Part17a.prime_dvd_prime_eq hDprime (hS'prime P hP) hD1
      have heq2 : D = Q := Char2Chowla.Part17a.prime_dvd_prime_eq hDprime (hS'prime Q hQ) hD2
      exact hne (heq1.symm.trans heq2)
    exact hrel.isCoprime
  have hHnotmem : H ∉ S' := by
    intro hmem
    have hPdvd : H ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
    obtain ⟨c, hc⟩ := hPdvd
    obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
    change a₀ * M + b₀ * H = 1 at hab
    have hdvd1 : H ∣ a₀ * M + b₀ * H := ⟨a₀ * c + b₀, by rw [hc]; ring⟩
    rw [hab] at hdvd1
    have hHunit : IsUnit H := isUnit_of_dvd_one hdvd1
    obtain ⟨u, hu⟩ := hHunit
    have hu1 : (u : (ZMod 2)[X]) = 1 := by
      rw [Char2Chowla.Part17a.subsingleton_units_zmod2_poly.elim u 1]; rfl
    have hH11 : H = 1 := by rw [← hu, hu1]
    have hprime : Prime H := hS'prime H hmem
    rw [hH11] at hprime
    exact hprime.not_isUnit isUnit_one
  obtain ⟨chiH, chiP, hHper, hHsup, hPall, hfacbox, hW⟩ := hfrob
  let chiH' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun _ => chiH
  let φ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => chiH A B * ∏ P ∈ S', chiP P A B
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) mA) (b : Polynomial.degreeLT (ZMod 2) mB),
      Char2Chowla.Part17d.boxTermAB h₀ F₁.1 (a.1 + Char2Chowla.Part17d.aShift m)
        (b.1 + Char2Chowla.Part17d.bShift m) =
      ((φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m) : ℤ) : ℝ) := by
    intro a b
    set F₀ : Char2Chowla.Part16.MonicDeg m :=
      (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).symm (a, b)
    have hF₀ : Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm F₀ = (a, b) :=
      (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).apply_symm_apply (a, b)
    have h1 : Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m = a.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA ×
        Polynomial.degreeLT (ZMod 2) mB => q.1.1) hF₀
    have h2 : Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part17d.bShift m = b.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA ×
        Polynomial.degreeLT (ZMod 2) mB => q.2.1) hF₀
    have hA : a.1 + Char2Chowla.Part17d.aShift m = Char2Chowla.Part5.split0 F₀.1 := by
      rw [← h1, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have hB : b.1 + Char2Chowla.Part17d.bShift m = Char2Chowla.Part5.split1 F₀.1 := by
      rw [← h2, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hA, hB, ← Char2Chowla.Part17d.boxTerm_eq_boxTermAB m h₀ F₀ F₁]
    unfold Char2Chowla.Part16.boxTerm
    have hfac := hfacbox F₀
    dsimp only [φ]
    rw [hfac]
  set T : ℤ := ∑ a : Polynomial.degreeLT (ZMod 2) mA, ∑ b : Polynomial.degreeLT (ZMod 2) mB,
    φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m)
  have hT : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁) =
      (T : ℝ) := by
    rw [Char2Chowla.Part17d.sum_boxTerm_eq_sum_frobBox m hm h₀ F₁]
    dsimp only [T]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))
  have hφper : ∀ A B, φ A B = φ (A %ₘ F₁.1) (B %ₘ F₁.1) := by
    intro A B
    dsimp only [φ]
    have hdvdH : H ∣ F₁.1 := ⟨M, hfacF.trans (mul_comm M H)⟩
    have hH1 : chiH A B = chiH (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      calc chiH A B = chiH (A %ₘ H) (B %ₘ H) := hHper A B
        _ = chiH ((A %ₘ F₁.1) %ₘ H) ((B %ₘ F₁.1) %ₘ H) := by
            have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := A)
            have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := B)
            rw [h1, h2]
        _ = chiH (A %ₘ F₁.1) (B %ₘ F₁.1) := (hHper (A %ₘ F₁.1) (B %ₘ F₁.1)).symm
    have hP1 : (∏ P ∈ S', chiP P A B) = ∏ P ∈ S', chiP P (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hdvdP : P ∣ F₁.1 := by
        have h1 : P ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
        exact dvd_trans h1 ⟨H, hfacF⟩
      calc chiP P A B = chiP P (A %ₘ P) (B %ₘ P) := (hPall P hP).1 A B
        _ = chiP P ((A %ₘ F₁.1) %ₘ P) ((B %ₘ F₁.1) %ₘ P) := by
            have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP
              (a := A)
            have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP
              (a := B)
            rw [h1, h2]
        _ = chiP P (A %ₘ F₁.1) (B %ₘ F₁.1) := ((hPall P hP).1 (A %ₘ F₁.1) (B %ₘ F₁.1)).symm
    rw [hH1, hP1]
  set R : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1 *
      Char2Chowla.Part17d.resChar F₁.1 (v.1 * Char2Chowla.Part17d.aShift m) *
      Char2Chowla.Part17d.resChar F₁.1 (w.1 * Char2Chowla.Part17d.bShift m)
  have hinvZ : (2 : ℤ) ^ (2 * d) * T = (2 : ℤ) ^ (mA + mB) * R :=
    Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hF₁monic hd1 φ hφper hmA (by omega : mB ≤ d)
      (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
  have hinv : (2 : ℝ) ^ (2 * d) * (T : ℝ) = (2 : ℝ) ^ (mA + mB) * (R : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hinvZ
    push_cast at h
    exact h
  have hwalsh : ∃ e : (ZMod 2)[X] → (ZMod 2)[X],
      (∀ P ∈ S', ∃ Q, (e P * Q) %ₘ P = 1) ∧
      (1 ≤ H.natDegree → ∃ Q, (e H * Q) %ₘ H = 1) ∧
      ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F₁.1 φ v w| ≤
        |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| *
          ∏ P ∈ S',
            |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
    by_cases hH1' : 1 ≤ H.natDegree
    · let χ' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P => if P = H then chiH else chiP P
      have hmonic' : ∀ P ∈ insert H S', P.Monic := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hHmonic
        · exact hS'monic P hP'
      have hdeg' : ∀ P ∈ insert H S', 1 ≤ P.natDegree := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hH1'
        · exact hS'deg P hP'
      have hcop' : ∀ P ∈ insert H S', ∀ Q ∈ insert H S', P ≠ Q → IsCoprime P Q := by
        intro P hP Q hQ hne
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact absurd rfl hne
          · have hQdvdM : Q ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R) hQ'
            obtain ⟨c, hc⟩ := hQdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨b₀, a₀ * c, ?_⟩
            rw [hc] at hab
            linear_combination hab
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · have hPdvdM : P ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R) hP'
            obtain ⟨c, hc⟩ := hPdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨a₀ * c, b₀, ?_⟩
            rw [hc] at hab
            linear_combination hab
          · exact hS'cop P hP' Q hQ' hne
      have hper' : ∀ P ∈ insert H S', ∀ A B, χ' P A B = χ' P (A %ₘ P) (B %ₘ P) := by
        intro P hP A B
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · simp only [χ', ↓reduceIte]; exact hHper A B
        · have hne : P ≠ H := fun h => hHnotmem (h ▸ hP')
          simp only [χ', hne, ↓reduceIte]; exact (hPall P hP').1 A B
      have hprod' : ∏ P ∈ insert H S', P = F₁.1 := by
        rw [Finset.prod_insert hHnotmem, ← hMprod, hfacF, mul_comm]
      have hχ'prod : ∀ A B, ∏ P ∈ insert H S', χ' P A B = φ A B := by
        intro A B
        rw [Finset.prod_insert hHnotmem]
        dsimp only [χ', φ]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hne : P ≠ H := fun h => hHnotmem (h ▸ hP)
        simp only [hne, ↓reduceIte]
      obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization
        (insert H S') χ' hmonic' hdeg' hcop' hper'
      refine ⟨e, fun P hP => he P (Finset.mem_insert_of_mem hP),
        fun _ => he H (Finset.mem_insert_self H S'), fun v w => ?_⟩
      have hcw : Char2Chowla.Part17g.walsh2 F₁.1 φ v w =
          Char2Chowla.Part17e.crtWalsh (insert H S') χ' v w := by
        unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh
        have hdeg'2 : F₁.1.natDegree = (∏ P ∈ insert H S', P).natDegree :=
          congrArg Polynomial.natDegree hprod'.symm
        rw [hdeg'2, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [hχ'prod a.1 b.1]
        exact (congrArg (fun q : (ZMod 2)[X] =>
          φ a.1 b.1 * Char2Chowla.Part17d.resChar q (v * a.1) *
            Char2Chowla.Part17d.resChar q (w * b.1)) hprod').symm
      rw [hcw, hfac' v w, Finset.prod_insert hHnotmem, abs_mul, Finset.abs_prod]
      have hHfac : |Char2Chowla.Part17e.localWalsh H χ' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| =
          |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| := by
        have hχH : χ' H = chiH := by dsimp only [χ']; simp
        unfold Char2Chowla.Part17e.localWalsh
        simp_rw [hχH]
        rfl
      have hS'eq' : (∏ P ∈ S',
          |Char2Chowla.Part17e.localWalsh P χ' ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) =
          ∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hne : P ≠ H := fun h => hHnotmem (h ▸ hP)
        have hP'' : χ' P = chiP P := funext (fun X => funext (fun Y => by
          dsimp only [χ']
          simp only [hne, ↓reduceIte]))
        unfold Char2Chowla.Part17e.localWalsh
        rw [hP'']
      rw [hHfac, hS'eq']
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      set c₀ : ℤ := chiH 0 0
      have hφ1 : ∀ A B, φ A B = c₀ * ∏ P ∈ S', chiP P A B := by
        intro A B
        dsimp only [φ]
        have hH0' : chiH A B = c₀ := by
          have hHper' : chiH A B = chiH (A %ₘ H) (B %ₘ H) := hHper A B
          rw [hHper', hH11, Polynomial.modByMonic_one, Polynomial.modByMonic_one]
        rw [hH0']
      have hMeq : ∏ P ∈ S', P = F₁.1 := by rw [← hMprod, hfacF, hH11, mul_one]
      obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S' chiP
        hS'monic hS'deg hS'cop (fun P hP => (hPall P hP).1)
      refine ⟨e, he, fun h => absurd h (by omega), fun v w => ?_⟩
      have hcw : Char2Chowla.Part17g.walsh2 F₁.1 φ v w =
          c₀ * Char2Chowla.Part17e.crtWalsh S' chiP v w := by
        unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh
        have hMdeg : F₁.1.natDegree = (∏ P ∈ S', P).natDegree :=
          congrArg Polynomial.natDegree hMeq.symm
        rw [hMdeg, Finset.sum_comm]
        have h1 : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              φ a.1 b.1 * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
            ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hφ1 a.1 b.1]
          ring
        rw [h1]
        have h2 : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
            c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
            c₀ * ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1) := by
          rw [Finset.mul_sum]
        rw [h2, hMeq]
      rw [hcw, hfac' v w, abs_mul, Finset.abs_prod]
      have hc₀ : |c₀| =
          |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| := by
        rw [hH11, abs_localWalsh_one]
      rw [hc₀]
  obtain ⟨e, he, heH, hwalsh⟩ := hwalsh
  let g : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P v w =>
    |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
  let gH : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun v w =>
    |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)|
  set Bad : Finset (ZMod 2)[X] := S'.filter (fun P => P ∣ h₀)
  set D₁ : Finset (ZMod 2)[X] := S'.filter (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
  set D₂ : Finset (ZMod 2)[X] := S'.filter (fun P => ¬ (P ∣ h₀) ∧ ¬ (P.natDegree ≤ y))
  set sumBad : ℕ := ∑ P ∈ Bad, P.natDegree
  set sumD₁ : ℕ := ∑ P ∈ D₁, P.natDegree
  set sumD₂ : ℕ := ∑ P ∈ D₂, P.natDegree
  have hS'split : S' = Bad ∪ (D₁ ∪ D₂) := by
    ext P
    simp only [Bad, D₁, D₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP
      by_cases hp : P ∣ h₀
      · exact Or.inl ⟨hP, hp⟩
      · by_cases hq : P.natDegree ≤ y
        · exact Or.inr (Or.inl ⟨hP, hp, hq⟩)
        · exact Or.inr (Or.inr ⟨hP, hp, hq⟩)
    · rintro (⟨hP, _⟩ | ⟨hP, _, _⟩ | ⟨hP, _, _⟩) <;> exact hP
  have hdisj1 : Disjoint Bad (D₁ ∪ D₂) := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    simp only [Bad, D₁, D₂, Finset.mem_filter, Finset.mem_union] at hP1 hP2
    rcases hP2 with h2 | h2
    · exact h2.2.1 hP1.2
    · exact h2.2.1 hP1.2
  have hdisj2 : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    simp only [D₁, D₂, Finset.mem_filter] at hP1 hP2
    exact hP2.2.2 hP1.2.2
  have hsumS' : sumBad + sumD₁ + sumD₂ = ∑ P ∈ S', P.natDegree := by
    rw [hS'split, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    dsimp only [sumBad, sumD₁, sumD₂]
    ring
  have hsumM : ∑ P ∈ S', P.natDegree = M.natDegree := by
    have h1 : M.natDegree = (∏ P ∈ S', P).natDegree := congrArg Polynomial.natDegree hMprod
    rw [h1, Polynomial.natDegree_prod_of_monic S' (fun P => P) hS'monic]
  have hpb : ∀ v w : (ZMod 2)[X], ∏ P ∈ S', g P v w ≤
      (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        ∏ P ∈ D₁, g P v w := by
    intro v w
    rw [Char2Chowla.Part17g.prod_split_three S' (fun P => P ∣ h₀) (fun P => P.natDegree ≤ y)
      (fun P => g P v w)]
    have hBad : ∏ P ∈ Bad, g P v w ≤ (2 : ℤ) ^ (2 * sumBad) := by
      calc ∏ P ∈ Bad, g P v w ≤ ∏ P ∈ Bad, (2 : ℤ) ^ (2 * P.natDegree) :=
            Finset.prod_le_prod₀ (fun P _ => abs_nonneg _) (fun P hP => by
              show |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
                (2 : ℤ) ^ (2 * P.natDegree)
              exact Char2Chowla.Part17g.abs_localWalsh_le_card_sq chiP
                ((hPall P (Finset.mem_filter.mp hP).1).2) ((v * e P) %ₘ P) ((w * e P) %ₘ P))
        _ = (2 : ℤ) ^ (∑ P ∈ Bad, 2 * P.natDegree) :=
            Finset.prod_pow_eq_pow_sum Bad (fun P => 2 * P.natDegree) 2
        _ = (2 : ℤ) ^ (2 * sumBad) := by rw [← Finset.mul_sum]
    have hD₂b : ∏ P ∈ D₂, g P v w ≤ (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) := by
      calc ∏ P ∈ D₂, g P v w ≤ ∏ P ∈ D₂, (4 * (2 : ℤ) ^ P.natDegree) :=
            Finset.prod_le_prod₀ (fun P _ => abs_nonneg _) (fun P hP => by
              obtain ⟨hP, hnot, _⟩ := Finset.mem_filter.mp hP
              have hb : Char2Chowla.Part17g.LocalWalshBounds P chiP := hW P hP hnot
              show |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
                4 * (2 : ℤ) ^ P.natDegree
              exact Char2Chowla.Part17g.abs_localWalsh_le_four (hS'monic P hP) (hS'deg P hP)
                (hS'prime P hP).irreducible chiP hb ((v * e P) %ₘ P) ((w * e P) %ₘ P))
        _ = (∏ _P ∈ D₂, (4 : ℤ)) * ∏ P ∈ D₂, (2 : ℤ) ^ P.natDegree := Finset.prod_mul_distrib
        _ = (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ sumD₂ := by
            rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum D₂ (fun P => P.natDegree) 2]
    have h12 : (∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w) ≤
        (2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w) :=
      mul_le_mul_of_nonneg_right hBad (Finset.prod_nonneg (fun P _ => abs_nonneg _))
    have h123 : ((∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w)) * (∏ P ∈ D₂, g P v w) ≤
        ((2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w)) *
          ((4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)) :=
      mul_le_mul h12 hD₂b (Finset.prod_nonneg (fun P _ => abs_nonneg _))
        (mul_nonneg (by positivity) (Finset.prod_nonneg (fun P _ => abs_nonneg _)))
    calc ((∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w)) * (∏ P ∈ D₂, g P v w)
        ≤ ((2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w)) *
            ((4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)) := h123
      _ = (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ∏ P ∈ D₁, g P v w := by ring
  have hprod_bound : ∀ v w : (ZMod 2)[X], gH v w * ∏ P ∈ S', g P v w ≤
      (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        (gH v w * ∏ P ∈ D₁, g P v w) := by
    intro v w
    have hgnn : 0 ≤ gH v w := abs_nonneg _
    calc gH v w * ∏ P ∈ S', g P v w
        ≤ gH v w * ((2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ∏ P ∈ D₁, g P v w) := mul_le_mul_of_nonneg_left (hpb v w) hgnn
      _ = (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            (gH v w * ∏ P ∈ D₁, g P v w) := by ring
  have hδ₁ : (∏ P ∈ D₁, P).natDegree = sumD₁ := by
    rw [Polynomial.natDegree_prod_of_monic D₁ (fun P => P)
      (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
  have hδ₁sm : sumD₁ ≤ (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree := by
    have hdvd : ∏ P ∈ D₁, P ∣ Char2Chowla.Part17a.smoothAllPart y F₁.1 := by
      unfold Char2Chowla.Part17a.smoothAllPart
      rw [Char2Chowla.Part17a.prod_primes_dvd_iff D₁
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1)]
      intro P hP
      obtain ⟨hP', _, hdeg⟩ := Finset.mem_filter.mp hP
      have hmem : P ∈ (Char2Chowla.Part17a.irredSupp F₁.1).filter
          (fun P => P.natDegree ≤ y) := by
        refine Finset.mem_filter.mpr ⟨?_, hdeg⟩
        rw [hS'eq] at hP'
        exact (Finset.mem_filter.mp hP').1
      exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
    obtain ⟨Q, hQ⟩ := hdvd
    have hsm0 : Char2Chowla.Part17a.smoothAllPart y F₁.1 ≠ 0 := by
      unfold Char2Chowla.Part17a.smoothAllPart
      refine Finset.prod_ne_zero_iff.mpr (fun P hP =>
        (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
    have hD₁monic : (∏ P ∈ D₁, P).Monic :=
      monic_prod_of_monic D₁ (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hsm0 hQ
    have hdegQ : (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree =
        (∏ P ∈ D₁, P).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hD₁monic.ne_zero hQ0]
    omega
  have hD₁HdegA : H.natDegree + sumD₁ ≤ nA := by omega
  have hD₁HdegB : H.natDegree + sumD₁ ≤ nB := by omega
  have hδ₁nA : sumD₁ ≤ nA := by omega
  have hδ₁nB : sumD₁ ≤ nB := by omega

  have hLH : (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
        |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1|) ≤ (2 : ℤ) ^ (3 * H.natDegree) := by
    by_cases hH1' : 1 ≤ H.natDegree
    · have h := sum_abs_localWalsh_le_cube hHmonic hH1' (fun _ => chiH) hHsup
      exact_mod_cast h
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      rw [hH11, Polynomial.natDegree_one]
      simp_rw [abs_localWalsh_one, sum_degreeLT_zero_single]
      simpa using hHsup 0 0
  have hfib : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
      gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) ≤
      (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
        ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
    by_cases hH1' : 1 ≤ H.natDegree
    · have hHne : H ∉ D₁ := fun h => hHnotmem (Finset.mem_filter.mp h).1
      have hinsdeg : (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := by
        rw [Finset.prod_insert hHne,
          Polynomial.natDegree_mul hH0
            (Finset.prod_ne_zero_iff.mpr (fun P hP =>
              (hS'prime P (Finset.mem_filter.mp hP).1).ne_zero)),
          hδ₁]
      have hmonic'' : ∀ P ∈ insert H D₁, P.Monic := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hHmonic
        · exact hS'monic P (Finset.mem_filter.mp hP').1
      have hdeg'' : ∀ P ∈ insert H D₁, 1 ≤ P.natDegree := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hH1'
        · exact hS'deg P (Finset.mem_filter.mp hP').1
      have hcop'' : ∀ P ∈ insert H D₁, ∀ Q ∈ insert H D₁, P ≠ Q → IsCoprime P Q := by
        intro P hP Q hQ hne
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact absurd rfl hne
          · have hQdvdM : Q ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R)
                (Finset.mem_filter.mp hQ').1
            obtain ⟨c, hc⟩ := hQdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨b₀, a₀ * c, ?_⟩
            rw [hc] at hab
            linear_combination hab
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · have hPdvdM : P ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R)
                (Finset.mem_filter.mp hP').1
            obtain ⟨c, hc⟩ := hPdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨a₀ * c, b₀, ?_⟩
            rw [hc] at hab
            linear_combination hab
          · exact hS'cop P (Finset.mem_filter.mp hP').1 Q (Finset.mem_filter.mp hQ').1 hne
      have he'' : ∀ P ∈ insert H D₁, ∃ Q, (e P * Q) %ₘ P = 1 := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact heH hH1'
        · exact he P (Finset.mem_filter.mp hP').1
      let χ'' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P =>
        if P = H then chiH else chiP P
      have hχH : χ'' H = chiH := by dsimp only [χ'']; simp
      have hLw : ∀ u t : (ZMod 2)[X],
          |Char2Chowla.Part17e.localWalsh H χ'' u t| =
            |Char2Chowla.Part17e.localWalsh H chiH' u t| := by
        intro u t
        unfold Char2Chowla.Part17e.localWalsh
        simp_rw [hχH]
        rfl
      have hLw' : ∀ P ∈ D₁, ∀ u t : (ZMod 2)[X],
          |Char2Chowla.Part17e.localWalsh P χ'' u t| =
            |Char2Chowla.Part17e.localWalsh P chiP u t| := by
        intro P hP u t
        have hne : P ≠ H := fun h => hHne (h ▸ hP)
        have hP'' : χ'' P = chiP P := funext (fun X => funext (fun Y => by
          dsimp only [χ'']
          simp only [hne, ↓reduceIte]))
        unfold Char2Chowla.Part17e.localWalsh
        simp_rw [hP'']
      have hnA' : (∏ P ∈ insert H D₁, P).natDegree ≤ nA := by
        calc (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := hinsdeg
          _ ≤ nA := hD₁HdegA
      have hnB' : (∏ P ∈ insert H D₁, P).natDegree ≤ nB := by
        calc (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := hinsdeg
          _ ≤ nB := hD₁HdegB
      have h := Char2Chowla.Part17g.sum_prod_unit_modByMonic_two (insert H D₁)
        hmonic'' hdeg'' hcop'' e he'' hnA' hnB'
        (fun P u t => |Char2Chowla.Part17e.localWalsh P χ'' u t|)
      rw [hinsdeg] at h
      have hlhs : (∑ v : Polynomial.degreeLT (ZMod 2) nA,
          ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ insert H D₁,
              |Char2Chowla.Part17e.localWalsh P χ'' ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)|) =
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 := by
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
        rw [Finset.prod_insert hHne]
        have h1 : |Char2Chowla.Part17e.localWalsh H χ'' ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| =
            gH v.1 w.1 := hLw _ _
        rw [h1]
        exact congrArg (gH v.1 w.1 * ·)
          (Finset.prod_congr rfl (fun P hP => hLw' P hP _ _))
      have hrhs : (∏ P ∈ insert H D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |Char2Chowla.Part17e.localWalsh P χ'' u.1 t.1|) =
          (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
              |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1|) *
          ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
        rw [Finset.prod_insert hHne]
        have h1 : (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
              |Char2Chowla.Part17e.localWalsh H χ'' u.1 t.1|) =
            ∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
                |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1| :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => hLw u.1 t.1))
        have h2 : (∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |Char2Chowla.Part17e.localWalsh P χ'' u.1 t.1|) =
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| :=
          Finset.prod_congr rfl (fun P hP => Finset.sum_congr rfl (fun u _ =>
            Finset.sum_congr rfl (fun t _ => hLw' P hP u.1 t.1)))
        rw [h1, h2]
      rw [hlhs, hrhs] at h
      calc (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)
          = (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) *
              ((∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
                  |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1|) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|) := h
        _ ≤ (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) *
              ((2 : ℤ) ^ (3 * H.natDegree) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hLH (Finset.prod_nonneg (fun P _ =>
                Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)))))
              (by positivity)
        _ = (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by ring
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      have h0 : (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) =
          (2 : ℤ) ^ (nA + nB - 2 * sumD₁) := by
        rw [hH11, Polynomial.natDegree_one]
        simp
      have h3 : (2 : ℤ) ^ (3 * H.natDegree) = 1 := by
        rw [hH11, Polynomial.natDegree_one]
        simp
      have hgH1 : ∀ v w : (ZMod 2)[X], gH v w ≤ 1 := by
        intro v w
        dsimp only [gH]
        rw [hH11, abs_localWalsh_one]
        exact hHsup 0 0
      have hnA' : (∏ P ∈ D₁, P).natDegree ≤ nA := by
        calc (∏ P ∈ D₁, P).natDegree = sumD₁ := hδ₁
          _ ≤ nA := hδ₁nA
      have hnB' : (∏ P ∈ D₁, P).natDegree ≤ nB := by
        calc (∏ P ∈ D₁, P).natDegree = sumD₁ := hδ₁
          _ ≤ nB := hδ₁nB
      have h := Char2Chowla.Part17g.sum_prod_unit_modByMonic_two D₁
        (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
        (fun P hP => hS'deg P (Finset.mem_filter.mp hP).1)
        (fun P hP Q hQ hne => hS'cop P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hne)
        e (fun P hP => he P (Finset.mem_filter.mp hP).1) hnA' hnB'
        (fun P u t => |Char2Chowla.Part17e.localWalsh P chiP u t|)
      rw [hδ₁] at h
      calc (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)
          ≤ ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              (1 : ℤ) * ∏ P ∈ D₁, g P v.1 w.1 := by
            refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => ?_))
            exact mul_le_mul_of_nonneg_right (hgH1 v.1 w.1)
              (Finset.prod_nonneg (fun P _ => abs_nonneg _))
        _ = ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P)
                ((w.1 * e P) %ₘ P)| := by
            refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => one_mul _))
        _ = (2 : ℤ) ^ (nA + nB - 2 * sumD₁) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := h
        _ = (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
            rw [h0, h3, mul_one]
  set K : ℤ := ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
      |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|
  have hK : (K : ℝ) ≤ (2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁) := by
    have h1 : (K : ℝ) ≤ ∏ P ∈ D₁, ((2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree)) := by
      have hcast : (K : ℝ) = ∏ P ∈ D₁,
          (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |((Char2Chowla.Part17e.localWalsh P chiP u.1 t.1 : ℤ) : ℝ)|) := by
        dsimp only [K]
        push_cast
        rfl
      rw [hcast]
      have hpt : ∀ P ∈ D₁, (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |((Char2Chowla.Part17e.localWalsh P chiP u.1 t.1 : ℤ) : ℝ)|) ≤
          (2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
        intro P hP
        obtain ⟨hP, hnot, _⟩ := Finset.mem_filter.mp hP
        have hb : Char2Chowla.Part17g.LocalWalshBounds P chiP := hW P hP hnot
        exact Char2Chowla.Part17g.sum_abs_localWalsh_le (hS'monic P hP) (hS'deg P hP)
          (hS'prime P hP).irreducible chiP hb
      refine Finset.prod_le_prod₀
        (fun P _ => Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)))
        (fun P hP => hpt P hP)
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum D₁ (fun P => 3 * P.natDegree) 2] at h1
    have h2 : (∑ P ∈ D₁, 3 * P.natDegree) = 3 * sumD₁ := by rw [← Finset.mul_sum]
    rw [h2] at h1
    exact h1
  set W : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    |Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1|
  have hsumZ : W ≤ (2 : ℤ) ^ (2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
      3 * H.natDegree) * (4 : ℤ) ^ (D₂.card) * K := by
    have h1 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        |Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1|) ≤
        ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          gH v.1 w.1 * ∏ P ∈ S', g P v.1 w.1 := by
      refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hwalsh v.1 w.1))
    have h2 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        gH v.1 w.1 * ∏ P ∈ S', g P v.1 w.1) ≤
        (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 := by
      set C : ℤ := (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)
      have h2' : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          gH v.1 w.1 * ∏ P ∈ S', g P v.1 w.1) ≤
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            (C * (gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hprod_bound v.1 w.1))
      have h3 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          C * (gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)) =
          C * ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 := by
        have h3a : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            C * (gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)) =
            ∑ v : Polynomial.degreeLT (ZMod 2) nA,
              C * ∑ w : Polynomial.degreeLT (ZMod 2) nB,
                gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 :=
          Finset.sum_congr rfl (fun v _ =>
            (Finset.mul_sum Finset.univ (fun w : Polynomial.degreeLT (ZMod 2) nB =>
              gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) C).symm)
        exact h3a.trans ((Finset.mul_sum Finset.univ
          (fun v : Polynomial.degreeLT (ZMod 2) nA =>
            ∑ w : Polynomial.degreeLT (ZMod 2) nB, gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) C).symm)
      exact h2'.trans (le_of_eq h3)
    have h3 : (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) ≤
        (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) * K) :=
      mul_le_mul_of_nonneg_left hfib (by positivity)
    have h4 : (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) * K) =
        (2 : ℤ) ^ (2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
          3 * H.natDegree) * (4 : ℤ) ^ (D₂.card) * K := by
      dsimp only [K]
      have h5 : (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|) =
          ((2 : ℤ) ^ (2 * sumBad) * (2 : ℤ) ^ (sumD₂) *
            (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree)) *
            (4 : ℤ) ^ (D₂.card) *
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by ring
      rw [h5, ← pow_add, ← pow_add, ← pow_add]
    exact h1.trans (h2.trans (h3.trans (le_of_eq h4)))
  have hsumR : (W : ℝ) ≤
      (2 : ℝ) ^ (2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
        3 * H.natDegree) *
        (4 : ℝ) ^ (D₂.card) * (K : ℝ) := by
    exact_mod_cast hsumZ
  have habsT : |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := by
    have h1 : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| = (2 : ℝ) ^ (mA + mB) * |(R : ℝ)| := by
      have h := congrArg (abs : ℝ → ℝ) hinv
      rw [abs_mul, abs_mul] at h
      have hp1 : |(2 : ℝ) ^ (2 * d)| = (2 : ℝ) ^ (2 * d) := abs_of_pos (pow_pos (by norm_num) _)
      have hp2 : |(2 : ℝ) ^ (mA + mB)| = (2 : ℝ) ^ (mA + mB) :=
        abs_of_pos (pow_pos (by norm_num) _)
      rw [hp1, hp2] at h
      exact h
    have h2 : |(R : ℝ)| ≤ (W : ℝ) := by
      have h := Char2Chowla.Part17g.abs_sum_walsh2_phase_le (M := F₁.1) (n₁ := nA) (n₂ := nB) φ
        (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
      dsimp only [R, W]
      rw [← Int.cast_abs]
      exact Int.cast_le.mpr h
    have h3 : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := by
      calc (2 : ℝ) ^ (2 * d) * |(T : ℝ)| = (2 : ℝ) ^ (mA + mB) * |(R : ℝ)| := h1
        _ ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := pow_pos (by norm_num) _
    rw [le_div_iff₀ hpos]
    calc |(T : ℝ)| * (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (2 * d) * |(T : ℝ)| := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := h3
  have hfinal : |(T : ℝ)| ≤
      (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ (D₂.card) * (2 / 3 : ℝ) ^ (D₁.card) := by
    set E : ℕ := 2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
      3 * H.natDegree
    have hE : mA + mB + E + 3 * sumD₁ = 2 * d + (d + sumBad) := by omega
    calc |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := habsT
      _ ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) * (K : ℝ)) /
            (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsumR (pow_nonneg (by norm_num) _))
            (pow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) *
            ((2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hK (mul_nonneg (pow_nonneg (by norm_num) _)
                (pow_nonneg (by norm_num) _)))
              (pow_nonneg (by norm_num) _))
            (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ (D₂.card) *
            (2 / 3 : ℝ) ^ (D₁.card) := by
          have h5 : (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) *
              ((2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) =
              ((2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) / (2 : ℝ) ^ (2 * d)) *
                (4 : ℝ) ^ (D₂.card) * (2 / 3 : ℝ) ^ (D₁.card) := by ring
          rw [h5]
          have h6 : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) /
              (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (d + sumBad) := by
            have h2d : (2 : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ (by norm_num)
            have hE' : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) =
                (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + sumBad) := by
              rw [← pow_add, ← pow_add, hE, pow_add]
            rw [hE']
            have h6a : (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + sumBad) / (2 : ℝ) ^ (2 * d) =
                (2 : ℝ) ^ (d + sumBad) * (2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ (2 * d) := by
              rw [mul_comm ((2 : ℝ) ^ (2 * d)) ((2 : ℝ) ^ (d + sumBad))]
            exact h6a.trans (mul_div_cancel_right₀ _ h2d)
          rw [h6]
  have hsumBad_le : sumBad ≤ h₀.natDegree := by
    set G₀ : (ZMod 2)[X] := ∏ P ∈ Bad, P
    have hG₀monic : G₀.Monic :=
      monic_prod_of_monic Bad (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hdvd : G₀ ∣ h₀ := by
      rw [Char2Chowla.Part17a.prod_primes_dvd_iff Bad
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) h₀]
      intro P hP
      exact (Finset.mem_filter.mp hP).2
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hh₀ hQ
    have hdegQ : h₀.natDegree = G₀.natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hG₀monic.ne_zero hQ0]
    have hG₀deg : G₀.natDegree = sumBad := by
      rw [Polynomial.natDegree_prod_of_monic Bad (fun P => P)
        (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
    omega
  have hD₂card : D₂.card * (y + 1) ≤ sumD₂ := by
    have h1' : ∀ P ∈ D₂, y + 1 ≤ P.natDegree := fun P hP => by
      obtain ⟨_, _, hlt⟩ := Finset.mem_filter.mp hP
      omega
    calc D₂.card * (y + 1) = D₂.card • (y + 1) := (nsmul_eq_mul D₂.card (y + 1)).symm
      _ = ∑ _P ∈ D₂, (y + 1) := (Finset.sum_const (y + 1)).symm
      _ ≤ ∑ P ∈ D₂, P.natDegree := Finset.sum_le_sum h1'
  have hD₂div : D₂.card ≤ m / (y + 1) := by
    rw [Nat.le_div_iff_mul_le hy1]
    omega
  have hD₁card : D₁.card = Char2Chowla.Part17a.omegaSmoothGood y h₀ M := by
    have hD₁eq : D₁ = (Char2Chowla.Part17a.smoothPrimes y \
        Char2Chowla.Part17a.badPrimes y h₀).filter (fun P => P ∣ M) := by
      ext P
      simp only [D₁, Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
        Char2Chowla.Part17a.mem_smoothPrimes,
        Char2Chowla.Part17a.badPrimes, Finset.mem_sdiff,
        Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0]
      constructor
      · rintro ⟨⟨hP, hdvdM⟩, hnot, hdeg⟩
        exact ⟨⟨⟨hP.irreducible, hdeg⟩, fun h => hnot h.2⟩, hdvdM⟩
      · rintro ⟨⟨⟨hirr, hdeg⟩, hnot⟩, hdvdM⟩
        exact ⟨⟨Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hirr, hdvdM⟩,
          fun h => hnot ⟨⟨hirr, hdeg⟩, h⟩, hdeg⟩
    unfold Char2Chowla.Part17a.omegaSmoothGood
    rw [hD₁eq]
  rw [hT]
  calc |(T : ℝ)| ≤ (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ (D₂.card) *
        (2 / 3 : ℝ) ^ (D₁.card) := hfinal
    _ ≤ (2 : ℝ) ^ (d + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by
        have hA : (2 : ℝ) ^ (d + sumBad) ≤ (2 : ℝ) ^ (d + h₀.natDegree) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hB : (4 : ℝ) ^ (D₂.card) ≤ (4 : ℝ) ^ (m / (y + 1)) :=
          pow_le_pow_right₀ (by norm_num) hD₂div
        have hC : (2 / 3 : ℝ) ^ (D₁.card) =
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by rw [hD₁card]
        rw [hC]
        exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) (le_refl _)
          (by positivity) (by positivity)

open Classical in

noncomputable def regionIVStratumFull (m k h hstar y : ℕ) :
    Finset (Polynomial.degreeLT (ZMod 2) m) :=
  Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
    F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
      (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h ∧
      (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
        (m - k) - (m + 1) / 2 - hstar)

open Classical in
theorem mem_regionIVStratumFull {m k h hstar y : ℕ}
    {F₁ : Polynomial.degreeLT (ZMod 2) m} :
    F₁ ∈ regionIVStratumFull m k h hstar y ↔
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          (m - k) - (m + 1) / 2 - hstar := by
  simp [regionIVStratumFull]

theorem sum_rpow_neg_two (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(2 * (k : ℝ)))) ≤
      (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ (-(2 : ℝ))
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    norm_num
  have hpt : ∀ k : ℕ, (2 : ℝ) ^ (-(2 * (k : ℝ))) = r ^ k := by
    intro k
    dsimp only [r]
    have h1 : -(2 * (k : ℝ)) = (-(2 : ℝ)) * (k : ℝ) := by ring
    rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [hpt]
  have hIcc : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, ← Finset.sum_Ico_add' (fun k : ℕ => r ^ k) 0 K 1]
  rw [← Finset.range_eq_Ico]
  have hsum : (∑ i ∈ Finset.range K, r ^ (i + 1)) = r * ∑ i ∈ Finset.range K, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_add, pow_one, mul_comm]
  rw [hsum]
  calc r * ∑ i ∈ Finset.range K, r ^ i
      ≤ r * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left (Char2Chowla.Part17a.geom_range_sum_le hr0 hr1 K) hr0
    _ ≤ 1 * (1 - r)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = (1 - r)⁻¹ := one_mul _

theorem sum_rpow_neg_half (hstar : ℕ) :
    (∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hpt : ∀ h : ℕ, (2 : ℝ) ^ (-(h : ℝ) / 2) = r ^ h := by
    intro h
    dsimp only [r]
    have h1 : -(h : ℝ) / 2 = (-(1 / 2 : ℝ)) * (h : ℝ) := by ring
    rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [hpt]
  exact Char2Chowla.Part17a.geom_range_sum_le hr0 hr1 (hstar + 1)

theorem weight_sum_fullModulus (K hstar : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
  have hpt : ∀ k h : ℕ, (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) =
      (2 : ℝ) ^ (-(2 * (k : ℝ))) * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
    intro k h
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hK := sum_rpow_neg_two K
  have hh := sum_rpow_neg_half hstar
  have hpos : 0 ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
    refine inv_nonneg.mpr ?_
    have : (2 : ℝ) ^ (-(2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      norm_num
    linarith
  calc (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(2 * (k : ℝ)))) *
        ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(h : ℝ) / 2)
      ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
          ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(h : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg (fun h _ => by positivity))
    _ ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hh hpos
    _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by ring

set_option maxHeartbeats 4000000 in
open Classical in

theorem region_IV_stratum_bound_fullModulus (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    {m k h hstar y : ℕ} (hm : 1 ≤ m) (hy : 2 ≤ y) (hkh : k + h ≤ m)
    (hh0 : h + h₀.natDegree ≤ m / 2) (hmA : (m + 1) / 2 ≤ m - k) (hhs : h ≤ hstar)
    (hks : hstar + k ≤ m / 2)
    (hfrob : ∀ F₁ ∈ regionIVStratumFull m k h hstar y,
      Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ F₁ ∈ regionIVStratumFull m k h hstar y,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
  set S : Finset (Polynomial.degreeLT (ZMod 2) m) := regionIVStratumFull m k h hstar y
  set d₁ : ℕ := m - k - h
  set Sq : Finset (Char2Chowla.Part16.MonicDeg h) :=
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
      (fun H => Char2Chowla.Part17a.IsSquarefull H.1)
  set Sq' : Finset (ZMod 2)[X] := Sq.map ⟨Subtype.val, Subtype.val_injective⟩
  have hfib : ∀ F₁ ∈ S,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
        (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
            (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, hsm⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hd : F₁.1.natDegree = m - k := by omega
    have hD₁H : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree +
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
        F₁.1.natDegree - (m + 1) / 2 := by
      rw [hd, hh]
      calc h + (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree
          ≤ h + ((m - k) - (m + 1) / 2 - hstar) := Nat.add_le_add_left hsm h
        _ ≤ hstar + ((m - k) - (m + 1) / 2 - hstar) := Nat.add_le_add_right hhs _
        _ = (m - k) - (m + 1) / 2 := by omega
    have hb := region_IV_fiber_plancherel_bound_fullModulus h₀ hh₀ hm (by omega : 1 ≤ y) F₁ hF₁0
      (by omega : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree ≤ m / 2)
      (by omega : (m + 1) / 2 ≤ F₁.1.natDegree) hD₁H (hfrob F₁ hF₁)
    rwa [hd] at hb
  have h1 : (∑ F₁ ∈ S,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
          (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    calc (∑ F₁ ∈ S,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ F₁ ∈ S, ((2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
              (Char2Chowla.Part17a.sqfreePart F₁.1))) := Finset.sum_le_sum hfib
      _ = (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
              (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
          rw [Finset.mul_sum]
  have hHsq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (Char2Chowla.Part17a.sqfullPart F₁.1).Monic :=
    fun F₁ => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)
  have hMsq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (Char2Chowla.Part17a.sqfreePart F₁.1).Monic :=
    fun F₁ => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
  have hdegF : ∀ F₁ ∈ S, F₁.1.natDegree = m - k := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, _, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    omega
  have hdegM : ∀ F₁ ∈ S,
      (Char2Chowla.Part17a.sqfreePart F₁.1).natDegree = d₁ := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hfac := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
    have hmul := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
      (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)] at hmul
    have hd := hdegF F₁ hF₁
    omega
  let g : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] :=
    fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1, Char2Chowla.Part17a.sqfreePart F₁.1)
  have hmaps : ∀ F₁ ∈ S, g F₁ ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁ := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨⟨Char2Chowla.Part17a.sqfullPart F₁.1, hHsq F₁, hh⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Char2Chowla.Part17a.sqfullPart_isSquarefull F₁.1⟩
    · exact Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hMsq F₁, hdegM F₁ hF₁⟩
  have hinj : ∀ F₁ ∈ S, ∀ G ∈ S, g F₁ = g G → F₁ = G := by
    intro F₁ hF₁ G hG h
    obtain ⟨h1', h2'⟩ := Prod.mk.inj h
    have hF₁0 : F₁.1 ≠ 0 := (Finset.mem_filter.mp hF₁).2.1
    have hG0 : G.1 ≠ 0 := (Finset.mem_filter.mp hG).2.1
    apply Subtype.ext
    calc F₁.1 = Char2Chowla.Part17a.sqfreePart F₁.1 * Char2Chowla.Part17a.sqfullPart F₁.1 :=
          Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
      _ = Char2Chowla.Part17a.sqfreePart G.1 * Char2Chowla.Part17a.sqfullPart G.1 := by
          rw [h1', h2']
      _ = G.1 := (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hG0).symm
  have h2 : (∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
      (Char2Chowla.Part17a.sqfreePart F₁.1))) ≤
      ∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2) := by
    have himg : (∑ p ∈ S.image g, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
        ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
          (Char2Chowla.Part17a.sqfreePart F₁.1)) :=
      (Finset.sum_image (fun F₁ hF₁ G hG h => hinj F₁ hF₁ G hG h)).trans
        (Finset.sum_congr rfl (fun F₁ _ => rfl))
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr (fun F₁ hF₁ => hmaps F₁ hF₁))
      (fun p _ _ => by positivity)
  have h3 : (∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
      (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
    rw [Finset.sum_product]
    have hX : (∑ M₁ ∈ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁)) =
        ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
      rw [Char2Chowla.Part17a.monicFinset, Finset.sum_map]
      rfl
    have hY : (∑ x ∈ Sq', ∑ y_1 ∈ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (x, y_1).2)) =
        ∑ _x ∈ Sq', ∑ M₁ ∈ Char2Chowla.Part17a.monicFinset d₁,
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun M₁ _ => rfl))
    rw [hY, hX, Finset.sum_const, nsmul_eq_mul]
    have hcard : Sq'.card = Sq.card := Finset.card_map _
    rw [hcard]
  have h4 : (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) ≤
      (2 : ℝ) ^ d₁ *
        ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
          (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
          (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
        + Real.exp (Real.exp 1) * (y : ℝ) *
          Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
    have h := Char2Chowla.Part17a.smooth_factor_average_zmod2 hy h₀ hh₀ (c := (2 / 3 : ℝ))
      (by norm_num) (by norm_num) hα0 hα1 d₁
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d₁ := by positivity
    have hne : (2 : ℝ) ^ d₁ ≠ 0 := hpos.ne'
    calc (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1))
        = (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) *
            ((2 : ℝ) ^ d₁ * (1 / (2 : ℝ) ^ d₁)) := by
          rw [mul_one_div_cancel hne, mul_one]
      _ = (2 : ℝ) ^ d₁ * ((1 / (2 : ℝ) ^ d₁) *
            ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
              (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) := by ring
      _ ≤ (2 : ℝ) ^ d₁ *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : (Sq.card : ℝ) ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2) :=
    Char2Chowla.Part17a.sqfull_monic_card_bound h
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have h6 : (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) ≤
      ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
        ((2 : ℝ) ^ d₁ *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) :=
    mul_le_mul h5 h4 (Finset.sum_nonneg (fun M₁ _ => by positivity))
      (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity))
  calc (∑ F₁ ∈ S,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
            (Char2Chowla.Part17a.sqfreePart F₁.1)) := h1
    _ ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) :=
        mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) (by positivity)
    _ ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ d₁ *
              ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
                (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
                (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
              + Real.exp (Real.exp 1) * (y : ℝ) *
                Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))))) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
        ring

end Char2Chowla.Part18a
