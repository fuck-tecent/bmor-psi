import Mathlib
import Conjectures.Goldbach.F2tPart25bAnfSarnakMu.Part25b3GeneralANFSarnak

-- The statement is the bounded-ANF Sarnak disjointness theorem
-- `C2C25b.Part25b3.thm_sarnak_bounded_anf_disjointness`, adapted from
-- CappuChira/fq-char2-full-chowla-collapse (work by nap and CappuChira, MIT License,
-- Copyright (c) 2026 CappuChira); see the imported modules. This file only transports the
-- coefficient-space formulation of the task to the upstream polynomial formulation.

namespace GoldbachF2tPart25bBridge

open Polynomial

noncomputable def degreeLTEquivFun2 (n : ℕ) :
    Polynomial.degreeLT (ZMod 2) n ≃ (Fin n → ZMod 2) where
  toFun p i := p.1.coeff i.1
  invFun f := ⟨∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ i.1, by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr (fun i _ => ?_)
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (f i)) ?_
    exact WithBot.coe_lt_coe.mpr i.2⟩
  left_inv p := Subtype.ext (by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have : ¬ k = j.1 := fun h => hjk (Fin.ext h.symm)
        rw [ite_eq_right this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero])]
      have hmem := Polynomial.mem_degreeLT.mp p.2
      exact ((Polynomial.degree_lt_iff_coeff_zero p.1 n).mp hmem k (by omega)).symm)
  right_inv f := funext fun i => by
    dsimp only
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : ¬ i.1 = j.1 := fun h => hji (Fin.ext h.symm)
      rw [ite_eq_right this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def degreeLTEquivMonicDeg2 (n : ℕ) :
    Polynomial.degreeLT (ZMod 2) n ≃ C2C25b.Part16.MonicDeg n where
  toFun r := ⟨Polynomial.X ^ n + r.1, by
    have hlt : r.1.degree < (Polynomial.X ^ n : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r.2
    refine ⟨(Polynomial.monic_X_pow n).add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩
  invFun F := ⟨F.1 - Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn
      have hlc : F.1.coeff k = 1 := by
        have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
      rw [ite_eq_left rfl, hlc, sub_self]
    · rw [ite_eq_right hkn, sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)]⟩
  left_inv r := Subtype.ext (by ring)
  right_inv F := Subtype.ext (by ring)

/-- Coefficient vector below degree `n`, as an additive map. -/
noncomputable def coefVec (n : ℕ) : (ZMod 2)[X] →+ (Fin n → ZMod 2) :=
  AddMonoidHom.mk' (fun G j => G.coeff j) (fun a b => by funext j; simp)

theorem coefVec_monic (n : ℕ) (c : Fin n → ZMod 2) :
    coefVec n (((degreeLTEquivMonicDeg2 n) ((degreeLTEquivFun2 n).symm c)).1) = c := by
  have h1 : coefVec n (((degreeLTEquivMonicDeg2 n) ((degreeLTEquivFun2 n).symm c)).1) =
      degreeLTEquivFun2 n ((degreeLTEquivFun2 n).symm c) := by
    funext j
    show (Polynomial.X ^ n + ((degreeLTEquivFun2 n).symm c).1).coeff j = _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by have := j.2; omega), zero_add]
    rfl
  rw [h1, Equiv.apply_symm_apply]

end GoldbachF2tPart25bBridge

open GoldbachF2tPart25bBridge Polynomial in
theorem Conjectures.Goldbach.F2tPart25bAnfSarnakMu : (∀ (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∃ C : ℝ, 0 < C ∧ ∀ (n D : ℕ), 1 ≤ n → 1 ≤ D → ∀ (Φ : (Fin n → ZMod 2) → ZMod 2), (∀ (ds : Fin (D + 1) → (Fin n → ZMod 2)) (x : Fin n → ZMod 2), (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ j : Fin (D + 1), if ε j then ds j else 0)) = 0) → let muZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (1 / (2 : ℝ) ^ n) * |∑ c : Fin n → ZMod 2, ((∏ i : Fin L, muZ2 (monicZ2 n c + h i) : ℤ) : ℝ) * (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤ C * (2 : ℝ) ^ D / (n : ℝ)) := by
  classical
  intro L hL h hinj
  obtain ⟨C, hC, hb⟩ := C2C25b.Part25b3.thm_sarnak_bounded_anf_disjointness L hL h hinj
  refine ⟨C, hC, ?_⟩
  intro n D hn hD Φ hΦ muZ2 monicZ2
  have hmu : ∀ F, muZ2 F = C2C25b.Part5.muZMod2 F := by
    intro F
    simp only [muZ2, C2C25b.Part5.muZMod2, UniqueFactorizationMonoid.moebius,
      UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map]
  let Ψ : (ZMod 2)[X] → ZMod 2 := fun G => Φ (coefVec n G)
  have hΨ : C2C25b.Part25b1.ANFDegreeLe D Ψ := by
    intro ds x
    have := hΦ (fun i => coefVec n (ds i)) (coefVec n x)
    rw [← this]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [Ψ, map_add, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  let e : (Fin n → ZMod 2) ≃ C2C25b.Part16.MonicDeg n :=
    (degreeLTEquivFun2 n).symm.trans (degreeLTEquivMonicDeg2 n)
  have key : (∑ c : Fin n → ZMod 2, ((∏ i : Fin L, muZ2 (monicZ2 n c + h i) : ℤ) : ℝ) *
      (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))) =
      ∑ F : C2C25b.Part16.MonicDeg n, C2C25b.Part25b2A.boolPhase Ψ F.1 *
        ((∏ i : Fin L, C2C25b.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ) := by
    apply Fintype.sum_equiv e
    intro c
    have hΨc : Ψ (e c).1 = Φ c := by
      show Φ (coefVec n (((degreeLTEquivMonicDeg2 n) ((degreeLTEquivFun2 n).symm c)).1)) = Φ c
      rw [coefVec_monic]
    rw [C2C25b.Part25b2A.boolPhase, hΨc, mul_comm]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hmu]
    rfl
  have hle := C2C25b.Part25b2.abs_twistedAvg_le_fibreMaxPhaseL1 h n D Ψ hΨ
  rw [key, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2:ℝ)^n)] at *
  exact (le_of_eq_of_le rfl hle).trans (hb n D hn hD)
