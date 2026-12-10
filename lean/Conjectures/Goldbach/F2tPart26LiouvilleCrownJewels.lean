import Mathlib
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part25b3Gen26e
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part26fno

-- One-point Liouville lambda Crown Jewels B & C over F_2[T] (Theorem 1.6(ii), Parts 26a-26p)
-- and their supporting modules are adapted from work by nap and CappuChira:
-- https://github.com/CappuChira/fq-char2-full-chowla-collapse/tree/765ef4ebd7a438c2b149939b82ec99f6fffbb600/lean/Char2Chowla
-- Copyright (c) 2026 CappuChira. MIT License.
-- The bridge below specializes Part26.thm_liouville_sarnak_bounded_anf (extending D = 0 via
-- anf_mono to D = 1 with factor 2) and Part26.thm_liouville_bdh_level_one to coefficient vectors.

namespace GoldbachF2tPart26Bridge

open Polynomial Finset Char2Chowla

private lemma degLT_equiv_symm_val (d : ℕ) (f : Fin d → ZMod 2) :
    ((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).1 =
      ∑ j : Fin d, Polynomial.C (f j) * Polynomial.X ^ (j : ℕ) := by
  ext n
  rw [Part11.coeff_finset_sum]
  by_cases hn : n < d
  · have hcoef : (((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).1).coeff n = f ⟨n, hn⟩ := by
      have h := congr_fun ((Polynomial.degreeLTEquiv (ZMod 2) d).apply_symm_apply f) ⟨n, hn⟩
      simpa [Polynomial.degreeLTEquiv] using h
    rw [hcoef]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hdeg : (((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).1).coeff n = 0 := by
      have hmem := ((Polynomial.degreeLTEquiv (ZMod 2) d).symm f).2
      rw [Polynomial.mem_degreeLT] at hmem
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hmem (Nat.cast_le.mpr (le_of_not_gt hn)))
    rw [hdeg]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]

private lemma monic_equiv_symm_val (n : ℕ) (c : Fin n → ZMod 2) :
    ((@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n).symm
      ((Polynomial.degreeLTEquiv (ZMod 2) n).symm c)).1 =
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
  change Polynomial.X ^ n + ((Polynomial.degreeLTEquiv (ZMod 2) n).symm c).1 = _
  rw [degLT_equiv_symm_val]

private def coeffProj (n : ℕ) : Polynomial (ZMod 2) →+ (Fin n → ZMod 2) where
  toFun F j := F.coeff (j : ℕ)
  map_zero' := by funext j; simp
  map_add' F G := by funext j; simp

private lemma coeffProj_monic (n : ℕ) (c : Fin n → ZMod 2) :
    coeffProj n (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = c := by
  funext i
  change (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) = c i
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt i.2), zero_add,
    Part11.coeff_finset_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma anf_pullback_addHom {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {D : ℕ} {Φ : W → ZMod 2}
    (hΦ : ∀ (ds : Fin (D + 1) → W) (x : W),
      (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ j : Fin (D + 1), if ε j then ds j else 0)) = 0)
    (L : V →+ W) :
    Part25b1.ANFDegreeLe D (fun x => Φ (L x)) := by
  intro ds x
  have h := hΦ (fun j => L (ds j)) (L x)
  rw [← h]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  dsimp only
  congr 1
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hε : ε j = true
  · simp [hε]
  · simp [hε]

end GoldbachF2tPart26Bridge

open GoldbachF2tPart26Bridge Char2Chowla in
theorem Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels : ((∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (n D : ℕ) (Φ : (Fin n → ZMod 2) → ZMod 2), (∀ (ds : Fin (D + 1) → (Fin n → ZMod 2)) (x : Fin n → ZMod 2), (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ j : Fin (D + 1), if ε j then ds j else 0)) = 0) → let lamZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card); let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (1 / (2 : ℝ) ^ n) * |∑ c : Fin n → ZMod 2, (lamZ2 (monicZ2 n c) : ℝ) * (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤ C₁ * (2 : ℝ) ^ D / ((n : ℝ) + 1)) ∧ (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n D : ℕ), 1 ≤ D → D < n → let lamZ2 : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card); let monicZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTZ2 : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (1 / (2 : ℝ) ^ (2 * n)) * ∑ qC : Fin D → ZMod 2, ∑ aC : Fin D → ZMod 2, ((∑ fC ∈ @Finset.filter (Fin n → ZMod 2) (fun fC => monicZ2 D qC ∣ (monicZ2 n fC - degLTZ2 D aC)) (Classical.decPred _) Finset.univ, lamZ2 (monicZ2 n fC) : ℤ) : ℝ) ^ 2 ≤ C₂ * ((2 : ℝ) ^ ((D : ℤ) - (n : ℤ)) + Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)))) := by
  classical
  have hlam : ∀ F : Polynomial (ZMod 2),
      @ite ℤ (F = 0) (Classical.propDecidable _) 0
        ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) =
      Part26.lambdaZMod2 F := fun F => by
    by_cases hF : F = 0
    · simp only [Part26.lambdaZMod2, hF, ↓reduceIte]
    · simp only [Part26.lambdaZMod2, hF, ↓reduceIte,
        UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map]
  constructor
  · obtain ⟨C, hC, hmain⟩ := Part26.thm_liouville_sarnak_bounded_anf
    refine ⟨2 * C, by positivity, fun n D Φ hΦ => ?_⟩
    intro lamZ2 monicZ2
    let Ψ : Polynomial (ZMod 2) → ZMod 2 := fun F => Φ (coeffProj n F)
    have hΨ : Part25b1.ANFDegreeLe D Ψ := anf_pullback_addHom hΦ (coeffProj n)
    let e : (Fin n → ZMod 2) ≃ Part16.MonicDeg n :=
      (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm.trans
        (@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n).symm
    have hsum : (∑ c : Fin n → ZMod 2, (lamZ2 (monicZ2 n c) : ℝ) * (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))) =
        ∑ F : Part16.MonicDeg n, Part25b2A.boolPhase Ψ F.1 * (Part26.lambdaZMod2 F.1 : ℝ) := by
      refine Fintype.sum_equiv e _ _ (fun c => ?_)
      have hec : (e c).1 = monicZ2 n c := monic_equiv_symm_val n c
      dsimp only [lamZ2]
      rw [hec, hlam (monicZ2 n c), mul_comm]
      congr 1
      simp only [Part25b2A.boolPhase, Ψ, monicZ2, coeffProj_monic]
    rw [hsum]
    have hbd : |∑ F : Part16.MonicDeg n, Part25b2A.boolPhase Ψ F.1 * (Part26.lambdaZMod2 F.1 : ℝ)| ≤
        (2 * C) * (2 : ℝ) ^ D * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
      by_cases hD : 1 ≤ D
      · have h1 := hmain n D hD Ψ hΨ
        refine h1.trans ?_
        have hle : C ≤ 2 * C := by linarith
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h2 := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ n)
        linarith
      · have hD0 : D = 0 := by omega
        subst hD0
        have hΨ1 : Part25b1.ANFDegreeLe 1 Ψ := Part25b1.anf_mono (Nat.zero_le 1) hΨ
        have h1 := hmain n 1 le_rfl Ψ hΨ1
        refine h1.trans_eq ?_
        ring
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc (1 / (2 : ℝ) ^ n) * |∑ F : Part16.MonicDeg n, Part25b2A.boolPhase Ψ F.1 * (Part26.lambdaZMod2 F.1 : ℝ)|
        ≤ (1 / (2 : ℝ) ^ n) * ((2 * C) * (2 : ℝ) ^ D * (2 : ℝ) ^ n / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * C) * (2 : ℝ) ^ D / ((n : ℝ) + 1) := by
          field_simp [h2n_pos.ne']
  · obtain ⟨C₂, hC₂, hbdh⟩ := Part26.thm_liouville_bdh_level_one
    refine ⟨C₂, hC₂, fun n D hD1 hDn => ?_⟩
    intro lamZ2 monicZ2 degLTZ2
    let eQ : (Fin D → ZMod 2) ≃ Part16.MonicDeg D :=
      (Polynomial.degreeLTEquiv (ZMod 2) D).toEquiv.symm.trans
        (@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ D).symm
    let eA : (Fin D → ZMod 2) ≃ Polynomial.degreeLT (ZMod 2) D :=
      (Polynomial.degreeLTEquiv (ZMod 2) D).toEquiv.symm
    let eF : (Fin n → ZMod 2) ≃ Part16.MonicDeg n :=
      (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm.trans
        (@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n).symm
    have heq : (1 / (2 : ℝ) ^ (2 * n)) * ∑ qC : Fin D → ZMod 2, ∑ aC : Fin D → ZMod 2,
          ((∑ fC ∈ @Finset.filter (Fin n → ZMod 2) (fun fC => monicZ2 D qC ∣ (monicZ2 n fC - degLTZ2 D aC)) (Classical.decPred _) Finset.univ, lamZ2 (monicZ2 n fC) : ℤ) : ℝ) ^ 2 =
        Part26.lambdaBdhVariance n D := by
      simp only [Part26.lambdaBdhVariance]
      congr 1
      refine Fintype.sum_equiv eQ _ _ (fun qC => ?_)
      refine Fintype.sum_equiv eA _ _ (fun aC => ?_)
      congr 1
      rw [Int.cast_sum]
      refine Finset.sum_bij (fun fC _ => eF fC) ?_ ?_ ?_ ?_
      · intro fC hfC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfC ⊢
        rw [show (eQ qC).1 = monicZ2 D qC from monic_equiv_symm_val D qC,
            show (eF fC).1 = monicZ2 n fC from monic_equiv_symm_val n fC,
            show (eA aC).1 = degLTZ2 D aC from degLT_equiv_symm_val D aC]
        exact hfC
      · intro x _ y _ hxy
        exact eF.injective hxy
      · intro F hF
        refine ⟨eF.symm F, ?_, eF.apply_symm_apply F⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
        rw [← show (eQ qC).1 = monicZ2 D qC from monic_equiv_symm_val D qC,
            ← show (eA aC).1 = degLTZ2 D aC from degLT_equiv_symm_val D aC]
        have hFval : monicZ2 n (eF.symm F) = F.1 := by
          dsimp only [monicZ2]
          rw [← monic_equiv_symm_val n (eF.symm F)]
          exact congrArg Subtype.val (eF.apply_symm_apply F)
        rw [hFval]
        exact hF
      · intro fC _
        dsimp only [lamZ2]
        rw [show (eF fC).1 = monicZ2 n fC from monic_equiv_symm_val n fC, hlam (monicZ2 n fC)]
    rw [heq]
    exact hbdh n D hD1 hDn
