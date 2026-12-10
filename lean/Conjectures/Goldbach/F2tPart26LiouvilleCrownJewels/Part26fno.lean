import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part26abc
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part25b3Gen26e
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part25d3PolyGenVonNeumann
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part25c3UniformShiftAndBDH

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part26fLiouvilleVonNeumann + Part26nLiouvilleBDH + Part26oLiouvilleBDHBound) for the Goldbach proof bundle.

section Merged_Part26fLiouvilleVonNeumann

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part25d3 (HasCSComplexityLe linearConfigAvg sysDegShift)
open Char2Chowla.Part25d1 (gowersNormPow walshHat walshSign walshLinfty u2_parseval_linfty_bound)
private noncomputable abbrev CoeffSpace (n : ℕ) := Polynomial.degreeLT (ZMod 2) n

noncomputable def lambdaOnVn (n : ℕ) (g : Polynomial.degreeLT (ZMod 2) n) : ℝ :=
  (lambdaZMod2 (X ^ n + g.1) : ℝ)

private noncomputable def coeffProjection (n : ℕ) : (ZMod 2)[X] →+ CoeffSpace n where
  toFun F := ⟨F %ₘ X ^ n, by
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_X_pow (R := ZMod 2)]
    exact Polynomial.degree_modByMonic_lt F (Polynomial.monic_X_pow (R := ZMod 2) n)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' F G := Subtype.ext (Polynomial.add_modByMonic F G)

private theorem coeffProjection_monic_add {n : ℕ} (g : CoeffSpace n) :
    coeffProjection n (X ^ n + g.1) = g := by
  apply Subtype.ext
  change (X ^ n + g.1) %ₘ X ^ n = g.1
  have h0 : (X ^ n : (ZMod 2)[X]) %ₘ X ^ n = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).mpr dvd_rfl
  have hg : g.1 %ₘ X ^ n = g.1 :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).mpr
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp g.2)
  rw [Polynomial.add_modByMonic, h0, hg, zero_add]

private theorem lambda_walshHat_eq (n : ℕ) (γ : CoeffSpace n →+ ZMod 2) :
    walshHat (lambdaOnVn n) γ = (1 / (2 : ℝ) ^ n) *
      ∑ F : Char2Chowla.Part16.MonicDeg n,
        Char2Chowla.Part25b2.boolPhase (γ.comp (coeffProjection n)) F.1 *
          (lambdaZMod2 F.1 : ℝ) := by
  unfold walshHat
  rw [Char2Chowla.Part16.card_degreeLT_zmod2, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine Fintype.sum_equiv (Char2Chowla.Part5.monicEquiv n).symm _ _ ?_
  intro g
  change walshSign (γ g) * (lambdaZMod2 (X ^ n + g.1) : ℝ) =
    Char2Chowla.Part25b2.boolPhase (γ.comp (coeffProjection n)) (X ^ n + g.1) *
      (lambdaZMod2 (X ^ n + g.1) : ℝ)
  simp only [Char2Chowla.Part25b2.boolPhase, Char2Chowla.Part25b2A.boolPhase, walshSign,
    AddMonoidHom.comp_apply, coeffProjection_monic_add]

theorem thm_liouville_gowers_u2 :
    ∃ C > 0, ∀ n : ℕ, gowersNormPow 2 (lambdaOnVn n) ≤ C / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, hw⟩ := cor_liouville_walsh_linfty
  refine ⟨C ^ 2, by positivity, fun n => ?_⟩
  have hhat : walshLinfty (lambdaOnVn n) ≤ C / ((n : ℝ) + 1) := by
    unfold walshLinfty
    refine Finset.sup'_le _ _ (fun γ _ => ?_)
    rw [lambda_walshHat_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 : ℝ) ^ n)]
    refine (mul_le_mul_of_nonneg_left (hw n (γ.comp (coeffProjection n))) (by positivity)).trans_eq ?_
    field_simp
  have hmean : (1 / (Fintype.card (CoeffSpace n) : ℝ)) *
      ∑ x : CoeffSpace n, lambdaOnVn n x ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 / (Fintype.card (CoeffSpace n) : ℝ)) * ∑ _ : CoeffSpace n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun x _ => ?_
        have h : |lambdaOnVn n x| ≤ 1 := by
          unfold lambdaOnVn
          exact_mod_cast abs_lambda_le_one (X ^ n + x.1)
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        field_simp
  have hz (x : CoeffSpace n) : x + x = 0 :=
    Subtype.ext (CharTwo.add_self_eq_zero x.1)
  calc
    _ ≤ (walshLinfty (lambdaOnVn n)) ^ 2 *
        ((1 / (Fintype.card (CoeffSpace n) : ℝ)) * ∑ x : CoeffSpace n, lambdaOnVn n x ^ 2) :=
      u2_parseval_linfty_bound hz _
    _ ≤ (walshLinfty (lambdaOnVn n)) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hmean (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_one, ← div_pow]
      exact pow_le_pow_left₀ (Char2Chowla.Part25d1.walshLinfty_nonneg _) hhat 2

theorem thm_liouville_poly_generalized_von_neumann {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : Char2Chowla.Part25d3.PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s) :
    ∃ (N₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n ≥ N₀,
      |linearConfigAvg Ψ n (fun _ x => (lambdaZMod2 x : ℝ))| ≤
        K * (gowersNormPow (s + 1) (lambdaOnVn (n + sysDegShift Ψ))) ^
          ((1 : ℝ) / (2 ^ (s + 1) : ℝ)) := by
  obtain ⟨N₀, K, hK, h⟩ :=
    Char2Chowla.Part25d3.thm_poly_generalized_von_neumann hs Ψ hcomp
  refine ⟨N₀, K, hK, fun n hn => ?_⟩
  have hb : ∀ (i : Fin t) (x : (ZMod 2)[X]), |(lambdaZMod2 x : ℝ)| ≤ 1 := fun _ x => by
    rw [← Int.cast_abs]
    exact_mod_cast abs_lambda_le_one x
  exact h n hn (fun _ x => (lambdaZMod2 x : ℝ)) hb

end Char2Chowla.Part26

end Merged_Part26fLiouvilleVonNeumann

section Merged_Part26nLiouvilleBDH

namespace Char2Chowla.Part26

open Polynomial Finset
open Char2Chowla.Part16 (MonicDeg)
open Char2Chowla.Part5 (card_monic_deg_zmod2)
open Char2Chowla.Part25c3 (monicDivisorCount)
open Char2Chowla.Part25d1 (gowersNormPow)
open scoped Classical
noncomputable def lambdaMeanSq (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, ((lambdaZMod2 F.1 : ℝ)) ^ 2

noncomputable def lambdaShiftCorr (n : ℕ) (H : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (lambdaZMod2 F.1 : ℝ) * (lambdaZMod2 (F.1 + H) : ℝ)

noncomputable def lambdaBdhVariance (n D : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * n)) * ∑ Q : MonicDeg D, ∑ a : Polynomial.degreeLT (ZMod 2) D,
    (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
      (lambdaZMod2 F.1 : ℝ)) ^ 2

theorem lambda_bdh_variance_exact_identity (n D : ℕ) (hD : D ≤ n) :
    lambdaBdhVariance n D =
      (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n +
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val |>.erase 0,
        (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H := by
  let f : (ZMod 2)[X] → ℝ := fun F => (lambdaZMod2 F : ℝ)
  have _ := hD
  have hQ_inner : ∀ Q : MonicDeg D,
      (∑ a : Polynomial.degreeLT (ZMod 2) D,
        (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F.1) ^ 2) =
      ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 + F₂.1) then f F₁.1 * f F₂.1 else 0 := fun Q => by
    have hsq : ∀ a : Polynomial.degreeLT (ZMod 2) D,
        (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F.1) ^ 2 =
        ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then f F₁.1 * f F₂.1 else 0 := fun a => by
      rw [sq, Finset.sum_mul]
      calc _ = ∑ F₁ ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
              ∑ F₂ ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F₁.1 * f F₂.1 :=
            Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then f F₁.1 * f F₂.1 else 0 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
            by_cases h1 : Q.1 ∣ (F₁.1 - a.1)
            · rw [ite_eq_left h1, Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₂ _ => by simp [h1])
            · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero (fun F₂ _ => by simp [h1])
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
    let a₁ : Polynomial.degreeLT (ZMod 2) D := ⟨F₁.1 %ₘ Q.1, by
      rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₁.1 Q.2.1
      rwa [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2] at this⟩
    have ha₁_iff : ∀ a : Polynomial.degreeLT (ZMod 2) D, Q.1 ∣ (F₁.1 - a.1) ↔ a = a₁ := fun a => by
      constructor
      · intro hd; apply Subtype.ext; dsimp only [a₁]
        have h1 : (F₁.1 - a.1) %ₘ Q.1 = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr hd
        have ha_mod : a.1 %ₘ Q.1 = a.1 := (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (by
          rw [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2]; exact Polynomial.mem_degreeLT.mp a.2)
        rw [Polynomial.sub_modByMonic, ha_mod, sub_eq_zero] at h1; exact h1.symm
      · rintro rfl; dsimp only [a₁]
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1, Polynomial.sub_modByMonic,
          (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (Polynomial.degree_modByMonic_lt F₁.1 Q.2.1),
          sub_self]
    by_cases h12 : Q.1 ∣ (F₁.1 + F₂.1)
    · rw [ite_eq_left h12, Finset.sum_eq_single a₁]
      · have h1 : Q.1 ∣ (F₁.1 - a₁.1) := (ha₁_iff a₁).mpr rfl
        have h2 : Q.1 ∣ (F₂.1 - a₁.1) := by
          have : F₂.1 - a₁.1 = (F₁.1 - a₁.1) + (F₁.1 + F₂.1) := by
            rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
            linear_combination -F₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
          rw [this]; exact dvd_add h1 h12
        rw [ite_eq_left ⟨h1, h2⟩]
      · intro a _ hne; rw [ite_eq_right (fun hm => hne ((ha₁_iff a).mp hm.1))]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · rw [ite_eq_right h12]; refine Finset.sum_eq_zero (fun a _ => ite_eq_right (fun hm => h12 ?_))
      have : F₁.1 + F₂.1 = (F₁.1 - a.1) + (F₂.1 - a.1) := by
        rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
        linear_combination -a.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [this]; exact dvd_add hm.1 hm.2
  have hdiag_off : ∀ F₁ : MonicDeg n,
      (∑ F₂ : MonicDeg n, (monicDivisorCount D (F₁.1 + F₂.1) : ℝ) * (f F₁.1 * f F₂.1)) =
      (2 : ℝ) ^ D * (f F₁.1) ^ 2 +
      ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        (monicDivisorCount D H : ℝ) * (f F₁.1 * f (F₁.1 + H)) := fun F₁ => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F₁)]
    congr 1
    · rw [Char2Chowla.Part17d.add_self_eq_zero_poly, sq]
      have h0 : monicDivisorCount D 0 = 2 ^ D := by
        unfold monicDivisorCount; simp [card_monic_deg_zmod2]
      rw [h0]; push_cast; rfl
    · refine Finset.sum_bij (fun F₂ _ => F₁.1 + F₂.1) ?_ ?_ ?_ ?_
      · intro F₂ hF₂; have hne : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂).1
        have h0 : F₁.1 + F₂.1 ≠ 0 := fun hz => hne (Subtype.ext (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hz).symm)
        have hlt : (F₁.1 + F₂.1).natDegree < n := by
          rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
          rw [Polynomial.coeff_add]
          by_cases hke : k = n
          · subst k; have c1 : F₁.1.coeff n = 1 := by simpa [F₁.2.2] using F₁.2.1.coeff_natDegree
            have c2 : F₂.1.coeff n = 1 := by simpa [F₂.2.2] using F₂.2.1.coeff_natDegree
            rw [c1, c2]; decide
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₁.2.2]; omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₂.2.2]; omega), add_zero]
        refine Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨⟨F₁.1 + F₂.1, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt⟩, Finset.mem_univ _, rfl⟩⟩
      · intro a _ b _ heq; exact Subtype.ext (add_left_cancel heq)
      · intro H hH; have hm := Finset.mem_erase.mp hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hm.2
        have hF2m : (F₁.1 + H'.1).Monic := F₁.2.1.add_of_left (by
          rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)
        have hF2d : (F₁.1 + H'.1).natDegree = n := by
          rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (by
            rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)), F₁.2.2]
        refine ⟨⟨F₁.1 + H'.1, hF2m, hF2d⟩, Finset.mem_erase.mpr ⟨fun heq => hm.1 (by
          have := congrArg Subtype.val heq; dsimp only at this
          have := add_left_cancel (this.trans (add_zero F₁.1).symm); exact this), Finset.mem_univ _⟩,
          by dsimp only; rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]⟩
      · intro F₂ _; congr 2; rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]

  have hmain : (1 / (2 : ℝ) ^ (2 * n)) * ∑ Q : MonicDeg D, ∑ a : Polynomial.degreeLT (ZMod 2) D,
      (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F.1) ^ 2 =
      (2 : ℝ) ^ ((D : ℤ) - n) * ((1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (f F.1) ^ 2) +
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        (monicDivisorCount D H : ℝ) * ((1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, f F.1 * f (F.1 + H)) := by
    simp_rw [hQ_inner]
    have hswap : (∑ Q : MonicDeg D, ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n,
        if Q.1 ∣ (F₁.1 + F₂.1) then f F₁.1 * f F₂.1 else 0) =
        ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, (monicDivisorCount D (F₁.1 + F₂.1) : ℝ) * (f F₁.1 * f F₂.1) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hswap]; simp_rw [hdiag_off]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hfactor : (∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        ∑ F₁ : MonicDeg n, (monicDivisorCount D H : ℝ) * (f F₁.1 * f (F₁.1 + H))) =
        ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
          (monicDivisorCount D H : ℝ) * ∑ F₁ : MonicDeg n, f F₁.1 * f (F₁.1 + H) :=
      Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    rw [hfactor, mul_add]
    congr 1
    · have hpow : (1 / (2 : ℝ) ^ (2 * n)) * (2 : ℝ) ^ D = (2 : ℝ) ^ ((D : ℤ) - n) * (1 / (2 : ℝ) ^ n) := by
        rw [one_div, one_div, ← zpow_natCast (2 : ℝ) (2 * n), ← zpow_neg, ← zpow_natCast (2 : ℝ) D,
          ← zpow_natCast (2 : ℝ) n, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      rw [← mul_assoc, hpow, mul_assoc]
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun H _ => ?_)
      rw [zpow_neg, zpow_natCast, one_div, show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add]; congr 1; omega]
      ring
  unfold lambdaBdhVariance lambdaMeanSq lambdaShiftCorr
  exact hmain

private def fin2Equiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun H := (H 0, H 1)
  invFun p := fun i => if i = 0 then p.1 else p.2
  left_inv H := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

private theorem char2_cancel_left (a b : (ZMod 2)[X]) : a + (a + b) = b := by
  rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]

private theorem char2_cancel_right (a b : (ZMod 2)[X]) : a + (b + a) = b := by
  rw [← add_assoc, add_comm a b, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

private theorem sum_monic_eq_sum_shift {n : ℕ} (F₁ : MonicDeg n) (g : (ZMod 2)[X] → ℝ) :
    (∑ F₂ : MonicDeg n, g F₂.1) = ∑ H : Polynomial.degreeLT (ZMod 2) n, g (F₁.1 + H.1) := by
  have hdeg : ∀ H : Polynomial.degreeLT (ZMod 2) n, H.1.degree < F₁.1.degree := by
    intro H
    rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
    exact Polynomial.mem_degreeLT.mp H.2
  refine Finset.sum_bij (fun (F₂ : MonicDeg n) _ =>
      (⟨F₁.1 + F₂.1, ?_⟩ : Polynomial.degreeLT (ZMod 2) n)) ?_ ?_ ?_ ?_
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_add]
    by_cases hkn : k = n
    · subst k
      have c1 : F₁.1.coeff n = 1 := by simpa [F₁.2.2] using F₁.2.1.coeff_natDegree
      have c2 : F₂.1.coeff n = 1 := by simpa [F₂.2.2] using F₂.2.1.coeff_natDegree
      rw [c1, c2]; decide
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₁.2.2]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₂.2.2]; omega), add_zero]
  · intro F₂ _; exact Finset.mem_univ _
  · intro F₂ _ F₂' _ heq
    have hval : F₁.1 + F₂.1 = F₁.1 + F₂'.1 := congrArg Subtype.val heq
    exact Subtype.ext (add_left_cancel hval)
  · intro H _
    refine ⟨⟨F₁.1 + H.1, ⟨F₁.2.1.add_of_left (hdeg H),
      (Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (hdeg H))).trans F₁.2.2⟩⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext (by dsimp only; exact char2_cancel_left F₁.1 H.1)
  · intro F₂ _
    exact congrArg g (char2_cancel_left F₁.1 F₂.1).symm

private theorem sum_monic_eq_sum_coeff {n : ℕ} (g : (ZMod 2)[X] → ℝ) :
    (∑ F : MonicDeg n, g F.1) = ∑ x : Polynomial.degreeLT (ZMod 2) n, g (X ^ n + x.1) := by
  have hdeg : ∀ x : Polynomial.degreeLT (ZMod 2) n, x.1.degree < (X ^ n : (ZMod 2)[X]).degree := by
    intro x
    rw [Polynomial.degree_X_pow (R := ZMod 2)]
    exact Polynomial.mem_degreeLT.mp x.2
  refine Finset.sum_bij (fun (F : MonicDeg n) _ =>
      (⟨F.1 + X ^ n, ?_⟩ : Polynomial.degreeLT (ZMod 2) n)) ?_ ?_ ?_ ?_
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_add]
    by_cases hkn : k = n
    · subst k
      have c1 : F.1.coeff n = 1 := by simpa [F.2.2] using F.2.1.coeff_natDegree
      rw [c1, Polynomial.coeff_X_pow, ite_eq_left rfl]
      decide
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega),
        Polynomial.coeff_X_pow, ite_eq_right hkn, add_zero]
  · intro F _; exact Finset.mem_univ _
  · intro F₁ _ F₂ _ heq
    have hval : F₁.1 + X ^ n = F₂.1 + X ^ n := congrArg Subtype.val heq
    exact Subtype.ext (add_right_cancel hval)
  · intro x _
    refine ⟨⟨X ^ n + x.1, ⟨(Polynomial.monic_X_pow (R := ZMod 2) n).add_of_left (hdeg x),
      (Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (hdeg x))).trans (Polynomial.natDegree_X_pow n)⟩⟩,
      Finset.mem_univ _, ?_⟩
    exact Subtype.ext (by dsimp only; rw [add_assoc]; exact char2_cancel_right (X ^ n) x.1)
  · intro F _
    exact congrArg g (char2_cancel_right (X ^ n) F.1).symm

theorem sum_lambdaShiftCorr_sq (n : ℕ) :
    (∑ H : Polynomial.degreeLT (ZMod 2) n, (lambdaShiftCorr n H.1) ^ 2) =
      (2 : ℝ) ^ n * gowersNormPow 2 (lambdaOnVn n) := by
  let f : (ZMod 2)[X] → ℝ := fun F => (lambdaZMod2 F : ℝ)
  have hC : ∀ H : (ZMod 2)[X], lambdaShiftCorr n H =
      (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, f F.1 * f (F.1 + H) := fun _ => rfl
  have hsq : ∀ H : (ZMod 2)[X], ((1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, f F.1 * f (F.1 + H)) ^ 2 =
      (1 / (2 : ℝ) ^ (2 * n)) * ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n,
        f F₁.1 * f (F₁.1 + H) * (f F₂.1 * f (F₂.1 + H)) := by
    intro H
    have h1 : (1 / (2 : ℝ) ^ n) ^ 2 = 1 / (2 : ℝ) ^ (2 * n) := by
      rw [one_div, inv_pow, ← pow_mul, mul_comm n 2, one_div]
    rw [mul_pow, h1]
    refine congrArg ((1 / (2 : ℝ) ^ (2 * n)) * ·) ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F₁ _ => ?_
    rw [Finset.mul_sum]
  have hinner : ∀ (H : Polynomial.degreeLT (ZMod 2) n) (F₁ : MonicDeg n),
      (∑ F₂ : MonicDeg n, f F₁.1 * f (F₁.1 + H.1) * (f F₂.1 * f (F₂.1 + H.1))) =
      ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f F₁.1 * f (F₁.1 + H.1) * (f (F₁.1 + H'.1) * f (F₁.1 + H'.1 + H.1)) :=
    fun H F₁ => sum_monic_eq_sum_shift F₁ (fun F => f F₁.1 * f (F₁.1 + H.1) * (f F * f (F + H.1)))
  have hcongr : ∀ H : Polynomial.degreeLT (ZMod 2) n,
      (∑ F₁ : MonicDeg n, ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f F₁.1 * f (F₁.1 + H.1) * (f (F₁.1 + H'.1) * f (F₁.1 + H'.1 + H.1))) =
      ∑ x : Polynomial.degreeLT (ZMod 2) n, ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f (X ^ n + x.1) * f ((X ^ n + x.1) + H.1) *
          (f ((X ^ n + x.1) + H'.1) * f ((X ^ n + x.1) + H'.1 + H.1)) :=
    fun H => sum_monic_eq_sum_coeff (fun F => ∑ H' : Polynomial.degreeLT (ZMod 2) n,
      f F * f (F + H.1) * (f (F + H'.1) * f (F + H'.1 + H.1)))
  have hprod : ∀ (x : Polynomial.degreeLT (ZMod 2) n) (H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n),
      (∏ ω : Fin 2 → Bool, f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0))) =
      f (X ^ n + x.1) * f ((X ^ n + x.1) + (H' 0).1) *
        (f ((X ^ n + x.1) + (H' 1).1) * f ((X ^ n + x.1) + (H' 1).1 + (H' 0).1)) := by
    intro x H'
    rw [Fintype.prod_equiv fin2Equiv
      (fun ω : Fin 2 → Bool => f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0)))
      (fun p : Bool × Bool => f (X ^ n + (x.1 + ((if p.1 then (H' 0).1 else 0) + (if p.2 then (H' 1).1 else 0)))))
      (fun ω => by congr 1; congr 1; rw [Fin.sum_univ_two]; rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
    have e1 : X ^ n + (x.1 + ((H' 0).1 + (H' 1).1)) = (X ^ n + x.1) + (H' 1).1 + (H' 0).1 := by ring
    have e2 : X ^ n + (x.1 + (H' 0).1) = (X ^ n + x.1) + (H' 0).1 := by ring
    have e3 : X ^ n + (x.1 + (H' 1).1) = (X ^ n + x.1) + (H' 1).1 := by ring
    rw [e1, e2, e3]
    ring
  have hsum : ∀ x : Polynomial.degreeLT (ZMod 2) n,
      (∑ H : Polynomial.degreeLT (ZMod 2) n, ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f (X ^ n + x.1) * f ((X ^ n + x.1) + H.1) *
          (f ((X ^ n + x.1) + H'.1) * f ((X ^ n + x.1) + H'.1 + H.1))) =
      ∑ H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n,
        ∏ ω : Fin 2 → Bool, f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0)) := by
    intro x
    simp_rw [hprod]
    rw [Fintype.sum_equiv fin2Equiv
      (fun H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n =>
        f (X ^ n + x.1) * f ((X ^ n + x.1) + (H' 0).1) *
          (f ((X ^ n + x.1) + (H' 1).1) * f ((X ^ n + x.1) + (H' 1).1 + (H' 0).1)))
      (fun p : Polynomial.degreeLT (ZMod 2) n × Polynomial.degreeLT (ZMod 2) n =>
        f (X ^ n + x.1) * f ((X ^ n + x.1) + p.1.1) *
          (f ((X ^ n + x.1) + p.2.1) * f ((X ^ n + x.1) + p.2.1 + p.1.1)))
      (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [hC, hsq]
  rw [← Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_congr rfl fun H _ => hcongr H, Finset.sum_comm]
  have h2 : (∑ x : Polynomial.degreeLT (ZMod 2) n, ∑ H : Polynomial.degreeLT (ZMod 2) n,
      ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f (X ^ n + x.1) * f ((X ^ n + x.1) + H.1) *
          (f ((X ^ n + x.1) + H'.1) * f ((X ^ n + x.1) + H'.1 + H.1))) =
      ∑ x : Polynomial.degreeLT (ZMod 2) n, ∑ H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n,
        ∏ ω : Fin 2 → Bool, f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0)) :=
    Finset.sum_congr rfl fun x _ => hsum x
  rw [h2]
  unfold gowersNormPow
  rw [Char2Chowla.Part16.card_degreeLT_zmod2, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : (2 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n) ^ (2 + 1)) = 1 / (2 : ℝ) ^ (2 * n) := by
    rw [show 2 + 1 = 3 from rfl, pow_succ, pow_succ, two_mul, pow_add]
    field_simp
  rw [← mul_assoc, hcard]
  refine congrArg ((1 / (2 : ℝ) ^ (2 * n)) * ·)
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun H' _ =>
      Finset.prod_congr rfl fun ω _ => ?_)
  congr 1
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hcoe : ∀ a b : Polynomial.degreeLT (ZMod 2) n, (a + b).1 = a.1 + b.1 := fun _ _ => rfl
  rw [hcoe x _, hcoe _ _]
  by_cases h0 : ω 0 = true <;> by_cases h1 : ω 1 = true <;> simp [h0, h1]

end Char2Chowla.Part26

end Merged_Part26nLiouvilleBDH

section Merged_Part26oLiouvilleBDHBound

namespace Char2Chowla.Part26

open Polynomial Finset
open Char2Chowla.Part16 (MonicDeg)
open Char2Chowla.Part5 (card_monic_deg_zmod2)
open Char2Chowla.Part25c3 (monicDivisorCount)
open Char2Chowla.Part25d1 (gowersNormPow)
open scoped Classical
private theorem units_zmod2_subsingleton : Subsingleton (ZMod 2)ˣ := by
  refine ⟨fun a b => ?_⟩
  have ha : a.val ≠ 0 := by
    intro h
    have h1 := a.val_inv
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hb : b.val ≠ 0 := by
    intro h
    have h1 := b.val_inv
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have ha1 : a.val = 1 := by
    have hv : ZMod.val a.val = 1 := by
      have hlt := ZMod.val_lt a.val
      have hne : ZMod.val a.val ≠ 0 := fun h =>
        ha (by rw [← ZMod.natCast_zmod_val a.val, h]; rfl)
      omega
    rw [← ZMod.natCast_zmod_val a.val, hv]
    rfl
  have hb1 : b.val = 1 := by
    have hv : ZMod.val b.val = 1 := by
      have hlt := ZMod.val_lt b.val
      have hne : ZMod.val b.val ≠ 0 := fun h =>
        hb (by rw [← ZMod.natCast_zmod_val b.val, h]; rfl)
      omega
    rw [← ZMod.natCast_zmod_val b.val, hv]
    rfl
  exact Units.ext (ha1.trans hb1.symm)

private theorem units_poly_subsingleton : Subsingleton (ZMod 2)[X]ˣ := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨r, hr, hur⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨s, hs, hvs⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have hrs : r = s :=
    congrArg Units.val (units_zmod2_subsingleton.elim (Units.mk0 r hr.ne_zero) (Units.mk0 s hs.ne_zero))
  exact Units.ext (by rw [← hur, ← hvs, hrs])

private theorem gcd_lcm_mul {D : ℕ} (Q₁ Q₂ : MonicDeg D) :
    gcd Q₁.1 Q₂.1 * lcm Q₁.1 Q₂.1 = Q₁.1 * Q₂.1 := by
  have : Subsingleton (ZMod 2)[X]ˣ := units_poly_subsingleton
  exact (associated_iff_eq (M := (ZMod 2)[X])).mp (gcd_mul_lcm Q₁.1 Q₂.1)

private theorem lcm_ne_zero {D : ℕ} (Q₁ Q₂ : MonicDeg D) : lcm Q₁.1 Q₂.1 ≠ 0 := by
  have hassoc := gcd_lcm_mul Q₁ Q₂
  intro h
  rw [h, mul_zero] at hassoc
  exact Q₁.2.1.ne_zero ((mul_eq_zero.mp hassoc.symm).resolve_right Q₂.2.1.ne_zero)

private theorem gcd_lcm_deg {D : ℕ} (Q₁ Q₂ : MonicDeg D) :
    (gcd Q₁.1 Q₂.1).natDegree + (lcm Q₁.1 Q₂.1).natDegree = 2 * D := by
  have hG : gcd Q₁.1 Q₂.1 ≠ 0 := by
    intro h
    have hassoc := gcd_lcm_mul Q₁ Q₂
    rw [h, zero_mul] at hassoc
    exact Q₁.2.1.ne_zero ((mul_eq_zero.mp hassoc.symm).resolve_right Q₂.2.1.ne_zero)
  have hL : lcm Q₁.1 Q₂.1 ≠ 0 := lcm_ne_zero Q₁ Q₂
  have hassoc : gcd Q₁.1 Q₂.1 * lcm Q₁.1 Q₂.1 = Q₁.1 * Q₂.1 := gcd_lcm_mul Q₁ Q₂
  have h1 := Polynomial.natDegree_mul hG hL
  have h2 := Polynomial.natDegree_mul Q₁.2.1.ne_zero Q₂.2.1.ne_zero
  rw [hassoc] at h1
  rw [Q₁.2.2, Q₂.2.2] at h2
  omega

private theorem card_dvd_le {n : ℕ} (L : (ZMod 2)[X]) (hL : L.Monic) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
      2 ^ (n - L.natDegree) := by
  let f : Polynomial.degreeLT (ZMod 2) n → Polynomial.degreeLT (ZMod 2) (n - L.natDegree) :=
    fun H => ⟨if h : L ∣ H.1 then H.1 /ₘ L else 0, by
      rw [Polynomial.mem_degreeLT]
      split_ifs with h
      · by_cases hH0 : H.1 = 0
        · rw [hH0, Polynomial.zero_divByMonic, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hlt : H.1.natDegree < n := by
            have h1 := Polynomial.mem_degreeLT.mp H.2
            rw [Polynomial.degree_eq_natDegree hH0] at h1
            exact WithBot.coe_lt_coe.mp h1
          have hq0 : H.1 /ₘ L ≠ 0 := by
            intro hq
            have hd := Polynomial.modByMonic_add_div H.1 L
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr h, zero_add, hq, mul_zero] at hd
            exact hH0 hd.symm
          have hdeg : (H.1 /ₘ L).natDegree < n - L.natDegree := by
            rw [Polynomial.natDegree_divByMonic H.1 hL]
            have hle := Polynomial.natDegree_le_of_dvd h hH0
            omega
          rw [Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_lt_coe.mpr hdeg
      · rw [Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _⟩
  refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans_eq
    (Char2Chowla.Part16.card_degreeLT_zmod2 _)
  intro H₁ h1 H₂ h2 heq
  have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
  have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
  have hq : H₁.1 /ₘ L = H₂.1 /ₘ L := by
    have hq' := congrArg Subtype.val heq
    dsimp only [f] at hq'
    rwa [dite_eq_left m1.2, dite_eq_left m2.2] at hq'
  have d1 := Polynomial.modByMonic_add_div H₁.1 L
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr m1.2, zero_add] at d1
  have d2 := Polynomial.modByMonic_add_div H₂.1 L
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr m2.2, zero_add] at d2
  exact Subtype.ext (by rw [← d1, ← d2, hq])

private theorem card_gcd_deg_le {D d : ℕ} :
    ((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
      (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card ≤
      2 ^ d * 2 ^ (D - d) * 2 ^ (D - d) := by
  let G : MonicDeg D × MonicDeg D → (ZMod 2)[X] := fun p => gcd p.1.1 p.2.1
  have hG0 : ∀ p, G p ≠ 0 := by
    intro p h
    dsimp only [G] at h
    rcases gcd_dvd_left p.1.1 p.2.1 with ⟨c, hc⟩
    rw [h, zero_mul] at hc
    exact p.1.2.1.ne_zero hc
  have hGdvd : ∀ p, G p ∣ p.1.1 ∧ G p ∣ p.2.1 :=
    fun p => ⟨gcd_dvd_left p.1.1 p.2.1, gcd_dvd_right p.1.1 p.2.1⟩
  have hq : ∀ p, (p.1.1 /ₘ G p).Monic ∧ (p.1.1 /ₘ G p).natDegree = D - (G p).natDegree ∧
      (p.2.1 /ₘ G p).Monic ∧ (p.2.1 /ₘ G p).natDegree = D - (G p).natDegree := by
    intro p
    have hq1 : p.1.1 /ₘ G p ≠ 0 := by
      intro h
      have hd := Polynomial.modByMonic_add_div p.1.1 (G p)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p))).mpr (hGdvd p).1,
        zero_add, h, mul_zero] at hd
      exact p.1.2.1.ne_zero hd.symm
    have hq2 : p.2.1 /ₘ G p ≠ 0 := by
      intro h
      have hd := Polynomial.modByMonic_add_div p.2.1 (G p)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p))).mpr (hGdvd p).2,
        zero_add, h, mul_zero] at hd
      exact p.2.2.1.ne_zero hd.symm
    refine ⟨monic_of_ne_zero hq1, ?_, monic_of_ne_zero hq2, ?_⟩
    · rw [Polynomial.natDegree_divByMonic p.1.1 (monic_of_ne_zero (hG0 p)), p.1.2.2]
    · rw [Polynomial.natDegree_divByMonic p.2.1 (monic_of_ne_zero (hG0 p)), p.2.2.2]
  let f : MonicDeg D × MonicDeg D → MonicDeg d × MonicDeg (D - d) × MonicDeg (D - d) := fun p =>
    if h : (G p).natDegree = d then
      (⟨G p, monic_of_ne_zero (hG0 p), h⟩,
        ⟨p.1.1 /ₘ G p, (hq p).1, by rw [(hq p).2.1, h]⟩,
        ⟨p.2.1 /ₘ G p, (hq p).2.2.1, by rw [(hq p).2.2.2, h]⟩)
    else
      (⟨X ^ d, Polynomial.monic_X_pow (R := ZMod 2) d, Polynomial.natDegree_X_pow d⟩,
        ⟨X ^ (D - d), Polynomial.monic_X_pow (R := ZMod 2) (D - d), Polynomial.natDegree_X_pow (D - d)⟩,
        ⟨X ^ (D - d), Polynomial.monic_X_pow (R := ZMod 2) (D - d), Polynomial.natDegree_X_pow (D - d)⟩)
  refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans_eq ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
    have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
    have hG : G p₁ = G p₂ := by
      have h1 := congrArg Prod.fst heq
      dsimp only [f] at h1
      rw [dite_eq_left m1.2, dite_eq_left m2.2] at h1
      dsimp only at h1
      exact congrArg Subtype.val h1
    have hQ1 : p₁.1.1 /ₘ G p₁ = p₂.1.1 /ₘ G p₂ := by
      have h1 := congrArg (fun q => q.2.1.1) heq
      dsimp only [f] at h1
      rw [dite_eq_left m1.2, dite_eq_left m2.2] at h1
      dsimp only at h1
      exact h1
    have hQ2 : p₁.2.1 /ₘ G p₁ = p₂.2.1 /ₘ G p₂ := by
      have h1 := congrArg (fun q => q.2.2.1) heq
      dsimp only [f] at h1
      rw [dite_eq_left m1.2, dite_eq_left m2.2] at h1
      dsimp only at h1
      exact h1
    have d1 := Polynomial.modByMonic_add_div p₁.1.1 (G p₁)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₁))).mpr (hGdvd p₁).1, zero_add] at d1
    have d2 := Polynomial.modByMonic_add_div p₂.1.1 (G p₂)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₂))).mpr (hGdvd p₂).1, zero_add] at d2
    have e1 := Polynomial.modByMonic_add_div p₁.2.1 (G p₁)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₁))).mpr (hGdvd p₁).2, zero_add] at e1
    have e2 := Polynomial.modByMonic_add_div p₂.2.1 (G p₂)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₂))).mpr (hGdvd p₂).2, zero_add] at e2
    exact Prod.ext (Subtype.ext (by rw [← d1, ← d2, hQ1, hG])) (Subtype.ext (by rw [← e1, ← e2, hQ2, hG]))
  · have hcard : Fintype.card (MonicDeg d × MonicDeg (D - d) × MonicDeg (D - d)) =
        2 ^ d * 2 ^ (D - d) * 2 ^ (D - d) := by
      rw [Fintype.card_prod, Fintype.card_prod]
      simp only [card_monic_deg_zmod2, mul_assoc]
    exact hcard

private theorem sum_gcd_pow_le (D : ℕ) :
    (∑ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree) ≤
      ((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D) := by
  have hGdeg : ∀ p : MonicDeg D × MonicDeg D, (gcd p.1.1 p.2.1).natDegree ≤ D := by
    intro p
    have hd := gcd_dvd_left p.1.1 p.2.1
    exact (Polynomial.natDegree_le_of_dvd hd p.1.2.1.ne_zero).trans_eq p.1.2.2
  have hsplit : ∀ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree =
      ∑ d ∈ Finset.range (D + 1), if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0 := by
    intro p
    have hp : (gcd p.1.1 p.2.1).natDegree ∈ Finset.range (D + 1) :=
      Finset.mem_range.mpr (by have := hGdeg p; omega)
    rw [Finset.sum_ite_eq, ite_eq_left hp]
  have h1 : (∑ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree) =
      ∑ p : MonicDeg D × MonicDeg D, ∑ d ∈ Finset.range (D + 1),
        if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0 :=
    Finset.sum_congr rfl fun p _ => hsplit p
  rw [h1, Finset.sum_comm (s := (Finset.univ : Finset (MonicDeg D × MonicDeg D))) (t := Finset.range (D + 1))]
  have h2 : ∀ d : ℕ, (∑ p : MonicDeg D × MonicDeg D,
      if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0) =
      (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
        (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ) := by
    intro d
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : (∑ d ∈ Finset.range (D + 1), ∑ p : MonicDeg D × MonicDeg D,
      if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0) =
      ∑ d ∈ Finset.range (D + 1), (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
        (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ) :=
    Finset.sum_congr rfl fun d _ => h2 d
  rw [h3]
  calc (∑ d ∈ Finset.range (D + 1), (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
          (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ))
      ≤ ∑ _d ∈ Finset.range (D + 1), (2 : ℝ) ^ (2 * D) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdD : d ≤ D := by have := Finset.mem_range.mp hd; omega
        have hc : (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
            (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ) ≤
            (2 : ℝ) ^ d * (2 : ℝ) ^ (D - d) * (2 : ℝ) ^ (D - d) := by
          exact_mod_cast card_gcd_deg_le (D := D) (d := d)
        calc (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
              (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ)
            ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ (D - d) * (2 : ℝ) ^ (D - d)) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (2 : ℝ) ^ (2 * D) := by
              rw [← pow_add, ← pow_add, ← pow_add]
              congr 1
              omega
    _ = ((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D) := by simp [Finset.card_range]

theorem sum_monicDivisorCount_sq_le (n D : ℕ) :
    (∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).erase 0,
      (monicDivisorCount D H.1 : ℝ) ^ 2) ≤ ((D : ℝ) + 1) * (2 : ℝ) ^ n := by
  let S : Finset (Polynomial.degreeLT (ZMod 2) n) :=
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).erase 0
  let cnt : MonicDeg D → MonicDeg D → ℕ :=
    fun Q₁ Q₂ => (S.filter (fun H => Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1)).card
  have hexp : ∀ H : Polynomial.degreeLT (ZMod 2) n, (monicDivisorCount D H.1 : ℝ) ^ 2 =
      ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, if Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1 then (1 : ℝ) else 0 := by
    intro H
    have hcard : (monicDivisorCount D H.1 : ℝ) =
        ∑ Q : MonicDeg D, if Q.1 ∣ H.1 then (1 : ℝ) else 0 := by
      unfold monicDivisorCount
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      split_ifs <;> norm_num
    rw [hcard, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q₂ _ => ?_
    by_cases h1 : Q₁.1 ∣ H.1 <;> by_cases h2 : Q₂.1 ∣ H.1 <;> simp [h1, h2]
  simp_rw [hexp]
  have hswap : (∑ H ∈ S, ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D,
      if Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1 then (1 : ℝ) else 0) =
      ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, (cnt Q₁ Q₂ : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (∑ H ∈ S, ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D,
      if Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1 then (1 : ℝ) else 0) ≤ ((D : ℝ) + 1) * (2 : ℝ) ^ n
  rw [hswap]
  have hterm : ∀ Q₁ Q₂ : MonicDeg D, (cnt Q₁ Q₂ : ℝ) ≤
      (2 : ℝ) ^ ((n : ℤ) - (lcm Q₁.1 Q₂.1).natDegree) := by
    intro Q₁ Q₂
    let L := lcm Q₁.1 Q₂.1
    have hL0 : L ≠ 0 := lcm_ne_zero Q₁ Q₂
    have hsub : S.filter (fun H => Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1) ⊆
        ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).erase 0 := by
      intro H hH
      have hm := Finset.mem_filter.mp hH
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm.1).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lcm_dvd hm.2.1 hm.2.2⟩⟩
    have h0 : (0 : Polynomial.degreeLT (ZMod 2) n) ∈
        (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_zero L⟩
    have hle : cnt Q₁ Q₂ ≤ 2 ^ (n - L.natDegree) := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0] at h1
      have h2 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
          2 ^ (n - L.natDegree) := card_dvd_le L (monic_of_ne_zero hL0)
      exact h1.trans ((Nat.sub_le _ 1).trans h2)
    by_cases hdn : L.natDegree ≤ n
    · have h1 : ((2 ^ (n - L.natDegree) : ℕ) : ℝ) = (2 : ℝ) ^ (n - L.natDegree) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ (n - L.natDegree) = (2 : ℝ) ^ ((n : ℤ) - (L.natDegree : ℤ)) := by
        rw [← zpow_natCast]
        exact congrArg ((2 : ℝ) ^ ·) (Nat.cast_sub (R := ℤ) hdn)
      exact (by exact_mod_cast hle : (cnt Q₁ Q₂ : ℝ) ≤ ((2 ^ (n - L.natDegree) : ℕ) : ℝ)).trans
        (h1.le.trans h2.le)
    · have hnd : n - L.natDegree = 0 := by omega
      have hcnt : cnt Q₁ Q₂ = 0 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h0] at h1
        have h2 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
            1 := by
          have h3 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
              2 ^ (n - L.natDegree) := card_dvd_le L (monic_of_ne_zero hL0)
          rw [hnd] at h3
          exact h3
        have h4 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card - 1 = 0 := by
          omega
        exact Nat.eq_zero_of_le_zero (h1.trans h4.le)
      rw [hcnt]
      simp only [Nat.cast_zero]
      positivity
  have hfactor : ∀ Q₁ Q₂ : MonicDeg D, (2 : ℝ) ^ ((n : ℤ) - ((lcm Q₁.1 Q₂.1).natDegree : ℤ)) =
      (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (2 : ℝ) ^ ((gcd Q₁.1 Q₂.1).natDegree : ℤ) := by
    intro Q₁ Q₂
    have h := gcd_lcm_deg Q₁ Q₂
    have hz : (n : ℤ) - ((lcm Q₁.1 Q₂.1).natDegree : ℤ) =
        ((n : ℤ) - 2 * (D : ℤ)) + ((gcd Q₁.1 Q₂.1).natDegree : ℤ) := by omega
    exact (congrArg ((2 : ℝ) ^ ·) hz).trans (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _)
  calc (∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, (cnt Q₁ Q₂ : ℝ))
      ≤ ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, (2 : ℝ) ^ ((n : ℤ) - (lcm Q₁.1 Q₂.1).natDegree) :=
        Finset.sum_le_sum fun Q₁ _ => Finset.sum_le_sum fun Q₂ _ => hterm Q₁ Q₂
    _ = (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) *
          ∑ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree := by
        simp_rw [hfactor, ← Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        congr 1
    _ ≤ (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D)) :=
        mul_le_mul_of_nonneg_left (sum_gcd_pow_le D) (by positivity)
    _ = ((D : ℝ) + 1) * (2 : ℝ) ^ n := by
        have hpow : (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (2 : ℝ) ^ (2 * D) = (2 : ℝ) ^ n := by
          have hexp : ((n : ℤ) - 2 * (D : ℤ)) + ((2 * D : ℕ) : ℤ) = (n : ℤ) := by push_cast; omega
          rw [← zpow_natCast (2 : ℝ) (2 * D), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hexp, zpow_natCast]
        calc (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D))
            = ((D : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (2 : ℝ) ^ (2 * D)) := by ring
          _ = ((D : ℝ) + 1) * (2 : ℝ) ^ n := by rw [hpow]

theorem thm_liouville_bdh_level_one :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → D < n →
      lambdaBdhVariance n D ≤ C * ((2 : ℝ) ^ ((D : ℤ) - n) + Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)) := by
  obtain ⟨C₂, hC₂, hU2⟩ := thm_liouville_gowers_u2
  refine ⟨1 + Real.sqrt C₂, by positivity, fun n D hD1 hDn => ?_⟩
  have hD : D ≤ n := by omega
  let Vn : Finset (ZMod 2)[X] := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val
  have hmean : lambdaMeanSq n ≤ 1 := by
    unfold lambdaMeanSq
    have h1 : ∀ F : MonicDeg n, ((lambdaZMod2 F.1 : ℝ)) ^ 2 ≤ 1 := by
      intro F
      have ha : |(lambdaZMod2 F.1 : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast abs_lambda_le_one F.1
      rw [← sq_abs]
      have h2 := pow_le_pow_left₀ (abs_nonneg ((lambdaZMod2 F.1 : ℝ))) ha 2
      exact h2.trans_eq (by norm_num)
    calc (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, ((lambdaZMod2 F.1 : ℝ)) ^ 2
        ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => h1 F) (by positivity)
      _ = 1 := by simp [card_monic_deg_zmod2]
  have hcs : (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ^ 2 ≤
      (((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (C₂ / ((n : ℝ) + 1) ^ 2)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Vn.erase 0)
      (fun H => (monicDivisorCount D H : ℝ)) (fun H => lambdaShiftCorr n H)
    have hτ : (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) ^ 2) ≤ ((D : ℝ) + 1) * (2 : ℝ) ^ n := by
      have herase : Vn.erase 0 =
          ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).erase 0).image Subtype.val := by
        ext x
        constructor
        · intro hx
          obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
          exact Finset.mem_image.mpr ⟨H, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
        · intro hx
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨H, Finset.mem_univ _, rfl⟩⟩
          intro h
          have hH0 : H = 0 := Subtype.ext h
          exact (Finset.mem_erase.mp hH).1 hH0
      rw [herase, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact sum_monicDivisorCount_sq_le n D
    have hC : (∑ H ∈ Vn.erase 0, (lambdaShiftCorr n H) ^ 2) ≤ (2 : ℝ) ^ n * (C₂ / ((n : ℝ) + 1) ^ 2) := by
      have hsub : (∑ H ∈ Vn.erase 0, (lambdaShiftCorr n H) ^ 2) ≤ ∑ H ∈ Vn, (lambdaShiftCorr n H) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Vn) (fun _ _ _ => sq_nonneg _)
      have himg : (∑ H ∈ Vn, (lambdaShiftCorr n H) ^ 2) =
          ∑ H : Polynomial.degreeLT (ZMod 2) n, (lambdaShiftCorr n H.1) ^ 2 :=
        Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
      exact hsub.trans (by rw [himg, sum_lambdaShiftCorr_sq]; exact mul_le_mul_of_nonneg_left (hU2 n) (by positivity))
    exact h1.trans (mul_le_mul hτ hC (by positivity) (by positivity))
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ^ 2 ≤
      (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1)) ^ 2 := by
    refine hcs.trans ?_
    have hy : (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1)) ^ 2 =
        (C₂ * ((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂.le, Real.sq_sqrt (by positivity)]
      ring
    rw [hy]
    have hring : (((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (C₂ / ((n : ℝ) + 1) ^ 2)) =
        (C₂ * ((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) := by ring
    rw [hring]
  have hy0 : 0 ≤ Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by positivity
  have habs := (abs_le_of_sq_le_sq' hsq hy0).2
  have hmain : (2 : ℝ) ^ (-(n : ℤ)) * (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ≤
      Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) := by
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1)) =
        Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
      have hinv : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ (by positivity)
      calc ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n * ((n : ℝ) + 1)⁻¹)
          = (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) := by ring
        _ = Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := by rw [hinv, mul_one]
    rw [← h2]
    exact mul_le_mul_of_nonneg_left habs (by positivity)
  rw [lambda_bdh_variance_exact_identity n D hD]
  change (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n +
      (2 : ℝ) ^ (-(n : ℤ)) * (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ≤ _
  have hA : (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n ≤ (2 : ℝ) ^ ((D : ℤ) - n) := by
    calc (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n
        ≤ (2 : ℝ) ^ ((D : ℤ) - n) * 1 :=
          mul_le_mul_of_nonneg_left hmean (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((D : ℤ) - n))
      _ = (2 : ℝ) ^ ((D : ℤ) - n) := mul_one _
  have hB : Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) ≤
      (1 + Real.sqrt C₂) * (Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)) := by
    have hle : Real.sqrt C₂ ≤ 1 + Real.sqrt C₂ := by linarith
    have hmul : Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) ≤ (1 + Real.sqrt C₂) * Real.sqrt ((D : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    calc Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)
        ≤ (1 + Real.sqrt C₂) * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hmul hn0.le
      _ = (1 + Real.sqrt C₂) * (Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)) := by ring
  have hA' : (2 : ℝ) ^ ((D : ℤ) - n) ≤ (1 + Real.sqrt C₂) * (2 : ℝ) ^ ((D : ℤ) - n) := by
    have hle : (1 : ℝ) ≤ 1 + Real.sqrt C₂ := by linarith [Real.sqrt_nonneg C₂]
    calc (2 : ℝ) ^ ((D : ℤ) - n) = 1 * (2 : ℝ) ^ ((D : ℤ) - n) := (one_mul _).symm
      _ ≤ (1 + Real.sqrt C₂) * (2 : ℝ) ^ ((D : ℤ) - n) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  linarith

end Char2Chowla.Part26

end Merged_Part26oLiouvilleBDHBound
