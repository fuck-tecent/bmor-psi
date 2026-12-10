import Conjectures.Goldbach.F2tExp2HigherGowersUsAnf.Part30d3AnfDAssemblyFq
import Conjectures.Goldbach.F2tExp2HigherGowersUsAnf.Part30d4GowersUsFq

-- Entry module for L-goldbach-f2t-exp2-higher-gowers-us-anf.

namespace GoldbachF2tExp2HigherGowers

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2BdhAux.Part30a
open GoldbachF2tExp2GowersAux.Part30d
open scoped Classical

private theorem gowers_us_lhs_bridge {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (s n : ℕ) :
    (1 / (Fintype.card K : ℝ) ^ ((s + 1) * n)) *
      ∑ x : Fin n → K, ∑ hs : Fin s → (Fin n → K),
        ∏ ε : Fin s → Bool,
          (∏ i : Fin L, (muK (monicPolyK n (x + ∑ j : Fin s, if ε j then hs j else 0) + h i) : ℝ)) =
    gowersNormPowK s (prodMuCoordK h n) := by
  unfold gowersNormPowK prodMuCoordK
  congr 1
  have hcard : (Fintype.card (Fin n → K) : ℝ) ^ (s + 1) = (Fintype.card K : ℝ) ^ ((s + 1) * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hcard]

private theorem signZ2_cast_eq_ite_30d {a : ZMod 2} :
    (signZ2 a : ℝ) = if a = 0 then (1 : ℝ) else (-1 : ℝ) := by
  unfold signZ2; split_ifs <;> norm_num

private theorem anf_sarnak_lhs_bridge {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (Φ : (Fin n → K) → ZMod 2) :
    (1 / (Fintype.card K : ℝ) ^ n) *
      |∑ c : Fin n → K, ((∏ i : Fin L, muK (monicPolyK n c + h i) : ℤ) : ℝ) *
        (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))| =
    |fullSpacePhaseCorrK K h n (Φ ∘ polyToCoeffHom K n)| := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold fullSpacePhaseCorrK
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (qK K : ℝ) ^ n)]
  change (1 / (qK K : ℝ) ^ n) * _ = (1 / (qK K : ℝ) ^ n) * _
  congr 2
  rw [Int.cast_sum]
  refine Fintype.sum_equiv (coeffToMonicDegEquiv K n) _ _ (fun c => ?_)
  have hFval : (coeffToMonicDegEquiv K n c).1 = monicPolyK n c := rfl
  rw [hFval, Int.cast_mul, Function.comp_apply, polyToCoeffHom_monicPolyK, signZ2_cast_eq_ite_30d]

end GoldbachF2tExp2HigherGowers

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.F2tExp2HigherGowersUsAnf : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); (∀ (s : ℕ), 3 ≤ s → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → let f : (Fin n → K) → ℝ := fun c => ∏ i : Fin L, (muK (monicPoly n c + h i) : ℝ); (1 / (q : ℝ) ^ ((s + 1) * n)) * ∑ x : Fin n → K, ∑ hs : Fin s → (Fin n → K), ∏ ε : Fin s → Bool, f (x + ∑ j : Fin s, if ε j then hs j else 0) ≤ C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) ∧ (∀ (D : ℕ), 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Φ : (Fin n → K) → ZMod 2), 2 ≤ n → (∀ (ds : Fin (D + 1) → (Fin n → K)) (x : Fin n → K), (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ j : Fin (D + 1), if ε j then ds j else 0)) = 0) → (1 / (q : ℝ) ^ n) * |∑ c : Fin n → K, ((∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ) * (if Φ c = 0 then (1 : ℝ) else (-1 : ℝ))| ≤ C * (2 : ℝ) ^ D * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
  classical
  intro K _ _ _ L hL h hh
  dsimp only
  constructor
  · intro s hs
    obtain ⟨C, hCpos, hC⟩ :=
      GoldbachF2tExp2GowersAux.Part30d.thm_exp2_shifted_prod_gowers_Us_pow_Fq (K := K) s L (by omega) hL h hh
    refine ⟨C, hCpos, fun n hn2 => ?_⟩
    have hbr := GoldbachF2tExp2HigherGowers.gowers_us_lhs_bridge (K := K) h s n
    have hb := hC n hn2
    have hle := hbr.trans_le hb
    simp only [GoldbachF2tExp2CorrAux.Part27a1.muK, GoldbachF2tExp2GowersAux.Part30d.monicPolyK] at hle
    refine le_trans (le_of_eq ?_) hle
    congr 1
  · intro D hD
    obtain ⟨C, hCpos, hC⟩ :=
      GoldbachF2tExp2GowersAux.Part30d.thm_exp2_anfD_sarnak_Fq (K := K) hD hL h hh
    refine ⟨C, hCpos, fun n Φ hn2 hΦ => ?_⟩
    have hΦ_anf : GoldbachF2tExp2BdhAux.Part30a.ANFDegreeLeK D Φ := hΦ
    have hΦ_poly : GoldbachF2tExp2BdhAux.Part30a.ANFDegreeLeK D
        (Φ ∘ GoldbachF2tExp2GowersAux.Part30d.polyToCoeffHom K n) :=
      GoldbachF2tExp2BdhAux.Part30a.anf_comp_addHom
        (GoldbachF2tExp2GowersAux.Part30d.polyToCoeffHom K n) hΦ_anf
    have hbr := GoldbachF2tExp2HigherGowers.anf_sarnak_lhs_bridge (K := K) h n Φ
    have hb := hC n hn2 (Φ ∘ GoldbachF2tExp2GowersAux.Part30d.polyToCoeffHom K n) hΦ_poly
    have hle := hbr.trans_le hb
    simp only [GoldbachF2tExp2CorrAux.Part27a1.muK, GoldbachF2tExp2GowersAux.Part30d.monicPolyK] at hle
    refine le_trans (le_of_eq ?_) hle
    congr 2
