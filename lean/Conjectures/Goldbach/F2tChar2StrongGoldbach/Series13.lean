import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part29aTDualLocalAndVdCFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part29c1GoodSetsAndPackingFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series08
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Subspaces

-- Adapted for this bundle from SuperPolyChar2.Part32b1GenLamLocalFactors. See entry for licenses and changes.
section Part32b1GenLamLocalFactors
namespace SuperPolyChar2.Part32b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29c1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def genLamLinearK (Λ : K[X]) (δ : K[X] × K[X]) : K[X] × K[X] :=
  (split0K Λ * δ.1 + X * split1K Λ * δ.2, split0K Λ * δ.2 + split1K Λ * δ.1)

set_option maxHeartbeats 4000000 in
noncomputable def genLamAffineK (Λ : K[X]) (c_aff x : K[X] × K[X]) : K[X] × K[X] :=
  genLamLinearK Λ x + c_aff

set_option maxHeartbeats 4000000 in
theorem genLamLinearK_zero (Λ : K[X]) : genLamLinearK Λ 0 = 0 := by
  apply Prod.ext <;> simp [genLamLinearK]

set_option maxHeartbeats 4000000 in
theorem genLamLinearK_add (Λ : K[X]) (δ₁ δ₂ : K[X] × K[X]) :
    genLamLinearK Λ (δ₁ + δ₂) = genLamLinearK Λ δ₁ + genLamLinearK Λ δ₂ := by
  apply Prod.ext <;> simp only [genLamLinearK, Prod.fst_add, Prod.snd_add] <;> ring

set_option maxHeartbeats 4000000 in
theorem genLamLinearK_smul (Λ R : K[X]) (δ : K[X] × K[X]) :
    genLamLinearK Λ (R * δ.1, R * δ.2) =
      (R * (genLamLinearK Λ δ).1, R * (genLamLinearK Λ δ).2) := by
  apply Prod.ext <;> simp only [genLamLinearK] <;> ring

set_option maxHeartbeats 4000000 in
theorem genLamAffineK_add (Λ : K[X]) (c_aff x δ : K[X] × K[X]) :
    genLamAffineK Λ c_aff (x + δ) = genLamAffineK Λ c_aff x + genLamLinearK Λ δ := by
  unfold genLamAffineK; rw [genLamLinearK_add]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

set_option maxHeartbeats 4000000 in
theorem genLamLinearK_one (δ : K[X] × K[X]) : genLamLinearK (1 : K[X]) δ = δ := by
  have h0 : split0K (1 : K[X]) = 1 := by
    have h := split0K_frob (K := K) 1 0; simpa using h
  have h1 : split1K (1 : K[X]) = 0 := by
    have h := split1K_frob (K := K) 1 0; simpa using h
  apply Prod.ext <;> simp [genLamLinearK, h0, h1]

set_option maxHeartbeats 4000000 in
theorem frobNormMapK_genLamLinearK (Λ : K[X]) (δ : K[X] × K[X]) :
    frobNormMapK (genLamLinearK Λ δ) = Λ * frobNormMapK δ := by
  unfold frobNormMapK genLamLinearK
  rw [CharTwo.add_sq, CharTwo.add_sq]
  conv_rhs => rw [frobenius_split_exists_K Λ]
  ring

set_option maxHeartbeats 4000000 in
theorem frobNormMapK_genLamAffineK (Λ : K[X]) (c_aff x : K[X] × K[X]) :
    frobNormMapK (genLamAffineK Λ c_aff x) = Λ * frobNormMapK x + frobNormMapK c_aff := by
  unfold genLamAffineK; rw [frobNormMapK_add, frobNormMapK_genLamLinearK]

set_option maxHeartbeats 4000000 in
theorem genLamLinearK_sq (Λ : K[X]) (δ : K[X] × K[X]) :
    genLamLinearK Λ (genLamLinearK Λ δ) = (Λ * δ.1, Λ * δ.2) := by
  have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
  have hsp := frobenius_split_exists_K Λ
  apply Prod.ext <;> dsimp only [genLamLinearK]
  · calc split0K Λ * (split0K Λ * δ.1 + X * split1K Λ * δ.2) +
            X * split1K Λ * (split0K Λ * δ.2 + split1K Λ * δ.1)
        = (split0K Λ ^ 2 + X * split1K Λ ^ 2) * δ.1 +
            (2 : K[X]) * (X * split0K Λ * split1K Λ * δ.2) := by ring
      _ = Λ * δ.1 := by rw [← hsp, htwo, zero_mul, add_zero]
  · calc split0K Λ * (split0K Λ * δ.2 + split1K Λ * δ.1) +
            split1K Λ * (split0K Λ * δ.1 + X * split1K Λ * δ.2)
        = (split0K Λ ^ 2 + X * split1K Λ ^ 2) * δ.2 +
            (2 : K[X]) * (split0K Λ * split1K Λ * δ.1) := by ring
      _ = Λ * δ.2 := by rw [← hsp, htwo, zero_mul, add_zero]

set_option maxHeartbeats 4000000 in
theorem axis_case1_frobNorm_eq (π F : K[X]) (x : K[X] × K[X]) :
    axisE π F + π * frobNormMapK x =
      frobNormMapK (genLamAffineK π (splitPairK (axisE π F)) x) := by
  rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK, add_comm]

set_option maxHeartbeats 4000000 in
theorem axis_case2_frobNorm_eq (π F : K[X]) (x : K[X] × K[X]) :
    axisE π F /ₘ π + frobNormMapK x =
      frobNormMapK (genLamAffineK 1 (splitPairK (axisE π F /ₘ π)) x) := by
  rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK, one_mul, add_comm]

set_option maxHeartbeats 4000000 in
theorem dvd_frobNormMapK_genLamLinearK_iff {P Λ : K[X]} (hIrr : Irreducible P)
    (hnd : ¬ (P ∣ Λ)) (δ : K[X] × K[X]) :
    P ∣ frobNormMapK (genLamLinearK Λ δ) ↔ P ∣ frobNormMapK δ := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  rw [frobNormMapK_genLamLinearK]
  exact ⟨fun h => (hPr.dvd_or_dvd h).resolve_left hnd, fun h => dvd_mul_of_dvd_right h Λ⟩

set_option maxHeartbeats 4000000 in
theorem dvd_snd_genLamLinearK_iff {P Λ : K[X]} (hIrr : Irreducible P)
    (hnd : ¬ (P ∣ Λ)) {δ : K[X] × K[X]} (hku : P ∣ frobNormMapK δ) :
    P ∣ (genLamLinearK Λ δ).2 ↔ P ∣ δ.2 := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  constructor
  · intro hy2
    set y := genLamLinearK Λ δ
    have hfy : P ∣ frobNormMapK y := (dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ).mpr hku
    have hy1sq : P ∣ y.1 ^ 2 := by
      have heq : y.1 ^ 2 = frobNormMapK y - X * y.2 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hfy (dvd_mul_of_dvd_right (dvd_trans hy2 ⟨y.2, sq _⟩) _)
    have hy1 : P ∣ y.1 := hPr.dvd_of_dvd_pow hy1sq
    have hsq : P ∣ (genLamLinearK Λ y).2 := by
      dsimp only [genLamLinearK]
      exact dvd_add (dvd_mul_of_dvd_right hy2 _) (dvd_mul_of_dvd_right hy1 _)
    have heq2 : (genLamLinearK Λ y).2 = Λ * δ.2 := congrArg Prod.snd (genLamLinearK_sq Λ δ)
    rw [heq2] at hsq
    exact (hPr.dvd_or_dvd hsq).resolve_left hnd
  · intro hd2
    have hd1sq : P ∣ δ.1 ^ 2 := by
      have heq : δ.1 ^ 2 = frobNormMapK δ - X * δ.2 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hku (dvd_mul_of_dvd_right (dvd_trans hd2 ⟨δ.2, sq _⟩) _)
    have hd1 : P ∣ δ.1 := hPr.dvd_of_dvd_pow hd1sq
    dsimp only [genLamLinearK]
    exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)

set_option maxHeartbeats 4000000 in
theorem deltaList_comp_genLamAffineK (Λ : K[X]) (c_aff : K[X] × K[X])
    (ds : List (K[X] × K[X])) (f : (K[X] × K[X]) → ℤ) (x : K[X] × K[X]) :
    deltaList ds (fun y => f (genLamAffineK Λ c_aff y)) x =
      deltaList (ds.map (genLamLinearK Λ)) f (genLamAffineK Λ c_aff x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, deltaList_cons]
    have hstep : deltaOne d (fun y => f (genLamAffineK Λ c_aff y)) =
        fun y => deltaOne (genLamLinearK Λ d) f (genLamAffineK Λ c_aff y) := by
      ext y; unfold deltaOne; dsimp only; rw [genLamAffineK_add]
    rw [hstep, ih]

set_option maxHeartbeats 4000000 in
noncomputable def chiMultiPK_genLam (Λ : K[X]) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) : ℤ :=
  chiMultiPK M U P (genLamAffineK Λ c_aff x)

set_option maxHeartbeats 4000000 in
noncomputable def chiProdK_genLam (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) (B : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ irredSuppK B, chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P x

set_option maxHeartbeats 4000000 in
theorem abs_chiMultiPK_genLam_le_one (Λ : K[X]) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) :
    |chiMultiPK_genLam Λ c_aff M U P x| ≤ 1 :=
  abs_chiMultiPK_le_one M U P _

set_option maxHeartbeats 4000000 in
theorem abs_chiProdK_genLam_le_one (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) (B : K[X]) (x : K[X] × K[X]) :
    |chiProdK_genLam compLam compCaff compM compU B x| ≤ 1 := by
  unfold chiProdK_genLam; rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun P _ => abs_chiMultiPK_genLam_le_one _ _ _ _ _ _)).trans_eq Finset.prod_const_one

set_option maxHeartbeats 4000000 in
theorem genLamAffineK_modByMonic {P : K[X]} (hPm : P.Monic) (Λ : K[X])
    (c_aff x : K[X] × K[X]) :
    ((genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).1 %ₘ P,
     (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).2 %ₘ P) =
      ((genLamAffineK Λ c_aff x).1 %ₘ P, (genLamAffineK Λ c_aff x).2 %ₘ P) := by
  have hd1 : P ∣ x.1 %ₘ P - x.1 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K x.1 P)
  have hd2 : P ∣ x.2 %ₘ P - x.2 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K x.2 P)
  apply Prod.ext <;> apply modByMonic_eq_of_dvd_sub_K hPm
  · have heq : (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).1 - (genLamAffineK Λ c_aff x).1 =
        split0K Λ * (x.1 %ₘ P - x.1) + X * split1K Λ * (x.2 %ₘ P - x.2) := by
      simp only [genLamAffineK, genLamLinearK, Prod.fst_add]; ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  · have heq : (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).2 - (genLamAffineK Λ c_aff x).2 =
        split0K Λ * (x.2 %ₘ P - x.2) + split1K Λ * (x.1 %ₘ P - x.1) := by
      simp only [genLamAffineK, genLamLinearK, Prod.snd_add]; ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)

set_option maxHeartbeats 4000000 in
theorem chiMultiPK_genLam_modByMonic (Λ : K[X]) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) {P : K[X]} (hPm : P.Monic) (x : K[X] × K[X]) :
    chiMultiPK_genLam Λ c_aff M U P x =
      chiMultiPK_genLam Λ c_aff M U P (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiPK_genLam
  rw [chiMultiPK_modByMonic M U hPm (genLamAffineK Λ c_aff x),
    chiMultiPK_modByMonic M U hPm (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)),
    genLamAffineK_modByMonic hPm Λ c_aff x]

set_option maxHeartbeats 4000000 in
theorem lem_3step_cubic_annihilation_genLam_local_Fq {P M Λ : K[X]} {U : Finset K[X]}
    (_hPm : P.Monic) (hIrr : Irreducible P) (hnd : ¬ (P ∣ Λ)) (c_aff : K[X] × K[X])
    {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : P ∣ frobNormMapK δ₁) (h2 : P ∣ frobNormMapK δ₂) (h3 : P ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPK_genLam Λ c_aff M U P) x =
      if ∀ u ∈ U, ¬ (P ∣ frobNormMapK (genLamAffineK Λ c_aff x) + u) then 1 else 0 := by
  unfold chiMultiPK_genLam
  rw [deltaList_comp_genLamAffineK]
  simp only [List.map_cons, List.map_nil]
  exact lem_3step_cubic_annihilation_local_plain_Fq hIrr
    ((dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ₁).mpr h1)
    ((dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ₂).mpr h2)
    ((dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ₃).mpr h3)
    (genLamAffineK Λ c_aff x)

set_option maxHeartbeats 4000000 in
theorem card_subBoxK_filter_genLam_dvd {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) {P Λ : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) (hnd : ¬ (P ∣ Λ))
    (hPd : P.natDegree ≤ α + β) (c_aff : K[X] × K[X]) (r : K[X]) :
    ((subBoxK α β x₀).filter
        (fun x => P ∣ frobNormMapK (genLamAffineK Λ c_aff x) + r)).card =
      qK K ^ (α + β - P.natDegree) := by
  have hcop : IsCoprime Λ P := (hIrr.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨s_inv, v, hbez⟩ := hcop
  have hSinv : P ∣ Λ * s_inv - 1 := ⟨-v, by linear_combination hbez⟩
  have hiff : ∀ x : K[X] × K[X],
      (P ∣ frobNormMapK (genLamAffineK Λ c_aff x) + r) ↔
        (P ∣ frobNormMapK x + s_inv * (frobNormMapK c_aff + r)) := by
    intro x; rw [frobNormMapK_genLamAffineK, add_assoc]
    set w := frobNormMapK c_aff + r
    constructor
    · intro hd
      rw [show frobNormMapK x + s_inv * w = s_inv * (Λ * frobNormMapK x + w) - (Λ * s_inv - 1) * frobNormMapK x by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hd s_inv) (dvd_mul_of_dvd_left hSinv _)
    · intro hd
      rw [show Λ * frobNormMapK x + w = Λ * (frobNormMapK x + s_inv * w) - (Λ * s_inv - 1) * w by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hd Λ) (dvd_mul_of_dvd_left hSinv _)
  simp_rw [hiff]
  exact card_subBoxK_filter_dvd hbal x₀ hPm hPd (s_inv * (frobNormMapK c_aff + r))

set_option maxHeartbeats 4000000 in
private theorem lem_3step_pointwise_bound_genLam_Fq
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hB_lam : ∀ P ∈ irredSuppK B, ¬ (P ∣ compLam P))
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hd1 : B ∣ frobNormMapK δ₁) (hd2 : B ∣ frobNormMapK δ₂) (hd3 : B ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
  have hcomm_list : ∀ f : (K[X] × K[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := by
    intro f; rw [deltaList_append]
    have hstep : ∀ (δ : K[X] × K[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' := deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'; simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]; rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ irredSuppK B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
          (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
              (y + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    intro P hP y
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPm := monic_of_mem_irredSuppK hP
    have hPr := prime_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos hPm hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
    rw [hcomm_list, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃]
        (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P) z) + u)
        then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_genLam_local_Fq hPm hIrr (hB_lam P hP) (compCaff P)
        (dvd_trans hPB hd1) (dvd_trans hPB hd2) (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (y + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
      rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProdK_genLam; rw [deltaList_finset_prod]
  have hprod_eq : (∏ P ∈ irredSuppK B,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) x) =
      if ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
          ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
        ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero hP ?_
      rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩
  rw [hprod_eq]
  by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
        (x + bitShiftSum ds_other ε)) + u)
  · rw [ite_eq_left hall, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · rw [ite_eq_right hall, Int.cast_zero, sub_zero, abs_one]
    push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have h1 : (1 : ℝ) ≤ ∑ u' ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u' then (1 : ℝ) else 0 := by
      simpa [hd] using Finset.single_le_sum (f := fun u' =>
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u' then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
    have h2 : (1 : ℝ) ≤ ∑ ε' : Fin ds_other.length → Bool, ∑ u' ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε')) + u' then (1 : ℝ) else 0 :=
      h1.trans (Finset.single_le_sum (f := fun ε' => ∑ u' ∈ compU P,
          if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε')) + u' then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        (Finset.mem_univ ε))
    exact h2.trans (Finset.single_le_sum (f := fun Q => ∑ ε' : Fin ds_other.length → Bool, ∑ u' ∈ compU Q,
        if Q ∣ frobNormMapK (genLamAffineK (compLam Q) (compCaff Q)
          (x + bitShiftSum ds_other ε')) + u' then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))) hP)

set_option maxHeartbeats 4000000 in
theorem lem_3step_cubic_annihilation_genLam_l1_Fq {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hBdeg : B.natDegree ≤ α + β)
    (hB_lam : ∀ P ∈ irredSuppK B, ¬ (P ∣ compLam P))
    (hUL : ∀ P ∈ irredSuppK B, (compU P).card ≤ L)
    (ds : List (K[X] × K[X])) {ds_other : List (K[X] × K[X])} {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hperm : ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]))
    (hd1 : δ₁ ∈ frobNormSubspaceK α β B) (hd2 : δ₂ ∈ frobNormSubspaceK α β B)
    (hd3 : δ₃ ∈ frobNormSubspaceK α β B) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)| ≤
      (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h1 : B ∣ frobNormMapK δ₁ := ((mem_frobNormSubspaceK_iff hbal hBm hBdeg δ₁).mp hd1).2
  have h2 : B ∣ frobNormMapK δ₂ := ((mem_frobNormSubspaceK_iff hbal hBm hBdeg δ₂).mp hd2).2
  have h3 : B ∣ frobNormMapK δ₃ := ((mem_frobNormSubspaceK_iff hbal hBm hBdeg δ₃).mp hd3).2
  have hlen : ds_other.length = ds.length - 3 := by
    have := hperm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  have hpt : ∀ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := fun x _ => by
    rw [deltaList_perm hperm]
    exact lem_3step_pointwise_bound_genLam_Fq compLam compCaff compM compU hBm hB_lam ds_other h1 h2 h3 x
  have hsum_x : (∑ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)|) ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u)).card : ℝ) := by
    calc _ ≤ ∑ x ∈ subBoxK α β x₀, ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool,
            ∑ u ∈ compU P, if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
            ∑ x ∈ subBoxK α β x₀, if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
          Finset.sum_congr rfl (fun _ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one])))
  have hcard : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
      (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)).card : ℝ) =
        (qK K : ℝ) ^ (α + β - P.natDegree) := fun P hP ε u _ => by
    have hPm := monic_of_mem_irredSuppK hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos hPm (prime_of_mem_irredSuppK hP) hBm.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK hP)
    have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBdeg
    have hshift : ∀ x, frobNormMapK (genLamAffineK (compLam P) (compCaff P) (x + bitShiftSum ds_other ε)) + u =
        frobNormMapK (genLamAffineK (compLam P) (compCaff P) x) +
          (frobNormMapK (genLamLinearK (compLam P) (bitShiftSum ds_other ε)) + u) := fun x => by
      rw [genLamAffineK_add, frobNormMapK_add]; ring
    simp_rw [hshift]
    exact_mod_cast card_subBoxK_filter_genLam_dvd hbal x₀ hPm hIrr (hB_lam P hP) hPd (compCaff P) _
  have hinner : (∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
      (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)).card : ℝ)) ≤
      (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (α + β - P.natDegree) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun P hP => ?_)
    have h1' : (∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u)).card : ℝ)) =
        (2 : ℝ) ^ (ds.length - 3) * ((compU P).card : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
      rw [Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun u hu => hcard P hP ε u hu))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        hlen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [h1']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL P hP) (by positivity)) (by positivity)
  calc (1 / (qK K : ℝ) ^ (α + β)) * _
      ≤ (1 / (qK K : ℝ) ^ (α + β)) * ((2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (α + β - P.natDegree)) :=
        mul_le_mul_of_nonneg_left (hsum_x.trans hinner) (by positivity)
    _ = (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [← mul_assoc, mul_comm (1 / (qK K : ℝ) ^ (α + β)), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun P hP => ?_)
        have hPm := monic_of_mem_irredSuppK hP
        have hPB : P ∣ B := (dvd_iff_multK_pos hPm (prime_of_mem_irredSuppK hP) hBm.ne_zero).mpr
          (multK_pos_of_mem_irredSuppK hP)
        have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBdeg
        rw [zpow_neg, zpow_natCast, one_div, mul_comm]
        have hpow : (qK K : ℝ) ^ (α + β) = (qK K : ℝ) ^ (α + β - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel hPd]
        rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]

set_option maxHeartbeats 4000000 in
theorem lem_3step_cubic_annihilation_genLam_l1_multi_Fq {α β L t : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : Fin t → K[X]) (hBm : ∀ r, (B r).Monic) (hBdeg : ∀ r, (B r).natDegree ≤ α + β)
    (hB_lam : ∀ r, ∀ P ∈ irredSuppK (B r), ¬ (P ∣ compLam P))
    (hUL : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L)
    (ds : List (K[X] × K[X]))
    (h3 : ∀ r : Fin t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
      ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
      δ₁ ∈ frobNormSubspaceK α β (B r) ∧ δ₂ ∈ frobNormSubspaceK α β (B r) ∧
      δ₃ ∈ frobNormSubspaceK α β (B r)) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - ∏ r : Fin t,
          (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| ≤
      (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
        ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hpt : ∀ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - ∏ r : Fin t,
          (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| ≤
      ∑ r : Fin t, |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| :=
    fun x _ => abs_one_sub_finset_prod_le Finset.univ _ (fun r _ => by
      exact_mod_cast deltaList_abs_le_one ds (abs_chiProdK_genLam_le_one compLam compCaff compM compU (B r)) x)
  calc (1 / (qK K : ℝ) ^ (α + β)) * _
      ≤ (1 / (qK K : ℝ) ^ (α + β)) * ∑ x ∈ subBoxK α β x₀,
          ∑ r : Fin t, |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = ∑ r : Fin t, (1 / (qK K : ℝ) ^ (α + β)) *
          ∑ x ∈ subBoxK α β x₀,
            |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ r : Fin t, (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) :=
        Finset.sum_le_sum (fun r _ => by
          obtain ⟨ds_other, δ₁, δ₂, δ₃, hperm, hd1, hd2, hd3⟩ := h3 r
          exact lem_3step_cubic_annihilation_genLam_l1_Fq hbal x₀ compLam compCaff compM compU
            (hBm r) (hBdeg r) (hB_lam r) (hUL r) ds hperm hd1 hd2 hd3)
    _ = _ := by rw [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
noncomputable def genLamLinearInvK (Λ Λ_inv : K[X]) (y : K[X] × K[X]) : K[X] × K[X] :=
  (Λ_inv * (genLamLinearK Λ y).1, Λ_inv * (genLamLinearK Λ y).2)

set_option maxHeartbeats 4000000 in
noncomputable def genLamAffineEquivDegreeLTK {P Λ Λ_inv : K[X]} (hPm : P.Monic)
    (c_aff : K[X] × K[X]) (hΛinv : P ∣ Λ * Λ_inv - 1) :
    (degreeLT K P.natDegree × degreeLT K P.natDegree) ≃
      (degreeLT K P.natDegree × degreeLT K P.natDegree) :=
  { toFun := fun p =>
      (⟨(genLamAffineK Λ c_aff (p.1.1, p.2.1)).1 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩,
       ⟨(genLamAffineK Λ c_aff (p.1.1, p.2.1)).2 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩)
    invFun := fun q =>
      (⟨(genLamLinearInvK Λ Λ_inv ((q.1.1, q.2.1) + c_aff)).1 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩,
       ⟨(genLamLinearInvK Λ Λ_inv ((q.1.1, q.2.1) + c_aff)).2 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩)
    left_inv := fun ⟨a, b⟩ => by
      set y := genLamAffineK Λ c_aff (a.1, b.1)
      have hd1 : P ∣ y.1 %ₘ P - y.1 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K y.1 P)
      have hd2 : P ∣ y.2 %ₘ P - y.2 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K y.2 P)
      have hsq := genLamLinearK_sq Λ (a.1, b.1)
      have hcc1 : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
      have hcc2 : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
      have hsub1 : (genLamLinearInvK Λ Λ_inv ((y.1 %ₘ P, y.2 %ₘ P) + c_aff)).1 - a.1 =
          Λ_inv * (split0K Λ * (y.1 %ₘ P - y.1) + X * split1K Λ * (y.2 %ₘ P - y.2)) +
          (Λ * Λ_inv - 1) * a.1 := by
        have h1 := congrArg Prod.fst hsq
        simp only [genLamLinearInvK, genLamLinearK, Prod.fst_add, Prod.snd_add] at h1 ⊢
        dsimp only [y, genLamAffineK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h1 + (Λ_inv * split0K Λ) * hcc1 + (Λ_inv * X * split1K Λ) * hcc2
      have hsub2 : (genLamLinearInvK Λ Λ_inv ((y.1 %ₘ P, y.2 %ₘ P) + c_aff)).2 - b.1 =
          Λ_inv * (split0K Λ * (y.2 %ₘ P - y.2) + split1K Λ * (y.1 %ₘ P - y.1)) +
          (Λ * Λ_inv - 1) * b.1 := by
        have h2 := congrArg Prod.snd hsq
        simp only [genLamLinearInvK, genLamLinearK, Prod.fst_add, Prod.snd_add] at h2 ⊢
        dsimp only [y, genLamAffineK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h2 + (Λ_inv * split0K Λ) * hcc2 + (Λ_inv * split1K Λ) * hcc1
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm a.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub1]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)) _)
          (dvd_mul_of_dvd_left hΛinv _)
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm b.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub2]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)) _)
          (dvd_mul_of_dvd_left hΛinv _)
    right_inv := fun ⟨a, b⟩ => by
      set z := genLamLinearInvK Λ Λ_inv ((a.1, b.1) + c_aff)
      have hd1 : P ∣ z.1 %ₘ P - z.1 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K z.1 P)
      have hd2 : P ∣ z.2 %ₘ P - z.2 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K z.2 P)
      have hsq := genLamLinearK_sq Λ (a.1 + c_aff.1, b.1 + c_aff.2)
      have hcc1 : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
      have hcc2 : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
      have hsub1 : (genLamAffineK Λ c_aff (z.1 %ₘ P, z.2 %ₘ P)).1 - a.1 =
          split0K Λ * (z.1 %ₘ P - z.1) + X * split1K Λ * (z.2 %ₘ P - z.2) +
          (Λ * Λ_inv - 1) * (a.1 + c_aff.1) := by
        have h1 := congrArg Prod.fst hsq
        simp only [genLamAffineK, genLamLinearK, Prod.fst_add] at h1 ⊢
        dsimp only [z, genLamLinearInvK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h1 + hcc1
      have hsub2 : (genLamAffineK Λ c_aff (z.1 %ₘ P, z.2 %ₘ P)).2 - b.1 =
          split0K Λ * (z.2 %ₘ P - z.2) + split1K Λ * (z.1 %ₘ P - z.1) +
          (Λ * Λ_inv - 1) * (b.1 + c_aff.2) := by
        have h2 := congrArg Prod.snd hsq
        simp only [genLamAffineK, genLamLinearK, Prod.snd_add] at h2 ⊢
        dsimp only [z, genLamLinearInvK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h2 + hcc2
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm a.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub1]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
          (dvd_mul_of_dvd_left hΛinv _)
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm b.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub2]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _))
          (dvd_mul_of_dvd_left hΛinv _) }

set_option maxHeartbeats 4000000 in
theorem abs_localWalshK_comp_genLamAffineK {P Λ : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hnd : ¬ (P ∣ Λ)) (c_aff : K[X] × K[X])
    (g : (K[X] × K[X]) → ℤ) (hg : ∀ x, g x = g (x.1 %ₘ P, x.2 %ₘ P)) (u v : K[X]) :
    ∃ u' v' : K[X],
      |localWalshK P (fun x => g (genLamAffineK Λ c_aff x)) u v| =
        |localWalshK P g u' v'| := by
  have hcop : IsCoprime Λ P := (hIrr.coprime_iff_not_dvd.mpr hnd).symm
  set Λ_inv := bezoutCofK Λ P
  have hΛinv : P ∣ Λ * Λ_inv - 1 := bezoutCofK_spec hcop
  set u' := Λ_inv * (u * split0K Λ + v * split1K Λ)
  set v' := Λ_inv * (u * X * split1K Λ + v * split0K Λ)
  set c_phase := Λ_inv * (u * (split0K Λ * c_aff.1 + X * split1K Λ * c_aff.2) +
    v * (split0K Λ * c_aff.2 + split1K Λ * c_aff.1))
  let e := genLamAffineEquivDegreeLTK hPm c_aff hΛinv
  have hsp := frobenius_split_exists_K Λ
  have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
  have heq : localWalshK P (fun x => g (genLamAffineK Λ c_aff x)) u v =
      resCharK P c_phase * localWalshK P g u' v' := by
    unfold localWalshK
    let _ : Fintype (degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => e p) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun q _ => ⟨e.symm q, Finset.mem_univ _, e.apply_symm_apply q⟩) ?_
    rintro ⟨a, b⟩ _
    change g (genLamAffineK Λ c_aff (a.1, b.1)) * resCharK P (u * a.1 + v * b.1) =
      resCharK P c_phase *
        (g ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P, (genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P) *
          resCharK P (u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
            v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P)))
    rw [hg (genLamAffineK Λ c_aff (a.1, b.1))]
    have hchar : resCharK P (u * a.1 + v * b.1) =
        resCharK P c_phase * resCharK P (u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P)) := by
      rw [← resCharK_add]
      apply resCharK_eq_of_dvd_sub
      have hd1 : P ∣ (genLamAffineK Λ c_aff (a.1, b.1)).1 -
          (genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P := dvd_sub_modByMonic_K _ P
      have hd2 : P ∣ (genLamAffineK Λ c_aff (a.1, b.1)).2 -
          (genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P := dvd_sub_modByMonic_K _ P
      have hmain : P ∣ (u * a.1 + v * b.1) -
          (c_phase + (u' * (genLamAffineK Λ c_aff (a.1, b.1)).1 +
            v' * (genLamAffineK Λ c_aff (a.1, b.1)).2)) := by
        have hcalc : (u * a.1 + v * b.1) -
            (c_phase + (u' * (genLamAffineK Λ c_aff (a.1, b.1)).1 +
              v' * (genLamAffineK Λ c_aff (a.1, b.1)).2)) =
            -(Λ * Λ_inv - 1) * (u * a.1 + v * b.1) -
            (2 : K[X]) * (Λ_inv * (u * X * split0K Λ * split1K Λ * b.1 +
              v * split0K Λ * split1K Λ * a.1 +
              u * (split0K Λ * c_aff.1 + X * split1K Λ * c_aff.2) +
              v * (split0K Λ * c_aff.2 + split1K Λ * c_aff.1))) := by
          dsimp only [u', v', c_phase, genLamAffineK, genLamLinearK, Prod.fst_add, Prod.snd_add]
          linear_combination (Λ_inv * (u * a.1 + v * b.1)) * hsp
        rw [hcalc, htwo, zero_mul, sub_zero]
        exact dvd_mul_of_dvd_left (dvd_neg.mpr hΛinv) _
      have hsplit : (u * a.1 + v * b.1) -
          (c_phase + (u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
            v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P))) =
          ((u * a.1 + v * b.1) - (c_phase + (u' * (genLamAffineK Λ c_aff (a.1, b.1)).1 +
            v' * (genLamAffineK Λ c_aff (a.1, b.1)).2))) +
          u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 - (genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 - (genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P) := by ring
      rw [hsplit]
      exact dvd_add (dvd_add hmain (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
    rw [hchar]; ring
  exact ⟨u', v', by rw [heq, abs_mul, abs_resCharK, one_mul]⟩

set_option maxHeartbeats 4000000 in
noncomputable def genLamPoleScaleK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) : AdjoinRoot P :=
  poleCoordK P (splitPairK Λ)

set_option maxHeartbeats 4000000 in
noncomputable def genLamPoleCoordK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) (δ : K[X] × K[X]) : AdjoinRoot P :=
  poleCoordK P (genLamLinearK Λ δ)

set_option maxHeartbeats 4000000 in
theorem poleCoordK_genLamLinearK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) (δ : K[X] × K[X]) :
    poleCoordK P (genLamLinearK Λ δ) = genLamPoleScaleK P Λ * poleCoordK P δ := by
  unfold genLamPoleScaleK splitPairK
  unfold poleCoordK genLamLinearK
  simp only [map_add, map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
  ring

set_option maxHeartbeats 4000000 in
theorem genLamPoleCoordK_eq_mul (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) (δ : K[X] × K[X]) :
    genLamPoleCoordK P Λ δ = genLamPoleScaleK P Λ * poleCoordK P δ :=
  poleCoordK_genLamLinearK P Λ δ

set_option maxHeartbeats 4000000 in
theorem genLamPoleScaleK_ne_zero {P Λ : K[X]} (hnd : ¬ (P ∣ Λ))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    genLamPoleScaleK P Λ ≠ 0 := by
  unfold genLamPoleScaleK
  intro h0
  have hd := (poleCoordK_eq_zero_iff P (splitPairK Λ)).mp h0
  rw [frobNormMapK_splitPairK] at hd
  exact hnd hd

set_option maxHeartbeats 4000000 in
theorem abs_localWalshK_deltaList_chiMultiPK_genLam_le {P M Λ : K[X]} {U : Finset K[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hnd : ¬ (P ∣ Λ)) (c_aff : K[X] × K[X])
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X])
    (hku : P ∣ frobNormMapK δk) (hks : ¬ P ∣ δk.2)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (genLamPoleCoordK P Λ)) (poleSetK P U)).Nonempty)
    (u v : K[X]) :
    |localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK_genLam Λ c_aff M U P)) u v| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (qK K : ℤ) ^ P.natDegree := by
  let g : (K[X] × K[X]) → ℤ :=
    deltaList (ds.map (genLamLinearK Λ) ++ [genLamLinearK Λ δk]) (chiMultiPK M U P)
  have hpull : deltaList (ds ++ [δk]) (chiMultiPK_genLam Λ c_aff M U P) =
      fun x => g (genLamAffineK Λ c_aff x) := by
    ext x; unfold chiMultiPK_genLam; rw [deltaList_comp_genLamAffineK]; simp [g]
  have hg_per : ∀ x : K[X] × K[X], g x = g (x.1 %ₘ P, x.2 %ₘ P) := by
    intro x; dsimp only [g]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    rw [chiMultiPK_modByMonic _ _ hP, chiMultiPK_modByMonic _ _ hP ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext <;> apply modByMonic_eq_of_dvd_sub_K hP
    · exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum _ ε).1) - (x.1 %ₘ P + (bitShiftSum _ ε).1) = _
        linear_combination (Polynomial.modByMonic_add_div x.1 P).symm⟩
    · exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum _ ε).2) - (x.2 %ₘ P + (bitShiftSum _ ε).2) = _
        linear_combination (Polynomial.modByMonic_add_div x.2 P).symm⟩
  rw [hpull]
  obtain ⟨u', v', hweq⟩ := abs_localWalshK_comp_genLamAffineK hP hIrr hnd c_aff g hg_per u v
  rw [hweq]
  have hku' : P ∣ frobNormMapK (genLamLinearK Λ δk) :=
    (dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δk).mpr hku
  have hks' : ¬ P ∣ (genLamLinearK Λ δk).2 := fun h =>
    hks ((dvd_snd_genLamLinearK_iff hIrr hnd hku).mp h)
  have hne' : (iterSymmDiff ((ds.map (genLamLinearK Λ)).map (poleCoordK P)) (poleSetK P U)).Nonempty := by
    rwa [List.map_map]
  simpa [g] using abs_localWalshK_deltaList_chiMultiPK_le hP hIrr hP1 hP2 hUinj
    (ds.map (genLamLinearK Λ)) (genLamLinearK Λ δk) hku' hks' hne' u' v'

set_option maxHeartbeats 4000000 in
theorem abs_subBoxK_delta_chiProdK_genLam_le {α β L : ℕ} (x₀ : K[X] × K[X])
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {Qstar : K[X]} (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar)
    (hQA : α ≤ Qstar.natDegree) (hQB : β ≤ Qstar.natDegree)
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X]) (hku : Qstar ∣ frobNormMapK δk)
    (hgood : ∀ P ∈ irredSuppK Qstar,
      ¬ (P ∣ compLam P) ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        (iterSymmDiff (ds.map (genLamPoleCoordK P (compLam P)))
          (poleSetK P (compU P))).Nonempty) :
    |(∑ x ∈ subBoxK α β x₀,
        (deltaList (ds ++ [δk]) (chiProdK_genLam compLam compCaff compM compU Qstar) x : ℝ))| ≤
      ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ)) ^ (irredSuppK Qstar).card * (qK K : ℝ) ^ Qstar.natDegree := by
  set S := irredSuppK Qstar
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have hQeq : Qstar = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : K[X] → (K[X] × K[X]) → ℤ := fun P x =>
    deltaList (ds ++ [δk])
      (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) x
  have hχ_per : ∀ P ∈ S, ∀ x : K[X] × K[X], χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := by
    intro P hP x; dsimp only [χ]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    have hPm := hS_mon P hP
    rw [chiMultiPK_genLam_modByMonic _ _ _ _ hPm,
      chiMultiPK_genLam_modByMonic _ _ _ _ hPm ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext <;> apply modByMonic_eq_of_dvd_sub_K hPm
    · exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum (ds ++ [δk]) ε).1) - (x.1 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) = _
        linear_combination (Polynomial.modByMonic_add_div x.1 P).symm⟩
    · exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum (ds ++ [δk]) ε).2) - (x.2 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) = _
        linear_combination (Polynomial.modByMonic_add_div x.2 P).symm⟩
  have hprod_eq : deltaList (ds ++ [δk])
      (chiProdK_genLam compLam compCaff compM compU Qstar) = fun x => ∏ P ∈ S, χ P x :=
    funext (fun x => deltaList_finset_prod (ds ++ [δk]) S _ x)
  have hprod_per : ∀ x : K[X] × K[X],
      deltaList (ds ++ [δk]) (chiProdK_genLam compLam compCaff compM compU Qstar) x =
        deltaList (ds ++ [δk]) (chiProdK_genLam compLam compCaff compM compU Qstar)
          (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := by
    intro x; rw [hprod_eq]; refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPm := hS_mon P hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    have hmod : ∀ p : K[X], (p %ₘ Qstar) %ₘ P = p %ₘ P := fun p =>
      modByMonic_eq_of_dvd_sub_K hPm (dvd_trans hPQ ⟨-(p /ₘ Qstar), by
        linear_combination Polynomial.modByMonic_add_div p Qstar⟩)
    calc χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := hχ_per P hP x
      _ = χ P ((x.1 %ₘ Qstar) %ₘ P, (x.2 %ₘ Qstar) %ₘ P) := by rw [hmod, hmod]
      _ = χ P (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := (hχ_per P hP (x.1 %ₘ Qstar, x.2 %ₘ Qstar)).symm
  refine subBox_fourier_completion_K hQmon hQA hQB x₀ _ hprod_per _ (fun u v => ?_)
  rw [hprod_eq]
  have hW_crt : |(localWalshK (∏ P ∈ S, P) (fun x => ∏ P ∈ S, χ P x) u v : ℝ)| ≤
      ∏ P ∈ S, ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree) := by
    refine abs_localWalshK_finset_prod_le S id χ
      (fun P => (2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree)
      hS_mon hS_cop hχ_per (fun P hP u' v' => ?_) u v
    obtain ⟨hnd, hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have hb := abs_localWalshK_deltaList_chiMultiPK_genLam_le (hS_mon P hP) hIrr hnd
      (compCaff P) hP1 hP2 hUinj ds δk (dvd_trans hPQ hku) hnd2 (hne hIrr) u' v'
    have hbR : |(localWalshK P (χ P) u' v' : ℝ)| ≤
        (2 : ℝ) ^ (ds.length + 1) * ((compU P).card : ℝ) * (qK K : ℝ) ^ P.natDegree := by
      exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL) (by positivity)) (by positivity))
  rw [← hQeq] at hW_crt
  refine hW_crt.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]

end SuperPolyChar2.Part32b

end Part32b1GenLamLocalFactors

-- Adapted for this bundle from SuperPolyChar2.Part41cTargetCubic. See entry for licenses and changes.
section Part41cTargetCubic
namespace SuperPolyChar2.Part41c

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A SuperPolyChar2.Part32a
open scoped Classical

noncomputable local instance coordBoxFintype {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    Fintype (degreeLT K n) := fintypeDegreeLTK K n

section Residue

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem split1_product_residue_sq {P M : K[X]} [Fact (Irreducible P)] (h : P ∣ M)
    (u : K[X]) :
    (AdjoinRoot.mk P (split1K (M * u))) ^ 2 =
      (AdjoinRoot.mk P (split1K M)) ^ 2 * AdjoinRoot.mk P u := by
  have hzero := (AdjoinRoot.mk_eq_zero (f := P)).mpr h
  rw [← map_pow, ← derivative_eq_split1K_sq, Polynomial.derivative_mul, map_add,
    map_mul, map_mul, hzero, zero_mul, add_zero, derivative_eq_split1K_sq, map_pow]

set_option maxHeartbeats 4000000 in
theorem card_target_coordinate {P M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (h : P ∣ M) (hsimple : ¬ P ^ 2 ∣ M) {L : ℕ} (hL : P.natDegree ≤ L)
    (offset y : AdjoinRoot P) :
    (univ.filter fun u : degreeLT K L =>
      offset + AdjoinRoot.mk P (split1K (M * u.1)) = y).card =
        qK K ^ (L - P.natDegree) := by
  classical
  let d := AdjoinRoot.mk P (split1K M)
  have hd : d ≠ 0 := dLocalK_ne_zero h hsimple
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective ((y - offset)^2 / d^2)
  let r : degreeLT K P.natDegree := ⟨p %ₘ P, modByMonic_mem_degreeLTK hPm p⟩
  have hset : (univ.filter fun u : degreeLT K L =>
      offset + AdjoinRoot.mk P (split1K (M * u.1)) = y) =
      (univ.filter fun u : degreeLT K L => u.1 %ₘ P = r.1) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    have hs := split1_product_residue_sq h u.1
    change _ = d ^ 2 * _ at hs
    constructor
    · intro he
      have he' : AdjoinRoot.mk P (split1K (M * u.1)) = y-offset := by linear_combination he
      rw [he'] at hs
      have hu : AdjoinRoot.mk P u.1 = AdjoinRoot.mk P p := by
        rw [hp, eq_div_iff (pow_ne_zero 2 hd), mul_comm]; exact hs.symm
      exact congrArg (AdjoinRoot.modByMonicHom hPm) hu |> (by
        simpa only [AdjoinRoot.modByMonicHom_mk] using ·)
    · intro he
      have hu : AdjoinRoot.mk P u.1 = ((y-offset)^2 / d^2) := by
        rw [← hp, ← mk_modByMonic_K hPm u.1, ← mk_modByMonic_K hPm p]; exact congrArg _ he
      rw [hu] at hs
      have he' : (AdjoinRoot.mk P (split1K (M * u.1)))^2 = (y-offset)^2 := by
        rw [hs]; field_simp
      have hval := congrArg (sqrtK (K := AdjoinRoot P)) he'
      simp only [sqrtK_sq] at hval
      linear_combination hval
  rw [hset]
  exact card_degreeLTK_modByMonic_eq hPm hL r

set_option maxHeartbeats 4000000 in
theorem sum_target_coordinate {P M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (h : P ∣ M) (hsimple : ¬ P ^ 2 ∣ M) {L : ℕ} (hL : P.natDegree ≤ L)
    (offset : AdjoinRoot P) (f : AdjoinRoot P → ℤ) :
    (∑ u : degreeLT K L, f (offset + AdjoinRoot.mk P (split1K (M * u.1)))) =
      (qK K ^ (L - P.natDegree) : ℕ) * ∑ w, f w := by
  classical
  let g (u : degreeLT K L) := offset + AdjoinRoot.mk P (split1K (M * u.1))
  change (∑ u, f (g u)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)
    (fun u => f (g u)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ _u ∈ univ.filter (fun u => g u = y), f y := Finset.sum_congr rfl fun u hu =>
      congrArg f (mem_filter.mp hu).2
    _ = _ := by simp [g, card_target_coordinate hPm h hsimple hL offset y]

end Residue

section Cubic

open Char2Chowla.Part22a1 Char2Chowla.Part22a2

set_option maxHeartbeats 4000000 in
theorem target_cubic_coefficient_ne_zero {E : Type*} [Field E] [Fintype E]
    [CharP E 2] [Module (ZMod 2) E] (V : Submodule (ZMod 2) E)
    {x d : E} (hx : x ∉ V) (hd : d ≠ 0) :
    (∑ v ∈ subspaceFinset V, (x + v)⁻¹) / d ^ 2 ≠ 0 := by
  rw [sum_inv_subspace_coset V hx]
  exact div_ne_zero (div_ne_zero (subspaceCoeffs_zero_ne_zero V)
    (fun h => hx ((subspacePoly_eval_eq_zero_iff V x).mp h))) (pow_ne_zero 2 hd)

set_option maxHeartbeats 4000000 in
theorem card_cubic_radical_le_four {E : Type*} [Field E] [Fintype E] [CharP E 2]
    {a : E} (ha : a ≠ 0) :
    (univ.filter fun u : E => a * u ^ 2 + sqrtK (a * u) = 0).card ≤ 4 := by
  classical
  let roots := univ.filter (fun u : E => a * u^3 + 0 * u^2 = 1)
  have hs : (univ.filter fun u : E => a * u ^ 2 + sqrtK (a * u) = 0) ⊆
      insert 0 roots := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    have he := add_eq_zero_iff_eq_K.mp (mem_filter.mp hu).2
    have h2 := congrArg (fun z : E => z^2) he
    change (a * u^2)^2 = (sqrtK (a*u))^2 at h2
    rw [sq_sqrtK] at h2
    apply mem_insert_of_mem
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp only [zero_mul, add_zero]
    apply mul_left_cancel₀ (mul_ne_zero ha hu0)
    rw [mul_one]
    linear_combination h2
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by
    have hr := Char2Chowla.Part2.card_cubic_roots_le_three a 0 1 ha
    change roots.card ≤ 3 at hr
    omega))

set_option maxHeartbeats 4000000 in
theorem complete_cubic_sum_sq_le {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (tr : E →+ ZMod 2) (htrace : ∃ z, tr z ≠ 0) (hFrob : ∀ z, tr (z ^ 2) = tr z)
    {a : E} (ha : a ≠ 0) (b c e : E) :
    (∑ w : E, Char2Chowla.Part2.signZ2 (tr (a*w^3+b*w^2+c*w+e))) ^ 2 ≤
      4 * (Fintype.card E : ℤ) := by
  classical
  let p (w : E) := a*w^3+b*w^2+c*w+e
  let f (w : E) := Char2Chowla.Part2.signZ2 (tr (p w))
  let g (u : E) := a*u^3+b*u^2+c*u
  let l (u : E) := a*u^2+sqrtK (a*u)
  have hdiff (w u : E) : p (w+u) + p w = g u + (a*u^2)*w+(a*u)*w^2 := by
    dsimp [p,g]
    linear_combination (a*w^3+b*w^2+c*w+e+a*w^2*u+a*w*u^2+b*w*u) * two_eq_zero_K (K := E)
  have hlin (u w : E) : tr ((a*u)*w^2) = tr (sqrtK (a*u)*w) := by
    rw [← hFrob (sqrtK (a*u)*w),mul_pow,sq_sqrtK]
  have hchar (w u : E) : f (w+u)*f w =
      Char2Chowla.Part2.signZ2 (tr (g u)) * Char2Chowla.Part2.signZ2 (tr (l u*w)) := by
    dsimp only [f,l]
    rw [← Char2Chowla.Part2.signZ2_add, ← map_add, hdiff,
      ← Char2Chowla.Part2.signZ2_add, add_mul, map_add, map_add, map_add, hlin, map_add]
    congr 1
    simp only [map_add]
    abel
  have hcorr : (∑ x, f x)^2 = ∑ u, ∑ w, f (w+u)*f w := by
    rw [Finset.sum_comm, sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_mul]
    congr 1
    exact (Fintype.sum_equiv (Equiv.addLeft w) (fun u => f (w+u)) f (fun _ => rfl)).symm
  change (∑ x, f x)^2 ≤ _
  rw [hcorr]
  calc
    ∑ u, ∑ w, f (w+u)*f w ≤
        ∑ u : E, (if l u = 0 then (Fintype.card E : ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro u _
      simp only [hchar, ← Finset.mul_sum, Char2Chowla.Part2.sum_signZ2_mul tr htrace]
      by_cases hu : l u = 0
      · simp only [hu, ite_true]
        apply mul_le_of_le_one_left (by positivity)
        exact le_trans (le_abs_self _) (Char2Chowla.Part2.abs_signZ2 _).le
      · simp [hu]
    _ = ((univ.filter fun u : E => l u = 0).card : ℤ) * Fintype.card E := by
      rw [← Finset.sum_filter]; simp
    _ ≤ 4 * (Fintype.card E : ℤ) := by
      gcongr
      exact_mod_cast card_cubic_radical_le_four ha

set_option maxHeartbeats 4000000 in
theorem target_trace_cubic_sum_sq_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) {a : AdjoinRoot P} (ha : a ≠ 0) (b c e : AdjoinRoot P) :
    (∑ w : AdjoinRoot P, GoldbachF2tExp2CorrAux.Part1.signZ2 (trEF2 P (a*w^3+b*w^2+c*w+e))) ^ 2 ≤
      4 * (Fintype.card (AdjoinRoot P) : ℤ) :=
  complete_cubic_sum_sq_le (trEF2 P) (trEF2_ne_zero P hPm) (trEF2_sq P hPm) ha b c e

set_option maxHeartbeats 4000000 in
theorem translated_target_product_sq_le {E : Type*} [Field E] [Fintype E]
    [CharP E 2] [Module (ZMod 2) E] (tr : E →+ ZMod 2)
    (htrace : ∃ z, tr z ≠ 0) (hFrob : ∀ z, tr (z^2) = tr z)
    (V : Submodule (ZMod 2) E) {η d : E} (hη : η ∉ V) (hd : d ≠ 0)
    (offset : E → E) :
    (∑ w : E, ∏ v ∈ subspaceFinset V, GoldbachF2tExp2CorrAux.Part1.signZ2
      (tr ((w + offset v)^3 / (d^2 * (η+v)))))^2 ≤ 4 * (Fintype.card E : ℤ) := by
  classical
  let s := subspaceFinset V
  let c (v : E) := (η+v)⁻¹ / d^2
  have hc : (∑ v ∈ s, c v) ≠ 0 := by
    dsimp only [c,s]
    rw [← Finset.sum_div]
    exact target_cubic_coefficient_ne_zero V hη hd
  have hphase (w : E) : (∏ v ∈ s, GoldbachF2tExp2CorrAux.Part1.signZ2
      (tr ((w + offset v)^3 / (d^2 * (η+v))))) =
      Char2Chowla.Part2.signZ2 (tr ((∑ v ∈ s, c v)*w^3 +
        (∑ v ∈ s, 3*c v*offset v)*w^2 + (∑ v ∈ s, 3*c v*(offset v)^2)*w +
        ∑ v ∈ s, c v*(offset v)^3)) := by
    rw [prod_signZ2_K, ← map_sum]
    change GoldbachF2tExp2CorrAux.Part1.signZ2 _ = GoldbachF2tExp2CorrAux.Part1.signZ2 _
    congr 2
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change (∑ w : E, ∏ v ∈ s, _) ^ 2 ≤ _
  simp_rw [hphase]
  exact complete_cubic_sum_sq_le tr htrace hFrob hc _ _ _

set_option maxHeartbeats 4000000 in
theorem polynomial_box_target_sq_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P M D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic)
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {L : ℕ} (hL : P.natDegree ≤ L) (V : Submodule (ZMod 2) (AdjoinRoot P))
    (η offset : AdjoinRoot P) (b : AdjoinRoot P → AdjoinRoot P) :
    (∑ u : degreeLT K L,
      ∏ v ∈ subspaceFinset V, if η + v = 0 then 0 else GoldbachF2tExp2CorrAux.Part1.signZ2
        (trEF2 P ((offset + AdjoinRoot.mk P (split1K (M * u.1)) + b v)^3 /
          (dLocalK P D ^ 2 * (η+v))))) ^ 2 ≤
      (qK K ^ (L-P.natDegree) : ℕ)^2 * (4 * (qK K ^ P.natDegree : ℕ) : ℤ) := by
  classical
  let d := dLocalK P D
  let f (w : AdjoinRoot P) : ℤ := ∏ v ∈ subspaceFinset V, if η+v=0 then 0 else
    GoldbachF2tExp2CorrAux.Part1.signZ2 (trEF2 P ((w+b v)^3 / (d^2*(η+v))))
  change (∑ u : degreeLT K L, f (offset + AdjoinRoot.mk P (split1K (M*u.1))))^2 ≤ _
  rw [sum_target_coordinate hPm hM hM2 hL offset f, mul_pow]
  by_cases hη : η ∈ V
  · have hf : ∀ w, f w = 0 := by
      intro w
      apply Finset.prod_eq_zero ((mem_subspaceFinset V η).mpr hη)
      simp only [add_self_K, ite_true]
    simp only [hf, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · have hf (w : AdjoinRoot P) : f w = ∏ v ∈ subspaceFinset V,
        GoldbachF2tExp2CorrAux.Part1.signZ2 (trEF2 P ((w+b v)^3 / (d^2*(η+v)))) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hne : η + v ≠ 0 := fun he =>
        hη (add_eq_zero_iff_eq_K.mp he ▸ (mem_subspaceFinset V v).mp hv)
      simp only [hne, ite_false]
    simp_rw [hf]
    have H := translated_target_product_sq_le (trEF2 P) (trEF2_ne_zero P hPm)
      (trEF2_sq P hPm) V hη (dLocalK_ne_zero hD hD2) b
    rw [card_adjoinRootK] at H
    exact mul_le_mul_of_nonneg_left H (sq_nonneg _)

set_option maxHeartbeats 4000000 in
theorem prod_independent_poles {H E A : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E] [CommMonoid A]
    (l : H →ₗ[ZMod 2] E) (hl : Function.Injective l) (b : H → E) (f : E → E → A) :
    ∏ h : H, f (l h) (b h) =
      ∏ v ∈ subspaceFinset l.range, f v (Function.extend l b (fun _ => 0) v) := by
  classical
  apply Finset.prod_bij (fun h _ => l h)
  · intro h _
    exact (mem_subspaceFinset l.range _).mpr ⟨h, rfl⟩
  · intro x _ y _ hxy
    exact hl hxy
  · intro v hv
    obtain ⟨h,rfl⟩ := (mem_subspaceFinset l.range v).mp hv
    exact ⟨h, mem_univ _, rfl⟩
  · intro h _
    rw [hl.extend_apply]

set_option maxHeartbeats 4000000 in
theorem normalized_target_bound {q L T : ℕ} (hq : 0 < q) (hT : T ≤ L) {s : ℤ}
    (h : s^2 ≤ (q^(L-T) : ℕ)^2 * (4 * (q^T : ℕ) : ℤ)) :
    |(s : ℝ) / (q:ℝ)^L| ≤ 2 / Real.sqrt ((q:ℝ)^T) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hpow : (0:ℝ) < (q:ℝ)^T := pow_pos hqr _
  have hsqrt := Real.sq_sqrt (le_of_lt hpow)
  have hsqrtpos := Real.sqrt_pos_of_pos hpow
  have hreal : (s:ℝ)^2 ≤ ((q:ℝ)^(L-T))^2*(4*(q:ℝ)^T) := by exact_mod_cast h
  have hleaf : |(s:ℝ)| ≤ (q:ℝ)^(L-T)*2*Real.sqrt ((q:ℝ)^T) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs]
    calc
      _ ≤ _ := hreal
      _ = _ := by rw [mul_pow, hsqrt]; ring
  rw [abs_div, abs_of_pos (pow_pos hqr _), div_le_div_iff₀ (pow_pos hqr _) hsqrtpos]
  calc
    _ ≤ ((q:ℝ)^(L-T)*2*Real.sqrt ((q:ℝ)^T))*Real.sqrt ((q:ℝ)^T) :=
      mul_le_mul_of_nonneg_right hleaf hsqrtpos.le
    _ = _ := by
      have hp : (q:ℝ)^L = (q:ℝ)^(L-T)*(q:ℝ)^T := by
        rw [← pow_add, Nat.sub_add_cancel hT]
      rw [mul_assoc (a := (q:ℝ)^(L-T)*2), ← sq, hsqrt, hp]
      ring

set_option maxHeartbeats 4000000 in
theorem target_local_factor_on_coset {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P M : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hM : P ∣ M) (D C u : K[X]) :
    (if P ∣ C+M*u then (0:ℤ) else GoldbachF2tExp2CorrAux.Part1.signZ2
        (localPhiSimpleK P D (split0K (C+M*u)) (split1K (C+M*u)))) =
      if etaLocalK P C = 0 then 0 else GoldbachF2tExp2CorrAux.Part1.signZ2
        (trEF2 P ((sigmaRootK P * dLocalK P D + AdjoinRoot.mk P (split1K (M*u)) +
          AdjoinRoot.mk P (split1K C))^3 / (dLocalK P D ^ 2 * etaLocalK P C))) := by
  have hzero := (AdjoinRoot.mk_eq_zero (f := P)).mpr hM
  have hres : AdjoinRoot.mk P (C+M*u) = AdjoinRoot.mk P C := by
    rw [map_add, map_mul, hzero, zero_mul, add_zero]
  have hη : etaLocalK P (C+M*u) = etaLocalK P C := by
    have hh : (etaLocalK P (C+M*u))^2 = (etaLocalK P C)^2 := by
      simpa only [etaLocalK_sq] using hres
    simpa only [sqrtK_sq] using congrArg (sqrtK (K := AdjoinRoot P)) hh
  have hm : P ∣ C+M*u ↔ etaLocalK P C = 0 := by
    rw [← AdjoinRoot.mk_eq_zero, hres, ← etaLocalK_sq, sq_eq_zero_iff]
  simp only [hm]
  split_ifs with he
  · rfl
  · unfold localPhiSimpleK
    change GoldbachF2tExp2CorrAux.Part1.signZ2 (trEF2 P
      ((_ + _)^3/(dLocalK P D^2*etaLocalK P (C+M*u)))) = _
    rw [hη, split1K_add, map_add]
    congr 4
    ring

set_option maxHeartbeats 4000000 in
theorem local_phase_box_sq_le {K H : Type*} [Field K] [Fintype K] [CharP K 2]
    [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]
    {P M D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic)
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {L : ℕ} (hL : P.natDegree ≤ L) (C : H → K[X]) (η : AdjoinRoot P)
    (l : H →ₗ[ZMod 2] AdjoinRoot P) (hl : Function.Injective l)
    (hpoles : ∀ v, etaLocalK P (C v) = η+l v) :
    (∑ u : degreeLT K L, ∏ v : H,
      if P ∣ C v + M*u.1 then 0 else GoldbachF2tExp2CorrAux.Part1.signZ2
        (localPhiSimpleK P D (split0K (C v + M*u.1)) (split1K (C v + M*u.1))))^2 ≤
      (qK K ^ (L-P.natDegree) : ℕ)^2 * (4 * (qK K ^ P.natDegree : ℕ) : ℤ) := by
  classical
  let b (v : H) := AdjoinRoot.mk P (split1K (C v))
  let off := sigmaRootK P * dLocalK P D
  let phase (u : degreeLT K L) (v z : AdjoinRoot P) : ℤ :=
    if η+v=0 then 0 else GoldbachF2tExp2CorrAux.Part1.signZ2
      (trEF2 P ((off+AdjoinRoot.mk P (split1K (M*u.1))+z)^3 / (dLocalK P D^2*(η+v))))
  simp_rw [target_local_factor_on_coset hM, hpoles]
  change (∑ u, ∏ v, phase u (l v) (b v)) ^ 2 ≤ _
  simp_rw [prod_independent_poles l hl b (phase _)]
  exact polynomial_box_target_sq_le hPm hM hM2 hD hD2 hL l.range η off _

set_option maxHeartbeats 4000000 in
private theorem cubeBitCases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

set_option maxHeartbeats 4000000 in
private def cubeBitEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z ≠ 0)
  invFun b := if b then 1 else 0
  left_inv z := by rcases cubeBitCases z with rfl | rfl <;> simp
  right_inv b := by cases b <;> simp

set_option maxHeartbeats 4000000 in
private theorem poleBitSum {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (ds : List (K[X] × K[X]))
    (z : Fin ds.length → ZMod 2) :
    poleCoordK P (bitShiftSum ds (fun i => cubeBitEquiv (z i))) =
      Fintype.linearCombination (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i]) z := by
  classical
  let A : (K[X] × K[X]) →+ AdjoinRoot P := {
    toFun := poleCoordK P
    map_zero' := by simp [poleCoordK]
    map_add' := poleCoordK_add P }
  change A (∑ i : Fin ds.length, if cubeBitEquiv (z i) then ds[i] else 0) = _
  rw [map_sum, Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases cubeBitCases (z i) with hz | hz
  · simp [hz, cubeBitEquiv]
  · simp [hz, cubeBitEquiv, A]

set_option maxHeartbeats 4000000 in
theorem chiMultiPK_singleton_poly {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [fE : Fintype (AdjoinRoot P)]
    (D s : K[X]) (x : K[X] × K[X]) :
    chiMultiPK D {s} P x =
      if P ∣ frobNormMapK x + s then 0 else
        GoldbachF2tExp2CorrAux.Part1.signZ2 (localPhiSimpleK P D
          (split0K (frobNormMapK x + s)) (split1K (frobNormMapK x + s))) := by
  classical
  have he := Subsingleton.elim fE (fintypeAdjoinRootK P)
  cases he
  simp only [chiMultiPK, dite_eq_left (Fact.out : Irreducible P), chiMultiPKaux,
    poleCoordK_mem_poleSetK_iff, Finset.mem_singleton, exists_eq_left,
    Finset.sum_singleton, split0K_add, split1K_add]
  have h0 := congrArg Prod.fst (splitPairK_frobNormMapK x)
  have h1 := congrArg Prod.snd (splitPairK_frobNormMapK x)
  change split0K (frobNormMapK x) = x.1 at h0
  change split1K (frobNormMapK x) = x.2 at h1
  rw [h0,h1]

set_option maxHeartbeats 4000000 in
theorem deltaList_chiMultiPK_singleton_box_sq_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P M D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic)
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {L : ℕ} (hL : P.natDegree ≤ L) (ds : List (K[X] × K[X])) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i])) :
    (∑ u : degreeLT K L, deltaList ds (chiMultiPK D {s} P) (splitPairK (W+M*u.1)))^2 ≤
      (qK K ^ (L-P.natDegree) : ℕ)^2 * (4 * (qK K ^ P.natDegree : ℕ) : ℤ) := by
  classical
  let e : (Fin ds.length → ZMod 2) ≃ (Fin ds.length → Bool) := Equiv.piCongrRight (fun _ => cubeBitEquiv)
  let v (i : Fin ds.length) := poleCoordK P ds[i]
  let l := Fintype.linearCombination (ZMod 2) v
  let C (z : Fin ds.length → ZMod 2) := W+s+frobNormMapK (bitShiftSum ds (e z))
  let η := etaLocalK P (W+s)
  have hpoles z : etaLocalK P (C z) = η + l z := by
    change poleCoordK P (splitPairK ((W+s)+frobNormMapK (bitShiftSum ds (e z)))) = _
    rw [splitPairK_add, splitPairK_frobNormMapK, poleCoordK_add]
    rw [show poleCoordK P (bitShiftSum ds (e z)) = l z from poleBitSum ds z]
    rfl
  have hpoint (u : degreeLT K L) : deltaList ds (chiMultiPK D {s} P) (splitPairK (W+M*u.1)) =
      ∏ z, if P ∣ C z + M*u.1 then 0 else GoldbachF2tExp2CorrAux.Part1.signZ2 (localPhiSimpleK P D
        (split0K (C z + M*u.1)) (split1K (C z + M*u.1))) := by
    rw [deltaList_eq_prod_bits]
    symm
    apply Fintype.prod_equiv e
    intro z
    rw [chiMultiPK_singleton_poly, frobNormMapK_add, frobNormMapK_splitPairK]
    rw [show W+M*u.1+frobNormMapK (bitShiftSum ds (e z))+s = C z + M*u.1 by dsimp [C]; ring]
  simp_rw [hpoint]
  exact local_phase_box_sq_le hPm hM hM2 hD hD2 hL C η l hind.fintypeLinearCombination_injective hpoles

set_option maxHeartbeats 4000000 in
theorem deltaList_genLam_singleton_target_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {L : ℕ} (hL : P.natDegree ≤ L)
    (ds : List (K[X] × K[X])) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ds.length => SuperPolyChar2.Part32b.genLamPoleCoordK P Λ ds[i])) :
    |((∑ u : degreeLT K L, deltaList ds (SuperPolyChar2.Part32b.chiMultiPK_genLam Λ c_aff D {s} P)
      (splitPairK (W + (R*P)*u.1)) : ℤ) : ℝ) / (qK K:ℝ)^L| ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) := by
  classical
  let m := (Λ*R)*P
  let ds' := ds.map (SuperPolyChar2.Part32b.genLamLinearK Λ)
  have hm : P ∣ m := dvd_mul_left _ _
  have hm2 : ¬ P^2 ∣ m := by
    intro hd
    apply hunit
    exact (mul_dvd_mul_iff_left hPm.ne_zero).mp (by simpa [m,pow_two,mul_comm] using hd)
  have hdir : LinearIndependent (ZMod 2)
      (fun i : Fin ds'.length => poleCoordK P ds'[i]) := by
    have hs : ds'.length = ds.length := List.length_map _
    let e := finCongr hs
    have hh := hind.comp e e.injective
    convert hh using 1
    funext i
    simp [ds',e,SuperPolyChar2.Part32b.genLamPoleCoordK]
  have hbox (u : degreeLT K L) : SuperPolyChar2.Part32b.genLamAffineK Λ c_aff
        (splitPairK (W+(R*P)*u.1)) = splitPairK ((Λ*W+frobNormMapK c_aff)+m*u.1) := by
    apply frobNormMapK_injective
    rw [SuperPolyChar2.Part32b.frobNormMapK_genLamAffineK, frobNormMapK_splitPairK,
      frobNormMapK_splitPairK]
    dsimp [m]
    ring
  have hpoint (u : degreeLT K L) : deltaList ds
        (SuperPolyChar2.Part32b.chiMultiPK_genLam Λ c_aff D {s} P) (splitPairK (W+(R*P)*u.1)) =
        deltaList ds' (chiMultiPK D {s} P) (splitPairK ((Λ*W+frobNormMapK c_aff)+m*u.1)) := by
    change deltaList ds (fun y => chiMultiPK D {s} P (SuperPolyChar2.Part32b.genLamAffineK Λ c_aff y)) _ = _
    rw [SuperPolyChar2.Part32b.deltaList_comp_genLamAffineK,hbox]
  apply normalized_target_bound (q := qK K) Fintype.card_pos hL
  simp_rw [hpoint]
  exact deltaList_chiMultiPK_singleton_box_sq_le hPm hm hm2 hD hD2 hL ds' _ s hdir

end Cubic

end SuperPolyChar2.Part41c

end Part41cTargetCubic

