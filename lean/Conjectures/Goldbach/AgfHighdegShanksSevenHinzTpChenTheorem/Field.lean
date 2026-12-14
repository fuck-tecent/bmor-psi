import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Field
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! The maximal real subfield `K7 = ℚ(ζ_7)^+ = ℚ[X]/(X^3 + X^2 - 2X - 1)`:
totally real cubic field, ring of integers `ℤ[θ] ≃ Polynomial ℤ ⧸ I7`,
discriminant `49`, class number `1`, and full unit signature rank (all 8 signs). -/

open Polynomial NumberField
open scoped Classical

noncomputable section

namespace Shanks7

/-- Defining monic cubic over `ℤ`: `X^3 + X^2 - 2X - 1`. -/
def shanksPolyZ : Polynomial ℤ :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1

/-- Defining monic cubic over `ℚ`: `X^3 + X^2 - 2X - 1`. -/
def shanksPolyQ : Polynomial ℚ :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1

/-- Defining monic cubic over `ℝ`: `X^3 + X^2 - 2X - 1`. -/
def shanksPolyR : Polynomial ℝ :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1

/-- The principal ideal `(X^3 + X^2 - 2X - 1)` in `Polynomial ℤ`, matching the target statement. -/
def shanksIdealZ : Ideal (Polynomial ℤ) :=
  Ideal.span {shanksPolyZ}

lemma shanksPolyZ_map_Q : shanksPolyZ.map (algebraMap ℤ ℚ) = shanksPolyQ := by
  simp only [shanksPolyZ, shanksPolyQ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  simp

lemma shanksPolyQ_map_R : shanksPolyQ.map (algebraMap ℚ ℝ) = shanksPolyR := by
  simp only [shanksPolyQ, shanksPolyR, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  simp

lemma shanksPolyZ_monic : shanksPolyZ.Monic := by
  unfold shanksPolyZ
  have h1 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C (2 : ℤ) * Polynomial.X - 1 :
      Polynomial ℤ) = Polynomial.X ^ 3 + (Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1) := by
    ring
  rw [h1]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  compute_degree!

lemma shanksPolyZ_natDegree : shanksPolyZ.natDegree = 3 := by
  unfold shanksPolyZ
  compute_degree!

lemma shanksPolyQ_monic : shanksPolyQ.Monic := by
  rw [← shanksPolyZ_map_Q]
  exact shanksPolyZ_monic.map _

lemma shanksPolyQ_natDegree : shanksPolyQ.natDegree = 3 := by
  rw [← shanksPolyZ_map_Q, shanksPolyZ_monic.natDegree_map]
  exact shanksPolyZ_natDegree

lemma shanksPolyR_natDegree : shanksPolyR.natDegree = 3 := by
  rw [← shanksPolyQ_map_R, shanksPolyQ_monic.natDegree_map]
  exact shanksPolyQ_natDegree

lemma shanksPolyR_monic : shanksPolyR.Monic := by
  rw [← shanksPolyQ_map_R]
  exact shanksPolyQ_monic.map _

private lemma shanksPolyZ_irreducible_mod2 :
    Irreducible (shanksPolyZ.map (Int.castRingHom (ZMod 2))) := by
  set p : Polynomial (ZMod 2) := shanksPolyZ.map (Int.castRingHom (ZMod 2))
  have hp_monic : p.Monic := shanksPolyZ_monic.map _
  have hp_deg : p.natDegree = 3 := by
    rw [shanksPolyZ_monic.natDegree_map, shanksPolyZ_natDegree]
  have hp_eq : p = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 := by
    dsimp only [p, shanksPolyZ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    have h2 : Polynomial.C ((Int.castRingHom (ZMod 2)) 2) = 0 := by
      rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, map_zero]
    have hm1 : (-1 : Polynomial (ZMod 2)) = 1 := by
      rw [← map_one Polynomial.C, ← map_neg, show (-1 : ZMod 2) = 1 by decide]
    rw [h2, zero_mul, sub_zero, sub_eq_add_neg, hm1]
  have hno_root : ∀ a : ZMod 2, p.eval a ≠ 0 := by
    intro a
    rw [hp_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases a <;> decide
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)).mpr ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  exact hno_root a ((Polynomial.mem_roots hp_monic.ne_zero).mp ha)

lemma shanksPolyZ_irreducible : Irreducible shanksPolyZ := by
  refine Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    shanksPolyZ shanksPolyZ_monic shanksPolyZ_irreducible_mod2

lemma shanksPolyQ_irreducible : Irreducible shanksPolyQ := by
  rw [← shanksPolyZ_map_Q]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map shanksPolyZ_monic).mp
    shanksPolyZ_irreducible

instance : Fact (Irreducible shanksPolyQ) := ⟨shanksPolyQ_irreducible⟩

/-- The Shanks cubic field `K7 = ℚ(ζ_7)^+`. -/
abbrev K7 : Type := AdjoinRoot shanksPolyQ

/-- The generator `θ = 2 cos(2π/7)` in `K7`. -/
def θ7 : K7 := AdjoinRoot.root shanksPolyQ

lemma θ7_cube : θ7 ^ 3 + θ7 ^ 2 - 2 * θ7 - 1 = 0 := by
  have h : Polynomial.aeval θ7
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1 : Polynomial ℚ) = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root shanksPolyQ
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one] at h
  simpa using h

lemma θ7_pow3 : θ7 ^ 3 = -θ7 ^ 2 + 2 * θ7 + 1 := by
  linear_combination θ7_cube

lemma θ7_pow4 : θ7 ^ 4 = 3 * θ7 ^ 2 - θ7 - 1 := by
  calc θ7 ^ 4 = θ7 * θ7 ^ 3 := by ring
    _ = θ7 * (-θ7 ^ 2 + 2 * θ7 + 1) := by rw [θ7_pow3]
    _ = -θ7 ^ 3 + 2 * θ7 ^ 2 + θ7 := by ring
    _ = -(-θ7 ^ 2 + 2 * θ7 + 1) + 2 * θ7 ^ 2 + θ7 := by rw [θ7_pow3]
    _ = 3 * θ7 ^ 2 - θ7 - 1 := by ring

lemma finrank_K7 : Module.finrank ℚ K7 = 3 := by
  rw [(AdjoinRoot.powerBasis shanksPolyQ_monic.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, shanksPolyQ_natDegree]

lemma deg_K7 : CMGold.deg K7 = 3 := by
  rw [CMGold.deg_eq, finrank_K7]

private def fR (x : ℝ) : ℝ := x ^ 3 + x ^ 2 - 2 * x - 1

private lemma eval_shanksPolyR (x : ℝ) : shanksPolyR.eval x = fR x := by
  simp [shanksPolyR, fR]

private lemma fR_continuous : Continuous fR := by
  unfold fR; fun_prop

private lemma exists_three_real_roots :
    ∃ r₁ r₂ r₃ : ℝ,
      1 < r₁ ∧ r₁ < 2 ∧
      -1 < r₂ ∧ r₂ < 0 ∧
      -2 < r₃ ∧ r₃ < -1 ∧
      shanksPolyR.eval r₁ = 0 ∧ shanksPolyR.eval r₂ = 0 ∧ shanksPolyR.eval r₃ = 0 := by
  have h1 : (0 : ℝ) ∈ Set.Ioo (fR 1) (fR 2) := by
    unfold fR; constructor <;> norm_num
  have h2 : (0 : ℝ) ∈ Set.Ioo (fR 0) (fR (-1)) := by
    unfold fR; constructor <;> norm_num
  have h3 : (0 : ℝ) ∈ Set.Ioo (fR (-2)) (fR (-1)) := by
    unfold fR; constructor <;> norm_num
  obtain ⟨r₁, hr₁, hfr₁⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    fR_continuous.continuousOn h1
  obtain ⟨r₂, hr₂, hfr₂⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
    fR_continuous.continuousOn h2
  obtain ⟨r₃, hr₃, hfr₃⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1)
    fR_continuous.continuousOn h3
  exact ⟨r₁, r₂, r₃, hr₁.1, hr₁.2, hr₂.1, hr₂.2, hr₃.1, hr₃.2,
    by rw [eval_shanksPolyR]; exact hfr₁,
    by rw [eval_shanksPolyR]; exact hfr₂,
    by rw [eval_shanksPolyR]; exact hfr₃⟩

/-- The three ordered real roots `r₃ < -1 < r₂ < 0 < 1 < r₁` of `X^3 + X^2 - 2X - 1`. -/
def r1 : ℝ := Classical.choose exists_three_real_roots
def r2 : ℝ := Classical.choose (Classical.choose_spec exists_three_real_roots)
def r3 : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec exists_three_real_roots))

lemma real_roots_spec :
    1 < r1 ∧ r1 < 2 ∧ -1 < r2 ∧ r2 < 0 ∧ -2 < r3 ∧ r3 < -1 ∧
    shanksPolyR.eval r1 = 0 ∧ shanksPolyR.eval r2 = 0 ∧ shanksPolyR.eval r3 = 0 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_three_real_roots))

lemma r1_bounds : 1 < r1 ∧ r1 < 2 := ⟨real_roots_spec.1, real_roots_spec.2.1⟩
lemma r2_bounds : -1 < r2 ∧ r2 < 0 := ⟨real_roots_spec.2.2.1, real_roots_spec.2.2.2.1⟩
lemma r3_bounds : -2 < r3 ∧ r3 < -1 := ⟨real_roots_spec.2.2.2.2.1, real_roots_spec.2.2.2.2.2.1⟩

lemma shanksPolyR_factor :
    shanksPolyR = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3) := by
  have hspec := real_roots_spec
  have h1 : Polynomial.X - Polynomial.C r1 ∣ shanksPolyR :=
    Polynomial.dvd_iff_isRoot.mpr hspec.2.2.2.2.2.2.1
  have h2 : Polynomial.X - Polynomial.C r2 ∣ shanksPolyR :=
    Polynomial.dvd_iff_isRoot.mpr hspec.2.2.2.2.2.2.2.1
  have h3 : Polynomial.X - Polynomial.C r3 ∣ shanksPolyR :=
    Polynomial.dvd_iff_isRoot.mpr hspec.2.2.2.2.2.2.2.2
  have hne12 : r1 ≠ r2 := by linarith [r1_bounds.1, r2_bounds.2]
  have hne13 : r1 ≠ r3 := by linarith [r1_bounds.1, r3_bounds.2]
  have hne23 : r2 ≠ r3 := by linarith [r2_bounds.1, r3_bounds.2]
  have hc12 : IsCoprime (Polynomial.X - Polynomial.C r1) (Polynomial.X - Polynomial.C r2) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne12).isUnit
  have hc13 : IsCoprime (Polynomial.X - Polynomial.C r1) (Polynomial.X - Polynomial.C r3) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne13).isUnit
  have hc23 : IsCoprime (Polynomial.X - Polynomial.C r2) (Polynomial.X - Polynomial.C r3) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne23).isUnit
  have hdvd : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3) ∣ shanksPolyR :=
    (hc13.mul_left hc23).mul_dvd (hc12.mul_dvd h1 h2) h3
  set q := (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3)
  have hq_monic : q.Monic :=
    ((Polynomial.monic_X_sub_C r1).mul (Polynomial.monic_X_sub_C r2)).mul
      (Polynomial.monic_X_sub_C r3)
  have hq_deg : q.natDegree = 3 := by
    dsimp only [q]
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C r1).mul (Polynomial.monic_X_sub_C r2)).ne_zero
        (Polynomial.monic_X_sub_C r3).ne_zero,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r1).ne_zero
        (Polynomial.monic_X_sub_C r2).ne_zero]
    simp
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc; exact shanksPolyR_monic.ne_zero hc
  have hcdeg : c.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hc
    rw [shanksPolyR_natDegree, Polynomial.natDegree_mul hq_monic.ne_zero hc0, hq_deg] at hd
    omega
  have hc_lead : c.leadingCoeff = 1 := by
    have hl := congrArg Polynomial.leadingCoeff hc
    rw [shanksPolyR_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff,
      one_mul] at hl
    exact hl.symm
  have hc1 : c = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hcdeg]
    have hcoeff : c.coeff 0 = 1 := by
      rw [← hcdeg]; exact hc_lead
    rw [hcoeff, map_one]
  rw [hc, hc1, mul_one]

private lemma shanksPolyR_eq_expanded :
    shanksPolyR = Polynomial.X ^ 3 - Polynomial.C (r1 + r2 + r3) * Polynomial.X ^ 2 +
      Polynomial.C (r1 * r2 + r2 * r3 + r3 * r1) * Polynomial.X -
      Polynomial.C (r1 * r2 * r3) := by
  rw [shanksPolyR_factor]
  simp only [map_add, map_mul]
  ring

lemma vieta_sum : r1 + r2 + r3 = -1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 2) shanksPolyR_eq_expanded
  simp only [shanksPolyR, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
  norm_num at h
  linarith

lemma vieta_s2 : r1 * r2 + r2 * r3 + r3 * r1 = -2 := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 1) shanksPolyR_eq_expanded
  simp only [shanksPolyR, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
  norm_num at h
  linarith

lemma vieta_prod : r1 * r2 * r3 = 1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 0) shanksPolyR_eq_expanded
  simp only [shanksPolyR, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
  norm_num at h
  linarith

/-- Build a real embedding `K7 →+* ℝ` sending `θ7` to a root `r` of `shanksPolyR`. -/
def realEmbOfRoot (r : ℝ) (hr : shanksPolyR.eval r = 0) : K7 →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
    rw [← Polynomial.eval_map, shanksPolyQ_map_R]
    exact hr)

@[simp] lemma realEmbOfRoot_θ7 (r : ℝ) (hr : shanksPolyR.eval r = 0) :
    realEmbOfRoot r hr θ7 = r :=
  AdjoinRoot.lift_root _

/-- The three real embeddings `K7 →+* ℝ`. -/
def embR (i : Fin 3) : K7 →+* ℝ :=
  match i with
  | ⟨0, _⟩ => realEmbOfRoot r1 real_roots_spec.2.2.2.2.2.2.1
  | ⟨1, _⟩ => realEmbOfRoot r2 real_roots_spec.2.2.2.2.2.2.2.1
  | ⟨2, _⟩ => realEmbOfRoot r3 real_roots_spec.2.2.2.2.2.2.2.2

/-- The corresponding three complex embeddings `K7 →+* ℂ` (landing in `ℝ`). -/
def embC (i : Fin 3) : K7 →+* ℂ :=
  Complex.ofRealHom.comp (embR i)

lemma embR_θ7_0 : embR 0 θ7 = r1 := realEmbOfRoot_θ7 r1 real_roots_spec.2.2.2.2.2.2.1
lemma embR_θ7_1 : embR 1 θ7 = r2 := realEmbOfRoot_θ7 r2 real_roots_spec.2.2.2.2.2.2.2.1
lemma embR_θ7_2 : embR 2 θ7 = r3 := realEmbOfRoot_θ7 r3 real_roots_spec.2.2.2.2.2.2.2.2

lemma embC_apply (i : Fin 3) (x : K7) : embC i x = ((embR i x : ℝ) : ℂ) := rfl

lemma embC_injective : Function.Injective embC := by
  intro i j h
  have hθ : ((embR i θ7 : ℝ) : ℂ) = ((embR j θ7 : ℝ) : ℂ) :=
    congrFun (congrArg DFunLike.coe h) θ7
  have hR : embR i θ7 = embR j θ7 := Complex.ofReal_injective hθ
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, embR_θ7_0, embR_θ7_1, embR_θ7_2] at hR <;>
    first | rfl | linarith [r1_bounds.1, r2_bounds.1, r2_bounds.2, r3_bounds.2]

lemma embC_surjective : Function.Surjective embC := by
  have hcard : Fintype.card (K7 →+* ℂ) = 3 := by
    rw [NumberField.Embeddings.card K7 ℂ, finrank_K7]
  have hbi : Function.Bijective embC :=
    (Fintype.bijective_iff_injective_and_card embC).mpr ⟨embC_injective, by simp [hcard]⟩
  exact hbi.2

lemma embC_isReal (i : Fin 3) : NumberField.ComplexEmbedding.IsReal (embC i) := by
  rw [NumberField.ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  change starRingEnd ℂ (embC i x) = embC i x
  simp [embC_apply]

instance instIsTotallyReal_K7 : IsTotallyReal K7 where
  isReal w := by
    obtain ⟨i, hi⟩ := embC_surjective w.embedding
    rw [← InfinitePlace.mk_embedding w, ← hi]
    exact InfinitePlace.isReal_mk_iff.mpr (embC_isReal i)

/-- Bijection between `Fin 3` and `InfinitePlace K7`. -/
def placeOfFin (i : Fin 3) : InfinitePlace K7 :=
  InfinitePlace.mk (embC i)

lemma placeOfFin_bijective : Function.Bijective placeOfFin := by
  have hcard : Fintype.card (InfinitePlace K7) = 3 := by
    have hsum := InfinitePlace.sum_mult_eq (K := K7)
    simp_rw [IsTotallyReal.mult_eq] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, finrank_K7] at hsum
    exact hsum
  refine (Fintype.bijective_iff_injective_and_card placeOfFin).mpr ⟨?_, by simp [hcard]⟩
  intro i j h
  have hmk := InfinitePlace.mk_eq_iff.mp h
  rcases hmk with h1 | h2
  · exact embC_injective h1
  · rw [NumberField.ComplexEmbedding.isReal_iff.mp (embC_isReal i)] at h2
    exact embC_injective h2

lemma emb_placeOfFin (i : Fin 3) (x : 𝓞 K7) :
    CMGold.emb x (placeOfFin i) = ((embR i (x : K7) : ℝ) : ℂ) := by
  have hmk : InfinitePlace.mk (placeOfFin i).embedding = InfinitePlace.mk (embC i) :=
    InfinitePlace.mk_embedding (placeOfFin i)
  rcases InfinitePlace.mk_eq_iff.mp hmk with h1 | h2
  · exact congrFun (congrArg DFunLike.coe h1) (x : K7)
  · have hreal : NumberField.ComplexEmbedding.IsReal (placeOfFin i).embedding :=
      IsTotallyReal.complexEmbedding_isReal _
    rw [NumberField.ComplexEmbedding.isReal_iff.mp hreal] at h2
    exact congrFun (congrArg DFunLike.coe h2) (x : K7)

/-- Integral element `θ7` in `𝓞 K7`. -/
def θ7O : 𝓞 K7 :=
  ⟨θ7, by
    refine ⟨shanksPolyZ, shanksPolyZ_monic, ?_⟩
    rw [shanksPolyZ]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one]
    simpa using θ7_cube⟩

@[simp] lemma coe_θ7O : (θ7O : K7) = θ7 := rfl

lemma θ7O_cube : θ7O ^ 3 + θ7O ^ 2 - 2 * θ7O - 1 = 0 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K7) K7
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_zero]
  exact θ7_cube

/-- Standard element `a + b θ + c θ^2` in `𝓞 K7`. -/
def mkO7 (a b c : ℤ) : 𝓞 K7 :=
  (a : 𝓞 K7) + (b : 𝓞 K7) * θ7O + (c : 𝓞 K7) * θ7O ^ 2

/-- The `ℚ`-power basis `[1, θ, θ^2]` of `K7`. -/
def pbK7 : PowerBasis ℚ K7 :=
  AdjoinRoot.powerBasis shanksPolyQ_monic.ne_zero

lemma pbK7_dim : pbK7.dim = 3 := by
  simp [pbK7, shanksPolyQ_natDegree]

/-- Explicit `ℚ`-basis `Fin 3 → K7` given by `1, θ7, θ7^2`. -/
def basisQ7 : Module.Basis (Fin 3) ℚ K7 :=
  pbK7.basis.reindex (finCongr pbK7_dim)

lemma basisQ7_apply (i : Fin 3) : basisQ7 i = θ7 ^ (i : ℕ) := by
  rw [basisQ7, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp [pbK7, θ7]
  rfl

private lemma trace_eq_sum_embR (x : K7) :
    (Algebra.trace ℚ K7 x : ℝ) = embR 0 x + embR 1 x + embR 2 x := by
  have hC : ((Algebra.trace ℚ K7 x : ℚ) : ℂ) = ∑ φ : K7 →+* ℂ, φ x := by
    have h := trace_eq_sum_embeddings (K := ℚ) (L := K7) (E := ℂ) (x := x)
    rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K7 ℂ)
      (fun φ => φ x) (fun σ => σ x) (fun _ => rfl)] at h
    simpa using h
  have hsum : ∑ φ : K7 →+* ℂ, φ x = ∑ i : Fin 3, embC i x :=
    (Fintype.sum_equiv (Equiv.ofBijective embC ⟨embC_injective, embC_surjective⟩)
      (fun i => embC i x) (fun φ => φ x) (fun _ => rfl)).symm
  rw [hsum, Fin.sum_univ_three] at hC
  apply Complex.ofReal_injective
  simpa [embC_apply] using hC

private lemma trace_one_K7 : Algebra.trace ℚ K7 (1 : K7) = 3 := by
  have hR : (Algebra.trace ℚ K7 (1 : K7) : ℝ) = (3 : ℝ) := by
    rw [trace_eq_sum_embR]; simp; norm_num
  exact_mod_cast hR

private lemma trace_θ7 : Algebra.trace ℚ K7 θ7 = -1 := by
  have hR : (Algebra.trace ℚ K7 θ7 : ℝ) = (-1 : ℝ) := by
    rw [trace_eq_sum_embR, embR_θ7_0, embR_θ7_1, embR_θ7_2, vieta_sum]
  exact_mod_cast hR

private lemma trace_θ7_sq : Algebra.trace ℚ K7 (θ7 ^ 2) = 5 := by
  have hR : (Algebra.trace ℚ K7 (θ7 ^ 2) : ℝ) = (5 : ℝ) := by
    rw [trace_eq_sum_embR, map_pow, map_pow, map_pow, embR_θ7_0, embR_θ7_1, embR_θ7_2]
    have hs := vieta_sum
    have hs2 := vieta_s2
    nlinarith [sq_nonneg (r1 + r2 + r3)]
  exact_mod_cast hR

private lemma trace_θ7_cube : Algebra.trace ℚ K7 (θ7 ^ 3) = -4 := by
  rw [θ7_pow3, map_add, map_add, map_neg, show (2 : K7) * θ7 = (2 : ℚ) • θ7 by simp [Algebra.smul_def],
    map_smul, trace_θ7_sq, trace_θ7, trace_one_K7]
  norm_num

private lemma trace_θ7_four : Algebra.trace ℚ K7 (θ7 ^ 4) = 13 := by
  rw [θ7_pow4, map_sub, map_sub, show (3 : K7) * θ7 ^ 2 = (3 : ℚ) • (θ7 ^ 2) by simp [Algebra.smul_def],
    map_smul, trace_θ7_sq, trace_θ7, trace_one_K7]
  norm_num

lemma discr_basisQ7 : Algebra.discr ℚ basisQ7 = 49 := by
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basisQ7_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, mul_one]
  have h11 : θ7 * θ7 = θ7 ^ 2 := by ring
  have h12 : θ7 * θ7 ^ 2 = θ7 ^ 3 := by ring
  have h21 : θ7 ^ 2 * θ7 = θ7 ^ 3 := by ring
  have h22 : θ7 ^ 2 * θ7 ^ 2 = θ7 ^ 4 := by ring
  rw [h11, h12, h21, h22]
  norm_num [trace_one_K7, trace_θ7, trace_θ7_sq, trace_θ7_cube, trace_θ7_four]

set_option maxHeartbeats 400000 in
/-- The integral basis of `𝓞 K7` equals `{1, θ7O, θ7O^2}`, and `discr K7 = 49`. -/
lemma discr_K7_and_basis :
    NumberField.discr K7 = 49 ∧
    ∀ x : 𝓞 K7, ∃ a b c : ℤ, x = mkO7 a b c := by
  let bInt := RingOfIntegers.basis K7
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K7) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by rw [← CMGold.deg, deg_K7])
  let bZ : Module.Basis (Fin 3) ℤ (𝓞 K7) := bInt.reindex eIdx
  let bQ : Module.Basis (Fin 3) ℚ K7 := (NumberField.integralBasis K7).reindex eIdx
  have hbQ_eq : ∀ i : Fin 3, bQ i = ((bZ i : 𝓞 K7) : K7) := by
    intro i; simp [bQ, bZ, bInt, NumberField.integralBasis_apply]
  let MZ : Matrix (Fin 3) (Fin 3) ℤ := fun i j => bZ.repr (θ7O ^ (j : ℕ)) i
  have htoM : bQ.toMatrix basisQ7 = MZ.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Matrix.map_apply, Module.Basis.toMatrix_apply]
    have hsum : (θ7O ^ (j : ℕ) : 𝓞 K7) = ∑ k : Fin 3, MZ k j • bZ k := by
      simpa [MZ] using (bZ.sum_repr (θ7O ^ (j : ℕ))).symm
    have hsumK : basisQ7 j = ∑ k : Fin 3, (algebraMap ℤ ℚ (MZ k j)) • bQ k := by
      rw [basisQ7_apply]
      have hc := congrArg (algebraMap (𝓞 K7) K7) hsum
      simp only [map_pow, map_sum, map_zsmul, ← hbQ_eq] at hc
      simpa [coe_θ7O, Int.cast_smul_eq_zsmul] using hc
    rw [hsumK, map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hdiscr_bQ : Algebra.discr ℚ bQ = (NumberField.discr K7 : ℚ) := by
    rw [NumberField.coe_discr]
    change Algebra.discr ℚ ((NumberField.integralBasis K7).reindex eIdx) = _
    rw [Module.Basis.coe_reindex]
    exact Algebra.discr_reindex ℚ (NumberField.integralBasis K7) eIdx
  have hdet_eq : (49 : ℚ) = ((MZ.det : ℤ) : ℚ) ^ 2 * (NumberField.discr K7 : ℚ) := by
    have h1 := Algebra.discr_of_matrix_vecMul (b := (bQ : Fin 3 → K7)) (P := bQ.toMatrix basisQ7)
    have h2 : Matrix.vecMul (bQ : Fin 3 → K7) ((bQ.toMatrix basisQ7).map (algebraMap ℚ K7)) =
        (basisQ7 : Fin 3 → K7) := by
      ext j
      rw [Matrix.vecMul, dotProduct]
      have h3 := bQ.sum_repr (basisQ7 j)
      simpa [Matrix.map_apply, Module.Basis.toMatrix_apply, Algebra.smul_def, mul_comm] using h3
    have hdetM : (MZ.map (algebraMap ℤ ℚ)).det = algebraMap ℤ ℚ MZ.det :=
      (RingHom.map_det (algebraMap ℤ ℚ) MZ).symm
    rw [h2, discr_basisQ7, htoM, hdetM, hdiscr_bQ] at h1
    simpa using h1
  have hdet_Z : (49 : ℤ) = MZ.det ^ 2 * NumberField.discr K7 := by
    exact_mod_cast hdet_eq
  have hgt : (2 : ℤ) < |NumberField.discr K7| :=
    NumberField.abs_discr_gt_two (by rw [finrank_K7]; norm_num)
  have habs : (49 : ℤ) = MZ.det ^ 2 * |NumberField.discr K7| := by
    have h := congrArg abs hdet_Z
    rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 49), abs_mul, abs_sq] at h
    exact h
  have hdet_sq : MZ.det ^ 2 = 1 := by
    have hle : MZ.det ^ 2 ≤ 16 := by nlinarith
    have hlo : -4 ≤ MZ.det := by nlinarith
    have hhi : MZ.det ≤ 4 := by nlinarith
    have hdvd : MZ.det ^ 2 ∣ 49 := ⟨|NumberField.discr K7|, habs⟩
    interval_cases MZ.det <;> first
      | (norm_num; done)
      | (norm_num at habs; done)
      | (norm_num at habs; omega)
  have hdiscr49 : NumberField.discr K7 = 49 := by
    rw [hdet_sq, one_mul] at hdet_Z
    exact hdet_Z.symm
  refine ⟨hdiscr49, ?_⟩
  have hunit : IsUnit MZ.det := Int.isUnit_iff.mpr (sq_eq_one_iff.mp hdet_sq)
  have hinv : IsUnit MZ := (Matrix.isUnit_iff_isUnit_det MZ).mpr hunit
  obtain ⟨U, hU⟩ := hinv
  intro x
  let v : Fin 3 → ℤ := fun i => bZ.repr x i
  let w : Fin 3 → ℤ := ((U⁻¹ : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ).mulVec v
  refine ⟨w 0, w 1, w 2, ?_⟩
  have hMZ_w : MZ.mulVec w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
  have hmk : mkO7 (w 0) (w 1) (w 2) = ∑ j : Fin 3, w j • (θ7O ^ (j : ℕ)) := by
    rw [Fin.sum_univ_three]
    simp [mkO7, zsmul_eq_mul]
  rw [hmk]
  apply bZ.repr.injective
  ext i
  rw [Fin.sum_univ_three]
  simp only [map_add, LinearEquiv.map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hi := congrFun hMZ_w i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
  simpa [MZ, v, mul_comm] using hi.symm

lemma discr_K7 : NumberField.discr K7 = 49 := discr_K7_and_basis.1

/-- `K7` has class number `1`, directly from Mathlib's Minkowski bound (`49 < 81`). -/
instance instPID_K7 : IsPrincipalIdealRing (𝓞 K7) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [discr_K7, IsTotallyReal.nrComplexPlaces_eq_zero, finrank_K7]
  norm_num

/-- Canonical surjective ring homomorphism `Polynomial ℤ →+* 𝓞 K7` sending `X ↦ θ7O`. -/
def evalO7 : Polynomial ℤ →+* 𝓞 K7 :=
  (Polynomial.aeval θ7O).toRingHom

lemma evalO7_X : evalO7 Polynomial.X = θ7O := by
  simp [evalO7]

lemma evalO7_C (a : ℤ) : evalO7 (Polynomial.C a) = (a : 𝓞 K7) := by
  simp [evalO7]

lemma evalO7_shanksPolyZ : evalO7 shanksPolyZ = 0 := by
  rw [evalO7, shanksPolyZ]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_add, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, map_one]
  simpa using θ7O_cube

private lemma coe_evalO7 (p : Polynomial ℤ) :
    (evalO7 p : K7) = Polynomial.aeval θ7 (p.map (algebraMap ℤ ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n a => simp [evalO7, coe_θ7O]

lemma evalO7_ker : RingHom.ker evalO7 = shanksIdealZ := by
  ext p
  rw [RingHom.mem_ker, shanksIdealZ, Ideal.mem_span_singleton]
  constructor
  · intro hp
    have hq : Polynomial.aeval θ7 (p.map (algebraMap ℤ ℚ)) = 0 := by
      rw [← coe_evalO7, hp]; rfl
    have hdvdQ : shanksPolyQ ∣ p.map (algebraMap ℤ ℚ) := by
      have hmin : minpoly ℚ θ7 = shanksPolyQ :=
        (minpoly.eq_of_irreducible_of_monic shanksPolyQ_irreducible
          (by rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root shanksPolyQ)
          shanksPolyQ_monic).symm
      rw [← hmin]
      exact minpoly.dvd ℚ θ7 hq
    rw [← shanksPolyZ_map_Q] at hdvdQ
    have hr := Polynomial.modByMonic_add_div p shanksPolyZ
    have hmod_map : (Polynomial.modByMonic p shanksPolyZ).map (algebraMap ℤ ℚ) = 0 := by
      have hd : shanksPolyZ.map (algebraMap ℤ ℚ) ∣
          (Polynomial.modByMonic p shanksPolyZ).map (algebraMap ℤ ℚ) := by
        have h1 : (Polynomial.modByMonic p shanksPolyZ).map (algebraMap ℤ ℚ) =
            p.map (algebraMap ℤ ℚ) -
              (shanksPolyZ.map (algebraMap ℤ ℚ)) * ((p /ₘ shanksPolyZ).map (algebraMap ℤ ℚ)) := by
          rw [← Polynomial.map_mul, ← Polynomial.map_sub]
          congr 1
          exact eq_sub_of_add_eq hr
        rw [h1]
        exact dvd_sub hdvdQ (dvd_mul_right _ _)
      by_contra hnz
      have hle := Polynomial.natDegree_le_of_dvd hd hnz
      have hne1 : shanksPolyZ ≠ 1 := by
        intro h1
        have hdeg1 := congrArg Polynomial.natDegree h1
        rw [shanksPolyZ_natDegree, Polynomial.natDegree_one] at hdeg1
        omega
      have hlt : (Polynomial.modByMonic p shanksPolyZ).natDegree < shanksPolyZ.natDegree :=
        Polynomial.natDegree_modByMonic_lt p shanksPolyZ_monic hne1
      have hdeg_eq : ((Polynomial.modByMonic p shanksPolyZ).map (algebraMap ℤ ℚ)).natDegree =
          (Polynomial.modByMonic p shanksPolyZ).natDegree :=
        Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) _
      rw [shanksPolyZ_monic.natDegree_map, hdeg_eq] at hle
      omega
    have hmod0 : Polynomial.modByMonic p shanksPolyZ = 0 :=
      Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
        (by simpa using hmod_map)
    exact ⟨p /ₘ shanksPolyZ, by simpa [hmod0] using hr.symm⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, evalO7_shanksPolyZ, zero_mul]

lemma evalO7_surjective : Function.Surjective evalO7 := by
  intro x
  obtain ⟨a, b, c, rfl⟩ := discr_K7_and_basis.2 x
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2, ?_⟩
  simp [evalO7, mkO7]

/-- Explicit ring isomorphism `(Polynomial ℤ ⧸ shanksIdealZ) ≃+* 𝓞 K7`. -/
def ringEquivO7 : (Polynomial ℤ ⧸ shanksIdealZ) ≃+* 𝓞 K7 :=
  (Ideal.quotientEquivAlgOfEq ℤ evalO7_ker.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective evalO7_surjective)

lemma ringEquivO7_mk (a b c : ℤ) :
    ringEquivO7 (Ideal.Quotient.mk shanksIdealZ
      (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)) =
      mkO7 a b c := by
  rw [ringEquivO7, RingEquiv.trans_apply]
  have h1 : (Ideal.quotientEquivAlgOfEq ℤ evalO7_ker.symm).toRingEquiv
      (Ideal.Quotient.mk shanksIdealZ
        (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)) =
      Ideal.Quotient.mk (RingHom.ker evalO7)
        (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) := rfl
  rw [h1]
  change evalO7 (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) =
    mkO7 a b c
  simp [evalO7, mkO7]

lemma mkO7_injective {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (h : mkO7 a₁ b₁ c₁ = mkO7 a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hK : ((a₁ : ℚ) : K7) + (b₁ : ℚ) * θ7 + (c₁ : ℚ) * θ7 ^ 2 =
      ((a₂ : ℚ) : K7) + (b₂ : ℚ) * θ7 + (c₂ : ℚ) * θ7 ^ 2 := by
    have hc := congrArg (algebraMap (𝓞 K7) K7) h
    simpa [mkO7, coe_θ7O] using hc
  have hlin : (a₁ : ℚ) • basisQ7 0 + (b₁ : ℚ) • basisQ7 1 + (c₁ : ℚ) • basisQ7 2 =
      (a₂ : ℚ) • basisQ7 0 + (b₂ : ℚ) • basisQ7 1 + (c₂ : ℚ) • basisQ7 2 := by
    simpa [basisQ7_apply, Algebra.smul_def] using hK
  have h0 := congrArg (fun v => basisQ7.repr v 0) hlin
  have h1 := congrArg (fun v => basisQ7.repr v 1) hlin
  have h2 := congrArg (fun v => basisQ7.repr v 2) hlin
  simp only [map_add, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The three elementary symmetric polynomials from the target statement. -/
def tr7 (a b c : ℤ) : ℤ := 3 * a - b + 5 * c

def s27 (a b c : ℤ) : ℤ :=
  3 * a ^ 2 - 2 * a * b + 10 * a * c - 2 * b ^ 2 - b * c + 6 * c ^ 2

def nm7 (a b c : ℤ) : ℤ :=
  a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c + 6 * a * c ^ 2 +
    b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3

lemma embR_mkO7 (i : Fin 3) (a b c : ℤ) :
    embR i (mkO7 a b c : K7) = (a : ℝ) + (b : ℝ) * embR i θ7 + (c : ℝ) * (embR i θ7) ^ 2 := by
  simp [mkO7, coe_θ7O]

lemma symm_mkO7 (a b c : ℤ) :
    let u := embR 0 (mkO7 a b c : K7)
    let v := embR 1 (mkO7 a b c : K7)
    let w := embR 2 (mkO7 a b c : K7)
    u + v + w = (tr7 a b c : ℝ) ∧
    u * v + v * w + w * u = (s27 a b c : ℝ) ∧
    u * v * w = (nm7 a b c : ℝ) := by
  dsimp only
  simp only [embR_mkO7, embR_θ7_0, embR_θ7_1, embR_θ7_2, tr7, s27, nm7]
  push_cast
  have h1 := vieta_sum
  have h2 := vieta_s2
  have h3 := vieta_prod
  refine ⟨?_, ?_, ?_⟩
  · have hpoly :
        ((a : ℝ) + (b : ℝ) * r1 + (c : ℝ) * r1 ^ 2) +
        ((a : ℝ) + (b : ℝ) * r2 + (c : ℝ) * r2 ^ 2) +
        ((a : ℝ) + (b : ℝ) * r3 + (c : ℝ) * r3 ^ 2) =
        3 * (a : ℝ) + (b : ℝ) * (r1 + r2 + r3) +
        (c : ℝ) * ((r1 + r2 + r3) ^ 2 - 2 * (r1 * r2 + r2 * r3 + r3 * r1)) := by ring
    rw [hpoly, h1, h2]; ring
  · have hpoly :
        ((a : ℝ) + (b : ℝ) * r1 + (c : ℝ) * r1 ^ 2) * ((a : ℝ) + (b : ℝ) * r2 + (c : ℝ) * r2 ^ 2) +
        ((a : ℝ) + (b : ℝ) * r2 + (c : ℝ) * r2 ^ 2) * ((a : ℝ) + (b : ℝ) * r3 + (c : ℝ) * r3 ^ 2) +
        ((a : ℝ) + (b : ℝ) * r3 + (c : ℝ) * r3 ^ 2) * ((a : ℝ) + (b : ℝ) * r1 + (c : ℝ) * r1 ^ 2) =
        3 * (a : ℝ) ^ 2 +
        2 * (a : ℝ) * (b : ℝ) * (r1 + r2 + r3) +
        2 * (a : ℝ) * (c : ℝ) * ((r1 + r2 + r3) ^ 2 - 2 * (r1 * r2 + r2 * r3 + r3 * r1)) +
        (b : ℝ) ^ 2 * (r1 * r2 + r2 * r3 + r3 * r1) +
        (b : ℝ) * (c : ℝ) * ((r1 + r2 + r3) * (r1 * r2 + r2 * r3 + r3 * r1) - 3 * (r1 * r2 * r3)) +
        (c : ℝ) ^ 2 * ((r1 * r2 + r2 * r3 + r3 * r1) ^ 2 - 2 * (r1 + r2 + r3) * (r1 * r2 * r3)) := by
      ring
    rw [hpoly, h1, h2, h3]; ring
  · have hpoly :
        ((a : ℝ) + (b : ℝ) * r1 + (c : ℝ) * r1 ^ 2) *
        ((a : ℝ) + (b : ℝ) * r2 + (c : ℝ) * r2 ^ 2) *
        ((a : ℝ) + (b : ℝ) * r3 + (c : ℝ) * r3 ^ 2) =
        (a : ℝ) ^ 3 +
        (a : ℝ) ^ 2 * (b : ℝ) * (r1 + r2 + r3) +
        (a : ℝ) ^ 2 * (c : ℝ) * ((r1 + r2 + r3) ^ 2 - 2 * (r1 * r2 + r2 * r3 + r3 * r1)) +
        (a : ℝ) * (b : ℝ) ^ 2 * (r1 * r2 + r2 * r3 + r3 * r1) +
        (a : ℝ) * (b : ℝ) * (c : ℝ) * ((r1 + r2 + r3) * (r1 * r2 + r2 * r3 + r3 * r1) - 3 * (r1 * r2 * r3)) +
        (a : ℝ) * (c : ℝ) ^ 2 * ((r1 * r2 + r2 * r3 + r3 * r1) ^ 2 - 2 * (r1 + r2 + r3) * (r1 * r2 * r3)) +
        (b : ℝ) ^ 3 * (r1 * r2 * r3) +
        (b : ℝ) ^ 2 * (c : ℝ) * ((r1 + r2 + r3) * (r1 * r2 * r3)) +
        (b : ℝ) * (c : ℝ) ^ 2 * ((r1 * r2 + r2 * r3 + r3 * r1) * (r1 * r2 * r3)) +
        (c : ℝ) ^ 3 * (r1 * r2 * r3) ^ 2 := by ring
    rw [hpoly, h1, h2, h3]; ring

lemma norm_mkO7 (a b c : ℤ) : Algebra.norm ℤ (mkO7 a b c) = nm7 a b c := by
  have hQ : ((Algebra.norm ℤ (mkO7 a b c) : ℤ) : ℚ) = Algebra.norm ℚ (mkO7 a b c : K7) :=
    Algebra.coe_norm_int (mkO7 a b c)
  have hC : ((Algebra.norm ℚ (mkO7 a b c : K7) : ℚ) : ℂ) =
      ∏ φ : K7 →+* ℂ, φ (mkO7 a b c : K7) := by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (mkO7 a b c : K7)
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K7 ℂ)
      (fun φ => φ (mkO7 a b c : K7)) (fun σ => σ (mkO7 a b c : K7)) (fun _ => rfl)] at h
    simpa using h
  have hprod : ∏ φ : K7 →+* ℂ, φ (mkO7 a b c : K7) =
      ∏ i : Fin 3, embC i (mkO7 a b c : K7) :=
    (Fintype.prod_equiv (Equiv.ofBijective embC ⟨embC_injective, embC_surjective⟩)
      (fun i => embC i (mkO7 a b c : K7)) (fun φ => φ (mkO7 a b c : K7)) (fun _ => rfl)).symm
  rw [hprod, Fin.prod_univ_three] at hC
  have hR : (Algebra.norm ℤ (mkO7 a b c) : ℝ) = (nm7 a b c : ℝ) := by
    apply Complex.ofReal_injective
    have hc' : ((Algebra.norm ℤ (mkO7 a b c) : ℤ) : ℂ) =
        ((Algebra.norm ℚ (mkO7 a b c : K7) : ℚ) : ℂ) := by
      exact_mod_cast hQ
    rw [Complex.ofReal_intCast, hc', hC]
    simp only [embC_apply, ← Complex.ofReal_mul]
    rw [(symm_mkO7 a b c).2.2, Complex.ofReal_intCast]
  exact_mod_cast hR

/-- Real-valued embeddings at each infinite place `v : InfinitePlace K7`. -/
def realVal (x : 𝓞 K7) (v : InfinitePlace K7) : ℝ :=
  (CMGold.emb x v).re

lemma emb_eq_realVal (x : 𝓞 K7) (v : InfinitePlace K7) :
    CMGold.emb x v = (realVal x v : ℂ) := by
  obtain ⟨i, rfl⟩ := placeOfFin_bijective.2 v
  rw [realVal, emb_placeOfFin, Complex.ofReal_re]

lemma realVal_placeOfFin (x : 𝓞 K7) (i : Fin 3) :
    realVal x (placeOfFin i) = embR i (x : K7) := by
  rw [realVal, emb_placeOfFin, Complex.ofReal_re]

/-- Descartes' rule of signs equivalence: `tr7 > 0 ∧ s27 > 0 ∧ nm7 > 0` iff totally positive! -/
lemma totallyPos_iff_symm (a b c : ℤ) :
    (0 < tr7 a b c ∧ 0 < s27 a b c ∧ 0 < nm7 a b c) ↔
      ∀ v : InfinitePlace K7, 0 < realVal (mkO7 a b c) v := by
  obtain ⟨h1, h2, h3⟩ := symm_mkO7 a b c
  set u := embR 0 (mkO7 a b c : K7)
  set v := embR 1 (mkO7 a b c : K7)
  set w := embR 2 (mkO7 a b c : K7)
  have hiff : (∀ p : InfinitePlace K7, 0 < realVal (mkO7 a b c) p) ↔ (0 < u ∧ 0 < v ∧ 0 < w) := by
    constructor
    · intro hp
      exact ⟨by simpa [realVal_placeOfFin] using hp (placeOfFin 0),
        by simpa [realVal_placeOfFin] using hp (placeOfFin 1),
        by simpa [realVal_placeOfFin] using hp (placeOfFin 2)⟩
    · rintro ⟨hu, hv, hw⟩ p
      obtain ⟨i, rfl⟩ := placeOfFin_bijective.2 p
      rw [realVal_placeOfFin]
      fin_cases i
      · exact hu
      · exact hv
      · exact hw
  rw [hiff]
  constructor
  · rintro ⟨ht1, ht2, ht3⟩
    have hr1 : (0 : ℝ) < u + v + w := by rw [h1]; exact_mod_cast ht1
    have hr2 : (0 : ℝ) < u * v + v * w + w * u := by rw [h2]; exact_mod_cast ht2
    have hr3 : (0 : ℝ) < u * v * w := by rw [h3]; exact_mod_cast ht3
    have hpos : ∀ t : ℝ, (t - u) * (t - v) * (t - w) = 0 → 0 < t := by
      intro t ht
      by_contra hle
      push Not at hle
      have hexp : (t - u) * (t - v) * (t - w) =
          t ^ 3 - (u + v + w) * t ^ 2 + (u * v + v * w + w * u) * t - u * v * w := by ring
      rw [hexp] at ht
      have h_t3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
      have h_t2 : 0 ≤ (u + v + w) * t ^ 2 := by positivity
      have h_t1 : (u * v + v * w + w * u) * t ≤ 0 := by nlinarith
      linarith
    exact ⟨hpos u (by ring), hpos v (by ring), hpos w (by ring)⟩
  · rintro ⟨hu, hv, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : ℝ) < (tr7 a b c : ℝ) := by rw [← h1]; linarith
      exact_mod_cast this
    · have : (0 : ℝ) < (s27 a b c : ℝ) := by rw [← h2]; positivity
      exact_mod_cast this
    · have : (0 : ℝ) < (nm7 a b c : ℝ) := by rw [← h3]; positivity
      exact_mod_cast this

/-- Units realizing all 8 sign signatures in `K7`: `-1`, `θ7O`, `θ7O + 1`. -/
def unitTheta : (𝓞 K7)ˣ where
  val := θ7O
  inv := θ7O ^ 2 + θ7O - 2
  val_inv := by
    have h := θ7O_cube
    linear_combination h
  inv_val := by
    have h := θ7O_cube
    linear_combination h

def unitThetaAddOne : (𝓞 K7)ˣ where
  val := θ7O + 1
  inv := 2 - θ7O ^ 2
  val_inv := by
    have h := θ7O_cube
    linear_combination -h
  inv_val := by
    have h := θ7O_cube
    linear_combination -h

private lemma realVal_sign_pair {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b < 0) ↔ xor (decide (a < 0)) (decide (b < 0)) = true := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hpos : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    simp [ha', hb', not_lt.mpr hpos.le]
  · have hneg : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
    simp [ha', not_lt.mpr hb'.le, hneg]
  · have hneg : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
    simp [not_lt.mpr ha'.le, hb', hneg]
  · have hpos : 0 < a * b := mul_pos ha' hb'
    simp [not_lt.mpr ha'.le, not_lt.mpr hb'.le, not_lt.mpr hpos.le]

private lemma realVal_sign_helper {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b * c < 0) ↔ xor (xor (decide (a < 0)) (decide (b < 0))) (decide (c < 0)) = true := by
  rw [realVal_sign_pair (mul_ne_zero ha hb) hc]
  have hab : decide (a * b < 0) = xor (decide (a < 0)) (decide (b < 0)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact realVal_sign_pair ha hb
  rw [hab]

/-- Every sign pattern `InfinitePlace K7 → Bool` is realized by a unit in `(𝓞 K7)ˣ`! -/
lemma exists_unit_with_signs (e : InfinitePlace K7 → Bool) :
    ∃ u : (𝓞 K7)ˣ, ∀ v : InfinitePlace K7,
      (realVal (u : 𝓞 K7) v < 0) ↔ e v = true := by
  let b0 := e (placeOfFin 0)
  let b1 := e (placeOfFin 1)
  let b2 := e (placeOfFin 2)
  let c0 : Bool := b0
  let c1 : Bool := xor b0 b1
  let c2 : Bool := xor b1 b2
  let u0 : (𝓞 K7)ˣ := if c0 then (-1 : (𝓞 K7)ˣ) else 1
  let u1 : (𝓞 K7)ˣ := if c1 then unitTheta else 1
  let u2 : (𝓞 K7)ˣ := if c2 then unitThetaAddOne else 1
  refine ⟨u0 * u1 * u2, fun v => ?_⟩
  obtain ⟨i, rfl⟩ := placeOfFin_bijective.2 v
  have hmul : ∀ (j : Fin 3) (x y : 𝓞 K7), realVal (x * y) (placeOfFin j) =
      realVal x (placeOfFin j) * realVal y (placeOfFin j) := fun j x y => by
    simp only [realVal_placeOfFin, map_mul]
  have hval0 : ∀ (j : Fin 3), realVal (u0 : 𝓞 K7) (placeOfFin j) = if c0 then -1 else 1 := by
    intro j; dsimp only [u0]; cases c0 <;> simp [realVal_placeOfFin]
  have hth0 : 0 < realVal (unitTheta : 𝓞 K7) (placeOfFin 0) := by
    rw [realVal_placeOfFin]; change 0 < embR 0 θ7; rw [embR_θ7_0]; linarith [r1_bounds.1]
  have hth1 : realVal (unitTheta : 𝓞 K7) (placeOfFin 1) < 0 := by
    rw [realVal_placeOfFin]; change embR 1 θ7 < 0; rw [embR_θ7_1]; exact r2_bounds.2
  have hth2 : realVal (unitTheta : 𝓞 K7) (placeOfFin 2) < 0 := by
    rw [realVal_placeOfFin]; change embR 2 θ7 < 0; rw [embR_θ7_2]; linarith [r3_bounds.2]
  have hp0 : 0 < realVal (unitThetaAddOne : 𝓞 K7) (placeOfFin 0) := by
    rw [realVal_placeOfFin]; change 0 < embR 0 (θ7 + 1); rw [map_add, map_one, embR_θ7_0]
    linarith [r1_bounds.1]
  have hp1 : 0 < realVal (unitThetaAddOne : 𝓞 K7) (placeOfFin 1) := by
    rw [realVal_placeOfFin]; change 0 < embR 1 (θ7 + 1); rw [map_add, map_one, embR_θ7_1]
    linarith [r2_bounds.1]
  have hp2 : realVal (unitThetaAddOne : 𝓞 K7) (placeOfFin 2) < 0 := by
    rw [realVal_placeOfFin]; change embR 2 (θ7 + 1) < 0; rw [map_add, map_one, embR_θ7_2]
    linarith [r3_bounds.2]
  have h1 : ∀ j : Fin 3, realVal (1 : 𝓞 K7) (placeOfFin j) = 1 := fun j => by
    simp [realVal_placeOfFin]
  simp only [Units.val_mul, hmul]
  fin_cases i
  · dsimp only
    change realVal (u0 : 𝓞 K7) (placeOfFin 0) * realVal (u1 : 𝓞 K7) (placeOfFin 0) *
        realVal (u2 : 𝓞 K7) (placeOfFin 0) < 0 ↔ e (placeOfFin 0) = true
    have ha : realVal (u0 : 𝓞 K7) (placeOfFin 0) ≠ 0 := by rw [hval0 0]; cases c0 <;> norm_num
    have hb : realVal (u1 : 𝓞 K7) (placeOfFin 0) ≠ 0 := by
      dsimp only [u1]; cases c1 <;> simp [h1, hth0.ne']
    have hc : realVal (u2 : 𝓞 K7) (placeOfFin 0) ≠ 0 := by
      dsimp only [u2]; cases c2 <;> simp [h1, hp0.ne']
    rw [realVal_sign_helper ha hb hc]
    have hda : decide (realVal (u0 : 𝓞 K7) (placeOfFin 0) < 0) = c0 := by
      rw [hval0 0]; by_cases hc0 : c0 = true <;> simp [hc0]
    have hdb : decide (realVal (u1 : 𝓞 K7) (placeOfFin 0) < 0) = false := by
      dsimp only [u1]; by_cases hc1 : c1 = true <;> simp [hc1, h1, not_lt.mpr hth0.le]
    have hdc : decide (realVal (u2 : 𝓞 K7) (placeOfFin 0) < 0) = false := by
      dsimp only [u2]; by_cases hc2 : c2 = true <;> simp [hc2, h1, not_lt.mpr hp0.le]
    rw [hda, hdb, hdc]; simp [c0, b0]
  · dsimp only
    change realVal (u0 : 𝓞 K7) (placeOfFin 1) * realVal (u1 : 𝓞 K7) (placeOfFin 1) *
        realVal (u2 : 𝓞 K7) (placeOfFin 1) < 0 ↔ e (placeOfFin 1) = true
    have ha : realVal (u0 : 𝓞 K7) (placeOfFin 1) ≠ 0 := by rw [hval0 1]; cases c0 <;> norm_num
    have hb : realVal (u1 : 𝓞 K7) (placeOfFin 1) ≠ 0 := by
      dsimp only [u1]; cases c1 <;> simp [h1, hth1.ne]
    have hc : realVal (u2 : 𝓞 K7) (placeOfFin 1) ≠ 0 := by
      dsimp only [u2]; cases c2 <;> simp [h1, hp1.ne']
    rw [realVal_sign_helper ha hb hc]
    have hda : decide (realVal (u0 : 𝓞 K7) (placeOfFin 1) < 0) = c0 := by
      rw [hval0 1]; by_cases hc0 : c0 = true <;> simp [hc0]
    have hdb : decide (realVal (u1 : 𝓞 K7) (placeOfFin 1) < 0) = c1 := by
      dsimp only [u1]; by_cases hc1 : c1 = true <;> simp [hc1, h1, hth1]
    have hdc : decide (realVal (u2 : 𝓞 K7) (placeOfFin 1) < 0) = false := by
      dsimp only [u2]; by_cases hc2 : c2 = true <;> simp [hc2, h1, not_lt.mpr hp1.le]
    rw [hda, hdb, hdc]
    change xor (xor c0 c1) false = true ↔ b1 = true
    dsimp only [c0, c1]; cases b0 <;> cases b1 <;> decide
  · dsimp only
    change realVal (u0 : 𝓞 K7) (placeOfFin 2) * realVal (u1 : 𝓞 K7) (placeOfFin 2) *
        realVal (u2 : 𝓞 K7) (placeOfFin 2) < 0 ↔ e (placeOfFin 2) = true
    have ha : realVal (u0 : 𝓞 K7) (placeOfFin 2) ≠ 0 := by rw [hval0 2]; cases c0 <;> norm_num
    have hb : realVal (u1 : 𝓞 K7) (placeOfFin 2) ≠ 0 := by
      dsimp only [u1]; cases c1 <;> simp [h1, hth2.ne]
    have hc : realVal (u2 : 𝓞 K7) (placeOfFin 2) ≠ 0 := by
      dsimp only [u2]; cases c2 <;> simp [h1, hp2.ne]
    rw [realVal_sign_helper ha hb hc]
    have hda : decide (realVal (u0 : 𝓞 K7) (placeOfFin 2) < 0) = c0 := by
      rw [hval0 2]; by_cases hc0 : c0 = true <;> simp [hc0]
    have hdb : decide (realVal (u1 : 𝓞 K7) (placeOfFin 2) < 0) = c1 := by
      dsimp only [u1]; by_cases hc1 : c1 = true <;> simp [hc1, h1, hth2]
    have hdc : decide (realVal (u2 : 𝓞 K7) (placeOfFin 2) < 0) = c2 := by
      dsimp only [u2]; by_cases hc2 : c2 = true <;> simp [hc2, h1, hp2]
    rw [hda, hdb, hdc]
    change xor (xor c0 c1) c2 = true ↔ b2 = true
    dsimp only [c0, c1, c2]; cases b0 <;> cases b1 <;> cases b2 <;> decide

end Shanks7
end
