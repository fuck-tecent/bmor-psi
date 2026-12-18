import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.PrimesAndDiff
import Conjectures.BenGreen.PyjamaPower.RingAlgebra
import Conjectures.BenGreen.PyjamaPower.SamplingCore

noncomputable section

namespace PyjamaUpper

namespace SamplingImpl

open scoped BigOperators Classical
open SamplingMod RingAlg

/-! ## Part 1: Factor Realization `bOf` and Approximation Bounds -/

def baseVec {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q : ℕ) (T : ℝ)
    (Z : Fin ((ℓ - 1) / 2) → ZMod Q) (k : Fin ((ℓ - 1) / 2)) : ℂ :=
  ∑ j : Fin ((ℓ - 1) / 2),
    (((Vmat hℓ_odd hℓ3)⁻¹ k j : ℝ) : ℂ) * ((T : ℂ) * phaseC Q (Z j))

def bOf {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q B : ℕ) (T : ℝ)
    (Z : Fin ((ℓ - 1) / 2) → ZMod Q) (r : Fin ((ℓ - 1) / 2) → Fin B × Fin B) : CycloGauss ℓ :=
  fromCoords ℓ (fun k =>
    ⟨round (baseVec hℓ_odd hℓ3 Q T Z k).re + ((r k).1.val : ℤ),
     round (baseVec hℓ_odd hℓ3 Q T Z k).im + ((r k).2.val : ℤ)⟩)

lemma bOf_approx {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B : ℕ} (hB1 : 1 ≤ B) {T : ℝ}
    (Z : Fin ((ℓ - 1) / 2) → ZMod Q) (r : Fin ((ℓ - 1) / 2) → Fin B × Fin B)
    (j : Fin ((ℓ - 1) / 2)) :
    ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r) - (T : ℂ) * phaseC Q (Z j)‖ ≤
      6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) := by
  let d := (ℓ - 1) / 2
  unfold bOf
  rw [emb_fromCoords]
  have hVinv : ∑ k : Fin d, baseVec hℓ_odd hℓ3 Q T Z k * (Vmat hℓ_odd hℓ3 j k : ℂ) =
      (T : ℂ) * phaseC Q (Z j) := by
    unfold baseVec
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j' : Fin d,
        ∑ k : Fin d, ((((Vmat hℓ_odd hℓ3)⁻¹ k j' : ℝ) : ℂ) * ((T : ℂ) * phaseC Q (Z j'))) *
          (Vmat hℓ_odd hℓ3 j k : ℂ) =
        (if j = j' then (1 : ℂ) else 0) * ((T : ℂ) * phaseC Q (Z j')) := by
      intro j'
      have hmul_eq : (Vmat hℓ_odd hℓ3 * (Vmat hℓ_odd hℓ3)⁻¹) j j' = if j = j' then 1 else 0 := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Vmat_det_ne_zero hℓ_odd hℓ3)),
            Matrix.one_apply]
      have hsumR : ∑ k : Fin d, Vmat hℓ_odd hℓ3 j k * (Vmat hℓ_odd hℓ3)⁻¹ k j' =
          if j = j' then 1 else 0 := by
        simpa [Matrix.mul_apply] using hmul_eq
      have hsumC : ∑ k : Fin d, (Vmat hℓ_odd hℓ3 j k : ℂ) * ((Vmat hℓ_odd hℓ3)⁻¹ k j' : ℂ) =
          if j = j' then 1 else 0 := by
        have := congrArg Complex.ofReal hsumR
        push_cast at this
        simpa [apply_ite Complex.ofReal] using this
      calc ∑ k : Fin d, ((((Vmat hℓ_odd hℓ3)⁻¹ k j' : ℝ) : ℂ) * ((T : ℂ) * phaseC Q (Z j'))) *
            (Vmat hℓ_odd hℓ3 j k : ℂ)
          = (∑ k : Fin d, (Vmat hℓ_odd hℓ3 j k : ℂ) * ((Vmat hℓ_odd hℓ3)⁻¹ k j' : ℂ)) *
            ((T : ℂ) * phaseC Q (Z j')) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (if j = j' then (1 : ℂ) else 0) * ((T : ℂ) * phaseC Q (Z j')) := by rw [hsumC]
    simp only [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hemb_x : ∀ k : Fin d, emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ k) = (Vmat hℓ_odd hℓ3 j k : ℂ) := by
    intro k
    rw [cycloGauss_xElem_eq]
    change (embReal hℓ_odd hℓ3 j (xElemReal ℓ k) : ℂ) + (embReal hℓ_odd hℓ3 j 0 : ℂ) * Complex.I = _
    simp [Vmat]
  simp_rw [hemb_x]
  rw [← hVinv, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin d, (gaussToC ⟨round (baseVec hℓ_odd hℓ3 Q T Z k).re + ((r k).1.val : ℤ),
          round (baseVec hℓ_odd hℓ3 Q T Z k).im + ((r k).2.val : ℤ)⟩ * (Vmat hℓ_odd hℓ3 j k : ℂ) -
          baseVec hℓ_odd hℓ3 Q T Z k * (Vmat hℓ_odd hℓ3 j k : ℂ))‖
      ≤ ∑ k : Fin d, ‖(gaussToC ⟨round (baseVec hℓ_odd hℓ3 Q T Z k).re + ((r k).1.val : ℤ),
          round (baseVec hℓ_odd hℓ3 Q T Z k).im + ((r k).2.val : ℤ)⟩ -
          baseVec hℓ_odd hℓ3 Q T Z k) * (Vmat hℓ_odd hℓ3 j k : ℂ)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun k _ => by ring_nf
    _ ≤ ∑ _k : Fin d, 3 * (B : ℝ) * 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real]
        have hV2 : |Vmat hℓ_odd hℓ3 j k| ≤ 2 := abs_embReal_xElemReal_le_two hℓ_odd hℓ3 j k
        have hdiff_k : ‖gaussToC ⟨round (baseVec hℓ_odd hℓ3 Q T Z k).re + ((r k).1.val : ℤ),
            round (baseVec hℓ_odd hℓ3 Q T Z k).im + ((r k).2.val : ℤ)⟩ -
            baseVec hℓ_odd hℓ3 Q T Z k‖ ≤ 3 * (B : ℝ) := by
          set δc := gaussToC ⟨round (baseVec hℓ_odd hℓ3 Q T Z k).re + ((r k).1.val : ℤ),
            round (baseVec hℓ_odd hℓ3 Q T Z k).im + ((r k).2.val : ℤ)⟩ -
            baseVec hℓ_odd hℓ3 Q T Z k
          have hre : |δc.re| ≤ 1 / 2 + (B : ℝ) := by
            have h1 : δc.re = ((round (baseVec hℓ_odd hℓ3 Q T Z k).re : ℝ) -
                (baseVec hℓ_odd hℓ3 Q T Z k).re) + ((r k).1.val : ℝ) := by
              simp [δc, gaussToC]; ring
            rw [h1]
            have hr1 : |(round (baseVec hℓ_odd hℓ3 Q T Z k).re : ℝ) -
                (baseVec hℓ_odd hℓ3 Q T Z k).re| ≤ 1 / 2 := by
              rw [abs_sub_comm]; exact abs_sub_round _
            have hr2 : |((r k).1.val : ℝ)| ≤ (B : ℝ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast (r k).1.isLt.le
            exact (abs_add_le _ _).trans (add_le_add hr1 hr2)
          have him : |δc.im| ≤ 1 / 2 + (B : ℝ) := by
            have h1 : δc.im = ((round (baseVec hℓ_odd hℓ3 Q T Z k).im : ℝ) -
                (baseVec hℓ_odd hℓ3 Q T Z k).im) + ((r k).2.val : ℝ) := by
              simp [δc, gaussToC]; ring
            rw [h1]
            have hr1 : |(round (baseVec hℓ_odd hℓ3 Q T Z k).im : ℝ) -
                (baseVec hℓ_odd hℓ3 Q T Z k).im| ≤ 1 / 2 := by
              rw [abs_sub_comm]; exact abs_sub_round _
            have hr2 : |((r k).2.val : ℝ)| ≤ (B : ℝ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast (r k).2.isLt.le
            exact (abs_add_le _ _).trans (add_le_add hr1 hr2)
          have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
          exact (Complex.norm_le_abs_re_add_abs_im δc).trans (by linarith)
        exact mul_le_mul hdiff_k hV2 (abs_nonneg _) (by positivity)
    _ = 6 * (d : ℝ) * (B : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma bOf_props {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B : ℕ} [NeZero Q] (hB1 : 1 ≤ B) {T η : ℝ}
    (hT_pos : 0 < T)
    (h6dB_le : 6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) ≤ T / 2)
    (h12dB_le : 12 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) /
      (T - 6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ)) ≤ η)
    (Z : Fin ((ℓ - 1) / 2) → ZMod Q) (r : Fin ((ℓ - 1) / 2) → Fin B × Fin B) :
    (∀ j, emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r) ≠ 0) ∧
    (∀ j, ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)‖ ≤ 2 * T) ∧
    (∀ j, ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r) /
        starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)) -
        phaseC Q (2 * Z j)‖ ≤ η) ∧
    0 < normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r) ∧
    ((normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r)).natAbs : ℝ) ≤ (2 * T) ^ (2 * ((ℓ - 1) / 2)) := by
  let d := (ℓ - 1) / 2
  have hEach : ∀ j : Fin d,
      T - 6 * (d : ℝ) * (B : ℝ) ≤ ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)‖ ∧
      ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)‖ ≤ T + 6 * (d : ℝ) * (B : ℝ) ∧
      ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r) /
        starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)) -
        (phaseC Q (Z j)) ^ 2‖ ≤ 2 * (6 * (d : ℝ) * (B : ℝ)) / (T - 6 * (d : ℝ) * (B : ℝ)) := by
    intro j
    exact norm_ratio_sub_sq_le (norm_phaseC Q (Z j)) (by positivity) (by linarith)
      (bOf_approx hℓ_odd hℓ3 hB1 Z r j)
  have hne : ∀ j, emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r) ≠ 0 := fun j =>
    norm_pos_iff.mp (by linarith [(hEach j).1])
  have hle2T : ∀ j, ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)‖ ≤ 2 * T := fun j =>
    by linarith [(hEach j).2.1]
  have hrat : ∀ j, ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r) /
      starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)) -
      phaseC Q (2 * Z j)‖ ≤ η := by
    intro j
    rw [phaseC_two_mul]
    calc _ ≤ 2 * (6 * (d : ℝ) * (B : ℝ)) / (T - 6 * (d : ℝ) * (B : ℝ)) := (hEach j).2.2
      _ = 12 * (d : ℝ) * (B : ℝ) / (T - 6 * (d : ℝ) * (B : ℝ)) := by ring
      _ ≤ η := h12dB_le
  have hnpos : 0 < normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r) :=
    normZ_pos_of_emb_ne_zero hℓ_odd hℓ3 _ hne
  have hnle : ((normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r)).natAbs : ℝ) ≤ (2 * T) ^ (2 * d) := by
    have habs : ((normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r)).natAbs : ℝ) =
        (normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r) : ℝ) := by
      have h1 : ((normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r)).natAbs : ℤ) =
          normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T Z r) := Int.natAbs_of_nonneg hnpos.le
      simpa using congrArg (Int.cast (R := ℝ)) h1
    rw [habs, normZ_eq_prod_norm_sq hℓ_odd hℓ3]
    have hprod : ∀ s_set : Finset (Fin d),
        ∏ j ∈ s_set, ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)‖ ^ 2 ≤
          ((2 * T) ^ 2) ^ s_set.card := by
      intro s_set
      induction s_set using Finset.induction_on with
      | empty => simp
      | insert a s_set ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        conv_rhs => rw [pow_succ']
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hle2T a) 2) ih
          (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
    calc ∏ j : Fin d, ‖emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T Z r)‖ ^ 2
        ≤ ((2 * T) ^ 2) ^ (Finset.univ : Finset (Fin d)).card := hprod Finset.univ
      _ = (2 * T) ^ (2 * d) := by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]
  exact ⟨hne, hle2T, hrat, hnpos, hnle⟩

/-! ## Part 2: Subset Products `hOf` and Their Complex & Modular Identities -/

abbrev RealSpace (d Q B s : ℕ) :=
  (Fin s → Fin d → ZMod Q) × (Fin s → Fin d → Fin B × Fin B)

def bTuple {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q B s : ℕ) (T : ℝ)
    (ω : RealSpace ((ℓ - 1) / 2) Q B s) (t : Fin s) : CycloGauss ℓ :=
  bOf hℓ_odd hℓ3 Q B T (ω.1 t) (ω.2 t)

def DOf {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q B s : ℕ) (T : ℝ)
    (ω : RealSpace ((ℓ - 1) / 2) Q B s) : ℕ :=
  ∏ t : Fin s, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t)).natAbs

def cBar {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q B s : ℕ) (T : ℝ)
    (ω : RealSpace ((ℓ - 1) / 2) Q B s) (t : Fin s) : CycloGauss ℓ :=
  Classical.choose (exists_mul_eq_normZ hℓ3 (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t)))

lemma cBar_spec {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q B s : ℕ) (T : ℝ)
    (ω : RealSpace ((ℓ - 1) / 2) Q B s) (t : Fin s) :
    CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t) * cBar hℓ_odd hℓ3 Q B s T ω t =
      (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGauss ℓ) := by
  rw [← normZ_conj hℓ_odd hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t)]
  exact Classical.choose_spec
    (exists_mul_eq_normZ hℓ3 (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t)))

def hOf {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (Q B s : ℕ) (T : ℝ)
    (ω : RealSpace ((ℓ - 1) / 2) Q B s) (I : NonemptySub s) : CycloGauss ℓ :=
  (∏ t ∈ I.1, (bTuple hℓ_odd hℓ3 Q B s T ω t * cBar hℓ_odd hℓ3 Q B s T ω t)) *
  (∏ t ∈ (Finset.univ \ I.1), (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGauss ℓ))

lemma emb_hOf {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B s : ℕ} {T : ℝ} (ω : RealSpace ((ℓ - 1) / 2) Q B s)
    (hpos : ∀ t : Fin s, 0 < normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t))
    (hne : ∀ (t : Fin s) (j : Fin ((ℓ - 1) / 2)),
      emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t) ≠ 0)
    (I : NonemptySub s) (j : Fin ((ℓ - 1) / 2)) :
    emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω I) =
      (DOf hℓ_odd hℓ3 Q B s T ω : ℂ) * ∏ t ∈ I.1,
        (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t) /
          starRingEnd ℂ (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t))) := by
  unfold hOf
  rw [map_mul, map_prod, map_prod]
  have hD_eq : (DOf hℓ_odd hℓ3 Q B s T ω : ℂ) =
      (∏ t ∈ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : ℂ)) *
      (∏ t ∈ Finset.univ \ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : ℂ)) := by
    have hp : ∀ t : Fin s,
        ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t)).natAbs : ℂ) =
          (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : ℂ) := by
      intro t
      have h1 : ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t)).natAbs : ℤ) =
          normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) := Int.natAbs_of_nonneg (hpos t).le
      simpa using congrArg (Int.cast (R := ℂ)) h1
    unfold DOf
    rw [Nat.cast_prod]
    simp_rw [hp]
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    congr 1; ext t; simp
  have hcBar_emb : ∀ t : Fin s,
      emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t * cBar hℓ_odd hℓ3 Q B s T ω t) =
        (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : ℂ) *
        (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t) /
          starRingEnd ℂ (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t))) := by
    intro t
    have hspec := congrArg (emb hℓ_odd hℓ3 j) (cBar_spec hℓ_odd hℓ3 Q B s T ω t)
    rw [map_mul, emb_conj, map_intCast] at hspec
    have hst : starRingEnd ℂ (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t)) ≠ 0 :=
      (map_ne_zero _).mpr (hne t j)
    rw [map_mul]
    have hc : emb hℓ_odd hℓ3 j (cBar hℓ_odd hℓ3 Q B s T ω t) =
        (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : ℂ) /
          starRingEnd ℂ (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t)) := by
      rw [eq_div_iff hst, mul_comm]; exact hspec
    rw [hc]; ring
  simp_rw [hcBar_emb, map_intCast, Finset.prod_mul_distrib]
  rw [hD_eq]; ring

lemma norm_hOf {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B s : ℕ} {T : ℝ} (ω : RealSpace ((ℓ - 1) / 2) Q B s)
    (hpos : ∀ t : Fin s, 0 < normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t))
    (hne : ∀ (t : Fin s) (j : Fin ((ℓ - 1) / 2)),
      emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t) ≠ 0)
    (I : NonemptySub s) (j : Fin ((ℓ - 1) / 2)) :
    ‖emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω I)‖ = (DOf hℓ_odd hℓ3 Q B s T ω : ℝ) := by
  rw [emb_hOf hℓ_odd hℓ3 ω hpos hne I j, norm_mul, Complex.norm_natCast, norm_prod]
  have hone : ∀ t ∈ I.1,
      ‖emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t) /
        starRingEnd ℂ (emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω t))‖ = 1 := by
    intro t _
    rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr (hne t j))]
  rw [Finset.prod_eq_one hone, mul_one]

lemma red_hOf {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B s m : ℕ} {T : ℝ} (ω : RealSpace ((ℓ - 1) / 2) Q B s)
    (hpos : ∀ t : Fin s, 0 < normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t))
    (I : NonemptySub s)
    (u : Fin s → (CycloGaussMod ℓ m)ˣ)
    (hu : ∀ t : Fin s, (u t : CycloGaussMod ℓ m) =
      CycloGaussMod.redMod ℓ m (bTuple hℓ_odd hℓ3 Q B s T ω t)) :
    CycloGaussMod.redMod ℓ m (hOf hℓ_odd hℓ3 Q B s T ω I) =
      (DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) *
        (((∏ t ∈ I.1, CycloGaussMod.unitRatioHom ℓ m (u t)) : (CycloGaussMod ℓ m)ˣ) :
          CycloGaussMod ℓ m) := by
  let uBar : (CycloGaussMod ℓ m)ˣ :=
    ∏ t ∈ I.1, Units.map (CycloGaussMod.conjMod ℓ m).toMonoidHom (u t)
  have hmul_eq :
      CycloGaussMod.redMod ℓ m (hOf hℓ_odd hℓ3 Q B s T ω I) * (uBar : CycloGaussMod ℓ m) =
      ((DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) *
        (((∏ t ∈ I.1, CycloGaussMod.unitRatioHom ℓ m (u t)) : (CycloGaussMod ℓ m)ˣ) :
          CycloGaussMod ℓ m)) * (uBar : CycloGaussMod ℓ m) := by
    have hconj_red : ∀ t : Fin s,
        ((Units.map (CycloGaussMod.conjMod ℓ m).toMonoidHom (u t) : (CycloGaussMod ℓ m)ˣ) :
          CycloGaussMod ℓ m) =
        CycloGaussMod.redMod ℓ m (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t)) := by
      intro t
      change CycloGaussMod.conjMod ℓ m (u t : CycloGaussMod ℓ m) = _
      rw [hu t]
      apply CycloGaussMod.ext <;> simp [CycloGaussMod.conjMod, CycloGaussMod.redMod, CycloGauss.conj]
    have hD_cast : (DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) =
        (∏ t ∈ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m)) *
        (∏ t ∈ Finset.univ \ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m)) := by
      have hp : ∀ t : Fin s,
          ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t)).natAbs : CycloGaussMod ℓ m) =
            (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m) := by
        intro t
        have h1 : ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t)).natAbs : ℤ) =
            normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) := Int.natAbs_of_nonneg (hpos t).le
        simpa using congrArg (Int.cast (R := CycloGaussMod ℓ m)) h1
      unfold DOf
      rw [Nat.cast_prod]
      simp_rw [hp]
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      congr 1; ext t; simp
    have hlhs : CycloGaussMod.redMod ℓ m (hOf hℓ_odd hℓ3 Q B s T ω I) * (uBar : CycloGaussMod ℓ m) =
        (DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) * ∏ t ∈ I.1, (u t : CycloGaussMod ℓ m) := by
      unfold hOf
      dsimp only [uBar]
      rw [map_mul, map_prod, map_prod]
      have huBar_val : ((∏ t ∈ I.1, Units.map (CycloGaussMod.conjMod ℓ m).toMonoidHom (u t) :
          (CycloGaussMod ℓ m)ˣ) : CycloGaussMod ℓ m) =
          ∏ t ∈ I.1, ((Units.map (CycloGaussMod.conjMod ℓ m).toMonoidHom (u t) :
            (CycloGaussMod ℓ m)ˣ) : CycloGaussMod ℓ m) :=
        map_prod (Units.coeHom (CycloGaussMod ℓ m)) _ _
      rw [huBar_val]
      simp_rw [hconj_red, map_intCast]
      calc ((∏ t ∈ I.1, CycloGaussMod.redMod ℓ m
              (bTuple hℓ_odd hℓ3 Q B s T ω t * cBar hℓ_odd hℓ3 Q B s T ω t)) *
            ∏ t ∈ Finset.univ \ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m)) *
            ∏ t ∈ I.1, CycloGaussMod.redMod ℓ m (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t))
          = (∏ t ∈ I.1, (CycloGaussMod.redMod ℓ m
              (bTuple hℓ_odd hℓ3 Q B s T ω t * cBar hℓ_odd hℓ3 Q B s T ω t) *
              CycloGaussMod.redMod ℓ m (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t)))) *
            ∏ t ∈ Finset.univ \ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m) := by
            rw [mul_right_comm, ← Finset.prod_mul_distrib]
        _ = (∏ t ∈ I.1, ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m) *
              (u t : CycloGaussMod ℓ m))) *
            ∏ t ∈ Finset.univ \ I.1, (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m) := by
            congr 1
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [map_mul, ← hu t]
            have hspec := congrArg (CycloGaussMod.redMod ℓ m) (cBar_spec hℓ_odd hℓ3 Q B s T ω t)
            rw [map_mul, map_intCast] at hspec
            calc ((u t : CycloGaussMod ℓ m) * CycloGaussMod.redMod ℓ m (cBar hℓ_odd hℓ3 Q B s T ω t)) *
                  CycloGaussMod.redMod ℓ m (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t))
                = (CycloGaussMod.redMod ℓ m (CycloGauss.conj ℓ (bTuple hℓ_odd hℓ3 Q B s T ω t)) *
                    CycloGaussMod.redMod ℓ m (cBar hℓ_odd hℓ3 Q B s T ω t)) *
                  (u t : CycloGaussMod ℓ m) := by ring
              _ = (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω t) : CycloGaussMod ℓ m) *
                  (u t : CycloGaussMod ℓ m) := by rw [hspec]
        _ = (DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) * ∏ t ∈ I.1, (u t : CycloGaussMod ℓ m) := by
            rw [Finset.prod_mul_distrib, hD_cast]; ring
    have hrhs : ((DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) *
          (((∏ t ∈ I.1, CycloGaussMod.unitRatioHom ℓ m (u t)) : (CycloGaussMod ℓ m)ˣ) :
            CycloGaussMod ℓ m)) * (uBar : CycloGaussMod ℓ m) =
        (DOf hℓ_odd hℓ3 Q B s T ω : CycloGaussMod ℓ m) * ∏ t ∈ I.1, (u t : CycloGaussMod ℓ m) := by
      rw [mul_assoc, ← Units.val_mul]
      congr 1
      have hprod_u : (∏ t ∈ I.1, CycloGaussMod.unitRatioHom ℓ m (u t)) * uBar = ∏ t ∈ I.1, u t := by
        dsimp [uBar]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        dsimp [CycloGaussMod.unitRatioHom]
        rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [hprod_u]
      exact map_prod (Units.coeHom (CycloGaussMod ℓ m)) _ _
    rw [hlhs, hrhs]
  have hmul_inv := congrArg (fun x => x * ((uBar⁻¹ : (CycloGaussMod ℓ m)ˣ) : CycloGaussMod ℓ m)) hmul_eq
  simpa [mul_assoc, ← Units.val_mul] using hmul_inv

/-! ## Part 3: Modular Fiber Count and Single-Test Bad Probability Bound -/

lemma fiber_r_card_le {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B s m : ℕ} [NeZero m] (hB1 : 1 ≤ B) {T : ℝ}
    (h5 : 5 * (2 * ((ℓ - 1) / 2) * s) * m ≤ B)
    (Z : Fin s → Fin ((ℓ - 1) / 2) → ZMod Q)
    (u : Fin s → (CycloGaussMod ℓ m)ˣ) :
    ((Finset.univ.filter fun r : Fin s → Fin ((ℓ - 1) / 2) → Fin B × Fin B =>
      ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
        (u t : CycloGaussMod ℓ m)).card : ℝ) ≤
    2 * ((B : ℝ) / (m : ℝ)) ^ (2 * ((ℓ - 1) / 2) * s) := by
  let d := (ℓ - 1) / 2
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let eMod := Equiv.ofBijective (fromCoordsMod ℓ m) (fromCoordsMod_bijective hℓ3 m)
  let tgt (t : Fin s) (k : Fin d) : ZMod m × ZMod m :=
    (((eMod.symm (u t : CycloGaussMod ℓ m) k).1 -
        (round (baseVec hℓ_odd hℓ3 Q T (Z t) k).re : ZMod m)),
     ((eMod.symm (u t : CycloGaussMod ℓ m) k).2 -
        (round (baseVec hℓ_odd hℓ3 Q T (Z t) k).im : ZMod m)))
  have hEq_r : (Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
      ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
        (u t : CycloGaussMod ℓ m)) =
      Fintype.piFinset (fun t : Fin s =>
        Fintype.piFinset (fun k : Fin d =>
          (Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = (tgt t k).1) ×ˢ
          (Finset.univ.filter fun y : Fin B => (y.val : ZMod m) = (tgt t k).2))) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_product]
    constructor
    · intro hr t k
      have ht := hr t
      unfold bOf at ht
      rw [redMod_fromCoords] at ht
      have hinv := congrArg eMod.symm ht
      have hleft : eMod.symm (fromCoordsMod ℓ m
          (fun k => (((round (baseVec hℓ_odd hℓ3 Q T (Z t) k).re + ((r t k).1.val : ℤ) : ℤ) : ZMod m),
            ((round (baseVec hℓ_odd hℓ3 Q T (Z t) k).im + ((r t k).2.val : ℤ) : ℤ) : ZMod m)))) =
          (fun k => (((round (baseVec hℓ_odd hℓ3 Q T (Z t) k).re + ((r t k).1.val : ℤ) : ℤ) : ZMod m),
            ((round (baseVec hℓ_odd hℓ3 Q T (Z t) k).im + ((r t k).2.val : ℤ) : ℤ) : ZMod m))) :=
        eMod.symm_apply_apply _
      rw [hleft] at hinv
      have hk := congrFun hinv k
      simp only [Int.cast_add, Int.cast_natCast] at hk
      have hk1 := congrArg Prod.fst hk
      have hk2 := congrArg Prod.snd hk
      dsimp only at hk1 hk2
      exact ⟨by dsimp [tgt]; rw [← hk1]; ring, by dsimp [tgt]; rw [← hk2]; ring⟩
    · intro hr t
      unfold bOf
      rw [redMod_fromCoords]
      have hcoords : (fun k =>
          (((round (baseVec hℓ_odd hℓ3 Q T (Z t) k).re + ((r t k).1.val : ℤ) : ℤ) : ZMod m),
           ((round (baseVec hℓ_odd hℓ3 Q T (Z t) k).im + ((r t k).2.val : ℤ) : ℤ) : ZMod m))) =
          eMod.symm (u t : CycloGaussMod ℓ m) := by
        funext k
        have ⟨h1, h2⟩ := hr t k
        ext
        · simp only [Int.cast_add, Int.cast_natCast, h1, tgt, add_sub_cancel]
        · simp only [Int.cast_add, Int.cast_natCast, h2, tgt, add_sub_cancel]
      rw [hcoords]
      exact eMod.apply_symm_apply _
  have hcard_nat : (Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
      ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
        (u t : CycloGaussMod ℓ m)).card ≤ (B / m + 1) ^ (2 * d * s) := by
    rw [hEq_r, Fintype.card_piFinset]
    calc ∏ t : Fin s, (Fintype.piFinset fun k : Fin d =>
          (Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = (tgt t k).1) ×ˢ
          (Finset.univ.filter fun y : Fin B => (y.val : ZMod m) = (tgt t k).2)).card
        = ∏ t : Fin s, ∏ k : Fin d,
          ((Finset.univ.filter fun x : Fin B => (x.val : ZMod m) = (tgt t k).1).card *
           (Finset.univ.filter fun y : Fin B => (y.val : ZMod m) = (tgt t k).2).card) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [Fintype.card_piFinset]
          refine Finset.prod_congr rfl fun k _ => Finset.card_product _ _
      _ ≤ ∏ _t : Fin s, ∏ _k : Fin d, ((B / m + 1) * (B / m + 1)) :=
          Finset.prod_le_prod fun t _ => Finset.prod_le_prod fun k _ =>
            Nat.mul_le_mul (card_fin_zmod_eq_le B m _) (card_fin_zmod_eq_le B m _)
      _ = (B / m + 1) ^ (2 * d * s) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul]
  have hdiv_le : ((B / m + 1 : ℕ) : ℝ) ≤ ((B : ℝ) / (m : ℝ)) * (1 + (m : ℝ) / (B : ℝ)) := by
    have h1 : ((B / m : ℕ) : ℝ) ≤ (B : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self B m
    have h2 : ((B : ℝ) / (m : ℝ)) * (1 + (m : ℝ) / (B : ℝ)) = (B : ℝ) / (m : ℝ) + 1 := by
      field_simp [hm_pos.ne', hB_pos.ne']
    push_cast; linarith
  calc ((Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
          ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
            (u t : CycloGaussMod ℓ m)).card : ℝ)
      ≤ ((B / m + 1 : ℕ) : ℝ) ^ (2 * d * s) := by exact_mod_cast hcard_nat
    _ ≤ (((B : ℝ) / (m : ℝ)) * (1 + (m : ℝ) / (B : ℝ))) ^ (2 * d * s) :=
        pow_le_pow_left₀ (by positivity) hdiv_le _
    _ = (1 + (m : ℝ) / (B : ℝ)) ^ (2 * d * s) * ((B : ℝ) / (m : ℝ)) ^ (2 * d * s) := by
        rw [mul_pow, mul_comm]
    _ ≤ 2 * ((B : ℝ) / (m : ℝ)) ^ (2 * d * s) :=
        mul_le_mul_of_nonneg_right (one_add_div_pow_le_two hB1 h5) (by positivity)

def RealHitsPred {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (Q B s m : ℕ) (T ε : ℝ) (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ω : RealSpace ((ℓ - 1) / 2) Q B s) (I : NonemptySub s) : Prop :=
  ∀ r : ℤ, (DOf hℓ_odd hℓ3 Q B s T ω : ZMod m) * (r : ZMod m) =
      Λ (CycloGaussMod.redMod ℓ m (hOf hℓ_odd hℓ3 Q B s T ω I)) →
    distInt ((r : ℝ) / (m : ℝ) +
      (∑ j : Fin ((ℓ - 1) / 2),
        a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω I) /
          (DOf hℓ_odd hℓ3 Q B s T ω : ℂ))).re) ≤ ε / 2

def RealBadPred {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (Q B s m : ℕ) (T ε : ℝ) (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ω : RealSpace ((ℓ - 1) / 2) Q B s) : Prop :=
  Nat.Coprime m (DOf hℓ_odd hℓ3 Q B s T ω) ∧
  ((Finset.univ.filter fun I : NonemptySub s =>
      RealHitsPred hℓ_odd hℓ3 Q B s m T ε Λ a ω I).card : ℝ) <
    (ε / 512) * ((2 ^ s - 1 : ℕ) : ℝ)


def BadIdealPred (ℓ m Q s : ℕ) (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ε : ℝ)
    (g : Fin s → CycloGaussMod.circleGroup ℓ m) (W : Fin s → Fin ((ℓ - 1) / 2) → ZMod Q) : Prop :=
  ((Finset.univ.filter fun I : NonemptySub s =>
    IdealHit ℓ m Q Λ a (ε / 4) (∏ t ∈ I.1, g t, fun j => ∑ t ∈ I.1, W t j)).card : ℝ) <
  (ε / 512) * ((2 ^ s - 1 : ℕ) : ℝ)

lemma badIdeal_card_lt
    {ℓ Q s m N_eff : ℕ} (hℓ3 : 3 ≤ ℓ) [NeZero Q] [NeZero m]
    (instFinG : Fintype (CycloGaussMod.circleGroup ℓ m))
    (hs1 : 1 ≤ s) (hNeff : 1 ≤ N_eff)
    {ε U : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hU : 2 ≤ U)
    (hQ_ge : 128 * ((((ℓ - 1) / 2 : ℕ) : ℝ) * U + 1) / (ε / 4) ≤ (Q : ℝ))
    (h2s_ge : 4097 * (N_eff : ℝ) * (1 / ε) ≤ ((2 ^ s - 1 : ℕ) : ℝ))
    (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ha : ∀ j, ‖a j‖ ≤ U)
    {Ω_loc : Type} [Fintype Ω_loc] [Nonempty Ω_loc] (X_loc : Ω_loc → ZMod m)
    (hdom_nat : ∀ y : ZMod m,
      (1 / 2 : ℝ) *
        (((Finset.univ.filter fun pq : Ω_loc × Ω_loc => X_loc pq.1 - X_loc pq.2 = y).card : ℝ) /
          ((Fintype.card Ω_loc : ℝ) ^ 2)) ≤
      ((Nat.card {g : CycloGaussMod.circleGroup ℓ m // Λ (g.1 : CycloGaussMod ℓ m) = y} : ℝ) /
        (Nat.card (CycloGaussMod.circleGroup ℓ m) : ℝ))) :
    ((Finset.univ.filter fun p : (Fin s → CycloGaussMod.circleGroup ℓ m) ×
        (Fin s → Fin ((ℓ - 1) / 2) → ZMod Q) =>
      BadIdealPred ℓ m Q s Λ a ε p.1 p.2).card : ℝ) <
    (1 / (4 * (N_eff : ℝ))) *
      ((Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s * (Q : ℝ) ^ (((ℓ - 1) / 2) * s)) := by
  let d := (ℓ - 1) / 2
  have hdom : ∀ y : ZMod m,
      (1 / 2 : ℝ) *
        (((Finset.univ.filter fun pq : Ω_loc × Ω_loc => X_loc pq.1 - X_loc pq.2 = y).card : ℝ) /
          ((Fintype.card Ω_loc : ℝ) ^ 2)) ≤
      ((Finset.univ.filter fun g : CycloGaussMod.circleGroup ℓ m =>
          Λ (g.1 : CycloGaussMod ℓ m) = y).card : ℝ) /
        (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) := by
    intro y
    have hy := hdom_nat y
    have hcard1 : Nat.card {g : CycloGaussMod.circleGroup ℓ m // Λ (g.1 : CycloGaussMod ℓ m) = y} =
        (Finset.univ.filter fun g : CycloGaussMod.circleGroup ℓ m =>
          Λ (g.1 : CycloGaussMod ℓ m) = y).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard2 : Nat.card (CycloGaussMod.circleGroup ℓ m) =
        Fintype.card (CycloGaussMod.circleGroup ℓ m) := Nat.card_eq_fintype_card
    rwa [hcard1, hcard2] at hy
  have hideal := ideal_hit_prob_ge ℓ m Q hℓ3 instFinG Λ hε0 hε4 (by linarith) a ha hQ_ge X_loc hdom
  let H := CycloGaussMod.circleGroup ℓ m × (Fin d → Multiplicative (ZMod Q))
  let toH : CycloGaussMod.circleGroup ℓ m × (Fin d → ZMod Q) ≃ H :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) Multiplicative.ofAdd)
  let A_H (x : H) : Prop := IdealHit ℓ m Q Λ a (ε / 4) (toH.symm x)
  have hprob_H : (ε / 256) * (Fintype.card H : ℝ) ≤ ((Finset.univ.filter A_H).card : ℝ) := by
    have hcard_H : Fintype.card H = Fintype.card (CycloGaussMod.circleGroup ℓ m × (Fin d → ZMod Q)) :=
      (Fintype.card_congr toH).symm
    have hcard_A : (Finset.univ.filter A_H).card =
        (Finset.univ.filter fun x => IdealHit ℓ m Q Λ a (ε / 4) x).card := by
      refine Finset.card_bij (fun x _ => toH.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro x₁ _ x₂ _ h; exact toH.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨toH y, by simp [A_H, hy], by simp⟩
    rw [hcard_H, hcard_A]
    exact hideal
  have hcheb := chebyshev_subset_products hs1 A_H (by positivity : 0 < ε / 256) hprob_H
  let eProd : (Fin s → H) ≃
      (Fin s → CycloGaussMod.circleGroup ℓ m) × (Fin s → Fin d → ZMod Q) :=
    { toFun := fun x => (fun t => (x t).1, fun t j => Multiplicative.toAdd ((x t).2 j))
      invFun := fun p t => (p.1 t, fun j => Multiplicative.ofAdd (p.2 t j))
      left_inv := fun x => by funext t; ext <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hprod_eq : ∀ (x : Fin s → H) (I : NonemptySub s),
      toH.symm (prodSub x I) = (∏ t ∈ I.1, (eProd x).1 t, fun j => ∑ t ∈ I.1, (eProd x).2 t j) := by
    intro x I
    have h1 : (prodSub x I).1 = ∏ t ∈ I.1, (x t).1 := Prod.fst_prod
    have h2 : ∀ j : Fin d, Multiplicative.toAdd ((prodSub x I).2 j) =
        ∑ t ∈ I.1, Multiplicative.toAdd ((x t).2 j) := by
      intro j
      unfold prodSub
      rw [Prod.snd_prod, Finset.prod_apply, toAdd_prod]
    exact Prod.ext h1 (funext h2)
  have hcard_eq :
      (Finset.univ.filter fun p : (Fin s → CycloGaussMod.circleGroup ℓ m) ×
          (Fin s → Fin d → ZMod Q) => BadIdealPred ℓ m Q s Λ a ε p.1 p.2).card =
      (Finset.univ.filter fun x : Fin s → H =>
        ((Finset.univ.filter fun I : NonemptySub s => A_H (prodSub x I)).card : ℝ) <
          ((ε / 256) / 2) * ((2 ^ s - 1 : ℕ) : ℝ)).card := by
    refine Finset.card_bij (fun p _ => eProd.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      dsimp only [BadIdealPred] at hp
      have hsub_eq : (Finset.univ.filter fun I : NonemptySub s => A_H (prodSub (eProd.symm p) I)) =
          (Finset.univ.filter fun I : NonemptySub s =>
            IdealHit ℓ m Q Λ a (ε / 4) (∏ t ∈ I.1, p.1 t, fun j => ∑ t ∈ I.1, p.2 t j)) := by
        refine Finset.filter_congr fun I _ => ?_
        dsimp only [A_H]
        rw [hprod_eq (eProd.symm p) I, Equiv.apply_symm_apply]
      rw [hsub_eq]
      have : (ε / 256) / 2 = ε / 512 := by ring
      rw [this]; exact hp
    · intro p₁ _ p₂ _ h; exact eProd.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨eProd x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [BadIdealPred]
      have hsub_eq : (Finset.univ.filter fun I : NonemptySub s =>
          IdealHit ℓ m Q Λ a (ε / 4) (∏ t ∈ I.1, (eProd x).1 t, fun j => ∑ t ∈ I.1, (eProd x).2 t j)) =
          (Finset.univ.filter fun I : NonemptySub s => A_H (prodSub x I)) := by
        refine Finset.filter_congr fun I _ => ?_
        dsimp only [A_H]
        rw [hprod_eq x I]
      rw [hsub_eq]
      have : ε / 512 = (ε / 256) / 2 := by ring
      rw [this]; exact hx
  rw [hcard_eq]
  have hcardH : (Fintype.card (Fin s → H) : ℝ) =
      (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s * (Q : ℝ) ^ (d * s) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card,
        mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hNeff_posR : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr hNeff
  have hfrac_lt : 4 / ((ε / 256) * ((2 ^ s - 1 : ℕ) : ℝ)) < 1 / (4 * (N_eff : ℝ)) := by
    have hpos_M : (0 : ℝ) < ((2 ^ s - 1 : ℕ) : ℝ) := by
      have : 0 < 4097 * (N_eff : ℝ) * (1 / ε) := by positivity
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 4096 * (N_eff : ℝ) < 4097 * (N_eff : ℝ) := by linarith
    have h2 : 4 * (4 * (N_eff : ℝ)) = (ε / 256) * (4096 * (N_eff : ℝ) * (1 / ε)) := by
      field_simp [hε0.ne']; ring
    rw [h2, one_mul]
    exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right h1 (by positivity)).trans_le h2s_ge)
      (by positivity)
  have hposH : 0 < (Fintype.card (Fin s → H) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc _ ≤ (4 / ((ε / 256) * ((2 ^ s - 1 : ℕ) : ℝ))) * (Fintype.card (Fin s → H) : ℝ) := hcheb
    _ < (1 / (4 * (N_eff : ℝ))) * (Fintype.card (Fin s → H) : ℝ) :=
        mul_lt_mul_of_pos_right hfrac_lt hposH
    _ = _ := by rw [hcardH]

lemma realBad_imp_badIdeal
    {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B s m : ℕ} [NeZero Q] [NeZero m]
    (hB1 : 1 ≤ B) (hs1 : 1 ≤ s)
    {T ε U : ℝ} (hε0 : 0 < ε) (hU : 2 ≤ U) (hT_pos : 0 < T)
    (h6dB_le : 6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) ≤ T / 2)
    (h12dB_le : 12 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) /
      (T - 6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ)) ≤
        ε / (16 * (s : ℝ) * (((ℓ - 1) / 2 : ℕ) : ℝ) * U))
    (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ha : ∀ j, ‖a j‖ ≤ U)
    (Z : Fin s → Fin ((ℓ - 1) / 2) → ZMod Q)
    (r : Fin s → Fin ((ℓ - 1) / 2) → Fin B × Fin B)
    (hbad : RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)) :
    ∃ u : Fin s → (CycloGaussMod ℓ m)ˣ,
      (∀ t, (u t : CycloGaussMod ℓ m) = CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t))) ∧
      BadIdealPred ℓ m Q s Λ a ε
        (fun t => (CycloGaussMod.unitRatioHom ℓ m).rangeRestrict (u t))
        (fun t j => (2 : ZMod Q) * Z t j) := by
  let d := (ℓ - 1) / 2
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨hcop, hfew⟩ := hbad
  have hbp := fun t => bOf_props hℓ_odd hℓ3 hB1 hT_pos h6dB_le h12dB_le (Z t) (r t)
  have hpos_t : ∀ t : Fin s, 0 < normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T (Z, r) t) := fun t => (hbp t).2.2.2.1
  have hne_t : ∀ (t : Fin s) (j : Fin d), emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T (Z, r) t) ≠ 0 :=
    fun t j => (hbp t).1 j
  have hD_pos : 1 ≤ DOf hℓ_odd hℓ3 Q B s T (Z, r) := by
    have : 0 < DOf hℓ_odd hℓ3 Q B s T (Z, r) :=
      Finset.prod_pos fun t _ => Int.natAbs_pos.mpr (hpos_t t).ne'
    omega
  have hunit_each : ∀ t : Fin s, IsUnit (CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t))) := by
    intro t
    rw [isUnit_redMod_iff_coprime hℓ3 m]
    have hdvd : (normZ hℓ3 (bOf hℓ_odd hℓ3 Q B T (Z t) (r t))).natAbs ∣ DOf hℓ_odd hℓ3 Q B s T (Z, r) :=
      Finset.dvd_prod_of_mem
        (fun i : Fin s => (normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T (Z, r) i)).natAbs) (Finset.mem_univ t)
    exact hcop.coprime_dvd_right hdvd
  let u : Fin s → (CycloGaussMod ℓ m)ˣ := fun t => (hunit_each t).unit
  have hu : ∀ t, (u t : CycloGaussMod ℓ m) =
      CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) :=
    fun t => (hunit_each t).unit_spec
  refine ⟨u, hu, ?_⟩
  have hsub : (Finset.univ.filter fun I : NonemptySub s =>
      IdealHit ℓ m Q Λ a (ε / 4)
        (∏ t ∈ I.1, (CycloGaussMod.unitRatioHom ℓ m).rangeRestrict (u t),
          fun j => ∑ t ∈ I.1, (2 : ZMod Q) * Z t j)) ⊆
      (Finset.univ.filter fun I : NonemptySub s => RealHitsPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r) I) := by
    intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    intro r_int hr_eq
    let gI : CycloGaussMod.circleGroup ℓ m :=
      ∏ t ∈ I.1, (CycloGaussMod.unitRatioHom ℓ m).rangeRestrict (u t)
    have hgI_val : (gI.1 : (CycloGaussMod ℓ m)ˣ) = ∏ t ∈ I.1, CycloGaussMod.unitRatioHom ℓ m (u t) :=
      map_prod (Subgroup.subtype _) _ _
    have hredI := red_hOf hℓ_odd hℓ3 (Z, r) hpos_t I u hu
    have hΛ_eq : Λ (CycloGaussMod.redMod ℓ m (hOf hℓ_odd hℓ3 Q B s T (Z, r) I)) =
        (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ZMod m) * Λ (gI.1 : CycloGaussMod ℓ m) := by
      rw [hredI, ← hgI_val]
      have hnsmul : (DOf hℓ_odd hℓ3 Q B s T (Z, r) : CycloGaussMod ℓ m) * (gI.1 : CycloGaussMod ℓ m) =
          (DOf hℓ_odd hℓ3 Q B s T (Z, r)) • (gI.1 : CycloGaussMod ℓ m) := by
        rw [nsmul_eq_mul]
      rw [hnsmul, map_nsmul, nsmul_eq_mul]
    rw [hΛ_eq] at hr_eq
    have hD_unit : IsUnit (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ZMod m) :=
      (ZMod.isUnit_iff_coprime (DOf hℓ_odd hℓ3 Q B s T (Z, r)) m).mpr hcop.symm
    have hr_zmod : (r_int : ZMod m) = Λ (gI.1 : CycloGaussMod ℓ m) :=
      hD_unit.mul_left_cancel hr_eq
    have hdvd_m : (m : ℤ) ∣ (r_int - ((Λ (gI.1 : CycloGaussMod ℓ m)).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          hr_zmod, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k_int, hk_int⟩ := hdvd_m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    have hr_diff : (r_int : ℝ) / (m : ℝ) =
        ((Λ (gI.1 : CycloGaussMod ℓ m)).val : ℝ) / (m : ℝ) + (k_int : ℝ) := by
      have hkR : (r_int : ℝ) - ((Λ (gI.1 : CycloGaussMod ℓ m)).val : ℝ) = (m : ℝ) * (k_int : ℝ) := by
        exact_mod_cast hk_int
      field_simp [hm_pos.ne']; linarith
    have hD_ne : (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have htel : |(∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T (Z, r) I) /
          (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ℂ))).re -
        (∑ j : Fin d, a j * phaseC Q (∑ t ∈ I.1, (2 : ZMod Q) * Z t j)).re| ≤ ε / 16 := by
      have hsub_re : (∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T (Z, r) I) /
            (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ℂ))).re -
          (∑ j : Fin d, a j * phaseC Q (∑ t ∈ I.1, (2 : ZMod Q) * Z t j)).re =
          (∑ j : Fin d, a j * (∏ t ∈ I.1,
            (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) /
              starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)))) -
            ∏ t ∈ I.1, phaseC Q ((2 : ZMod Q) * Z t j))).re := by
        rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [emb_hOf hℓ_odd hℓ3 (Z, r) hpos_t hne_t I j, mul_div_cancel_left₀ _ hD_ne,
            phaseC_sum, ← mul_sub]
        rfl
      rw [hsub_re]
      calc |(∑ j : Fin d, a j * (∏ t ∈ I.1,
              (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) /
                starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)))) -
              ∏ t ∈ I.1, phaseC Q ((2 : ZMod Q) * Z t j))).re|
          ≤ ‖∑ j : Fin d, a j * (∏ t ∈ I.1,
              (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) /
                starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)))) -
              ∏ t ∈ I.1, phaseC Q ((2 : ZMod Q) * Z t j))‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ j : Fin d, ‖a j‖ * ‖∏ t ∈ I.1,
              (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) /
                starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)))) -
              ∏ t ∈ I.1, phaseC Q ((2 : ZMod Q) * Z t j)‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ ≤ ∑ _j : Fin d, U * ((s : ℝ) * (ε / (16 * (s : ℝ) * (d : ℝ) * U))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have htel_j := norm_prod_sub_prod_le I.1
              (fun t => emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) /
                starRingEnd ℂ (emb hℓ_odd hℓ3 j (bOf hℓ_odd hℓ3 Q B T (Z t) (r t))))
              (fun t => phaseC Q ((2 : ZMod Q) * Z t j))
              (by positivity)
              (fun t _ => by
                rw [norm_div, RCLike.norm_conj,
                    div_self (norm_ne_zero_iff.mpr ((hbp t).1 j))])
              (fun t _ => norm_phaseC Q _)
              (fun t _ => (hbp t).2.2.1 j)
            have hcard_le : (I.1.card : ℝ) ≤ (s : ℝ) := by
              have := Finset.card_le_univ I.1
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            exact mul_le_mul (ha j)
              (htel_j.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
              (norm_nonneg _) (by linarith)
        _ = ε / 16 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [(show (s : ℝ) ≠ 0 by positivity), (show (d : ℝ) ≠ 0 by positivity),
              (show U ≠ 0 by linarith)]
    have hI_dist : distInt (((Λ (gI.1 : CycloGaussMod ℓ m)).val : ℝ) / (m : ℝ) +
        (∑ j : Fin d, a j * phaseC Q (∑ t ∈ I.1, (2 : ZMod Q) * Z t j)).re) ≤ ε / 4 := hI
    have hrew : (r_int : ℝ) / (m : ℝ) +
        (∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T (Z, r) I) /
          (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ℂ))).re =
        (((Λ (gI.1 : CycloGaussMod ℓ m)).val : ℝ) / (m : ℝ) +
        (∑ j : Fin d, a j * phaseC Q (∑ t ∈ I.1, (2 : ZMod Q) * Z t j)).re) +
        ((∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T (Z, r) I) /
          (DOf hℓ_odd hℓ3 Q B s T (Z, r) : ℂ))).re -
          (∑ j : Fin d, a j * phaseC Q (∑ t ∈ I.1, (2 : ZMod Q) * Z t j)).re) + (k_int : ℝ) := by
      rw [hr_diff]; ring
    rw [hrew, distInt_add_int]
    exact (distInt_add_le_of_abs _ _).trans (by linarith [hI_dist, htel])
  have hcard_le : ((Finset.univ.filter fun I : NonemptySub s =>
      IdealHit ℓ m Q Λ a (ε / 4)
        (∏ t ∈ I.1, (CycloGaussMod.unitRatioHom ℓ m).rangeRestrict (u t),
          fun j => ∑ t ∈ I.1, (2 : ZMod Q) * Z t j)).card : ℝ) ≤
      ((Finset.univ.filter fun I : NonemptySub s =>
        RealHitsPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r) I).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard_le.trans_lt hfew

lemma bad_single_test_lt
    {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {Q B s m N_eff : ℕ} [NeZero Q] [NeZero m]
    (hQ_odd : Odd Q) (hB1 : 1 ≤ B) (hs1 : 1 ≤ s) (hNeff : 1 ≤ N_eff)
    {T ε U : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hU : 2 ≤ U) (hT_pos : 0 < T)
    (hQ_ge : 128 * ((((ℓ - 1) / 2 : ℕ) : ℝ) * U + 1) / (ε / 4) ≤ (Q : ℝ))
    (h2s_ge : 4097 * (N_eff : ℝ) * (1 / ε) ≤ ((2 ^ s - 1 : ℕ) : ℝ))
    (h5 : 5 * (2 * ((ℓ - 1) / 2) * s) * m ≤ B)
    (h6dB_le : 6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) ≤ T / 2)
    (h12dB_le : 12 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ) /
      (T - 6 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (B : ℝ)) ≤
        ε / (16 * (s : ℝ) * (((ℓ - 1) / 2 : ℕ) : ℝ) * U))
    (Λ : CycloGaussMod ℓ m →+ ZMod m)
    (a : Fin ((ℓ - 1) / 2) → ℂ) (ha : ∀ j, ‖a j‖ ≤ U)
    {Ω_loc : Type} [Fintype Ω_loc] [Nonempty Ω_loc] (X_loc : Ω_loc → ZMod m)
    (hdom_nat : ∀ y : ZMod m,
      (1 / 2 : ℝ) *
        (((Finset.univ.filter fun pq : Ω_loc × Ω_loc => X_loc pq.1 - X_loc pq.2 = y).card : ℝ) /
          ((Fintype.card Ω_loc : ℝ) ^ 2)) ≤
      ((Nat.card {g : CycloGaussMod.circleGroup ℓ m // Λ (g.1 : CycloGaussMod ℓ m) = y} : ℝ) /
        (Nat.card (CycloGaussMod.circleGroup ℓ m) : ℝ))) :
    ((Finset.univ.filter (RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a)).card : ℝ) <
      (1 / (2 * (N_eff : ℝ))) * (Fintype.card (RealSpace ((ℓ - 1) / 2) Q B s) : ℝ) := by
  let d := (ℓ - 1) / 2
  have : Finite (CycloGaussMod ℓ m) := CycloGaussMod.finite_cycloGaussMod ℓ m hℓ3
  cases nonempty_fintype (CycloGaussMod.circleGroup ℓ m) with | intro instFinG =>
  cases nonempty_fintype (CycloGaussMod ℓ m)ˣ with | intro instFinU =>
  cases nonempty_fintype (CycloGaussMod ℓ m) with | intro instFinCG =>
  have hBadIdeal_le := badIdeal_card_lt hℓ3 instFinG hs1 hNeff hε0 hε4 hU hQ_ge h2s_ge Λ a ha X_loc hdom_nat
  have hU_le_m : (Fintype.card (CycloGaussMod ℓ m)ˣ : ℝ) ≤ (m : ℝ) ^ (2 * d) := by
    have h1 : Fintype.card (CycloGaussMod ℓ m)ˣ ≤ Fintype.card (CycloGaussMod ℓ m) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    have h2 : Fintype.card (CycloGaussMod ℓ m) = m ^ (2 * d) := by
      rw [← Nat.card_eq_fintype_card, CycloGaussMod.natCard_cycloGaussMod ℓ m hℓ3]
    exact_mod_cast h1.trans_eq h2
  have hGs_pos : (0 : ℝ) < (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) s
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hZ_to_G : ∀ Z : Fin s → Fin d → ZMod Q,
      ((Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
          RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)).card : ℝ) ≤
      2 * (B : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s *
        ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
          BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ) := by
    intro Z
    let BadU := Finset.univ.filter fun u : Fin s → (CycloGaussMod ℓ m)ˣ =>
      BadIdealPred ℓ m Q s Λ a ε
        (fun t => (CycloGaussMod.unitRatioHom ℓ m).rangeRestrict (u t))
        (fun t j => (2 : ZMod Q) * Z t j)
    have hsub_r : (Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
        RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)) ⊆
        BadU.biUnion (fun u => Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
          ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
            (u t : CycloGaussMod ℓ m)) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨u, hu, hbadu⟩ :=
        realBad_imp_badIdeal hℓ_odd hℓ3 hB1 hs1 hε0 hU hT_pos h6dB_le h12dB_le Λ a ha Z r hr.2
      rw [Finset.mem_biUnion]
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => (hu t).symm⟩⟩
    have hZ_sum : ((Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
          RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)).card : ℝ) ≤
        2 * ((B : ℝ) / (m : ℝ)) ^ (2 * d * s) * (BadU.card : ℝ) := by
      calc _ ≤ ((BadU.biUnion (fun u => Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
              ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
                (u t : CycloGaussMod ℓ m))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_r
        _ ≤ ∑ u ∈ BadU, ((Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
              ∀ t, CycloGaussMod.redMod ℓ m (bOf hℓ_odd hℓ3 Q B T (Z t) (r t)) =
                (u t : CycloGaussMod ℓ m)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ BadU, 2 * ((B : ℝ) / (m : ℝ)) ^ (2 * d * s) :=
            Finset.sum_le_sum fun u _ => fiber_r_card_le hℓ_odd hℓ3 hB1 h5 Z u
        _ = 2 * ((B : ℝ) / (m : ℝ)) ^ (2 * d * s) * (BadU.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hpre := @card_preimage_monoidHom_fun
      (CycloGaussMod ℓ m)ˣ (CycloGaussMod.circleGroup ℓ m) _ _ instFinU instFinG
      (CycloGaussMod.unitRatioHom ℓ m).rangeRestrict
      (MonoidHom.rangeRestrict_surjective _) s
      (fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
        BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)) _
    have hpreR : (BadU.card : ℝ) * (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s =
        (Fintype.card (CycloGaussMod ℓ m)ˣ : ℝ) ^ s *
          ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
            BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hpre
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at h
      exact h
    have hU_rat : (Fintype.card (CycloGaussMod ℓ m)ˣ : ℝ) ^ s ≤ (m : ℝ) ^ (2 * d * s) := by
      calc (Fintype.card (CycloGaussMod ℓ m)ˣ : ℝ) ^ s
          ≤ ((m : ℝ) ^ (2 * d)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_m s
        _ = (m : ℝ) ^ (2 * d * s) := (pow_mul _ _ _).symm
    have hBadU_le : (BadU.card : ℝ) ≤
        ((m : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s) *
          ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
            BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hGs_pos, hpreR]
      exact mul_le_mul_of_nonneg_right hU_rat (Nat.cast_nonneg _)
    calc _ ≤ 2 * ((B : ℝ) / (m : ℝ)) ^ (2 * d * s) *
            (((m : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s) *
              ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
                BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ)) :=
          hZ_sum.trans (mul_le_mul_of_nonneg_left hBadU_le (by positivity))
      _ = 2 * (B : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s *
            ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
              BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ) := by
          rw [div_pow]
          field_simp [(pow_ne_zero (2 * d * s) hm_pos.ne'), hGs_pos.ne']
  have hbij_Z : Function.Bijective (fun Z : Fin s → Fin d → ZMod Q => fun t j => (2 : ZMod Q) * Z t j) := by
    have h2 := mul_two_bijective_zmod Q hQ_odd
    refine ⟨fun Z₁ Z₂ h => funext fun t => funext fun j => h2.1 (congrFun (congrFun h t) j),
      fun W => ⟨fun t j => (h2.2 (W t j)).choose, funext fun t => funext fun j => (h2.2 (W t j)).choose_spec⟩⟩
  have hsum_Z_eq :
      ∑ Z : Fin s → Fin d → ZMod Q,
        ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
          BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ) =
      ((Finset.univ.filter fun p : (Fin s → CycloGaussMod.circleGroup ℓ m) ×
          (Fin s → Fin d → ZMod Q) => BadIdealPred ℓ m Q s Λ a ε p.1 p.2).card : ℝ) := by
    let eZ := Equiv.ofBijective _ hbij_Z
    have h1 : ∑ Z : Fin s → Fin d → ZMod Q,
        (Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
          BadIdealPred ℓ m Q s Λ a ε g (eZ Z)).card =
        ∑ W : Fin s → Fin d → ZMod Q,
        (Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
          BadIdealPred ℓ m Q s Λ a ε g W).card :=
      Fintype.sum_equiv eZ _ _ (fun _ => rfl)
    have h2 : ∑ W : Fin s → Fin d → ZMod Q,
        (Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
          BadIdealPred ℓ m Q s Λ a ε g W).card =
        (Finset.univ.filter fun p : (Fin s → CycloGaussMod.circleGroup ℓ m) ×
          (Fin s → Fin d → ZMod Q) => BadIdealPred ℓ m Q s Λ a ε p.1 p.2).card := by
      simp_rw [Finset.card_filter]
      exact (Fintype.sum_prod_type_right
        (fun p : (Fin s → CycloGaussMod.circleGroup ℓ m) × (Fin s → Fin d → ZMod Q) =>
          if BadIdealPred ℓ m Q s Λ a ε p.1 p.2 then (1 : ℕ) else 0)).symm
    exact_mod_cast h1.trans h2
  have hcard_split :
      ((Finset.univ.filter (RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a)).card : ℝ) =
      ∑ Z : Fin s → Fin d → ZMod Q,
        ((Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
          RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)).card : ℝ) := by
    have hnat : (Finset.univ.filter (RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a)).card =
        ∑ Z : Fin s → Fin d → ZMod Q,
          (Finset.univ.filter fun r : Fin s → Fin d → Fin B × Fin B =>
            RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)).card := by
      simp_rw [Finset.card_filter]
      exact Fintype.sum_prod_type
        (fun ω : RealSpace d Q B s => if RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a ω then (1 : ℕ) else 0)
    exact_mod_cast hnat
  have hcard_Ωreal : (Fintype.card (RealSpace d Q B s) : ℝ) = (Q : ℝ) ^ (d * s) * (B : ℝ) ^ (2 * d * s) := by
    dsimp [RealSpace]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ZMod.card, Fintype.card_prod, Fintype.card_fin,
        ← sq, ← pow_mul, ← pow_mul, ← pow_mul]
    push_cast; ring
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNeff_posR : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr hNeff
  rw [hcard_split, hcard_Ωreal]
  calc ∑ Z : Fin s → Fin d → ZMod Q,
          ((Finset.univ.filter fun r => RealBadPred hℓ_odd hℓ3 Q B s m T ε Λ a (Z, r)).card : ℝ)
      ≤ ∑ Z : Fin s → Fin d → ZMod Q,
          (2 * (B : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s *
            ((Finset.univ.filter fun g : Fin s → CycloGaussMod.circleGroup ℓ m =>
              BadIdealPred ℓ m Q s Λ a ε g (fun t j => (2 : ZMod Q) * Z t j)).card : ℝ)) :=
        Finset.sum_le_sum fun Z _ => hZ_to_G Z
    _ = 2 * (B : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s *
          ((Finset.univ.filter fun p : (Fin s → CycloGaussMod.circleGroup ℓ m) ×
            (Fin s → Fin d → ZMod Q) => BadIdealPred ℓ m Q s Λ a ε p.1 p.2).card : ℝ) := by
        rw [← Finset.mul_sum, hsum_Z_eq]
    _ < 2 * (B : ℝ) ^ (2 * d * s) / (Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s *
          ((1 / (4 * (N_eff : ℝ))) *
            ((Fintype.card (CycloGaussMod.circleGroup ℓ m) : ℝ) ^ s * (Q : ℝ) ^ (d * s))) :=
        mul_lt_mul_of_pos_left hBadIdeal_le (by positivity)
    _ = (1 / (2 * (N_eff : ℝ))) * ((Q : ℝ) ^ (d * s) * (B : ℝ) ^ (2 * d * s)) := by
        field_simp [hGs_pos.ne', hNeff_posR.ne']
        ring

/-! ## Part 4: Quantitative Log-Bound Helpers (Fast Pure `ℕ`/`ℝ` Lemmas) -/

lemma log_Neff_bound {d m₀ K_net N N_eff : ℕ} {ε U L_all : ℝ}
    (hd1 : 1 ≤ d) (hm₀2 : 2 ≤ m₀) (hε0 : 0 < ε) (hinvε : 4 ≤ 1 / ε) (hU2 : 2 ≤ U)
    (hL14 : 14 ≤ L_all)
    (hd_le : (d : ℝ) ≤ L_all) (hlm : Real.log (m₀ : ℝ) ≤ L_all)
    (hlU : Real.log U ≤ L_all) (hlε : Real.log (1 / ε) ≤ L_all)
    (hNeff_eq : N_eff = max N 1)
    (hN_bound : N ≤ m₀ ^ (2 * d + 1) * (2 * K_net + 1) ^ (2 * d))
    (hK_eq : K_net = Nat.ceil (U / (ε / (8 * (d : ℝ)))) + 1) :
    Real.log (N_eff : ℝ) ≤ 25 * L_all ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm₀_nn : 0 ≤ Real.log (m₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₀))
  have hUstep : U / (ε / (8 * (d : ℝ))) = 8 * (d : ℝ) * U * (1 / ε) := by
    field_simp [hε0.ne', hd_pos.ne']
  have hge : (64 : ℝ) ≤ 8 * (d : ℝ) * U * (1 / ε) := by
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hdu : (2 : ℝ) ≤ (d : ℝ) * U := by nlinarith
    have hduε : (8 : ℝ) ≤ (d : ℝ) * U * (1 / ε) := by nlinarith
    linarith
  have hK_le : (2 * K_net + 1 : ℝ) ≤ 24 * (d : ℝ) * U * (1 / ε) := by
    have hceil : (K_net : ℝ) ≤ 8 * (d : ℝ) * U * (1 / ε) + 2 := by
      rw [hK_eq, hUstep]
      have := Nat.ceil_lt_add_one (show 0 ≤ 8 * (d : ℝ) * U * (1 / ε) by positivity)
      push_cast; linarith
    linarith
  have hNeff_le : (N_eff : ℝ) ≤ (m₀ : ℝ) ^ (2 * d + 1) * (24 * (d : ℝ) * U * (1 / ε)) ^ (2 * d) := by
    have h1 : (N : ℝ) ≤ (m₀ : ℝ) ^ (2 * d + 1) * (2 * K_net + 1 : ℝ) ^ (2 * d) := by
      exact_mod_cast hN_bound
    have h2 : (m₀ : ℝ) ^ (2 * d + 1) * (2 * K_net + 1 : ℝ) ^ (2 * d) ≤
        (m₀ : ℝ) ^ (2 * d + 1) * (24 * (d : ℝ) * U * (1 / ε)) ^ (2 * d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK_le _) (by positivity)
    have h1_le : (1 : ℝ) ≤ (m₀ : ℝ) ^ (2 * d + 1) * (24 * (d : ℝ) * U * (1 / ε)) ^ (2 * d) := by
      have hm1 : (1 : ℝ) ≤ (m₀ : ℝ) ^ (2 * d + 1) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m₀))
      have hK1 : (1 : ℝ) ≤ (24 * (d : ℝ) * U * (1 / ε)) ^ (2 * d) :=
        one_le_pow₀ (by linarith)
      nlinarith
    rw [hNeff_eq]; push_cast
    exact max_le (h1.trans h2) h1_le
  have hNeff_pos : (0 : ℝ) < (N_eff : ℝ) := by
    have : 1 ≤ N_eff := by rw [hNeff_eq]; exact le_max_right _ _
    exact Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log hNeff_pos hNeff_le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog24 : Real.log 24 ≤ 4 := by
    have h3 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2.5 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
    rw [← Real.exp_nat_mul] at h4
    have h5 : (24 : ℝ) ≤ Real.exp 4 := by norm_num at h4 ⊢; linarith
    exact (Real.log_le_log (by norm_num) h5).trans (by rw [Real.log_exp])
  have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
  have h2d1 : ((2 * d + 1 : ℕ) : ℝ) ≤ 3 * L_all := by push_cast; linarith
  have h2d : ((2 * d : ℕ) : ℝ) ≤ 2 * L_all := by push_cast; linarith
  have h1 : ((2 * d + 1 : ℕ) : ℝ) * Real.log (m₀ : ℝ) ≤ (3 * L_all) * L_all :=
    mul_le_mul h2d1 hlm hlogm₀_nn (by linarith)
  have h2 : ((2 * d : ℕ) : ℝ) * (Real.log 24 + Real.log (d : ℝ) + Real.log U + Real.log (1 / ε)) ≤
      (2 * L_all) * (4 + L_all + L_all + L_all) := by
    refine mul_le_mul h2d (by linarith) ?_ (by linarith)
    have : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    have : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
    linarith
  nlinarith

lemma s_bound_aux {N_eff s : ℕ} {ε L_all : ℝ}
    (hNeff1 : 1 ≤ N_eff) (hε0 : 0 < ε) (hinvε : 4 ≤ 1 / ε) (hL14 : 14 ≤ L_all)
    (hlε : Real.log (1 / ε) ≤ L_all) (hlogN : Real.log (N_eff : ℝ) ≤ 25 * L_all ^ 2)
    (hs_eq : s = Nat.clog 2 (4097 * N_eff * (Nat.ceil (1 / ε) + 1) + 2) + 1) :
    (s : ℝ) ≤ 100 * L_all ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let X := 4097 * N_eff * (Nat.ceil (1 / ε) + 1) + 2
  have hclog_le : (Nat.clog 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 + 1 := by
    by_cases hc0 : Nat.clog 2 X = 0
    · rw [hc0, Nat.cast_zero]
      have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      positivity
    · have hlt : 2 ^ (Nat.clog 2 X - 1) < X := by
        by_contra h
        push Not at h
        have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h
        omega
      have hltR : (2 : ℝ) ^ (Nat.clog 2 X - 1) < (X : ℝ) := by exact_mod_cast hlt
      have hlog := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow] at hlog
      have h1 : ((Nat.clog 2 X - 1 : ℕ) : ℝ) < Real.log (X : ℝ) / Real.log 2 := by
        rwa [lt_div_iff₀ hlog2_pos]
      have h2 : ((Nat.clog 2 X - 1 : ℕ) : ℝ) = (Nat.clog 2 X : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
  have hX_le : (X : ℝ) ≤ 16388 * (N_eff : ℝ) * (1 / ε) := by
    have hceil : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ 2 * (1 / ε) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 1 / ε by positivity)
      linarith
    have hNeff1R : (1 : ℝ) ≤ (N_eff : ℝ) := by exact_mod_cast hNeff1
    dsimp [X]; push_cast; nlinarith
  have hNeff_pos : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX : Real.log (X : ℝ) ≤ Real.log 16388 + Real.log (N_eff : ℝ) + Real.log (1 / ε) := by
    have h1 := Real.log_le_log (by positivity) hX_le
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hNeff_pos.ne'] at h1
    exact h1
  have hlog16 : Real.log 16388 ≤ 10 := by
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h3 10
    rw [← Real.exp_nat_mul] at h4
    have h5 : (16388 : ℝ) ≤ Real.exp 10 := by norm_num at h4 ⊢; linarith
    exact (Real.log_le_log (by norm_num) h5).trans (by rw [Real.log_exp])
  have hdiv2 : Real.log (X : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    have hnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    nlinarith
  have hs_cast : (s : ℝ) = (Nat.clog 2 X : ℝ) + 1 := by rw [hs_eq]; push_cast; rfl
  nlinarith

lemma log_D_bound_aux {d m₀ s B D : ℕ} {ε U T L_all : ℝ}
    (hd1 : 1 ≤ d) (hm₀2 : 2 ≤ m₀) (hs1 : 1 ≤ s) (hB1 : 1 ≤ B) (hD1 : 1 ≤ D)
    (hε0 : 0 < ε) (hinvε : 4 ≤ 1 / ε) (hU2 : 2 ≤ U) (hL14 : 14 ≤ L_all)
    (hd_le : (d : ℝ) ≤ L_all) (hlm : Real.log (m₀ : ℝ) ≤ L_all)
    (hlU : Real.log U ≤ L_all) (hlε : Real.log (1 / ε) ≤ L_all)
    (hs_le : (s : ℝ) ≤ 100 * L_all ^ 2)
    (hB_eq : B = 10 * s * d * m₀ + 1)
    (hT_eq : T = (10000 / ε) * (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ))
    (hD_le : (D : ℝ) ≤ (2 * T) ^ (2 * d * s)) :
    Real.log (D : ℝ) ≤ L_all ^ 30 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log hD_pos hD_le
  rw [Real.log_pow] at hlog
  have hlogB : Real.log (B : ℝ) ≤ 105 * L_all ^ 2 := by
    have hB_le : (B : ℝ) ≤ 11 * (s : ℝ) * (d : ℝ) * (m₀ : ℝ) := by
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hm1R : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀2
      have hsd : (1 : ℝ) ≤ (s : ℝ) * (d : ℝ) := by nlinarith
      have hsdm : (2 : ℝ) ≤ (s : ℝ) * (d : ℝ) * (m₀ : ℝ) := by nlinarith
      rw [hB_eq]; push_cast; linarith
    have h1 := Real.log_le_log hB_pos hB_le
    rw [Real.log_mul (by positivity) hm_pos.ne',
        Real.log_mul (by positivity) hd_pos.ne',
        Real.log_mul (by norm_num) hs_pos.ne'] at h1
    have hlog11 : Real.log 11 ≤ 11 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlogs : Real.log (s : ℝ) ≤ (s : ℝ) := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
    nlinarith
  have hlog2T : Real.log (2 * T) ≤ 250 * L_all ^ 2 := by
    have h2T : 2 * T = 20000 * (1 / ε) * (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ) := by
      rw [hT_eq]; ring
    rw [h2T,
        Real.log_mul (by positivity) hB_pos.ne',
        Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hs_pos.ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
    have hlog20k : Real.log 20000 ≤ 11 := by
      have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (2.7 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h3 11
      rw [← Real.exp_nat_mul] at h4
      have h5 : (20000 : ℝ) ≤ Real.exp 11 := by norm_num at h4 ⊢; linarith
      exact (Real.log_le_log (by norm_num) h5).trans (by rw [Real.log_exp])
    have hlogs : Real.log (s : ℝ) ≤ (s : ℝ) := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
    push_cast; nlinarith
  have h2ds_le : ((2 * d * s : ℕ) : ℝ) ≤ 200 * L_all ^ 3 := by
    push_cast
    have h1 : 2 * (d : ℝ) * (s : ℝ) ≤ 2 * L_all * (100 * L_all ^ 2) :=
      mul_le_mul (by linarith) hs_le (by positivity) (by linarith)
    linarith
  have hlog2T_nn : 0 ≤ Real.log (2 * T) := by
    apply Real.log_nonneg
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hsd : (1 : ℝ) ≤ (s : ℝ) * (d : ℝ) ^ 2 := by nlinarith
    have hUB : (2 : ℝ) ≤ U * (B : ℝ) := by nlinarith
    have hsdUB : (2 : ℝ) ≤ (s : ℝ) * (d : ℝ) ^ 2 * (U * (B : ℝ)) := by nlinarith
    rw [hT_eq]
    have hrew : 2 * ((10000 / ε) * (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ)) =
        20000 * (1 / ε) * ((s : ℝ) * (d : ℝ) ^ 2 * (U * (B : ℝ))) := by ring
    rw [hrew]; nlinarith
  have hlogD_poly : Real.log (D : ℝ) ≤ 50000 * L_all ^ 5 := by
    calc Real.log (D : ℝ)
        ≤ ((2 * d * s : ℕ) : ℝ) * Real.log (2 * T) := hlog
      _ ≤ (200 * L_all ^ 3) * (250 * L_all ^ 2) :=
          mul_le_mul h2ds_le hlog2T hlog2T_nn (by positivity)
      _ = 50000 * L_all ^ 5 := by ring
  have h50k : (50000 : ℝ) ≤ L_all ^ 25 := by
    have h1 : (2 : ℝ) ^ 25 ≤ L_all ^ 25 := pow_le_pow_left₀ (by norm_num) (by linarith) 25
    norm_num at h1; linarith
  calc Real.log (D : ℝ) ≤ 50000 * L_all ^ 5 := hlogD_poly
    _ ≤ L_all ^ 25 * L_all ^ 5 := mul_le_mul_of_nonneg_right h50k (by positivity)
    _ = L_all ^ 30 := by rw [← pow_add]

lemma card_S_bound_aux {S_card T_card N N_eff : ℕ} {ε L_all : ℝ}
    (hNeff1 : 1 ≤ N_eff) (hN_le : N ≤ N_eff) (hT_le : T_card ≤ N)
    (hε0 : 0 < ε) (hinvε : 4 ≤ 1 / ε) (hL14 : 14 ≤ L_all)
    (hlogN : Real.log (N_eff : ℝ) ≤ 25 * L_all ^ 2)
    (hS_le : S_card ≤ Nat.ceil ((Real.log ((T_card : ℝ) + 1) + 1) / (ε / 512))) :
    (S_card : ℝ) ≤ (1 / ε) * L_all ^ 25 := by
  have h2 : (S_card : ℝ) ≤ (Nat.ceil ((Real.log ((T_card : ℝ) + 1) + 1) / (ε / 512)) : ℝ) :=
    by exact_mod_cast hS_le
  have h3 : (T_card : ℝ) + 1 ≤ 2 * (N_eff : ℝ) := by
    have hle : (T_card : ℝ) ≤ (N_eff : ℝ) := by exact_mod_cast hT_le.trans hN_le
    have h1 : (1 : ℝ) ≤ (N_eff : ℝ) := by exact_mod_cast hNeff1
    linarith
  have hNeff_pos : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogT : Real.log ((T_card : ℝ) + 1) ≤ 1 + 25 * L_all ^ 2 := by
    have h := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by norm_num) hNeff_pos.ne'] at h
    have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hceil_lt := Nat.ceil_lt_add_one
    (show 0 ≤ (Real.log ((T_card : ℝ) + 1) + 1) / (ε / 512) by
      have : 0 ≤ Real.log ((T_card : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T_card])
      positivity)
  have hS_poly : (S_card : ℝ) ≤ (1 / ε) * (20000 * L_all ^ 2) := by
    have hrew : (Real.log ((T_card : ℝ) + 1) + 1) / (ε / 512) =
        (1 / ε) * (512 * (Real.log ((T_card : ℝ) + 1) + 1)) := by
      field_simp [hε0.ne']
    rw [hrew] at hceil_lt h2
    have h1 : (1 : ℝ) ≤ 1 / ε := by linarith
    have h4 : 512 * (Real.log ((T_card : ℝ) + 1) + 1) + 1 ≤ 20000 * L_all ^ 2 := by nlinarith
    have h5 : (1 / ε) * (512 * (Real.log ((T_card : ℝ) + 1) + 1)) + 1 ≤
        (1 / ε) * (512 * (Real.log ((T_card : ℝ) + 1) + 1) + 1) := by nlinarith
    have h6 : (1 / ε) * (512 * (Real.log ((T_card : ℝ) + 1) + 1) + 1) ≤
        (1 / ε) * (20000 * L_all ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have h20k : (20000 : ℝ) ≤ L_all ^ 23 := by
    have h1 : (2 : ℝ) ^ 23 ≤ L_all ^ 23 := pow_le_pow_left₀ (by norm_num) (by linarith) 23
    norm_num at h1; linarith
  calc (S_card : ℝ) ≤ (1 / ε) * (20000 * L_all ^ 2) := hS_poly
    _ ≤ (1 / ε) * (L_all ^ 23 * L_all ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h20k (by positivity)) (by positivity)
    _ = (1 / ε) * L_all ^ 25 := by rw [← pow_add]

lemma two_pow_s_ge_aux {N_eff s : ℕ} {ε : ℝ}
    (hNeff : 1 ≤ N_eff) (_hε0 : 0 < ε)
    (hs_eq : s = Nat.clog 2 (4097 * N_eff * (Nat.ceil (1 / ε) + 1) + 2) + 1) :
    1 ≤ s ∧ 4097 * (N_eff : ℝ) * (1 / ε) ≤ ((2 ^ s - 1 : ℕ) : ℝ) := by
  have hs1 : 1 ≤ s := by rw [hs_eq]; omega
  refine ⟨hs1, ?_⟩
  have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (4097 * N_eff * (Nat.ceil (1 / ε) + 1) + 2)
  have hs_pow : 4097 * N_eff * (Nat.ceil (1 / ε) + 1) + 2 ≤ 2 ^ s := by
    rw [hs_eq]
    exact hclog.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have hsub : 4097 * N_eff * (Nat.ceil (1 / ε) + 1) ≤ 2 ^ s - 1 := by omega
  have h1 : 4097 * (N_eff : ℝ) * ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ ((2 ^ s - 1 : ℕ) : ℝ) := by
    have h0 : ((4097 * N_eff * (Nat.ceil (1 / ε) + 1) : ℕ) : ℝ) ≤ ((2 ^ s - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsub
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h0
    exact h0
  have h2 : 1 / ε ≤ ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hNeff_pos : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr hNeff
  calc 4097 * (N_eff : ℝ) * (1 / ε)
      ≤ 4097 * (N_eff : ℝ) * ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ ((2 ^ s - 1 : ℕ) : ℝ) := h1

lemma T_bounds_aux {d s B : ℕ} {ε U T : ℝ}
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hB1 : 1 ≤ B)
    (hε0 : 0 < ε) (hinvε : 4 ≤ 1 / ε) (hU2 : 2 ≤ U)
    (hT_eq : T = (10000 / ε) * (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ)) :
    0 < T ∧
    6 * (d : ℝ) * (B : ℝ) ≤ T / 2 ∧
    12 * (d : ℝ) * (B : ℝ) / (T - 6 * (d : ℝ) * (B : ℝ)) ≤
      ε / (16 * (s : ℝ) * (d : ℝ) * U) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : 0 < T := by rw [hT_eq]; positivity
  have h6 : 6 * (d : ℝ) * (B : ℝ) ≤ T / 2 := by
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hsd : (d : ℝ) ≤ (s : ℝ) * (d : ℝ) ^ 2 := by nlinarith
    have hsdB : (d : ℝ) * (B : ℝ) ≤ (s : ℝ) * (d : ℝ) ^ 2 * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hsd hB_pos.le
    have h1 : T = 10000 * (1 / ε) * U * ((s : ℝ) * (d : ℝ) ^ 2 * (B : ℝ)) := by rw [hT_eq]; ring
    have h2 : (80000 : ℝ) ≤ 10000 * (1 / ε) * U := by nlinarith
    rw [h1]; nlinarith
  have h12 : 12 * (d : ℝ) * (B : ℝ) / (T - 6 * (d : ℝ) * (B : ℝ)) ≤
      ε / (16 * (s : ℝ) * (d : ℝ) * U) := by
    have hden : T / 2 ≤ T - 6 * (d : ℝ) * (B : ℝ) := by linarith
    calc 12 * (d : ℝ) * (B : ℝ) / (T - 6 * (d : ℝ) * (B : ℝ))
        ≤ 12 * (d : ℝ) * (B : ℝ) / (T / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 24 * (d : ℝ) * (B : ℝ) / T := by ring
      _ ≤ ε / (16 * (s : ℝ) * (d : ℝ) * U) := by
          rw [div_le_div_iff₀ hT_pos (by positivity)]
          have hsimp : ε * T = 10000 * (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ) := by
            rw [hT_eq]; field_simp [hε0.ne']
          rw [hsimp]
          have hnn : 0 ≤ (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ) := by positivity
          nlinarith
  exact ⟨hT_pos, h6, h12⟩

lemma union_bound_exists {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    {N_eff : ℕ} (hNeff : 1 ≤ N_eff) (hcard : Fintype.card α ≤ N_eff)
    (bad : α → β → Prop)
    (hbad : ∀ a : α, ((Finset.univ.filter (bad a)).card : ℝ) <
      (1 / (2 * (N_eff : ℝ))) * (Fintype.card β : ℝ)) :
    ∃ b : β, ∀ a : α, ¬ bad a b := by
  let allBad := (Finset.univ : Finset α).biUnion (fun a => Finset.univ.filter (bad a))
  have hallBad_lt : (allBad.card : ℝ) < (Fintype.card β : ℝ) := by
    have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hNeff_pos : (0 : ℝ) < (N_eff : ℝ) := Nat.cast_pos.mpr hNeff
    calc (allBad.card : ℝ)
        ≤ ∑ a : α, ((Finset.univ.filter (bad a)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a : α, (1 / (2 * (N_eff : ℝ))) * (Fintype.card β : ℝ) :=
          Finset.sum_le_sum fun a _ => (hbad a).le
      _ = ((Fintype.card α : ℝ) / (2 * (N_eff : ℝ))) * (Fintype.card β : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (1 / 2) * (Fintype.card β : ℝ) := by
          have hle : (Fintype.card α : ℝ) / (2 * (N_eff : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (Fintype.card α : ℝ) ≤ (N_eff : ℝ) := by exact_mod_cast hcard
            linarith
          exact mul_le_mul_of_nonneg_right hle hβ_pos.le
      _ < (Fintype.card β : ℝ) := by linarith
  have hlt_nat : allBad.card < (Finset.univ : Finset β).card := by
    rw [Finset.card_univ]; exact_mod_cast hallBad_lt
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  exact ⟨b, fun a h => hb (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)⟩

/-! ## Part 5: Main Sampling Lemma (`lem_sample`, Korsky Lemma 5.1) -/

abbrev LocalHypType : Prop :=
  ∃ (C_loc : ℝ) (p₀ : ℕ), 0 < C_loc ∧ 10 ≤ p₀ ∧
    ∀ (ℓ m : ℕ), ℓ.Prime → ℓ % 12 = 11 → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → max p₀ (2 * ℓ + 1) ≤ p) →
      ∀ (Λ : CycloGaussMod ℓ m →+ ZMod m),
        Function.Surjective Λ →
        (∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
          ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m z)).val) →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → ZMod m),
          ∀ y : ZMod m,
            (∏ p ∈ m.primeFactors, (1 - C_loc * (p : ℝ) ^ (-(1 / 4 : ℝ)))) *
                (((Finset.univ.filter fun pq : Ω × Ω => X pq.1 - X pq.2 = y).card : ℝ) /
                  ((Fintype.card Ω : ℝ) ^ 2)) ≤
              ((Nat.card {g : CycloGaussMod.circleGroup ℓ m //
                  Λ (g.1 : CycloGaussMod ℓ m) = y} : ℝ) /
                (Nat.card (CycloGaussMod.circleGroup ℓ m) : ℝ))

abbrev SampleHypType : Prop :=
  ∃ (C_Y C_D C_S : ℕ),
    ∀ (ℓ : ℕ), ℓ.Prime → ℓ % 12 = 11 →
      ∀ (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
      (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∀ (m₀ : ℕ), 2 ≤ m₀ →
      ∀ (U : ℝ), 2 ≤ U →
        ∃ (Y D : ℕ) (S : Finset (CycloGauss ℓ)),
          2 * ℓ < Y ∧ 1 ≤ D ∧
          (Y : ℝ) ≤ ((ℓ : ℝ) + Real.log (m₀ : ℝ) + 2) ^ C_Y ∧
          Real.log (D : ℝ) ≤
            ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U + 2) ^ C_D ∧
          (S.card : ℝ) ≤
            (1 / ε) * ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U + 2) ^ C_S ∧
          (∀ h ∈ S, ∀ j : Fin ((ℓ - 1) / 2),
            ‖emb hℓ_odd hℓ3 j h‖ = (D : ℝ)) ∧
          (∀ (m : ℕ), 1 ≤ m → m ≤ m₀ →
            Nat.Coprime m D →
            (∀ p : ℕ, p.Prime → p ∣ m → Y < p) →
            ∀ (Λ : CycloGaussMod ℓ m →+ ZMod m),
              Function.Surjective Λ →
              (∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
                ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m z)).val) →
              ∀ (a : Fin ((ℓ - 1) / 2) → ℂ), (∀ j, ‖a j‖ ≤ U) →
                ∃ h ∈ S,
                  ∀ r : ℤ, (D : ZMod m) * (r : ZMod m) = Λ (CycloGaussMod.redMod ℓ m h) →
                    distInt ((r : ℝ) / (m : ℝ) +
                      (∑ j : Fin ((ℓ - 1) / 2), a j * (emb hℓ_odd hℓ3 j h / (D : ℂ))).re) ≤ ε)

end SamplingImpl

end PyjamaUpper
