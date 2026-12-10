import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.ZdClause
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.MvBound
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.HuxleyBound
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.LindelofMellinB
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.TraceS1S2B
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.RMoments
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.AffineEquidistD
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.S3RefinedC
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.EnergyBoundC

-- Adapted headless fragments from Crescent12138/goldbach-grh-circle-toolkit (Apache-2.0):
-- - ZetaZeroDensityKit (author: waw129420-tech)
-- - LargeValuesRankinSieveKit (goldbach-grh-circle-toolkit contributors)

/-!
Main assembly (`P2_main.lean`): derives Guth-Maynard Theorem 1.1 (`gm_clause`) and the full
three-clause pillar theorem (`guth_maynard_pillar_main`) from the 9 interface blocks, with
complete proofs.
-/

namespace GMProof

noncomputable section

open Complex MeasureTheory Finset Filter Topology
open scoped BigOperators

/-- Real power helper: if `0 < x`, `0 < A`, `0 < α`, and `x ^ α ≤ A`, then `x ≤ A ^ (1 / α)`. -/
private lemma rpow_le_imp_le_rpow_inv {x A α : ℝ} (hx : 0 ≤ x) (_hA : 0 ≤ A) (hα : 0 < α)
    (h : x ^ α ≤ A) : x ≤ A ^ (1 / α) := by
  have h1 : (x ^ α) ^ (1 / α) ≤ A ^ (1 / α) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx α) h (by positivity)
  rw [← Real.rpow_mul hx, mul_one_div_cancel hα.ne', Real.rpow_one] at h1
  exact h1

/-- If `x ≥ 1` and `a ≤ b`, then `x ^ a ≤ x ^ b`. -/
private lemma rpow_mono_of_one_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

/-- Greedy `δ`-separated sub-selection from a `1`-separated point set in `[0, T]`:
    for `δ ≥ 1`, there exists `R' ≤ R` and an injection `idx : Fin R' → Fin R` such that
    `t ∘ idx` is `δ`-separated and `(R : ℝ) ≤ (2 * δ + 2) * (R' : ℝ)`. -/
private lemma exists_separated_subselection {R : ℕ} {δ : ℝ} {t : Fin R → ℝ}
    (hδ : 1 ≤ δ) (hS : IsSep 1 t) :
    ∃ (R' : ℕ) (idx : Fin R' → Fin R),
      IsSep δ (t ∘ idx) ∧ (R : ℝ) ≤ (2 * δ + 2) * (R' : ℝ) := by
  classical
  -- Choose a maximal `δ`-separated subset `S ⊆ Finset.univ`
  let IsSepSet : Finset (Fin R) → Prop :=
    fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |t i - t j|
  let good : Finset (Finset (Fin R)) := Finset.univ.filter IsSepSet
  have hne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsSepSet]⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := good.exists_max_image Finset.card hne
  have hSsep : IsSepSet S := (Finset.mem_filter.mp hSmem).2
  -- Every `i : Fin R` lies within `< δ` of some `j ∈ S`
  have hcov : ∀ i : Fin R, ∃ j ∈ S, |t i - t j| < δ := by
    intro i
    by_cases hi : i ∈ S
    · exact ⟨i, hi, by simp; linarith⟩
    · by_contra hno
      push Not at hno
      have hS' : IsSepSet (insert i S) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact absurd rfl hab
        · exact hno b hbS
        · rw [abs_sub_comm]; exact hno a haS
        · exact hSsep a haS b hbS hab
      have hmem' : insert i S ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩
      have hle := hSmax (insert i S) hmem'
      rw [Finset.card_insert_of_notMem hi] at hle
      omega
  -- For each `j ∈ S`, the ball `{i : |t i - t j| < δ}` has size `≤ 2 * δ + 2` (by 1-separation)
  have hball : ∀ j ∈ S,
      ((Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)).card : ℝ) ≤ 2 * δ + 2 := by
    intro j _
    let B := Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)
    let e := B.equivFin
    let tB : Fin B.card → ℝ := fun k => t (e.symm k).1 - (t j - δ)
    have hBI : InIcc (2 * δ) tB := by
      intro k
      have hk := (Finset.mem_filter.mp (e.symm k).2).2
      have habs := abs_lt.mp hk
      exact ⟨by dsimp [tB]; linarith, by dsimp [tB]; linarith⟩
    have hBS : IsSep 1 tB := by
      intro a b hab
      have hne' : (e.symm a).1 ≠ (e.symm b).1 := fun h =>
        hab (e.symm.injective (Subtype.ext h))
      have hs := hS _ _ hne'
      have heq : tB a - tB b = t (e.symm a).1 - t (e.symm b).1 := by dsimp [tB]; ring
      rw [heq]
      exact hs
    have hle := card_le_of_isSep_inIcc (T := 2 * δ) (δ := 1) (by linarith) zero_lt_one hBI hBS
    linarith
  have hunion : (Finset.univ : Finset (Fin R)) ⊆
      S.biUnion (fun j => Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)) := by
    intro i _
    obtain ⟨j, hj, hlt⟩ := hcov i
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  have hRle : (R : ℝ) ≤ (2 * δ + 2) * (S.card : ℝ) := by
    have hc1 : R ≤ ∑ j ∈ S, (Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)).card := by
      calc R = (Finset.univ : Finset (Fin R)).card := by simp
        _ ≤ ((S.biUnion (fun j => Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)))).card :=
            Finset.card_le_card hunion
        _ ≤ ∑ j ∈ S, (Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)).card :=
            Finset.card_biUnion_le
    have hc2 : (R : ℝ) ≤ ∑ j ∈ S,
        ((Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)).card : ℝ) := by
      exact_mod_cast hc1
    calc (R : ℝ)
        ≤ ∑ j ∈ S, ((Finset.univ.filter (fun i : Fin R => |t i - t j| < δ)).card : ℝ) := hc2
      _ ≤ ∑ _j ∈ S, (2 * δ + 2) := Finset.sum_le_sum hball
      _ = (2 * δ + 2) * (S.card : ℝ) := by simp [nsmul_eq_mul]; ring
  let eS := S.equivFin
  refine ⟨S.card, fun k => (eS.symm k).1, ?_, hRle⟩
  intro a b hab
  have hne' : (eS.symm a).1 ≠ (eS.symm b).1 := fun h =>
    hab (eS.symm.injective (Subtype.ext h))
  exact hSsep _ (eS.symm a).2 _ (eS.symm b).2 hne'

set_option maxHeartbeats 800000 in
/-- Guth-Maynard Proposition 3.1 (`prpstn:KeyProp`) at `T = N^{6/5}` and `σ ∈ [7/10, 4/5]`. -/
private lemma gm_key_prop (η : ℝ) (hη : 0 < η) (hη_le : η ≤ (1 : ℝ) / 100) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N R : ℕ) (σ : ℝ) (b : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → (7 : ℝ) / 10 ≤ σ → σ ≤ (4 : ℝ) / 5 →
        (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖b n‖ ≤ 1) →
        let T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
        InIcc T t → IsSep (T ^ η) t →
        (∀ i : Fin R, (N : ℝ) ^ σ ≤ ‖posDirPoly N b (t i)‖) →
        (R : ℝ) ≤ C * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 28 * η) := by
  obtain ⟨C1, hC1, hTr⟩ := trace_s1_s2_bound η hη hη_le
  obtain ⟨C2, hC2, hS3⟩ := s3_refined_bound η hη hη_le
  obtain ⟨C3, hC3, hEn⟩ := energy_bound η hη hη_le
  let K : ℝ := 6 * C1 * (1 + C2 * (1 + Real.sqrt C3))
  have hKpos : 0 < K := by positivity
  refine ⟨max K 1, by positivity, ?_⟩
  intro N R σ b t hN hσ1 hσ2 hb T hI hS hV
  by_cases hR0 : R = 0
  · subst hR0
    simp only [Nat.cast_zero]
    positivity
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hR0)
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hTge2 : 2 ≤ T := by
    dsimp [T]
    have hpow : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ ((6 : ℝ) / 5) :=
      rpow_mono_of_one_le hN1 (by norm_num)
    rw [Real.rpow_one] at hpow
    linarith
  have hTpos : 0 < T := by linarith
  have hT34 : T ^ ((3 : ℝ) / 4) ≤ (N : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_mul hNpos.le]
    have : (N : ℝ) ^ (((6 : ℝ) / 5) * ((3 : ℝ) / 4)) ≤ (N : ℝ) ^ (1 : ℝ) :=
      rpow_mono_of_one_le hN1 (by norm_num)
    simpa [Real.rpow_one] using this
  have hNleT : (N : ℝ) ≤ T := by
    dsimp [T]
    have : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := rpow_mono_of_one_le hN1 (by norm_num)
    simpa [Real.rpow_one] using this
  have hSep1 : IsSep 1 t := by
    intro i j hij
    have h1 : (1 : ℝ) ≤ T ^ η := Real.one_le_rpow (by linarith) hη.le
    exact le_trans h1 (hS i j hij)
  -- Apply the three interface blocks
  have h1 := hTr N R σ b t hN hσ1 hσ2 hb hI hS hV
  have h2 := hS3 N R t hN hI hS
  have h3 := hEn N R T σ b t hN hTge2 hT34 hNleT hσ1 hσ2 hb hI hSep1 hV
  -- Bound `sqrt(gmEnergy t)` using `sqrt(a + b + c) ≤ sqrt a + sqrt b + sqrt c`
  have hsqrt_add3 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := by
    intro x y z hx hy hz
    have h12 : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
      have hsq : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    have h123 : Real.sqrt ((x + y) + z) ≤ Real.sqrt (x + y) + Real.sqrt z := by
      have hsq : (x + y) + z ≤ (Real.sqrt (x + y) + Real.sqrt z) ^ 2 := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x + y), Real.sq_sqrt hz,
          Real.sqrt_nonneg (x + y), Real.sqrt_nonneg z]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    linarith
  have hT5 : Real.sqrt (T ^ (10 * η)) = T ^ (5 * η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]
    congr 1; ring
  have hsqrtE : Real.sqrt (gmEnergy t) ≤
      Real.sqrt C3 * T ^ (5 * η) *
        (Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ) +
          (R : ℝ) ^ ((21 : ℝ) / 16) * T ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ) +
          (R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by
    have hle := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hT5] at hle
    have hsum := hsqrt_add3
      ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ))
      ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ))
      ((R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ))
      (by positivity) (by positivity) (by positivity)
    have hs1 : Real.sqrt ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ)) =
        Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ) := by
      rw [Real.sqrt_mul hRpos.le, Real.sqrt_eq_rpow ((N : ℝ) ^ (4 - 4 * σ)),
        ← Real.rpow_mul hNpos.le]
      congr 2; ring
    have hs2 : Real.sqrt ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ)) =
        (R : ℝ) ^ ((21 : ℝ) / 16) * T ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have h1' : Real.sqrt ((R : ℝ) ^ ((21 : ℝ) / 8)) = (R : ℝ) ^ ((21 : ℝ) / 16) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hRpos.le]; congr 1; norm_num
      have h2' : Real.sqrt (T ^ ((1 : ℝ) / 4)) = T ^ ((1 : ℝ) / 8) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]; congr 1; norm_num
      have h3' : Real.sqrt ((N : ℝ) ^ (1 - 2 * σ)) = (N : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
      rw [h1', h2', h3']
    have hs3 : Real.sqrt ((R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) =
        (R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (R : ℝ) 3, ← Real.rpow_mul hRpos.le, ← Real.rpow_mul hNpos.le]
      have ha : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 2) = (3 : ℝ) / 2 := by norm_num
      have hc : (1 - 2 * σ) * ((1 : ℝ) / 2) = (1 : ℝ) / 2 - σ := by ring
      rw [ha, hc]
    rw [hs1, hs2, hs3] at hsum
    exact hle.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  -- Combine into the 6-term inequality `R^3 * N^(6σ-3) ≤ A * max_6`
  have hTeta_eq : (N : ℝ) ^ (10 * η) * (T ^ (10 * η) * T ^ (5 * η)) = (N : ℝ) ^ (28 * η) := by
    dsimp [T]
    rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  have hT5ge1 : (1 : ℝ) ≤ T ^ (5 * η) := Real.one_le_rpow (by linarith) (by positivity)
  have hT10ge1 : (1 : ℝ) ≤ T ^ (10 * η) := Real.one_le_rpow (by linarith) (by positivity)
  have hT15ge1 : (1 : ℝ) ≤ T ^ (10 * η) * T ^ (5 * η) := one_le_mul_of_one_le_of_one_le hT10ge1 hT5ge1
  let B1 : ℝ := (N : ℝ) ^ 3
  let B2 : ℝ := (R : ℝ) ^ 2 * (N : ℝ) ^ 2
  let B3 : ℝ := T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)
  let B4 : ℝ := T * (R : ℝ) * (N : ℝ) ^ (3 - 2 * σ)
  let B5 : ℝ := T * (R : ℝ) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)
  let B6 : ℝ := T ^ ((9 : ℝ) / 8) * (R : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)
  have hTNsqrt : T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) ≤
      Real.sqrt C3 * T ^ (5 * η) * (B4 + B6 + B5) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrtE (by positivity : 0 ≤ T * (N : ℝ) * Real.sqrt (R : ℝ))
    have hterm1 : T * (N : ℝ) * Real.sqrt (R : ℝ) * (Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ)) = B4 := by
      dsimp [B4]
      have hsr : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt hRpos.le
      have hnp : (N : ℝ) * (N : ℝ) ^ (2 - 2 * σ) = (N : ℝ) ^ (3 - 2 * σ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc T * (N : ℝ) * Real.sqrt (R : ℝ) * (Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ))
          = T * (Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ)) * ((N : ℝ) * (N : ℝ) ^ (2 - 2 * σ)) := by ring
        _ = T * (R : ℝ) * (N : ℝ) ^ (3 - 2 * σ) := by rw [hsr, hnp]
    have hterm2 : T * (N : ℝ) * Real.sqrt (R : ℝ) *
        ((R : ℝ) ^ ((21 : ℝ) / 16) * T ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ)) = B6 := by
      dsimp [B6]
      have htr : T * T ^ ((1 : ℝ) / 8) = T ^ ((9 : ℝ) / 8) := by
        conv_lhs => arg 1; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hTpos]; congr 1; norm_num
      have hrr : Real.sqrt (R : ℝ) * (R : ℝ) ^ ((21 : ℝ) / 16) = (R : ℝ) ^ ((29 : ℝ) / 16) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRpos]; congr 1; norm_num
      have hnr : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ) = (N : ℝ) ^ ((3 : ℝ) / 2 - σ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc T * (N : ℝ) * Real.sqrt (R : ℝ) *
            ((R : ℝ) ^ ((21 : ℝ) / 16) * T ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ))
          = (T * T ^ ((1 : ℝ) / 8)) * (Real.sqrt (R : ℝ) * (R : ℝ) ^ ((21 : ℝ) / 16)) *
              ((N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by ring
        _ = _ := by rw [htr, hrr, hnr]
    have hterm3 : T * (N : ℝ) * Real.sqrt (R : ℝ) *
        ((R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ)) = B5 := by
      dsimp [B5]
      have hrr : Real.sqrt (R : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2) = (R : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRpos]
        have : (1 : ℝ) / 2 + (3 : ℝ) / 2 = (2 : ℝ) := by norm_num
        rw [this, Real.rpow_two]
      have hnr : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ) = (N : ℝ) ^ ((3 : ℝ) / 2 - σ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc T * (N : ℝ) * Real.sqrt (R : ℝ) *
            ((R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ))
          = T * (Real.sqrt (R : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2)) *
              ((N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by ring
        _ = _ := by rw [hrr, hnr]
    calc T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)
        ≤ _ := hmul
      _ = Real.sqrt C3 * T ^ (5 * η) *
            (T * (N : ℝ) * Real.sqrt (R : ℝ) * (Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ)) +
             T * (N : ℝ) * Real.sqrt (R : ℝ) *
               ((R : ℝ) ^ ((21 : ℝ) / 16) * T ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ)) +
             T * (N : ℝ) * Real.sqrt (R : ℝ) *
               ((R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2 - σ))) := by ring
      _ = Real.sqrt C3 * T ^ (5 * η) * (B4 + B6 + B5) := by rw [hterm1, hterm2, hterm3]
  have hS3_le : ‖gmS3Trunc N (Nat.ceil (T ^ (1 + η) / (N : ℝ)) + 2) t‖ ≤
      C2 * (1 + Real.sqrt C3) * (T ^ (10 * η) * T ^ (5 * η)) * (B3 + B4 + B5 + B6) := by
    have hB3 : 0 ≤ B3 := by positivity
    have hB4 : 0 ≤ B4 := by positivity
    have hB5 : 0 ≤ B5 := by positivity
    have hB6 : 0 ≤ B6 := by positivity
    have hstep1 : B3 + T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) ≤
        B3 + Real.sqrt C3 * T ^ (5 * η) * (B4 + B6 + B5) := by linarith [hTNsqrt]
    have hstep2 : B3 + Real.sqrt C3 * T ^ (5 * η) * (B4 + B6 + B5) ≤
        (1 + Real.sqrt C3) * T ^ (5 * η) * (B3 + B4 + B5 + B6) := by
      have hb3' : B3 ≤ 1 * T ^ (5 * η) * B3 := by nlinarith
      nlinarith [Real.sqrt_nonneg C3]
    calc ‖gmS3Trunc N (Nat.ceil (T ^ (1 + η) / (N : ℝ)) + 2) t‖
        ≤ C2 * T ^ (10 * η) * (B3 + T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := h2
      _ ≤ C2 * T ^ (10 * η) * ((1 + Real.sqrt C3) * T ^ (5 * η) * (B3 + B4 + B5 + B6)) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by positivity)
      _ = C2 * (1 + Real.sqrt C3) * (T ^ (10 * η) * T ^ (5 * η)) * (B3 + B4 + B5 + B6) := by ring
  have hcomb : ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3) ≤
      (K / 6) * (N : ℝ) ^ (28 * η) * (B1 + B2 + B3 + B4 + B5 + B6) := by
    have hB1 : 0 ≤ B1 := by positivity
    have hB2 : 0 ≤ B2 := by positivity
    have hB36 : 0 ≤ B3 + B4 + B5 + B6 := by positivity
    have hinner : B1 + B2 + ‖gmS3Trunc N (Nat.ceil (T ^ (1 + η) / (N : ℝ)) + 2) t‖ ≤
        (1 + C2 * (1 + Real.sqrt C3)) * (T ^ (10 * η) * T ^ (5 * η)) *
          (B1 + B2 + B3 + B4 + B5 + B6) := by
      have h12 : B1 + B2 ≤ 1 * (T ^ (10 * η) * T ^ (5 * η)) * (B1 + B2) := by nlinarith
      have hc2nn : 0 ≤ C2 * (1 + Real.sqrt C3) := by positivity
      have hmul1 : 0 ≤ (T ^ (10 * η) * T ^ (5 * η)) := by positivity
      nlinarith [hS3_le]
    calc ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3)
        ≤ C1 * (N : ℝ) ^ (10 * η) *
            (B1 + B2 + ‖gmS3Trunc N (Nat.ceil (T ^ (1 + η) / (N : ℝ)) + 2) t‖) := h1
      _ ≤ C1 * (N : ℝ) ^ (10 * η) *
            ((1 + C2 * (1 + Real.sqrt C3)) * (T ^ (10 * η) * T ^ (5 * η)) *
              (B1 + B2 + B3 + B4 + B5 + B6)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C1 * (1 + C2 * (1 + Real.sqrt C3)) *
            ((N : ℝ) ^ (10 * η) * (T ^ (10 * η) * T ^ (5 * η))) *
            (B1 + B2 + B3 + B4 + B5 + B6) := by ring
      _ = (K / 6) * (N : ℝ) ^ (28 * η) * (B1 + B2 + B3 + B4 + B5 + B6) := by
          rw [hTeta_eq]; dsimp [K]; ring
  -- Now split by which of the 6 terms `B1..B6` is largest
  let M_max6 : ℝ := max (max (max B1 B2) (max B3 B4)) (max B5 B6)
  have hsum6 : B1 + B2 + B3 + B4 + B5 + B6 ≤ 6 * M_max6 := by
    have h1m : B1 ≤ M_max6 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have h2m : B2 ≤ M_max6 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have h3m : B3 ≤ M_max6 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have h4m : B4 ≤ M_max6 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have h5m : B5 ≤ M_max6 := le_trans (le_max_left _ _) (le_max_right _ _)
    have h6m : B6 ≤ M_max6 := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hmain6 : ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3) ≤ K * (N : ℝ) ^ (28 * η) * M_max6 := by
    calc ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3)
        ≤ (K / 6) * (N : ℝ) ^ (28 * η) * (6 * M_max6) :=
          hcomb.trans (mul_le_mul_of_nonneg_left hsum6 (by positivity))
      _ = K * (N : ℝ) ^ (28 * η) * M_max6 := by ring
  let A : ℝ := max K 1 * (N : ℝ) ^ (28 * η)
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (le_max_right K 1)
    (Real.one_le_rpow hN1 (by positivity))
  have hKleA : K * (N : ℝ) ^ (28 * η) ≤ A :=
    mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)
  have hA_pow : ∀ p : ℝ, 0 < p → p ≤ 1 → A ^ p ≤ A := fun p hp hp1 => by
    have := rpow_mono_of_one_le hA1 hp1
    simpa [Real.rpow_one] using this
  have hmainA : ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3) ≤ A * M_max6 := by
    have hMnn : 0 ≤ M_max6 := le_trans (by positivity : 0 ≤ B1)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    exact hmain6.trans (mul_le_mul_of_nonneg_right hKleA hMnn)
  have hTarget : (R : ℝ) ≤ A * (N : ℝ) ^ ((18 - 20 * σ) / 5) := by
    have hcases : M_max6 = B1 ∨ M_max6 = B2 ∨ M_max6 = B3 ∨ M_max6 = B4 ∨ M_max6 = B5 ∨ M_max6 = B6 := by
      dsimp [M_max6]
      rcases max_choice (max (max B1 B2) (max B3 B4)) (max B5 B6) with hL | hR
      · rw [hL]
        rcases max_choice (max B1 B2) (max B3 B4) with hLL | hLR
        · rw [hLL]; rcases max_choice B1 B2 with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2)]
        · rw [hLR]; rcases max_choice B3 B4 with h3 | h4 <;>
            [exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr (Or.inl h4)))]
      · rw [hR]
        rcases max_choice B5 B6 with h5 | h6 <;>
          [exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))]
    rcases hcases with hB | hB | hB | hB | hB | hB
    · -- Branch 1: B1 = N^3 -> R ≤ A^(1/3) * N^(2 - 2σ)
      rw [hB] at hmainA
      have hdiv : (R : ℝ) ^ (3 : ℝ) ≤ A * (N : ℝ) ^ (6 - 6 * σ) := by
        have hpos : 0 < (N : ℝ) ^ (6 * σ - 3) := by positivity
        have hm : (R : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (6 * σ - 3) ≤
            (A * (N : ℝ) ^ (6 - 6 * σ)) * (N : ℝ) ^ (6 * σ - 3) := by
          have heq : (N : ℝ) ^ (6 - 6 * σ) * (N : ℝ) ^ (6 * σ - 3) = B1 := by
            dsimp [B1]
            rw [← Real.rpow_add hNpos, show (6 - 6 * σ) + (6 * σ - 3) = (3 : ℝ) by ring,
              show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [mul_assoc, heq]
          simpa [Real.rpow_natCast] using hmainA
        exact le_of_mul_le_mul_right hm hpos
      have hroot := rpow_le_imp_le_rpow_inv hRpos.le (by positivity) (by norm_num : (0 : ℝ) < 3) hdiv
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hNpos.le] at hroot
      calc (R : ℝ) ≤ A ^ (1 / 3 : ℝ) * (N : ℝ) ^ ((6 - 6 * σ) * (1 / 3 : ℝ)) := hroot
        _ ≤ A * (N : ℝ) ^ ((18 - 20 * σ) / 5) :=
            mul_le_mul (hA_pow _ (by norm_num) (by norm_num))
              (rpow_mono_of_one_le hN1 (by linarith)) (by positivity) (by linarith)
    · -- Branch 2: B2 = R^2 * N^2 -> R ≤ A * N^(5 - 6σ)
      rw [hB] at hmainA
      have hdiv : (R : ℝ) ≤ A * (N : ℝ) ^ (5 - 6 * σ) := by
        have hpos : 0 < (R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3) := by positivity
        have hm : (R : ℝ) * ((R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3)) ≤
            (A * (N : ℝ) ^ (5 - 6 * σ)) * ((R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3)) := by
          have heq : (N : ℝ) ^ (5 - 6 * σ) * (N : ℝ) ^ (6 * σ - 3) = (N : ℝ) ^ 2 := by
            rw [← Real.rpow_add hNpos, show (5 - 6 * σ) + (6 * σ - 3) = (2 : ℝ) by ring, Real.rpow_two]
          calc (R : ℝ) * ((R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3))
              = (R : ℝ) ^ 3 * (N : ℝ) ^ (6 * σ - 3) := by ring
            _ ≤ A * B2 := hmainA
            _ = A * ((R : ℝ) ^ 2 * ((N : ℝ) ^ (5 - 6 * σ) * (N : ℝ) ^ (6 * σ - 3))) := by
                dsimp [B2]; rw [heq]
            _ = _ := by ring
        exact le_of_mul_le_mul_right hm hpos
      exact hdiv.trans (mul_le_mul_of_nonneg_left (rpow_mono_of_one_le hN1 (by linarith)) (by linarith))
    · -- Branch 3: B3 = T^2 * R^(3/2) -> R^(3/2) ≤ A * N^(27/5 - 6σ) -> R ≤ A^(2/3) * N^((18-20σ)/5)
      rw [hB] at hmainA
      have hdiv : (R : ℝ) ^ ((3 : ℝ) / 2) ≤ A * (N : ℝ) ^ ((27 : ℝ) / 5 - 6 * σ) := by
        have hpos : 0 < (R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (6 * σ - 3) := by positivity
        have hm : (R : ℝ) ^ ((3 : ℝ) / 2) * ((R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (6 * σ - 3)) ≤
            (A * (N : ℝ) ^ ((27 : ℝ) / 5 - 6 * σ)) * ((R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (6 * σ - 3)) := by
          have hrr : (R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ ((3 : ℝ) / 2) = (R : ℝ) ^ 3 := by
            rw [← Real.rpow_add hRpos, show (3 : ℝ) / 2 + (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
          have hnn : (N : ℝ) ^ ((27 : ℝ) / 5 - 6 * σ) * (N : ℝ) ^ (6 * σ - 3) = T ^ 2 := by
            dsimp [T]
            rw [← Real.rpow_add hNpos, ← Real.rpow_two, ← Real.rpow_mul hNpos.le]
            congr 1; ring
          calc (R : ℝ) ^ ((3 : ℝ) / 2) * ((R : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (6 * σ - 3))
              = ((R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ ((3 : ℝ) / 2)) * (N : ℝ) ^ (6 * σ - 3) := by ring
            _ = (R : ℝ) ^ 3 * (N : ℝ) ^ (6 * σ - 3) := by rw [hrr]
            _ ≤ A * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) := hmainA
            _ = A * (((N : ℝ) ^ ((27 : ℝ) / 5 - 6 * σ) * (N : ℝ) ^ (6 * σ - 3)) * (R : ℝ) ^ ((3 : ℝ) / 2)) := by
                rw [hnn]
            _ = _ := by ring
        exact le_of_mul_le_mul_right hm hpos
      have hroot := rpow_le_imp_le_rpow_inv hRpos.le (by positivity) (by norm_num : (0 : ℝ) < 3 / 2) hdiv
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hNpos.le] at hroot
      calc (R : ℝ) ≤ A ^ (1 / (3 / 2 : ℝ)) * (N : ℝ) ^ (((27 : ℝ) / 5 - 6 * σ) * (1 / (3 / 2 : ℝ))) := hroot
        _ ≤ A * (N : ℝ) ^ ((18 - 20 * σ) / 5) :=
            mul_le_mul (hA_pow _ (by norm_num) (by norm_num))
              (rpow_mono_of_one_le hN1 (by linarith)) (by positivity) (by linarith)
    · -- Branch 4: B4 = T * R * N^(3 - 2σ) -> R^2 ≤ A * N^(36/5 - 8σ) -> R ≤ A^(1/2) * N^((18-20σ)/5)
      rw [hB] at hmainA
      have hdiv : (R : ℝ) ^ (2 : ℝ) ≤ A * (N : ℝ) ^ ((36 : ℝ) / 5 - 8 * σ) := by
        have hpos : 0 < (R : ℝ) * (N : ℝ) ^ (6 * σ - 3) := by positivity
        have hm : (R : ℝ) ^ (2 : ℝ) * ((R : ℝ) * (N : ℝ) ^ (6 * σ - 3)) ≤
            (A * (N : ℝ) ^ ((36 : ℝ) / 5 - 8 * σ)) * ((R : ℝ) * (N : ℝ) ^ (6 * σ - 3)) := by
          have hnn : (N : ℝ) ^ ((36 : ℝ) / 5 - 8 * σ) * (N : ℝ) ^ (6 * σ - 3) =
              T * (N : ℝ) ^ (3 - 2 * σ) := by
            dsimp [T]
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1; ring
          calc (R : ℝ) ^ (2 : ℝ) * ((R : ℝ) * (N : ℝ) ^ (6 * σ - 3))
              = (R : ℝ) ^ 3 * (N : ℝ) ^ (6 * σ - 3) := by rw [Real.rpow_two]; ring
            _ ≤ A * (T * (R : ℝ) * (N : ℝ) ^ (3 - 2 * σ)) := hmainA
            _ = A * ((R : ℝ) * (T * (N : ℝ) ^ (3 - 2 * σ))) := by ring
            _ = A * ((R : ℝ) * ((N : ℝ) ^ ((36 : ℝ) / 5 - 8 * σ) * (N : ℝ) ^ (6 * σ - 3))) := by
                rw [hnn]
            _ = _ := by ring
        exact le_of_mul_le_mul_right hm hpos
      have hroot := rpow_le_imp_le_rpow_inv hRpos.le (by positivity) (by norm_num : (0 : ℝ) < 2) hdiv
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hNpos.le] at hroot
      calc (R : ℝ) ≤ A ^ (1 / 2 : ℝ) * (N : ℝ) ^ (((36 : ℝ) / 5 - 8 * σ) * (1 / 2 : ℝ)) := hroot
        _ ≤ A * (N : ℝ) ^ ((18 - 20 * σ) / 5) :=
            mul_le_mul (hA_pow _ (by norm_num) (by norm_num))
              (rpow_mono_of_one_le hN1 (by linarith)) (by positivity) (by linarith)
    · -- Branch 5: B5 = T * R^2 * N^(3/2 - σ) -> R ≤ A * N^(57/10 - 7σ)
      rw [hB] at hmainA
      have hdiv : (R : ℝ) ≤ A * (N : ℝ) ^ ((57 : ℝ) / 10 - 7 * σ) := by
        have hpos : 0 < (R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3) := by positivity
        have hm : (R : ℝ) * ((R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3)) ≤
            (A * (N : ℝ) ^ ((57 : ℝ) / 10 - 7 * σ)) * ((R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3)) := by
          have hnn : (N : ℝ) ^ ((57 : ℝ) / 10 - 7 * σ) * (N : ℝ) ^ (6 * σ - 3) =
              T * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) := by
            dsimp [T]
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1; ring
          calc (R : ℝ) * ((R : ℝ) ^ 2 * (N : ℝ) ^ (6 * σ - 3))
              = (R : ℝ) ^ 3 * (N : ℝ) ^ (6 * σ - 3) := by ring
            _ ≤ A * (T * (R : ℝ) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)) := hmainA
            _ = A * ((R : ℝ) ^ 2 * (T * (N : ℝ) ^ ((3 : ℝ) / 2 - σ))) := by ring
            _ = A * ((R : ℝ) ^ 2 * ((N : ℝ) ^ ((57 : ℝ) / 10 - 7 * σ) * (N : ℝ) ^ (6 * σ - 3))) := by
                rw [hnn]
            _ = _ := by ring
        exact le_of_mul_le_mul_right hm hpos
      exact hdiv.trans (mul_le_mul_of_nonneg_left (rpow_mono_of_one_le hN1 (by linarith)) (by linarith))
    · -- Branch 6: B6 = T^(9/8) * R^(29/16) * N^(3/2 - σ) -> R^(19/16) ≤ A * N^(117/20 - 7σ)
      rw [hB] at hmainA
      have hdiv : (R : ℝ) ^ ((19 : ℝ) / 16) ≤ A * (N : ℝ) ^ ((117 : ℝ) / 20 - 7 * σ) := by
        have hpos : 0 < (R : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ (6 * σ - 3) := by positivity
        have hm : (R : ℝ) ^ ((19 : ℝ) / 16) * ((R : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ (6 * σ - 3)) ≤
            (A * (N : ℝ) ^ ((117 : ℝ) / 20 - 7 * σ)) * ((R : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ (6 * σ - 3)) := by
          have hrr : (R : ℝ) ^ ((19 : ℝ) / 16) * (R : ℝ) ^ ((29 : ℝ) / 16) = (R : ℝ) ^ 3 := by
            rw [← Real.rpow_add hRpos, show (19 : ℝ) / 16 + (29 : ℝ) / 16 = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
          have hnn : (N : ℝ) ^ ((117 : ℝ) / 20 - 7 * σ) * (N : ℝ) ^ (6 * σ - 3) =
              T ^ ((9 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) := by
            dsimp [T]
            rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1; ring
          calc (R : ℝ) ^ ((19 : ℝ) / 16) * ((R : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ (6 * σ - 3))
              = ((R : ℝ) ^ ((19 : ℝ) / 16) * (R : ℝ) ^ ((29 : ℝ) / 16)) * (N : ℝ) ^ (6 * σ - 3) := by ring
            _ = (R : ℝ) ^ 3 * (N : ℝ) ^ (6 * σ - 3) := by rw [hrr]
            _ ≤ A * (T ^ ((9 : ℝ) / 8) * (R : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)) := hmainA
            _ = A * ((R : ℝ) ^ ((29 : ℝ) / 16) * (T ^ ((9 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ))) := by ring
            _ = A * ((R : ℝ) ^ ((29 : ℝ) / 16) *
                  ((N : ℝ) ^ ((117 : ℝ) / 20 - 7 * σ) * (N : ℝ) ^ (6 * σ - 3))) := by rw [hnn]
            _ = _ := by ring
        exact le_of_mul_le_mul_right hm hpos
      have hroot := rpow_le_imp_le_rpow_inv hRpos.le (by positivity) (by norm_num : (0 : ℝ) < 19 / 16) hdiv
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hNpos.le] at hroot
      calc (R : ℝ) ≤ A ^ (1 / (19 / 16 : ℝ)) * (N : ℝ) ^ (((117 : ℝ) / 20 - 7 * σ) * (1 / (19 / 16 : ℝ))) := hroot
        _ ≤ A * (N : ℝ) ^ ((18 - 20 * σ) / 5) :=
            mul_le_mul (hA_pow _ (by norm_num) (by norm_num))
              (rpow_mono_of_one_le hN1 (by linarith)) (by positivity) (by linarith)
  calc (R : ℝ)
      ≤ A * (N : ℝ) ^ ((18 - 20 * σ) / 5) := hTarget
    _ = max K 1 * ((N : ℝ) ^ (28 * η) * (N : ℝ) ^ ((18 - 20 * σ) / 5)) := by dsimp [A]; ring
    _ = max K 1 * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 28 * η) := by
        rw [← Real.rpow_add hNpos]; congr 2; ring

/-- Elementary bound `(Real.log x)^2 ≤ C_log * x ^ ε` for `x ≥ 1` and `ε > 0`. -/
private lemma log_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 2 ≤ C * x ^ ε := by
  refine ⟨(2 / ε) ^ 2, by positivity, ?_⟩
  intro x hx
  have h1 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) (ε / 2))
    linarith
  rw [Real.log_rpow (by linarith : 0 < x)] at h1
  have hlog : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
    have : Real.log x = (2 / ε) * (ε / 2 * Real.log x) := by field_simp [hε.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (Real.log x) ^ 2
      ≤ ((2 / ε) * x ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
    _ = (2 / ε) ^ 2 * (x ^ (ε / 2)) ^ 2 := by ring
    _ = (2 / ε) ^ 2 * x ^ ε := by
        rw [← Real.rpow_two (x ^ (ε / 2)), ← Real.rpow_mul (by linarith : 0 ≤ x)]
        congr 2; ring

set_option maxHeartbeats 800000 in
/-- Guth-Maynard Theorem 1.1 (Clause 2 of the frozen statement). -/
private theorem gm_clause :
    ∀ ε : ℝ, 0 < ε → ∃ C_GM : ℝ, 0 < C_GM ∧
      ∀ (N R : ℕ) (T V : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → 2 ≤ T → 0 < V →
        (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖a n‖ ≤ 1) →
        InIcc T t → IsSep 1 t →
        (∀ i : Fin R, V ≤ ‖dirPoly N a (t i)‖) →
        (R : ℝ) ≤ C_GM * ((N : ℝ) * T) ^ ε *
          ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 +
            T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) := by
  intro ε hε
  obtain ⟨C_MV, hCMV, hMV⟩ := mv_bound
  obtain ⟨C_H, hCH, hHux⟩ := huxley_bound
  obtain ⟨C_log0, hClog0, hLog0⟩ := log_sq_le_rpow hε
  let C_log : ℝ := max C_log0 1
  have hClog : 1 ≤ C_log := le_max_right _ _
  have hLog : ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 2 ≤ C_log * x ^ ε := fun x hx =>
    (hLog0 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let η : ℝ := min (ε / 40) ((1 : ℝ) / 100)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ (1 : ℝ) / 100 := min_le_right _ _
  have hη_eps : 35 * η ≤ ε := by
    have : η ≤ ε / 40 := min_le_left _ _
    linarith
  obtain ⟨C_kp, hCkp, hKP⟩ := gm_key_prop η hη hη_le
  let C_GM : ℝ := max (max (2 * C_MV) (C_H * C_log)) (8 * C_kp)
  have hCGM : 0 < C_GM := by positivity
  refine ⟨C_GM, hCGM, ?_⟩
  intro N R T V a t hN hT hV ha hI hS hD
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hTpos : 0 < T := by linarith
  have hNT1 : (1 : ℝ) ≤ (N : ℝ) * T := by nlinarith
  have hNTeps1 : (1 : ℝ) ≤ ((N : ℝ) * T) ^ ε := Real.one_le_rpow hNT1 hε.le
  have hG : dirEnergy N a ≤ (N : ℝ) := dirEnergy_le_of_norm_le_one N a ha
  have hGnn : 0 ≤ dirEnergy N a := dirEnergy_nonneg N a
  let RHS_base : ℝ :=
    (N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 + T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4
  have hRHSnn : 0 ≤ RHS_base := by positivity
  -- Case 0: R = 0
  by_cases hR0 : R = 0
  · subst hR0; simp only [Nat.cast_zero]; positivity
  -- Case 1: V > N (impossible since R > 0 and ‖D(t_i)‖ ≤ N)
  by_cases hVN : (N : ℝ) < V
  · exfalso
    have i0 : Fin R := ⟨0, Nat.pos_of_ne_zero hR0⟩
    have hle := norm_dirPoly_le_of_norm_le_one N a (t i0) ha
    linarith [hD i0]
  push Not at hVN
  -- Helper: MV bound gives R ≤ C_MV * (N^2 / V^2 + T * N / V^2)
  have hR_MV : (R : ℝ) ≤ C_MV * ((N : ℝ) ^ 2 / V ^ 2 + T * (N : ℝ) / V ^ 2) := by
    have hsum := hMV N R T a t hN hT hI hS
    have hlow : (R : ℝ) * V ^ 2 ≤ Finset.sum Finset.univ (fun i : Fin R => ‖dirPoly N a (t i)‖ ^ 2) := by
      calc (R : ℝ) * V ^ 2
          = Finset.sum Finset.univ (fun _ : Fin R => V ^ 2) := by simp [nsmul_eq_mul]
        _ ≤ Finset.sum Finset.univ (fun i : Fin R => ‖dirPoly N a (t i)‖ ^ 2) :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hV.le (hD i) 2)
    have hle : (R : ℝ) * V ^ 2 ≤ C_MV * ((N : ℝ) + T) * (N : ℝ) :=
      hlow.trans (hsum.trans (mul_le_mul_of_nonneg_left hG (by positivity)))
    have hle' : (R : ℝ) ≤ C_MV * ((N : ℝ) + T) * (N : ℝ) / V ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hV)).mpr hle
    calc (R : ℝ) ≤ C_MV * ((N : ℝ) + T) * (N : ℝ) / V ^ 2 := hle'
      _ = C_MV * ((N : ℝ) ^ 2 / V ^ 2 + T * (N : ℝ) / V ^ 2) := by ring
  -- Case 2: T ≤ N (MV gives 2 * C_MV * N^2 / V^2)
  by_cases hTN : T ≤ (N : ℝ)
  · have hstep : (R : ℝ) ≤ 2 * C_MV * ((N : ℝ) ^ 2 / V ^ 2) := by
      have htn_le : T * (N : ℝ) / V ^ 2 ≤ (N : ℝ) ^ 2 / V ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg V)
        nlinarith
      have hmul : C_MV * ((N : ℝ) ^ 2 / V ^ 2 + T * (N : ℝ) / V ^ 2) ≤
          C_MV * ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ 2 / V ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hCMV.le
      linarith [hR_MV, hmul]
    have hC1 : 2 * C_MV ≤ C_GM := le_trans (le_max_left _ _) (le_max_left _ _)
    calc (R : ℝ) ≤ 2 * C_MV * ((N : ℝ) ^ 2 / V ^ 2) := hstep
      _ ≤ C_GM * ((N : ℝ) * T) ^ ε * RHS_base := by
          have : (N : ℝ) ^ 2 / V ^ 2 ≤ RHS_base := by dsimp [RHS_base]; linarith [show 0 ≤ (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 by positivity, show 0 ≤ T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4 by positivity]
          calc 2 * C_MV * ((N : ℝ) ^ 2 / V ^ 2)
              ≤ (C_GM * 1) * RHS_base := mul_le_mul (by linarith) this (by positivity) (by positivity)
            _ ≤ C_GM * ((N : ℝ) * T) ^ ε * RHS_base := by
                apply mul_le_mul_of_nonneg_right _ hRHSnn
                exact mul_le_mul_of_nonneg_left hNTeps1 hCGM.le
  push Not at hTN
  -- Case 3: V ≤ N^(7/10) (MV gives C_MV * (N^2/V^2 + T*N^(12/5)/V^4))
  by_cases hVlow : V ≤ (N : ℝ) ^ ((7 : ℝ) / 10)
  · have hV2 : V ^ 2 ≤ (N : ℝ) ^ ((7 : ℝ) / 5) := by
      calc V ^ 2 ≤ ((N : ℝ) ^ ((7 : ℝ) / 10)) ^ 2 := pow_le_pow_left₀ hV.le hVlow 2
        _ = (N : ℝ) ^ ((7 : ℝ) / 5) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
    have htn : T * (N : ℝ) / V ^ 2 ≤ T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4 := by
      have heq : (N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 5) = (N : ℝ) ^ ((12 : ℝ) / 5) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      have hmul : T * (N : ℝ) * V ^ 2 ≤ T * (N : ℝ) ^ ((12 : ℝ) / 5) := by
        calc T * (N : ℝ) * V ^ 2
            ≤ T * (N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left hV2 (by positivity)
          _ = T * ((N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 5)) := by ring
          _ = T * (N : ℝ) ^ ((12 : ℝ) / 5) := by rw [heq]
      rw [div_le_div_iff₀ (sq_pos_of_pos hV) (pow_pos hV 4)]
      have : T * (N : ℝ) * V ^ 4 = (T * (N : ℝ) * V ^ 2) * V ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg V)
    have hC1 : C_MV ≤ C_GM := by
      have : 2 * C_MV ≤ C_GM := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hsub : (N : ℝ) ^ 2 / V ^ 2 + T * (N : ℝ) / V ^ 2 ≤ RHS_base := by
      dsimp [RHS_base]
      linarith [show 0 ≤ (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 by positivity]
    calc (R : ℝ) ≤ C_MV * RHS_base := hR_MV.trans (mul_le_mul_of_nonneg_left hsub hCMV.le)
      _ ≤ (C_GM * 1) * RHS_base := mul_le_mul_of_nonneg_right (by linarith) hRHSnn
      _ ≤ C_GM * ((N : ℝ) * T) ^ ε * RHS_base := by
          apply mul_le_mul_of_nonneg_right _ hRHSnn
          exact mul_le_mul_of_nonneg_left hNTeps1 hCGM.le
  push Not at hVlow
  -- Case 4: V ≥ N^(4/5) (Huxley gives C_H * (N^2/V^2 + T*N^(12/5)*(log(NT))^2/V^4))
  by_cases hVhigh : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ V
  · have hH := hHux N R T a t hN hT hI hS V hV hD
    have hV2 : (N : ℝ) ^ ((8 : ℝ) / 5) ≤ V ^ 2 := by
      calc (N : ℝ) ^ ((8 : ℝ) / 5)
          = ((N : ℝ) ^ ((4 : ℝ) / 5)) ^ 2 := by
            rw [← Real.rpow_two, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
        _ ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hVhigh 2
    have hG3 : dirEnergy N a ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ hGnn hG 3
    have hlog := hLog ((N : ℝ) * T) hNT1
    have ht1 : (N : ℝ) * dirEnergy N a / V ^ 2 ≤ (N : ℝ) ^ 2 / V ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg V)
      nlinarith
    have ht2 : T * (N : ℝ) * dirEnergy N a ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6 ≤
        C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) := by
      have hN4 : (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ ((12 : ℝ) / 5) * (N : ℝ) ^ ((8 : ℝ) / 5) := by
        rw [← Real.rpow_add hNpos, show (12 : ℝ) / 5 + (8 : ℝ) / 5 = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]; ring
      have hnum : T * (N : ℝ) * dirEnergy N a ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 ≤
          (C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5))) * V ^ 2 := by
        calc T * (N : ℝ) * dirEnergy N a ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2
            ≤ T * ((N : ℝ) * (N : ℝ) ^ 3) * (C_log * ((N : ℝ) * T) ^ ε) := by
              have ha1 : T * (N : ℝ) * dirEnergy N a ^ 3 ≤ T * ((N : ℝ) * (N : ℝ) ^ 3) := by
                have := mul_le_mul_of_nonneg_left hG3 (by positivity : 0 ≤ T * (N : ℝ))
                linarith
              exact mul_le_mul ha1 hlog (sq_nonneg _) (by positivity)
          _ = C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5)) * (N : ℝ) ^ ((8 : ℝ) / 5) := by
              rw [hN4]; ring
          _ ≤ (C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5))) * V ^ 2 :=
              mul_le_mul_of_nonneg_left hV2 (by positivity)
      rw [div_le_iff₀ (pow_pos hV 6)]
      have hrhs : C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) * V ^ 6 =
          (C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5))) * V ^ 2 := by
        field_simp [hV.ne']
      rw [hrhs]
      exact hnum
    have hCH_le : C_H ≤ C_GM := by
      have : C_H * C_log ≤ C_GM := le_trans (le_max_right _ _) (le_max_left _ _)
      nlinarith
    have hCHL_le : C_H * C_log ≤ C_GM := le_trans (le_max_right _ _) (le_max_left _ _)
    calc (R : ℝ)
        ≤ C_H * ((N : ℝ) ^ 2 / V ^ 2 +
            C_log * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4)) :=
          hH.trans (mul_le_mul_of_nonneg_left (by linarith) hCH.le)
      _ = C_H * ((N : ℝ) ^ 2 / V ^ 2) +
            (C_H * C_log) * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) := by ring
      _ ≤ C_GM * ((N : ℝ) * T) ^ ε * ((N : ℝ) ^ 2 / V ^ 2) +
            C_GM * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) := by
          have ha : C_H * ((N : ℝ) ^ 2 / V ^ 2) ≤ C_GM * ((N : ℝ) * T) ^ ε * ((N : ℝ) ^ 2 / V ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith
          have hb : (C_H * C_log) * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) ≤
              C_GM * ((N : ℝ) * T) ^ ε * (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hCHL_le (by positivity)
          linarith
      _ ≤ C_GM * ((N : ℝ) * T) ^ ε * RHS_base := by
          dsimp [RHS_base]
          have : 0 ≤ C_GM * ((N : ℝ) * T) ^ ε * ((N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4) := by positivity
          linarith
  push Not at hVhigh
  -- Case 5 (MAIN RANGE): N < T and N^(7/10) < V < N^(4/5)
  let σ : ℝ := Real.log V / Real.log (N : ℝ)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hVeq : V = (N : ℝ) ^ σ := by
    dsimp [σ]
    rw [Real.rpow_def_of_pos hNpos, mul_div_cancel₀ _ hlogN.ne', Real.exp_log hV]
  have hσ1 : (7 : ℝ) / 10 ≤ σ := by
    dsimp [σ]
    rw [le_div_iff₀ hlogN]
    have hlog := Real.log_le_log (by positivity) hVlow.le
    rw [Real.log_rpow hNpos] at hlog
    exact hlog
  have hσ2 : σ ≤ (4 : ℝ) / 5 := by
    dsimp [σ]
    rw [div_le_iff₀ hlogN]
    have hlog := Real.log_le_log hV hVhigh.le
    rw [Real.log_rpow hNpos] at hlog
    exact hlog
  -- Tile [0, T] into K_tiles = Nat.ceil (T / T₀) intervals of length T₀ = N^(6/5)
  let T₀ : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_ge2 : 2 ≤ T₀ := by
    dsimp [T₀]
    have : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := rpow_mono_of_one_le hN1 (by norm_num)
    rw [Real.rpow_one] at this; linarith
  let K_tiles : ℕ := Nat.ceil (T / T₀)
  have hK_tiles_pos : 0 < K_tiles := Nat.ceil_pos.mpr (div_pos hTpos hT₀_pos)
  -- For each tile `k < K_tiles`, collect indices with `t i ∈ [k * T₀, (k + 1) * T₀]`
  let tileSet : ℕ → Finset (Fin R) := fun k =>
    Finset.univ.filter (fun i : Fin R => (k : ℝ) * T₀ ≤ t i ∧ t i ≤ ((k : ℝ) + 1) * T₀)
  have htile_cov : (Finset.univ : Finset (Fin R)) ⊆ (Finset.range K_tiles).biUnion tileSet := by
    intro i _
    have hi0 : 0 ≤ t i := (hI i).1
    have hiT : t i ≤ T := (hI i).2
    have hKT : T ≤ (K_tiles : ℝ) * T₀ := by
      have := Nat.le_ceil (T / T₀)
      exact (div_le_iff₀ hT₀_pos).mp this
    by_cases htop : t i = (K_tiles : ℝ) * T₀
    · refine Finset.mem_biUnion.mpr ⟨K_tiles - 1, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have : ((K_tiles - 1 : ℕ) : ℝ) + 1 = (K_tiles : ℝ) := by
          rw [Nat.cast_sub hK_tiles_pos]; norm_num
        nlinarith
      · have hsub : ((K_tiles - 1 : ℕ) : ℝ) + 1 = (K_tiles : ℝ) := by
          rw [Nat.cast_sub hK_tiles_pos]; norm_num
        rw [hsub, htop]
    · have hlt : t i < (K_tiles : ℝ) * T₀ := lt_of_le_of_ne (hiT.trans hKT) htop
      let k : ℕ := Nat.floor (t i / T₀)
      have hk_lt : k < K_tiles := by
        apply (Nat.floor_lt (div_nonneg hi0 hT₀_pos.le)).mpr
        exact (div_lt_iff₀ hT₀_pos).mpr hlt
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (le_div_iff₀ hT₀_pos).mp (Nat.floor_le (div_nonneg hi0 hT₀_pos.le))
      · exact le_of_lt ((div_lt_iff₀ hT₀_pos).mp (Nat.lt_floor_add_one (t i / T₀)))
  -- Bound each tile by `4 * C_kp * N^((18 - 20σ)/5 + 30η)`
  have htile_bound : ∀ k ∈ Finset.range K_tiles,
      ((tileSet k).card : ℝ) ≤ 4 * C_kp * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 30 * η) := by
    intro k _
    let Sk := tileSet k
    let e := Sk.equivFin
    let t_shift : Fin Sk.card → ℝ := fun j => t (e.symm j).1 - (k : ℝ) * T₀
    have hI_sh : InIcc T₀ t_shift := by
      intro j
      have hj := (Finset.mem_filter.mp (e.symm j).2).2
      exact ⟨by dsimp [t_shift]; linarith [hj.1], by dsimp [t_shift]; linarith [hj.2]⟩
    have hS_sh : IsSep 1 t_shift := by
      intro j₁ j₂ hj
      have hne' : (e.symm j₁).1 ≠ (e.symm j₂).1 := fun h =>
        hj (e.symm.injective (Subtype.ext h))
      have heq : t_shift j₁ - t_shift j₂ = t (e.symm j₁).1 - t (e.symm j₂).1 := by
        dsimp [t_shift]; ring
      rw [heq]
      exact hS _ _ hne'
    have hT₀η1 : 1 ≤ T₀ ^ η := Real.one_le_rpow (by linarith) hη.le
    obtain ⟨R', idx, hS', hR'le⟩ := exists_separated_subselection hT₀η1 hS_sh
    -- Apply `hKP` to `t_shift ∘ idx` with shifted/conjugated coefficients
    let b_sh : ℕ → ℂ := fun n =>
      star (a n) * ((n : ℝ) : ℂ) ^ ((((k : ℝ) * T₀ : ℝ) : ℂ) * Complex.I)
    have hb_sh : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖b_sh n‖ ≤ 1 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have hm := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (by omega : 0 < n)
      dsimp only [b_sh]
      rw [norm_mul, norm_star, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : ((((k : ℝ) * T₀ : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
      exact ha n hn
    have hV_sh : ∀ j : Fin R', (N : ℝ) ^ σ ≤ ‖posDirPoly N b_sh ((t_shift ∘ idx) j)‖ := by
      intro j
      have heq : posDirPoly N b_sh ((t_shift ∘ idx) j) =
          posDirPoly N (fun n => star (a n)) (t (e.symm (idx j)).1) := by
        unfold posDirPoly
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have hm := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (by omega : 0 < n)
        have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
        dsimp only [b_sh, Function.comp_apply, t_shift]
        rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]
        congr 2
        push_cast
        ring
      rw [heq, norm_posDirPoly_star_eq, ← hVeq]
      exact hD (e.symm (idx j)).1
    have hI' : InIcc T₀ (t_shift ∘ idx) := fun j => hI_sh (idx j)
    have hkp := hKP N R' σ b_sh (t_shift ∘ idx) hN hσ1 hσ2 hb_sh hI' hS' hV_sh
    have h2d : 2 * T₀ ^ η + 2 ≤ 4 * T₀ ^ η := by linarith
    have hT₀_pow : T₀ ^ η ≤ (N : ℝ) ^ (2 * η) := by
      dsimp [T₀]
      rw [← Real.rpow_mul hNpos.le]
      exact rpow_mono_of_one_le hN1 (by linarith)
    calc (Sk.card : ℝ)
        ≤ (2 * T₀ ^ η + 2) * (R' : ℝ) := hR'le
      _ ≤ (4 * (N : ℝ) ^ (2 * η)) * (C_kp * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 28 * η)) :=
          mul_le_mul (by linarith) hkp (by positivity) (by positivity)
      _ = 4 * C_kp * ((N : ℝ) ^ (2 * η) * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 28 * η)) := by ring
      _ = 4 * C_kp * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 30 * η) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
  -- Sum over the `K_tiles` tiles
  have hR_sum : (R : ℝ) ≤ (K_tiles : ℝ) * (4 * C_kp * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 30 * η)) := by
    have hc1 : R ≤ ∑ k ∈ Finset.range K_tiles, (tileSet k).card := by
      calc R = (Finset.univ : Finset (Fin R)).card := by simp
        _ ≤ ((Finset.range K_tiles).biUnion tileSet).card := Finset.card_le_card htile_cov
        _ ≤ ∑ k ∈ Finset.range K_tiles, (tileSet k).card := Finset.card_biUnion_le
    have hc2 : (R : ℝ) ≤ ∑ k ∈ Finset.range K_tiles, ((tileSet k).card : ℝ) := by
      exact_mod_cast hc1
    calc (R : ℝ)
        ≤ ∑ k ∈ Finset.range K_tiles, ((tileSet k).card : ℝ) := hc2
      _ ≤ ∑ _k ∈ Finset.range K_tiles, (4 * C_kp * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 30 * η)) :=
          Finset.sum_le_sum htile_bound
      _ = (K_tiles : ℝ) * (4 * C_kp * (N : ℝ) ^ ((18 - 20 * σ) / 5 + 30 * η)) := by
          simp [nsmul_eq_mul]
  have hK_le : (K_tiles : ℝ) ≤ T / T₀ + 1 := by
    have := Nat.ceil_lt_add_one (div_nonneg hTpos.le hT₀_pos.le)
    linarith
  have hV4 : V ^ 4 = (N : ℝ) ^ (4 * σ) := by
    rw [hVeq, ← Real.rpow_natCast ((N : ℝ) ^ σ) 4, ← Real.rpow_mul hNpos.le]
    congr 1; push_cast; ring
  have hpow1 : (N : ℝ) ^ ((18 - 20 * σ) / 5) = (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 := by
    rw [hV4, ← Real.rpow_sub hNpos]; congr 1; ring
  have hpow2 : (T / T₀) * (N : ℝ) ^ ((18 - 20 * σ) / 5) = T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4 := by
    rw [hV4]
    dsimp [T₀]
    have hdiv : (N : ℝ) ^ ((18 - 20 * σ) / 5) / (N : ℝ) ^ ((6 : ℝ) / 5) =
        (N : ℝ) ^ ((12 : ℝ) / 5) / (N : ℝ) ^ (4 * σ) := by
      rw [← Real.rpow_sub hNpos, ← Real.rpow_sub hNpos]; congr 1; ring
    calc (T / (N : ℝ) ^ ((6 : ℝ) / 5)) * (N : ℝ) ^ ((18 - 20 * σ) / 5)
        = T * ((N : ℝ) ^ ((18 - 20 * σ) / 5) / (N : ℝ) ^ ((6 : ℝ) / 5)) := by ring
      _ = T * ((N : ℝ) ^ ((12 : ℝ) / 5) / (N : ℝ) ^ (4 * σ)) := by rw [hdiv]
      _ = T * (N : ℝ) ^ ((12 : ℝ) / 5) / (N : ℝ) ^ (4 * σ) := by ring
  have hNeps : (N : ℝ) ^ (30 * η) ≤ ((N : ℝ) * T) ^ ε := by
    calc (N : ℝ) ^ (30 * η)
        ≤ (N : ℝ) ^ ε := rpow_mono_of_one_le hN1 (by linarith)
      _ ≤ ((N : ℝ) * T) ^ ε := Real.rpow_le_rpow hNpos.le (by nlinarith) hε.le
  have hC8 : 4 * C_kp ≤ C_GM := by
    have : 8 * C_kp ≤ C_GM := le_max_right _ _
    linarith
  have hsplit : (N : ℝ) ^ ((18 - 20 * σ) / 5 + 30 * η) =
      (N : ℝ) ^ (30 * η) * (N : ℝ) ^ ((18 - 20 * σ) / 5) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  calc (R : ℝ)
      ≤ (T / T₀ + 1) * (4 * C_kp * ((N : ℝ) ^ (30 * η) * (N : ℝ) ^ ((18 - 20 * σ) / 5))) := by
        rw [← hsplit]
        exact hR_sum.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    _ = (4 * C_kp * (N : ℝ) ^ (30 * η)) *
          ((T / T₀) * (N : ℝ) ^ ((18 - 20 * σ) / 5) + (N : ℝ) ^ ((18 - 20 * σ) / 5)) := by ring
    _ = (4 * C_kp * (N : ℝ) ^ (30 * η)) *
          (T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4 + (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4) := by
        rw [hpow2, hpow1]
    _ ≤ (C_GM * ((N : ℝ) * T) ^ ε) * RHS_base := by
        apply mul_le_mul (mul_le_mul hC8 hNeps (by positivity) hCGM.le)
        · dsimp [RHS_base]; linarith [show 0 ≤ (N : ℝ) ^ 2 / V ^ 2 by positivity]
        · positivity
        · positivity

/-- Main three-clause theorem matching the frozen target verbatim. -/
theorem guth_maynard_pillar_main :
    (∃ C_MV C_H : ℝ, 0 < C_MV ∧ 0 < C_H ∧
      ∀ (N R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → 2 ≤ T → (∀ i : Fin R, t i ∈ Set.Icc 0 T) →
        (∀ i j : Fin R, i ≠ j → 1 ≤ |t i - t j|) →
        let D : ℝ → ℂ := fun τ => Finset.sum (Finset.Icc (N + 1) (2 * N))
          (fun n => a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I))
        let G : ℝ := Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => ‖a n‖ ^ 2)
        Finset.sum Finset.univ (fun i : Fin R => ‖D (t i)‖ ^ 2) ≤ C_MV * ((N : ℝ) + T) * G ∧
        (∀ V : ℝ, 0 < V → (∀ i : Fin R, V ≤ ‖D (t i)‖) →
          (R : ℝ) ≤ C_H * ((N : ℝ) * G / V ^ 2 +
            T * (N : ℝ) * G ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C_GM : ℝ, 0 < C_GM ∧
      ∀ (N R : ℕ) (T V : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → 2 ≤ T → 0 < V →
        (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖a n‖ ≤ 1) →
        (∀ i : Fin R, t i ∈ Set.Icc 0 T) →
        (∀ i j : Fin R, i ≠ j → 1 ≤ |t i - t j|) →
        (∀ i : Fin R, V ≤ ‖Finset.sum (Finset.Icc (N + 1) (2 * N))
          (fun n => a n * ((n : ℝ) : ℂ) ^ (-(t i : ℂ) * Complex.I))‖) →
        (R : ℝ) ≤ C_GM * ((N : ℝ) * T) ^ ε *
          ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 +
            T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C_ZD : ℝ, 0 < C_ZD ∧
      ∀ (σ T : ℝ), (1 : ℝ) / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
        tsum (fun ρ : {ρ : ℂ // σ ≤ ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} =>
          ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)) ≤
          C_ZD * T ^ ((30 : ℝ) * (1 - σ) / 13 + ε)) := by
  refine ⟨?_, gm_clause, zd_clause⟩
  obtain ⟨C_MV, hCMV, hMV⟩ := mv_bound
  obtain ⟨C_H, hCH, hH⟩ := huxley_bound
  refine ⟨C_MV, C_H, hCMV, hCH, ?_⟩
  intro N R T a t hN hT hI hS
  exact ⟨hMV N R T a t hN hT hI hS, fun V hV hD => hH N R T a t hN hT hI hS V hV hD⟩

end
end GMProof

theorem Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues : (by
  classical
  exact (∃ C_MV C_H : ℝ, 0 < C_MV ∧ 0 < C_H ∧ ∀ (N R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ), 2 ≤ N → 2 ≤ T → (∀ i : Fin R, t i ∈ Set.Icc 0 T) → (∀ i j : Fin R, i ≠ j → 1 ≤ |t i - t j|) → let D : ℝ → ℂ := fun τ => Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I)); let G : ℝ := Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => ‖a n‖ ^ 2); Finset.sum Finset.univ (fun i : Fin R => ‖D (t i)‖ ^ 2) ≤ C_MV * ((N : ℝ) + T) * G ∧ (∀ V : ℝ, 0 < V → (∀ i : Fin R, V ≤ ‖D (t i)‖) → (R : ℝ) ≤ C_H * ((N : ℝ) * G / V ^ 2 + T * (N : ℝ) * G ^ 3 * (Real.log ((N : ℝ) * T)) ^ 2 / V ^ 6))) ∧ (∀ ε : ℝ, 0 < ε → ∃ C_GM : ℝ, 0 < C_GM ∧ ∀ (N R : ℕ) (T V : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ), 2 ≤ N → 2 ≤ T → 0 < V → (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖a n‖ ≤ 1) → (∀ i : Fin R, t i ∈ Set.Icc 0 T) → (∀ i j : Fin R, i ≠ j → 1 ≤ |t i - t j|) → (∀ i : Fin R, V ≤ ‖Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => a n * ((n : ℝ) : ℂ) ^ (-(t i : ℂ) * Complex.I))‖) → (R : ℝ) ≤ C_GM * ((N : ℝ) * T) ^ ε * ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ ((18 : ℝ) / 5) / V ^ 4 + T * (N : ℝ) ^ ((12 : ℝ) / 5) / V ^ 4)) ∧ (∀ ε : ℝ, 0 < ε → ∃ C_ZD : ℝ, 0 < C_ZD ∧ ∀ (σ T : ℝ), (1 : ℝ) / 2 ≤ σ → σ ≤ 1 → 2 ≤ T → tsum (fun ρ : {ρ : ℂ // σ ≤ ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0} => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)) ≤ C_ZD * T ^ ((30 : ℝ) * (1 - σ) / 13 + ε))) := by
  classical
  exact GMProof.guth_maynard_pillar_main
