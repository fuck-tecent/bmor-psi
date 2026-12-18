import Conjectures.Erdos.P269.Part28
noncomputable section
/- Inlined local module SourcePolarityQuantitativeGrid. -/
section




/-! Explicit denominator and margin for the signed source perturbation grid. -/
namespace Erdos269Proof

open Matrix
open scoped BigOperators

theorem sourceSlack_weights_bound_of_active_matrix {R : Type*} [DecidableEq R] {k : ℕ}
    (rows : R → (Fin k → ℝ) →L[ℝ] ℝ) (I : Finset R) (index : Fin k ≃ I)
    (hI : Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I))
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    (hentries : ∀ j a, |rows j (Pi.single a (1 : ℝ))| ≤ B)
    (hdet : δ ≤ |(LinearMap.toMatrix' (LinearMap.pi
      (fun a : Fin k => (rows (index a)).toLinearMap))).det|) (j : R) :
    (∑ i ∈ I, |rows j (sourceRay (fun a => (rows a).toLinearMap) I i)|) ≤
      (I.card : ℝ) * (k * ((Nat.factorial k : ℝ) * B ^ k / δ * B)) := by
  let f := LinearMap.pi (fun a : Fin k => (rows (index a)).toLinearMap)
  let A := LinearMap.toMatrix' f
  let C : ℝ := (Nat.factorial k : ℝ) * B ^ k / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA (a b : Fin k) : |A a b| ≤ B := by
    rw [show A a b = f (Pi.single b (1 : ℝ)) a by exact LinearMap.toMatrix'_apply f a b]
    exact hentries _ _
  calc
    _ ≤ ∑ _i ∈ I, (k : ℝ) * (C * B) := by
      apply Finset.sum_le_sum
      intro i hi
      let v := sourceRay (fun a => (rows a).toLinearMap) I i
      let b : Fin k → ℝ := fun a => if (index a : R) = i then -1 else 0
      have hv : A *ᵥ v = b := by
        change (LinearMap.toMatrix' f) *ᵥ v = b
        rw [LinearMap.toMatrix'_mulVec]
        funext a
        exact sourceRay_eval (fun a => (rows a).toLinearMap) I hI hi (index a).property
      have hb (a : Fin k) : |b a| ≤ B := by
        by_cases he : (index a : R) = i <;> simp [b, he, hB, zero_le_one.trans hB]
      have hcoord (a : Fin k) : |v a| ≤ C := by
        simpa only [Fintype.card_fin] using source_cramer_coordinate_bound A b v hv hδ hdet hA hb a
      have hrep : v = ∑ a, v a • Pi.single a (1 : ℝ) := by
        funext a
        simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
      have heval : rows j v = ∑ a, v a * rows j (Pi.single a (1 : ℝ)) := by
        conv_lhs => rw [hrep]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [show sourceRay (fun a => (rows a).toLinearMap) I i = v from rfl, heval]
      calc
        _ ≤ ∑ a, |v a * rows j (Pi.single a (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin k, C * B := by
          apply Finset.sum_le_sum
          intro a _
          rw [abs_mul]
          exact mul_le_mul (hcoord a) (hentries j a) (abs_nonneg _) hC
        _ = _ := by simp
    _ = _ := by simp [C]

theorem sourcePerturbation_rational_grid_bounded {R E : Type*}
    [Fintype R] [DecidableEq R] [Nonempty R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (tag : R → GateBoundary) {gap W : ℝ}
    (hgap : 0 < gap) (hW : 0 ≤ W)
    (hweights : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ j ∉ I, (∑ i ∈ I, |(rows j) (sourceRay (fun k => (rows k).toLinearMap) I i)|) ≤ W) :
    let N := Fintype.card (Finset R × R) + 1
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ 1 + max 1 (2 * N * (W + 1) / gap) ∧
      ∃ numerator : R → ℤ,
        let shift := fun j => (numerator j : ℝ) / (D : ℝ)
        (∀ j, 1 ≤ (numerator j).natAbs ∧ (numerator j).natAbs ≤ N ∧ |shift j| ≤ gap / 2) ∧
        (∀ j, match tag j with | .strict => shift j < 0 | .weak => 0 < shift j) ∧
        ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
          ∀ j ∉ I, (D : ℝ)⁻¹ / 3 ≤ |sourceSlack rows shift I j| ∧
            |sourceSlack rows shift I j| ≤ gap / 2 := by
  classical
  let linearRows := fun j => (rows j).toLinearMap
  let tests := (Finset.univ : Finset (Finset R × R)).filter
    (fun p => Function.Bijective (sourceRowMap linearRows p.1) ∧ p.2 ∉ p.1)
  let N := Fintype.card (Finset R × R) + 1
  let M : ℝ := max 1 (2 * N * (W + 1) / gap)
  let D := ⌈M⌉₊
  have hM : 1 ≤ M := le_max_left _ _
  have hMD : M ≤ (D : ℝ) := Nat.le_ceil _
  have hDreal : 0 < (D : ℝ) := zero_lt_one.trans_le (hM.trans hMD)
  have hD : 0 < D := by exact_mod_cast hDreal
  have hDupper : (D : ℝ) ≤ 1 + M := by
    simpa only [add_comm] using (Nat.ceil_lt_add_one (zero_le_one.trans hM)).le
  let q : ℝ := (D : ℝ)⁻¹
  let δ : ℝ := (N : ℝ) / D
  have hq : 0 < q := inv_pos.mpr hDreal
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδbudget : δ * (W + 1) ≤ gap / 2 := by
    have hbound := (div_le_iff₀ hgap).mp ((le_max_right 1 _).trans hMD)
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hDreal]
    linarith only [hbound]
  have hδsmall : δ ≤ gap / 2 := (le_mul_of_one_le_right hδ (by linarith)).trans hδbudget
  let weight (p : Finset R × R) (i : R) := -(rows p.2) (sourceRay linearRows p.1 i)
  let idx (i : R) (a : Fin N) : ℤ := match tag i with
    | .strict => -((a.val + 1 : ℕ) : ℤ)
    | .weak => ((a.val + 1 : ℕ) : ℤ)
  let position (i : R) (a : Fin N) : ℝ := (idx i a : ℝ) / (D : ℝ)
  have hidxAbs (i : R) (a : Fin N) : (idx i a).natAbs = a.val + 1 := by
    cases hi : tag i <;> simp only [idx, hi, Int.natAbs_neg, Int.natAbs_natCast]
  have hlocal (i : R) (a : Fin N) : |position i a| ≤ δ := by
    have ha : (a.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    have ha' : |(idx i a : ℝ)| = (a.val : ℝ) + 1 := by
      simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_add, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ℝ)) (hidxAbs i a)
    change |(idx i a : ℝ) / (D : ℝ)| ≤ δ
    rw [abs_div, abs_of_pos hDreal, ha']
    exact div_le_div_of_nonneg_right ha hDreal.le
  have hseparated (i : R) (a b : Fin N) (hab : a ≠ b) : q ≤ |position i a - position i b| := by
    have hidx : idx i a ≠ idx i b := by
      have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
      intro h
      have hsame := congrArg Int.natAbs h
      rw [hidxAbs, hidxAbs] at hsame
      exact hval (by omega)
    have hnat : 1 ≤ (idx i a - idx i b).natAbs :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr hidx)
    have habs : (1 : ℝ) ≤ |(idx i a : ℝ) - (idx i b : ℝ)| := by
      have hc : (1 : ℝ) ≤ ((idx i a - idx i b).natAbs : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using hc
    change q ≤ |(idx i a : ℝ) / (D : ℝ) - (idx i b : ℝ) / (D : ℝ)|
    rw [← sub_div, abs_div, abs_of_pos hDreal]
    exact (one_div (D : ℝ)).symm.le.trans (div_le_div_of_nonneg_right habs hDreal.le)
  have hsize : tests.card < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_le_univ _)
  obtain ⟨choice, hchoice⟩ := affine_chamber_grid tests Prod.snd Prod.fst position weight
    (fun _ => 0) hq hsize (fun p hp => (Finset.mem_filter.mp hp).2.2) hseparated
  let numerator := fun j => idx j (choice j)
  refine ⟨D, hD, hDupper, numerator, ?_, ?_, ?_⟩
  · intro j
    have hn : (numerator j).natAbs = (choice j).val + 1 := hidxAbs j (choice j)
    rw [hn]
    exact ⟨by omega, (choice j).isLt, (hlocal j (choice j)).trans hδsmall⟩
  · intro j
    have hpos : 0 < ((choice j).val : ℝ) + 1 := by positivity
    cases hj : tag j <;> simp only [numerator, idx, hj] <;> push_cast
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hDreal
    · exact div_pos hpos hDreal
  · intro I hI j hj
    have ht : (I, j) ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hj⟩
    have hs := hchoice (I, j) ht
    simp only [zero_add] at hs
    rw [sourceSlack_row_expansion rows _ I hI j]
    refine ⟨hs, ?_⟩
    have hw : (∑ i ∈ I, |weight (I, j) i|) ≤ W := by
      simpa only [weight, abs_neg] using hweights I hI j hj
    let shift := fun i => position i (choice i)
    have hsum : |∑ i ∈ I, weight (I, j) i * shift i| ≤ δ * ∑ i ∈ I, |weight (I, j) i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        rw [abs_mul, mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hlocal i (choice i)) (abs_nonneg _))
    change |shift j - ∑ i ∈ I, weight (I, j) i * shift i| ≤ _
    calc
      _ ≤ |shift j| + |∑ i ∈ I, weight (I, j) i * shift i| := abs_sub _ _
      _ ≤ δ + δ * (∑ i ∈ I, |weight (I, j) i|) := add_le_add (hlocal j (choice j)) hsum
      _ ≤ δ * (W + 1) := by
        rw [mul_add, mul_one]
        linarith only [mul_le_mul_of_nonneg_left hw hδ]
      _ ≤ gap / 2 := hδbudget




end Erdos269Proof

end

/- Inlined local module MainFilterInitialRootGrid. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The initial crossing geometry has an explicit signed rational grid. -/
namespace Erdos269Proof

open Matrix
open scoped BigOperators Classical

private theorem rootGrid_active_det_lower {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin k) ℤ) {D : ℕ} (hD : 0 < D) (hdet : A.det ≠ 0)
    (hentry : ∀ a b, A a b = (N a b : ℝ) / (D : ℝ)) :
    (D : ℝ)⁻¹ ^ k ≤ |A.det| := by
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hA : A = (D : ℝ)⁻¹ • N.map (Int.castRingHom ℝ) := by
    ext a b
    rw [hentry]
    change (N a b : ℝ) / (D : ℝ) = (D : ℝ)⁻¹ * (N a b : ℝ)
    rw [div_eq_mul_inv, mul_comm]
  have hN : N.det ≠ 0 := by
    intro hzero
    apply hdet
    rw [hA, Matrix.det_smul, ← integer_matrix_det_cast, hzero, Int.cast_zero, mul_zero]
  rw [hA, Matrix.det_smul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hDreal.le) _),
    Fintype.card_fin]
  exact le_mul_of_one_le_right (pow_nonneg (inv_nonneg.mpr hDreal.le) _) (integer_matrix_det_abs_lower N hN)

theorem sourceGrid_from_integer_normals {R : Type*}
    [Fintype R] [DecidableEq R] [Nonempty R] {k : ℕ}
    (rows : R → (Fin k → ℝ) →L[ℝ] ℝ) (tag : R → GateBoundary)
    (N : R → Fin k → ℤ) {D : ℕ} (hD : 0 < D) {B g : ℝ}
    (hB : 1 ≤ B) (hg : 0 < g)
    (hentry : ∀ l j, rows l (Pi.single j 1) = (N l j : ℝ) / (D : ℝ))
    (hheight : ∀ l j, |rows l (Pi.single j 1)| ≤ B) :
    let t := Fintype.card (Finset R × R) + 1
    let W := (k : ℝ) * (k * ((Nat.factorial k : ℝ) * B ^ k / ((D : ℝ)⁻¹ ^ k) * B))
    ∃ Q : ℕ, 0 < Q ∧ (Q : ℝ) ≤ 1 + max 1 (2 * t * (W + 1) / g) ∧
      ∃ numerator : R → ℤ,
        let shift := fun l => (numerator l : ℝ) / (Q : ℝ)
        (∀ l, 1 ≤ (numerator l).natAbs ∧ (numerator l).natAbs ≤ t ∧ |shift l| ≤ g / 2) ∧
        (∀ l, match tag l with | .strict => shift l < 0 | .weak => 0 < shift l) ∧
        ∀ I, Function.Bijective (sourceRowMap (fun l => (rows l).toLinearMap) I) →
          ∀ l ∉ I, (Q : ℝ)⁻¹ / 3 ≤ |sourceSlack rows shift I l| ∧
            |sourceSlack rows shift I l| ≤ g / 2 := by
  let δ := (D : ℝ)⁻¹ ^ k
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := pow_pos (inv_pos.mpr hDreal) _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  apply sourcePerturbation_rational_grid_bounded rows tag hg (by positivity)
  intro I hI l _
  let allRows := fun l => (rows l).toLinearMap
  have hcard : Fintype.card I = k := by
    have h := (LinearEquiv.ofBijective (sourceRowMap allRows I) hI).finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
  let idx : Fin k ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  let f := LinearMap.pi (fun j : Fin k => allRows (idx j))
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply hI.1
      funext j
      have he := congrFun hxy (idx.symm j)
      change allRows (idx (idx.symm j)) x = allRows (idx (idx.symm j)) y at he
      change allRows j x = allRows j y
      simpa only [Equiv.apply_symm_apply] using he
    · intro y
      obtain ⟨x,hx⟩ := hI.2 (fun j => y (idx.symm j))
      refine ⟨x,?_⟩
      funext j
      have he := congrFun hx (idx j)
      change allRows (idx j) x = y (idx.symm (idx j)) at he
      change allRows (idx j) x = y j
      simpa only [Equiv.symm_apply_apply] using he
  let e := LinearEquiv.ofBijective f hbij
  have hcomp : e.symm.toLinearMap.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  have hd : (LinearMap.toMatrix' f).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_left_inverse (B := LinearMap.toMatrix' e.symm.toLinearMap)
    rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  have hA (a b : Fin k) : (LinearMap.toMatrix' f) a b = (N (idx a) b : ℝ) / D := by
    rw [LinearMap.toMatrix'_apply]
    exact hentry _ _
  have hlower := rootGrid_active_det_lower _ (fun a b => N (idx a) b) hD hd hA
  have hweights := sourceSlack_weights_bound_of_active_matrix rows I idx hI hB hδ hheight hlower l
  have hcard' : I.card = k := by simpa only [Fintype.card_coe] using hcard
  simpa only [hcard', δ] using hweights

theorem mainRootCrossingRaw_denominator {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    (a : ι → ℤ) {D : ℕ} (hD : 0 < D) (i : ι)
    (box : {j : ι // j ≠ i} → MainFilterAxis)
    (d z : {j : ι // j ≠ i} → ℤ) (e f n m : ℤ) (x : X)
    (label : SourceRootCrossingRow {j : ι // j ≠ i}) :
    let logs := fun j => (a j : ℝ) / (D : ℝ)
    let code := mainRootCrossingLogValue logs i d z e f n m label
    sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X label
      (((z,n),x),m) = (((D : ℤ) * mainRootCrossingAxisValue box z m label +
        ∑ j, code j * a j : ℤ) : ℝ) / (D : ℝ) := by
  let logs := fun j => (a j : ℝ) / (D : ℝ)
  let code := mainRootCrossingLogValue logs i d z e f n m label
  let scalar := mainRootCrossingAxisValue box z m label
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  dsimp only
  rw [mainRootCrossingRaw_value]
  change (scalar : ℝ) + (∑ j, (code j : ℝ) * ((a j : ℝ) / D)) =
    ((((D : ℤ) * scalar + ∑ j, code j * a j : ℤ) : ℝ) / D)
  push_cast
  rw [add_div, mul_comm (D : ℝ), mul_div_cancel_right₀ _ hDreal, Finset.sum_div]
  simp only [mul_div_assoc]

theorem mainInitialRoot_rational_grid {ι X R : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Fintype R] [DecidableEq R] [Nonempty R]
    (a : ι → ℤ) {D : ℕ} (hD : 0 < D) (i : ι)
    {L : Submodule ℤ (((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ)}
    (own : X →ₗ[ℤ] ℤ) {k : ℕ}
    (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L
      (sourceRootOwnProjection own)).rangeRestrict.ker)
    (box : {j : ι // j ≠ i} → MainFilterAxis) (d : {j : ι // j ≠ i} → ℤ)
    (e f D₀ : ℤ) (hD₀ : ∀ p : (X × ℤ) × ℤ, D₀ • p ∈
      (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    (label : R → SourceRootCrossingRow {j : ι // j ≠ i})
    {B g : ℝ} (hB : 1 ≤ B) (hg : 0 < g) :
    let logs := fun j => (a j : ℝ) / (D : ℝ)
    let raw := sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X
    let tag := sourceRootCrossingBoundary box ∘ label
    let staged := fun l => sourceRootStageGate sectionMap basis (raw (label l)) D₀ hD₀ (tag l)
    let rows := fun l => (staged l).row.toContinuousLinearMap
    let t := Fintype.card (Finset R × R) + 1
    let W := (k : ℝ) * (k * ((Nat.factorial k : ℝ) * B ^ k / ((D : ℝ)⁻¹ ^ k) * B))
    (∀ l j, |raw (label l) ((basis j : L) : ((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ)| ≤ B) →
    ∃ Q : ℕ, 0 < Q ∧ (Q : ℝ) ≤ 1 + max 1 (2 * t * (W + 1) / g) ∧
      ∃ numerator : R → ℤ,
        let shift := fun l => (numerator l : ℝ) / (Q : ℝ)
        (∀ l, 1 ≤ (numerator l).natAbs ∧ (numerator l).natAbs ≤ t ∧ |shift l| ≤ g / 2) ∧
        (∀ l, match tag l with | .strict => shift l < 0 | .weak => 0 < shift l) ∧
        ∀ I, Function.Bijective (sourceRowMap (fun l => (rows l).toLinearMap) I) →
          ∀ l ∉ I, (Q : ℝ)⁻¹ / 3 ≤ |sourceSlack rows shift I l| ∧
            |sourceSlack rows shift I l| ≤ g / 2 := by
  let logs := fun j => (a j : ℝ) / (D : ℝ)
  let raw := sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X
  let tag := sourceRootCrossingBoundary box ∘ label
  let staged := fun l => sourceRootStageGate sectionMap basis (raw (label l)) D₀ hD₀ (tag l)
  let rows := fun l => (staged l).row.toContinuousLinearMap
  dsimp only
  intro hheight
  have hnormal (l : R) (j : Fin k) : rows l (Pi.single j 1) = raw (label l) ((basis j : L) : _) := by
    change (staged l).row (Pi.single j 1) = _
    simp [staged, sourceRootStageGate, Pi.single_apply, smul_eq_mul, mul_ite]
  have hden (l : R) (j : Fin k) : ∃ n : ℤ, rows l (Pi.single j 1) = (n : ℝ) / (D : ℝ) := by
    rw [hnormal]
    let v := ((basis j : L) : ((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ)
    change ∃ n : ℤ, raw (label l) v = _
    let u := mainRootCrossingAxisValue box v.1.1.1 v.2 (label l)
    let z := mainRootCrossingLogValue logs i d v.1.1.1 e f v.1.1.2 v.2 (label l)
    exact ⟨(D : ℤ) * u + ∑ j, z j * a j,
      mainRootCrossingRaw_denominator a hD i box d v.1.1.1 e f v.1.1.2 v.2 v.1.2 (label l)⟩
  choose N hN using hden
  exact sourceGrid_from_integer_normals rows tag N hD hB hg hN (fun l j => by
    rw [hnormal]
    exact hheight l j)

theorem mainInitialRoot_endpoint_order_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (d : {j : ι // j ≠ i} → ℤ) (e : ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hd : ∀ j, |(d j : ℝ)| ≤ H) (he : |(e : ℝ)| ≤ H) (j : ι) :
    |(((mainLogCoefficients Subtype.val d - Pi.single i e : ι → ℤ) j) : ℝ)| ≤
      mainGlobalCrossingHeight (Fintype.card ι) H := by
  let J := {j : ι // j ≠ i}
  have hcard : Fintype.card J ≤ Fintype.card ι :=
    Fintype.card_le_of_injective (Subtype.val : J → ι) Subtype.val_injective
  have ha := mainLogCoefficients_abs_le (Subtype.val : J → ι) d hH hd j
  have hb : |(((Pi.single i e : ι → ℤ) j) : ℝ)| ≤ H := by
    by_cases hj : j = i
    · simpa [hj] using he
    · simpa [hj] using hH
  simp only [Pi.sub_apply, Int.cast_sub]
  refine (abs_sub _ _).trans ((add_le_add ha hb).trans ?_)
  have hT := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
    (Fintype.card J : ℝ) ≤ Fintype.card ι) hH
  unfold mainGlobalCrossingHeight
  nlinarith only [hT, hH, sq_nonneg H, Nat.cast_nonneg (α := ℝ) (Fintype.card ι),
    mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hH,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg H)]

theorem mainInitialRoot_signed_gate_on_fiber {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup X] {primes : ι → ℕ}
    {approximation : ι → ℚ} {B gap g shift : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation B gap) (hgap : 0 < gap)
    (hg : 0 < g) (hg1 : g ≤ 1) (hgg : g ≤ gap / 2)
    (i : ι) {L : Submodule ℤ (((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ)}
    (own : X →ₗ[ℤ] ℤ) {k : ℕ}
    (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (hsec : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.comp
      sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L
      (sourceRootOwnProjection own)).rangeRestrict.ker)
    (box : {j : ι // j ≠ i} → MainFilterAxis) (d : {j : ι // j ≠ i} → ℤ)
    (e f : ℤ) {D₀ : ℤ} (hD₀ : D₀ ≠ 0)
    (hD : ∀ p : (X × ℤ) × ℤ, D₀ • p ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    (label : SourceRootCrossingRow {j : ι // j ≠ i}) (x : X) (h m : ℤ) (c : Fin k → ℤ)
    (hm : ((x,h),m) ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range) :
    let logs := fun j => Real.log (primes j)
    let rounded := fun j => (approximation j : ℝ)
    let p := sourceRootAugmentProjection L (sourceRootOwnProjection own)
    let a := ((integerFiberCoordinates p.rangeRestrict sectionMap hsec ⟨((x,h),m),hm⟩ basis).symm c : L)
    let z := (a : ((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ).1.1.1
    let tag := sourceRootCrossingBoundary box label
    let stage := fun (l : ι → ℝ) => sourceRootStageGate sectionMap basis
      (sourceRootCrossingRaw (l ∘ Subtype.val) box (l i) (l i * f) d e X label) D₀ hD tag
    (∀ j, |(mainRootCrossingLogValue logs i d z e f (own x + h) m label j : ℝ)| ≤ B) →
    (∀ j, |(((mainLogCoefficients Subtype.val d - Pi.single i e : ι → ℤ) j) : ℝ)| ≤ B) →
    |shift| ≤ g / 2 → (match tag with | .strict => shift < 0 | .weak => 0 < shift) →
    ((stage logs).holds x c h m ↔
      sourceRowValue (stage rounded).row (stage rounded).base (stage rounded).own (stage rounded).scale
        x c h m ≤ shift) := by
  let logs := fun j => Real.log (primes j)
  let rounded := fun j => (approximation j : ℝ)
  let p := sourceRootAugmentProjection L (sourceRootOwnProjection own)
  let a := ((integerFiberCoordinates p.rangeRestrict sectionMap hsec ⟨((x,h),m),hm⟩ basis).symm c : L)
  let z := (a : ((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ).1.1.1
  let tag := sourceRootCrossingBoundary box label
  let raw (l : ι → ℝ) := sourceRootCrossingRaw (l ∘ Subtype.val) box (l i) (l i * f) d e X label
  let stage (l : ι → ℝ) := sourceRootStageGate sectionMap basis (raw l) D₀ hD tag
  dsimp only
  intro hcode horderHeight hs htag
  have ha : p a = ((x,h),m) := congrArg Subtype.val
    ((integerFiberCoordinates p.rangeRestrict sectionMap hsec ⟨((x,h),m),hm⟩ basis).symm c).property
  have htuple := sourceRootAugmentProjection_fiber_tuple own a x h m ha
  have heval (l : ι → ℝ) : sourceRowValue (stage l).row (stage l).base (stage l).own (stage l).scale x c h m =
      raw l (((z,own x + h),x),m) := by
    have he := sourceRootStageGate_raw_value_on_fiber sectionMap hsec basis (raw l) hD₀ hD tag x h m c hm
    dsimp only at he htuple
    exact he.trans (congrArg (raw l) htuple)
  have horder : mainLogRow (logs ∘ Subtype.val) d ≤ logs i * (e : ℝ) ↔
      mainLogRow (rounded ∘ Subtype.val) d ≤ rounded i * (e : ℝ) := by
    simpa only [mul_comm (e : ℝ)] using
      hagree.main_crossing_endpoint_order Subtype.val i d e horderHeight
  have hcodeEq : mainRootCrossingLogValue rounded i d z e f (own x + h) m label =
      mainRootCrossingLogValue logs i d z e f (own x + h) m label := by
    cases label <;> simp only [mainRootCrossingLogValue, horder]
  change (stage logs).holds x c h m ↔ sourceRowValue (stage rounded).row (stage rounded).base
    (stage rounded).own (stage rounded).scale x c h m ≤ shift
  unfold SourceStageGate.holds
  rw [heval logs, heval rounded]
  have hv := mainRootCrossingRaw_value rounded i box d z e f (own x + h) m x label
  change raw rounded _ = _ at hv
  rw [hv, hcodeEq]
  exact hagree.mainRootCrossing_exact_signed_gate hgap hg hg1 hgg i box d z e f (own x + h) m x label
    hcode hs htag






end Erdos269Proof

end

/- Inlined local module SourceStageRationalVertexSlack. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A denominator shared by rational normals and intercepts separates every unused vertex slack. -/
namespace Erdos269Proof

open Matrix
open scoped BigOperators

theorem sourceRationalActiveSlack_separation {R : Type*} [DecidableEq R] {k : ℕ}
    (rows : R → (Fin k → ℝ) →L[ℝ] ℝ) (rhs : R → ℝ) (N : R → Fin k → ℤ) (b : R → ℤ)
    {D : ℕ} (hD : 0 < D) {B : ℝ} (hB : 1 ≤ B)
    (hrow : ∀ l j, (N l j : ℝ) = (D : ℝ) * rows l (Pi.single j 1))
    (hrhs : ∀ l, (b l : ℝ) = (D : ℝ) * rhs l)
    (hheight : ∀ l j, |rows l (Pi.single j 1)| ≤ B)
    (I : Finset R) (hI : Function.Bijective (sourceRowMap (fun l => (rows l).toLinearMap) I)) (l : R) :
    sourceSlack rows rhs I l = 0 ∨
      ((D : ℝ) * ((Nat.factorial k : ℝ) * ((D : ℝ) * B) ^ k))⁻¹ ≤ |sourceSlack rows rhs I l| := by
  classical
  by_cases hzero : sourceSlack rows rhs I l = 0
  · exact Or.inl hzero
  right
  let linearRows := fun l => (rows l).toLinearMap
  let vertex := sourceApex linearRows rhs I
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hcard : Fintype.card I = k := by
    have h := (LinearEquiv.ofBijective (sourceRowMap linearRows I) hI).finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h.symm
  let index : Fin k ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  let A : Matrix (Fin k) (Fin k) ℤ := fun i => N (index i)
  let AR := A.map (Int.castRingHom ℝ)
  let u : Fin k → ℤ := fun i => b (index i)
  let uR : Fin k → ℝ := fun i => (u i : ℝ)
  have hEval (r : R) (v : Fin k → ℝ) :
      ∑ j, (N r j : ℝ) * v j = (D : ℝ) * rows r v := by
    have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, hrow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmul (v : Fin k → ℝ) (i : Fin k) :
      (AR *ᵥ v) i = (D : ℝ) * rows (index i) v := hEval (index i) v
  have hdAR : AR.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,hzeroV⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hv
    apply hI.1
    funext j
    have ht := congrFun hzeroV (index.symm j)
    rw [hmul, Equiv.apply_symm_apply] at ht
    have h0 := (mul_eq_zero.mp ht).resolve_left hDreal.ne'
    change rows j v = rows j 0
    simpa only [map_zero] using h0
  have hsolve : AR *ᵥ vertex = uR := by
    funext j
    rw [hmul]
    change (D : ℝ) * linearRows (index j) vertex = (b (index j) : ℝ)
    rw [sourceApex_tight linearRows rhs I hI (index j).property, hrhs]
  have hcramer : AR.cramer uR = AR.det • vertex := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdAR
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hsolve]
  have hcast (j : Fin k) : (A.cramer u j : ℝ) = (A.det : ℝ) * vertex j := by
    rw [Matrix.cramer_apply, integer_matrix_det_cast, Matrix.map_updateCol]
    change (AR.updateCol j uR).det = _
    rw [← Matrix.cramer_apply, hcramer, ← integer_matrix_det_cast]
    rfl
  let num := b l * A.det - ∑ j, N l j * A.cramer u j
  have hnum : (num : ℝ) = (D : ℝ) * (A.det : ℝ) * sourceSlack rows rhs I l := by
    have hdot : (∑ j, (N l j : ℝ) * ((A.det : ℝ) * vertex j)) =
        (A.det : ℝ) * ((D : ℝ) * rows l vertex) := by
      rw [← hEval l vertex, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [num, Int.cast_sub, Int.cast_mul, Int.cast_sum, hcast, hdot, hrhs, sourceSlack, vertex, linearRows]
    ring
  have hdetcast : (A.det : ℝ) ≠ 0 := by rw [integer_matrix_det_cast]; exact hdAR
  have hn : num ≠ 0 := by
    intro hn
    rw [hn, Int.cast_zero] at hnum
    exact (mul_ne_zero (mul_ne_zero hDreal.ne' hdetcast) hzero) hnum.symm
  have hnumLower : (1 : ℝ) ≤ |(num : ℝ)| := by
    have hnumPos : (0 : ℤ) < |num| := abs_pos.mpr hn
    exact_mod_cast (show (1 : ℤ) ≤ |num| by omega)
  have hdetUpper : |(A.det : ℝ)| ≤ (Nat.factorial k : ℝ) * ((D : ℝ) * B) ^ k := by
    have hcoeff (i j : Fin k) : |(A i j : ℝ)| ≤ (D : ℝ) * B := by
      change |(N (index i) j : ℝ)| ≤ (D : ℝ) * B
      rw [hrow, abs_mul, abs_of_pos hDreal]
      exact mul_le_mul_of_nonneg_left (hheight _ _) hDreal.le
    simpa only [Fintype.card_fin] using integer_matrix_det_abs_upper A hcoeff
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [hnum, abs_mul, abs_mul, abs_of_pos hDreal] at hnumLower
  exact hnumLower.trans (by
    rw [mul_comm |sourceSlack rows rhs I l|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdetUpper hDreal.le) (abs_nonneg _))



end Erdos269Proof
end

/- Inlined local module SourceStageRoundedArithmetic. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Common rational coordinates and exact gate signs on a saved source roster. -/
namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def sourceStageGateIntercept {X : Type*} {k : ℕ} (g : SourceStageGate X k)
    (x : X) (h m : ℤ) : ℝ :=
  g.base x + g.own * (h : ℝ) + g.scale * (m : ℝ)

private theorem sourceArithmetic_den_sub {a b : ℚ} {D : ℕ}
    (ha : a.den ∣ D) (hb : b.den ∣ D) : (a - b).den ∣ D :=
  (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha hb)

private theorem sourceArithmetic_int_mul_den {a : ℚ} {D : ℕ} (n : ℤ)
    (ha : a.den ∣ D) : ((n : ℚ) * a).den ∣ D :=
  (Rat.mul_den_dvd _ _).trans (by simpa using ha)

private theorem sourceArithmetic_intercept_den {X P : Type*} {k : ℕ}
    (a : SourceStageRationalLogData X P k) {S : Set X} {D : ℕ} {H : ℝ}
    (ha : a.Bounded S D H) {x : X} (hx : x ∈ S) (h m : ℤ) (p : P) :
    (a.base x p + (h : ℚ) * a.own p + (m : ℚ) * a.scale p).den ∣ D := by
  apply (Rat.add_den_dvd_lcm _ _).trans
  apply Nat.lcm_dvd
  · exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (ha.2.1 x hx p).2
      (sourceArithmetic_int_mul_den h (ha.2.2.1 p).2))
  · exact sourceArithmetic_int_mul_den m (ha.2.2.2 p).2

theorem sourceStageArithmetic_point_coefficients {X P : Type*} {k : ℕ}
    (a : SourceStageRationalLogData X P k) {S : Set X} {D : ℕ} (hD : 0 < D) {H T : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T) (ha : a.Bounded S D H) {x : X} (hx : x ∈ S)
    (z : Fin k → ℤ) (h m : ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ T)
    (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) (p : P) :
    let G := max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H)
    |(a.coefficients x z h m p : ℝ)| ≤ G ∧ ((a.coefficients x z h m p).den : ℝ) ≤ G := by
  simp only [SourceStageRationalLogData.coefficients, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · push_cast
    have hsum : |∑ j, (a.row p j : ℝ) * (z j : ℝ)| ≤ (k : ℝ) * H * T := by
      calc
        _ ≤ ∑ j, |(a.row p j : ℝ) * (z j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, H * T := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (ha.1 p j) (hz j) (abs_nonneg _) hH)
        _ = _ := by simp [mul_assoc]
    have hown : |(h : ℝ) * (a.own p : ℝ)| ≤ T * H := by
      rw [abs_mul]
      exact mul_le_mul hh (ha.2.2.1 p).1 (abs_nonneg _) hT
    have hscale : |(m : ℝ) * (a.scale p : ℝ)| ≤ T * H := by
      rw [abs_mul]
      exact mul_le_mul hm (ha.2.2.2 p).1 (abs_nonneg _) hT
    calc
      _ ≤ ((k : ℝ) * H * T + H + T * H + T * H) :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add hsum (ha.2.1 x hx p).1)) hown)) hscale)
      _ ≤ _ := le_max_right _ _
  · have hden := sourceArithmetic_den_sub (sourceArithmetic_den_sub
      (sourceArithmetic_den_sub (show ((↑(∑ j, a.row p j * z j : ℤ)) : ℚ).den ∣ D by rw [Rat.den_intCast]; exact one_dvd D)
        (ha.2.1 x hx p).2) (sourceArithmetic_int_mul_den h (ha.2.2.1 p).2))
      (sourceArithmetic_int_mul_den m (ha.2.2.2 p).2)
    exact (by exact_mod_cast Nat.le_of_dvd hD hden : (_ : ℝ) ≤ (D : ℝ)).trans (le_max_left _ _)

theorem sourceStageArithmetic_rounding_holds {X P : Type*} [Fintype P] {k : ℕ}
    {primes : P → ℕ} {approximation : P → ℚ} {F gap : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation F gap)
    (a : SourceStageArithmeticGate X P k) {S : Set X} {D : ℕ} (hD : 0 < D) {H T : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T) (ha : a.Bounded S D H) {x : X} (hx : x ∈ S)
    (z : Fin k → ℤ) (h m : ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ T)
    (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T)
    (hbudget : (max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H)) ^
       (Fintype.card P + 1) ≤ F) :
    (a.gate (fun p => Real.log (primes p))).holds x z h m ↔
      (a.gate (fun p => (approximation p : ℝ))).holds x z h m := by
  cases a with
  | rational => rfl
  | logarithmic a =>
    let G := max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H)
    have hG : 0 ≤ G := (Nat.cast_nonneg D).trans (le_max_left _ _)
    have hbound := sourceStageArithmetic_point_coefficients a hD hH hT ha hx z h m hz hh hm
    have hzeroPos := hagree.rational_log_form hG (a.coefficients x z h m)
      (fun p => (hbound p).2) (fun p => (hbound p).1) hbudget
    dsimp only at hzeroPos
    simp only [SourceStageArithmeticGate.gate, SourceStageGate.holds]
    rw [a.raw_value, a.raw_value]
    simp only [SourceStageRationalLogData.gate]
    cases a.boundary with
    | weak => simpa only [upperCondition, not_lt] using not_congr hzeroPos.2
    | strict =>
      simp only [upperCondition, lt_iff_le_and_ne]
      exact and_congr (by simpa only [not_lt] using not_congr hzeroPos.2) (not_congr hzeroPos.1)

private theorem sourceArithmetic_combination_multiple {P : Type*} [Fintype P]
    (a : P → ℚ) {D Q : ℕ} (hQ : 0 < Q) (num : P → ℤ)
    (ha : ∀ p, (a p).den ∣ D) :
    ∃ n : ℤ, (n : ℝ) = ((D * Q : ℕ) : ℝ) *
      sourceStageLogCombination (fun p => (num p : ℝ) / (Q : ℝ)) a := by
  have hden (p : P) : ((a p).den : ℤ) ∣ (D : ℤ) := by exact_mod_cast ha p
  choose cleared hclear using fun p => rational_denominator_clears (hden p)
  have hc (p : P) : (cleared p : ℝ) = (D : ℝ) * (a p : ℝ) := by
    have h := congrArg (fun u : ℚ => (u : ℝ)) (hclear p)
    simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using h.symm
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  refine ⟨∑ p, cleared p * num p, ?_⟩
  simp only [Int.cast_sum, Int.cast_mul, hc, sourceStageLogCombination_apply, Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  field_simp

private theorem sourceArithmetic_row_eval {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageRationalLogData X P k) (logs : P → ℝ) (j : Fin k) :
    (a.gate logs).row (Pi.single j 1) = sourceStageLogCombination logs (fun p => (a.row p j : ℚ)) := by
  simp [SourceStageRationalLogData.gate, logSourceFunctional_apply, logRow, sourceStageLogCombination_apply,
    Pi.single_apply, mul_ite]

private theorem sourceArithmetic_intercept_eval {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageRationalLogData X P k) (logs : P → ℝ) (x : X) (h m : ℤ) :
    sourceStageGateIntercept (a.gate logs) x h m = sourceStageLogCombination logs
      (fun p => a.base x p + (h : ℚ) * a.own p + (m : ℚ) * a.scale p) := by
  simp only [sourceStageGateIntercept, SourceStageRationalLogData.gate, sourceStageLogCombination_apply,
    Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, add_mul, Finset.sum_add_distrib]
  conv_lhs => rw [mul_comm (∑ p, (a.own p : ℝ) * logs p), mul_comm (∑ p, (a.scale p : ℝ) * logs p),
    Finset.mul_sum, Finset.mul_sum]
  simp only [mul_assoc]

private theorem sourceArithmetic_log_rounded_coordinates {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageRationalLogData X P k) {S : Set X} {D Q : ℕ} (hQ : 0 < Q)
    (n : P → ℤ) {H : ℝ} (hdata : data.Bounded S D H) :
    let logs := fun p => (n p : ℝ) / (Q : ℝ)
    (∀ j, ∃ N : ℤ, (N : ℝ) = ((D * Q : ℕ) : ℝ) * (data.gate logs).row (Pi.single j 1)) ∧
    ∀ x ∈ S, ∀ h m, ∃ N : ℤ, (N : ℝ) = ((D * Q : ℕ) : ℝ) *
      sourceStageGateIntercept (data.gate logs) x h m := by
  dsimp only
  refine ⟨fun j => ?_, fun x hx h m => ?_⟩
  · rw [sourceArithmetic_row_eval]
    exact sourceArithmetic_combination_multiple _ hQ n (fun p => by rw [Rat.den_intCast]; exact one_dvd D)
  · rw [sourceArithmetic_intercept_eval]
    exact sourceArithmetic_combination_multiple _ hQ n (sourceArithmetic_intercept_den data hdata hx h m)
theorem sourceStageArithmetic_rounded_coordinates {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageArithmeticGate X P k) {S : Set X} {D Q : ℕ} (hQ : 0 < Q)
    (num : P → ℤ) {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (ha : a.Bounded S D H) (hnum : ∀ p, |(num p : ℝ) / (Q : ℝ)| ≤ U) :
    let g := a.gate (fun p => (num p : ℝ) / (Q : ℝ))
    let B := max 1 (max H ((Fintype.card P : ℝ) * H * U))
    (∀ j, |g.row (Pi.single j 1)| ≤ B ∧
      ∃ n : ℤ, (n : ℝ) = ((D * Q : ℕ) : ℝ) * g.row (Pi.single j 1)) ∧
    ∀ x ∈ S, ∀ h m, ∃ n : ℤ, (n : ℝ) = ((D * Q : ℕ) : ℝ) * sourceStageGateIntercept g x h m := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  dsimp only
  cases a with
  | rational data =>
    let ones : Unit → ℤ := fun _ => Q
    have hOne : (fun p => (ones p : ℝ) / (Q : ℝ)) = (fun _ => 1) := by
      funext p
      simp [ones, hQr]
    have hEval' := sourceArithmetic_log_rounded_coordinates data hQ ones ha
    dsimp only at hEval'
    rw [hOne] at hEval'
    refine ⟨fun j => ⟨?_, hEval'.1 j⟩, hEval'.2⟩
    change |(data.gate (fun _ => 1)).row (Pi.single j 1)| ≤ _
    rw [sourceArithmetic_row_eval]
    exact (by simpa [sourceStageLogCombination_apply] using ha.1 () j : _ ≤ H).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  | logarithmic data =>
    have hEval' := sourceArithmetic_log_rounded_coordinates data hQ num ha
    exact ⟨fun j => ⟨by
      change |(data.gate _).row (Pi.single j 1)| ≤ _
      rw [sourceArithmetic_row_eval, sourceStageLogCombination_apply]
      simp only [Rat.cast_intCast]
      calc
        _ ≤ ∑ p, |(data.row p j : ℝ) * ((num p : ℝ) / (Q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : P, H * U := Finset.sum_le_sum (fun p _ => by
          rw [abs_mul]
          exact mul_le_mul (ha.1 p j) (hnum p) (abs_nonneg _) hH)
        _ = (Fintype.card P : ℝ) * H * U := by simp [mul_assoc]
        _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _), hEval'.1 j⟩, hEval'.2⟩




end Erdos269Proof
end

/- Inlined local module SourceStageClippedSignedGrid. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A uniform signed grid for the saved fitted source rows and the inherited caps. -/
namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def sourceStageRoundedGate {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageArithmeticGate X P k) (D : ℕ) (n : P → ℤ) : SourceStageGate X k :=
  a.gate (fun p => (n p : ℝ) / (D : ℝ))

noncomputable def sourceStageRoundedRows {X P R : Type*} [Fintype P] {k : ℕ}
    (a : R → SourceStageArithmeticGate X P k) (D : ℕ) (n : P → ℤ) :
    R → (Fin k → ℝ) →L[ℝ] ℝ :=
  fun l => (sourceStageRoundedGate (a l) D n).row.toContinuousLinearMap

structure SourceStageSignedGrid {X P R : Type*} [Fintype P] [Fintype R] [DecidableEq R]
    {k : ℕ} (roster : R → SourceStageArithmeticGate X P k) (primes : P → ℕ)
    (samples : Set X) (T : ℝ) where
  primeDen : ℕ
  primeDen_pos : 0 < primeDen
  primeNum : P → ℤ
  normBound : ℝ
  normBound_one : 1 ≤ normBound
  normBound_le : ∀ l j, |sourceStageRoundedRows roster primeDen primeNum l (Pi.single j 1)| ≤ normBound
  gap : ℝ
  gap_pos : 0 < gap
  shiftDen : ℕ
  shiftDen_pos : 0 < shiftDen
  shiftNum : R → ℤ
  shift_budget :
    let t := Fintype.card (Finset R × R) + 1
    ∀ l, 1 ≤ (shiftNum l).natAbs ∧ (shiftNum l).natAbs ≤ t ∧ |(shiftNum l : ℝ) / shiftDen| ≤ gap / 2
  shift_signed :
    ∀ l, match (sourceStageRoundedGate (roster l) primeDen primeNum).boundary with
      | .strict => (shiftNum l : ℝ) / shiftDen < 0
      | .weak => 0 < (shiftNum l : ℝ) / shiftDen
  vertex_margin :
    let rows := sourceStageRoundedRows roster primeDen primeNum
    ∀ x ∈ samples, ∀ h m I l,
      Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      let rhs := fun j => sourceStageGateIntercept (sourceStageRoundedGate (roster j) primeDen primeNum) x h m
      sourceSlack rows rhs I l = 0 ∨ gap ≤ |sourceSlack rows rhs I l|
  shift_margin :
    let rows := sourceStageRoundedRows roster primeDen primeNum
    let shift := fun l => (shiftNum l : ℝ) / (shiftDen : ℝ)
    ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
      ∀ l ∉ I, (shiftDen : ℝ)⁻¹ / 3 ≤ |sourceSlack rows shift I l| ∧ |sourceSlack rows shift I l| ≤ gap / 2
  point_margin :
    ∀ x ∈ samples, ∀ h m (z : Fin k → ℤ) l,
      let g := sourceStageRoundedGate (roster l) primeDen primeNum
      let d := sourceStageGateIntercept g x h m - g.row (fun j => (z j : ℝ))
      d = 0 ∨ gap ≤ |d|
  exact_gate :
    ∀ x ∈ samples, ∀ (h m : ℤ) (z : Fin k → ℤ),
      (∀ j, |(z j : ℝ)| ≤ T) → |(h : ℝ)| ≤ T → |(m : ℝ)| ≤ T →
      ∀ l, let g := sourceStageRoundedGate (roster l) primeDen primeNum
      ((roster l).gate (fun p => Real.log (primes p))).holds x z h m ↔
        g.row (fun j => (z j : ℝ)) ≤ sourceStageGateIntercept g x h m + (shiftNum l : ℝ) / shiftDen

private theorem sourceIntegerCleared_point_gap {k : ℕ}
    (row : (Fin k → ℝ) →ₗ[ℝ] ℝ) (rhs : ℝ) (N : Fin k → ℤ) (n : ℤ)
    {D : ℕ} (hD : 0 < D) (hN : ∀ j, (N j : ℝ) = (D : ℝ) * row (Pi.single j 1))
    (hn : (n : ℝ) = (D : ℝ) * rhs) (z : Fin k → ℤ) :
    let d := rhs - row (fun j => (z j : ℝ))
    d = 0 ∨ (D : ℝ)⁻¹ ≤ |d| := by
  let v := fun j => (z j : ℝ)
  let d := rhs - row v
  by_cases hd : d = 0
  · exact Or.inl hd
  right
  let q := n - ∑ j, N j * z j
  have hv : v = ∑ j, (z j : ℝ) • Pi.single j (1 : ℝ) := by
    funext j
    simp [v, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hsum : (∑ j, (N j : ℝ) * (z j : ℝ)) = (D : ℝ) * row v := by
    rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, hN]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hclear : (q : ℝ) = (D : ℝ) * d := by
    simp only [q, Int.cast_sub, Int.cast_sum, Int.cast_mul, d, hn, hsum, mul_sub]
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, Int.cast_zero] at hclear
    exact (mul_ne_zero hDreal.ne' hd) hclear.symm
  have hpos : (0 : ℤ) < |q| := abs_pos.mpr hq
  have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |q| by omega)
  rw [hclear, abs_mul, abs_of_pos hDreal] at h1
  rw [inv_eq_one_div]
  exact (div_le_iff₀ hDreal).mpr (by simpa only [mul_comm] using h1)

private theorem sourceStageGate_holds_intercept {X : Type*} {k : ℕ} (gate : SourceStageGate X k)
    (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    gate.holds x z h m ↔ upperCondition gate.boundary (sourceStageGateIntercept gate x h m)
      (gate.row (fun j => (z j : ℝ))) := by
  cases hb : gate.boundary <;>
    simp only [SourceStageGate.holds, hb, upperCondition, sourceRowValue, sourceStageGateIntercept] <;>
    constructor <;> intro h <;> linarith

theorem SourceStageSignedGrid.rounded_holds {X P R : Type*}
    [Fintype P] [Fintype R] [DecidableEq R] {k : ℕ}
    {roster : R → SourceStageArithmeticGate X P k} {primes : P → ℕ} {samples : Set X} {T : ℝ}
    (grid : SourceStageSignedGrid roster primes samples T) (x : X) (hx : x ∈ samples)
    (h m : ℤ) (z : Fin k → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ T)
    (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) (l : R) :
    ((roster l).gate (fun p => Real.log (primes p))).holds x z h m ↔
      (sourceStageRoundedGate (roster l) grid.primeDen grid.primeNum).holds x z h m := by
  let g := sourceStageRoundedGate (roster l) grid.primeDen grid.primeNum
  have hshift := sourcePerturbation_exact_gate g.boundary grid.gap_pos
    (grid.shift_budget l).2.2 (grid.point_margin x hx h m z l) (grid.shift_signed l)
  exact (grid.exact_gate x hx h m z hz hh hm l).trans
    (hshift.symm.trans (sourceStageGate_holds_intercept g x z h m).symm)

def SourceStageSignedGrid.HasBudget {X P R : Type*} [Fintype P] [Fintype R] [DecidableEq R]
    {k : ℕ} {roster : R → SourceStageArithmeticGate X P k} {primes : P → ℕ}
    {samples : Set X} {T : ℝ} (grid : SourceStageSignedGrid roster primes samples T)
    (D : ℕ) (H U tol c κ : ℝ) : Prop :=
  let F := (max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H)) ^ (Fintype.card P + 1)
  let logGap := c * F ^ (-κ)
  let B := max 1 (max H ((Fintype.card P : ℝ) * H * (U + tol)))
  let E := ((D * grid.primeDen : ℕ) : ℝ)
  let W := (k : ℝ) * (k * ((Nat.factorial k : ℝ) * B ^ k / (E⁻¹ ^ k) * B))
  let t := Fintype.card (Finset R × R) + 1
  (grid.primeDen : ℝ) ≤ 1 + max 1 (max tol⁻¹ (2 * Fintype.card P * F / logGap)) ∧
  (∀ p, |Real.log (primes p) - (grid.primeNum p : ℝ) / (grid.primeDen : ℝ)| ≤ tol) ∧
  grid.normBound = B ∧
  grid.gap = (E * ((Nat.factorial k : ℝ) * (E * B) ^ k))⁻¹ ∧
  (grid.shiftDen : ℝ) ≤ 1 + max 1 (2 * t * (W + 1) / grid.gap)

theorem sourceStage_saved_rational_grid {X P R : Type*}
    [Fintype P] [Fintype R] [DecidableEq R] [Nonempty R] {k : ℕ}
    (roster : R → SourceStageArithmeticGate X P k) {primes : P → ℕ}
    {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation primes c κ)
    (samples : Set X) {D : ℕ} (hD : 0 < D) {H T U tol : ℝ}
    (hH : 1 ≤ H) (hT : 0 ≤ T) (hU : 0 ≤ U) (htol : 0 < tol)
    (hlogs : ∀ p, |Real.log (primes p)| ≤ U)
    (hbounded : ∀ l, (roster l).Bounded samples D H) :
    ∃ grid : SourceStageSignedGrid roster primes samples T, grid.HasBudget D H U tol c κ := by
  let F := (max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H)) ^ (Fintype.card P + 1)
  have hDreal : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hF : 1 ≤ F := one_le_pow₀ (hDreal.trans (le_max_left _ _))
  obtain ⟨Q,hQ,hQup,num,happrox,hagree⟩ := hsep.exists_uniform_rationalization hc hF htol
  let rounded := fun l => sourceStageRoundedGate (roster l) Q num
  let rows := sourceStageRoundedRows roster Q num
  let B := max 1 (max H ((Fintype.card P : ℝ) * H * (U + tol)))
  let E := D * Q
  let gap := (((E : ℕ) : ℝ) * ((Nat.factorial k : ℝ) * (((E : ℕ) : ℝ) * B) ^ k))⁻¹
  have hE : 0 < E := Nat.mul_pos hD hQ
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE
  have hEone : 1 ≤ (E : ℝ) := by exact_mod_cast hE
  have hB : 1 ≤ B := le_max_left _ _
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hgapPoint : gap ≤ (E : ℝ)⁻¹ := by
    apply inv_anti₀ hEr
    apply le_mul_of_one_le_right hEr.le
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hEone hB))
  have hratcast (p : P) : ((((num p : ℚ) / (Q : ℚ)) : ℚ) : ℝ) =
      (num p : ℝ) / (Q : ℝ) := by simp
  have happrox' (p : P) : |Real.log (primes p) - (num p : ℝ) / (Q : ℝ)| ≤ tol := by
    simpa only [hratcast] using happrox p
  have hnum (p : P) : |(num p : ℝ) / (Q : ℝ)| ≤ U + tol := by
    have hv := abs_sub_le (0 : ℝ) (Real.log (primes p)) ((num p : ℝ) / (Q : ℝ))
    simp only [zero_sub, abs_neg] at hv
    exact hv.trans (add_le_add (hlogs p) (happrox' p))
  have hcoords (l : R) := sourceStageArithmetic_rounded_coordinates (roster l) hQ num
    (zero_le_one.trans hH) (add_nonneg hU htol.le) (hbounded l) hnum
  have hentry (l : R) (j : Fin k) : ∃ n : ℤ, (n : ℝ) = (E : ℝ) * rows l (Pi.single j 1) :=
    ((hcoords l).1 j).2
  choose N hN using hentry
  have height (l : R) (j : Fin k) : |rows l (Pi.single j 1)| ≤ B := ((hcoords l).1 j).1
  have hentry' (l : R) (j : Fin k) : rows l (Pi.single j 1) = (N l j : ℝ) / (E : ℝ) := by
    apply (eq_div_iff hEr.ne').mpr
    rw [hN, mul_comm]
  let tag := fun l => (rounded l).boundary
  obtain ⟨SD,hSD,hSDup,ns,hsmall,hsigned,hshift⟩ :=
    sourceGrid_from_integer_normals rows tag N hE hB hgap hentry' height
  have hvertex (x : X) (hx : x ∈ samples) (h m : ℤ) (I : Finset R) (l : R)
      (hI : Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I)) :
      let rhs := fun j => sourceStageGateIntercept (rounded j) x h m
      sourceSlack rows rhs I l = 0 ∨ gap ≤ |sourceSlack rows rhs I l| := by
    let rhs := fun j => sourceStageGateIntercept (rounded j) x h m
    have hrhs (j : R) : ∃ v : ℤ, (v : ℝ) = (E : ℝ) * rhs j := (hcoords j).2 x hx h m
    choose b hb using hrhs
    exact sourceRationalActiveSlack_separation rows rhs N b hE hB hN hb height I hI l
  have hpoint (x : X) (hx : x ∈ samples) (h m : ℤ) (z : Fin k → ℤ) (l : R) :
      let g := rounded l
      let d := sourceStageGateIntercept g x h m - g.row (fun j => (z j : ℝ))
      d = 0 ∨ gap ≤ |d| := by
    obtain ⟨n,hn⟩ := (hcoords l).2 x hx h m
    have hraw := sourceIntegerCleared_point_gap (rounded l).row _ (N l) n hE (hN l) hn z
    exact hraw.imp id (le_trans hgapPoint)
  have hexact (x : X) (hx : x ∈ samples) (h m : ℤ) (z : Fin k → ℤ)
      (hz : ∀ j, |(z j : ℝ)| ≤ T) (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) (l : R) :
      let g := rounded l
      ((roster l).gate (fun p => Real.log (primes p))).holds x z h m ↔
        g.row (fun j => (z j : ℝ)) ≤ sourceStageGateIntercept g x h m + (ns l : ℝ) / (SD : ℝ) := by
    have ht := sourceStageArithmetic_rounding_holds hagree (roster l) hD
      (zero_le_one.trans hH) hT (hbounded l) hx z h m hz hh hm (le_refl F)
    simp only [hratcast] at ht
    exact ht.trans ((sourceStageGate_holds_intercept (rounded l) x z h m).trans
      (sourcePerturbation_exact_gate (tag l) hgap (hsmall l).2.2 (hpoint x hx h m z l) (hsigned l)))
  let grid : SourceStageSignedGrid roster primes samples T :=
    ⟨Q,hQ,num,B,hB,height,gap,hgap,SD,hSD,ns,hsmall,hsigned,hvertex,hshift,hpoint,hexact⟩
  exact ⟨grid, hQup, happrox', rfl, rfl, hSDup⟩



end Erdos269Proof
end

/- Inlined local module SourceStageNormalizedGrid. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Clear the common prime denominator before taking a later fitted source chart. -/
namespace Erdos269Proof

open scoped BigOperators Classical

def SourceStageGate.scalePositive {X : Type*} {k : ℕ} (q : ℝ) (g : SourceStageGate X k) :
    SourceStageGate X k :=
  ⟨q • g.row, fun x => q * g.base x, q * g.own, q * g.scale, g.boundary⟩

theorem SourceStageGate.scalePositive_holds {X : Type*} {k : ℕ} (q : ℝ) (hq : 0 < q)
    (g : SourceStageGate X k) (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (g.scalePositive q).holds x z h m ↔ g.holds x z h m := by
  have hraw : sourceRowValue (g.scalePositive q).row (g.scalePositive q).base
      (g.scalePositive q).own (g.scalePositive q).scale x z h m =
      q * sourceRowValue g.row g.base g.own g.scale x z h m := by
    simp only [scalePositive, sourceRowValue, LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [SourceStageGate.holds, hraw]
  change upperCondition g.boundary 0 (_ * _) ↔ _
  let v := sourceRowValue g.row g.base g.own g.scale x z h m
  cases g.boundary with
  | strict => simpa only [upperCondition, mul_zero] using
      (mul_lt_mul_iff_right₀ hq : q * v < q * 0 ↔ v < 0)
  | weak => simpa only [upperCondition, mul_zero] using
      (mul_le_mul_iff_right₀ hq : q * v ≤ q * 0 ↔ v ≤ 0)

private def sourceStageIntegralNormal {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageRationalLogData X P k) (n : P → ℤ) : SourceStageRationalLogData X Unit k :=
  ⟨fun _ j => ∑ p, n p * a.row p j, fun x _ => ∑ p, (n p : ℚ) * a.base x p,
    fun _ => ∑ p, (n p : ℚ) * a.own p, fun _ => ∑ p, (n p : ℚ) * a.scale p, a.boundary⟩

private theorem sourceStageIntegralNormal_gate {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageRationalLogData X P k) (n : P → ℤ) :
    (sourceStageIntegralNormal a n).gate (fun _ => 1) = a.gate (fun p => (n p : ℝ)) := by
  have hf (v : P → ℚ) :
      sourceStageLogCombination (fun _ : Unit => 1) (fun _ => ∑ p, (n p : ℚ) * v p) =
        sourceStageLogCombination (fun p => (n p : ℝ)) v := by
    simp only [sourceStageLogCombination_apply, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, mul_one,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
  simp only [sourceStageIntegralNormal, SourceStageRationalLogData.gate, hf]
  congr 1
  apply LinearMap.ext
  intro z
  simp only [logSourceFunctional_apply, logRow, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul,
    mul_one, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)

private theorem sourceStageGate_scale_logs {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageRationalLogData X P k) (q : ℝ) (logs : P → ℝ) :
    a.gate (fun p => q * logs p) = (a.gate logs).scalePositive q := by
  have hf (v : P → ℚ) :
      sourceStageLogCombination (fun p => q * logs p) v = q * sourceStageLogCombination logs v := by
    simp only [sourceStageLogCombination_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  simp only [SourceStageRationalLogData.gate, SourceStageGate.scalePositive, hf]
  congr 1
  apply LinearMap.ext
  intro z
  simp only [logSourceFunctional_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hcol := hf (fun p => (a.row p j : ℚ))
  simp only [sourceStageLogCombination_apply, Rat.cast_intCast] at hcol
  unfold logRow
  rw [hcol, mul_assoc]

noncomputable def SourceStageArithmeticGate.normalized {X P : Type*} [Fintype P] {k : ℕ}
    (D : ℕ) (num : P → ℤ) : SourceStageArithmeticGate X P k → SourceStageArithmeticGate X P k
  | .rational a => .rational (sourceStageIntegralNormal a (fun _ => D))
  | .logarithmic a => .rational (sourceStageIntegralNormal a num)

theorem SourceStageArithmeticGate.normalized_gate {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageArithmeticGate X P k) {D : ℕ} (hD : 0 < D) (num : P → ℤ) (logs : P → ℝ) :
    (a.normalized D num).gate logs = (sourceStageRoundedGate a D num).scalePositive (D : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  cases a with
  | rational a =>
    change (sourceStageIntegralNormal a (fun _ => D)).gate (fun _ => 1) = (a.gate (fun _ => 1)).scalePositive _
    rw [sourceStageIntegralNormal_gate, ← sourceStageGate_scale_logs]
    simp
  | logarithmic a =>
    change (sourceStageIntegralNormal a num).gate (fun _ => 1) = (a.gate _).scalePositive _
    rw [sourceStageIntegralNormal_gate, ← sourceStageGate_scale_logs]
    congr 1
    funext p
    exact (mul_div_cancel₀ _ hDr).symm

theorem SourceStageSignedGrid.normalized_holds {X P R : Type*}
    [Fintype P] [Fintype R] [DecidableEq R] {k : ℕ}
    {roster : R → SourceStageArithmeticGate X P k} {primes : P → ℕ} {S : Set X} {T : ℝ}
    (grid : SourceStageSignedGrid roster primes S T) (x : X) (hx : x ∈ S) (h m : ℤ) (z : Fin k → ℤ)
    (hz : ∀ j, |(z j : ℝ)| ≤ T) (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) (l : R) :
    ((roster l).gate (fun p => Real.log (primes p))).holds x z h m ↔
      (((roster l).normalized grid.primeDen grid.primeNum).gate (fun p => Real.log (primes p))).holds x z h m := by
  rw [SourceStageArithmeticGate.normalized_gate _ grid.primeDen_pos, SourceStageGate.scalePositive_holds _ (by
    exact_mod_cast grid.primeDen_pos)]
  exact grid.rounded_holds x hx h m z hz hh hm l

private theorem sourceStageScaledRowMap_eval {R : Type*} {k : ℕ} (rows : R → (Fin k → ℝ) →L[ℝ] ℝ)
    (q : ℝ) (I : Finset R) (x : Fin k → ℝ) :
    sourceRowMap (fun j => ((q • rows j) : (Fin k → ℝ) →L[ℝ] ℝ).toLinearMap) I x =
      q • sourceRowMap (fun j => (rows j).toLinearMap) I x := by
  funext j
  simp [sourceRowMap_apply, Pi.smul_apply, smul_eq_mul]

theorem sourceStageScaledRows_bijective {R : Type*} {k : ℕ} (rows : R → (Fin k → ℝ) →L[ℝ] ℝ)
    (q : ℝ) (hq : q ≠ 0) (I : Finset R) :
    Function.Bijective (sourceRowMap (fun j => ((q • rows j) : (Fin k → ℝ) →L[ℝ] ℝ).toLinearMap) I) ↔
      Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) := by
  let e : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) := LinearEquiv.smulOfUnit (Units.mk0 q hq)
  let f := sourceRowMap (fun j => (rows j).toLinearMap) I
  have hscaled : (sourceRowMap (fun j => ((q • rows j) : (Fin k → ℝ) →L[ℝ] ℝ).toLinearMap) I :
      (Fin k → ℝ) → (I → ℝ)) = e ∘ f := by
    funext x
    exact sourceStageScaledRowMap_eval rows q I x
  rw [hscaled]
  constructor
  · intro h
    have he := e.symm.bijective.comp h
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using he
  · exact e.bijective.comp

theorem sourceStageScaledRows_slack {R : Type*} {k : ℕ} (rows : R → (Fin k → ℝ) →L[ℝ] ℝ)
    (rhs : R → ℝ) (q : ℝ) (hq : q ≠ 0) (I : Finset R)
    (hI : Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I)) (l : R) :
    sourceSlack (fun j => q • rows j) (q • rhs) I l = q * sourceSlack rows rhs I l := by
  let scaled := fun j => ((q • rows j) : (Fin k → ℝ) →L[ℝ] ℝ).toLinearMap
  let raw := fun j => (rows j).toLinearMap
  have hs := (sourceStageScaledRows_bijective rows q hq I).mpr hI
  have hv : sourceApex scaled (q • rhs) I = sourceApex raw rhs I := by
    apply hs.1
    funext j
    change scaled j (sourceApex scaled (q • rhs) I) = scaled j (sourceApex raw rhs I)
    rw [sourceApex_tight scaled _ I hs j.property]
    change q * rhs j = q * raw j (sourceApex raw rhs I)
    rw [sourceApex_tight raw rhs I hI j.property]
  change (q * rhs l - scaled l (sourceApex scaled (q • rhs) I)) = _
  rw [hv]
  change q * rhs l - q * rows l (sourceApex raw rhs I) = _
  rw [sourceSlack, mul_sub]

theorem SourceStageSignedGrid.normalized_count {X P : Type*} [Fintype P] {k : ℕ}
    (chart : SourceStageRawChart X k) (saved : List (SourceStageArithmeticGate X P k)) {primes : P → ℕ}
    {samples : Set X} {T : ℝ} (grid : SourceStageSignedGrid saved.get primes samples T)
    (hrows : saved.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) = chart.gates)
    (x : X) (hx : x ∈ samples) (h m : ℤ)
    (hz : ∀ z ∈ chart.points x h m, ∀ j, |(z j : ℝ)| ≤ T)
    (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) :
    let gates := saved.map (fun a => (a.normalized grid.primeDen grid.primeNum).gate (fun p => Real.log (primes p)))
    let rounded : SourceStageRawChart X k := ⟨gates, chart.masks, chart.points⟩
    rounded.masks = chart.masks ∧ rounded.count x h m = chart.count x h m := by
  dsimp only
  refine ⟨rfl, ?_⟩
  unfold SourceStageRawChart.count
  congr 1
  apply Finset.sum_congr rfl
  intro z hz'
  rw [sourceStageGate_product_eq, sourceStageGate_product_eq, ← hrows]
  simp only [List.forall_mem_map, List.forall_mem_iff_get]
  apply congrArg predicateBit
  apply propext
  exact forall_congr' (fun l => (grid.normalized_holds x hx h m z (hz z hz') hh hm l).symm)

private theorem sourceStageIntegralNormal_bound {X P : Type*} [Fintype P] {k : ℕ}
    (data : SourceStageRationalLogData X P k) (num : P → ℤ)
    {S : Set X} {D : ℕ} {H V : ℝ} (_hH : 0 ≤ H) (hV : 0 ≤ V)
    (hnum : ∀ p, |(num p : ℝ)| ≤ V) (ha : data.Bounded S D H) :
    (sourceStageIntegralNormal data num).Bounded S D ((Fintype.card P : ℝ) * V * H) := by
  have hsum (f : P → ℝ) (hf : ∀ p, |f p| ≤ H) :
      |∑ p, (num p : ℝ) * f p| ≤ (Fintype.card P : ℝ) * V * H := by
    calc
      _ ≤ ∑ p, |(num p : ℝ) * f p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : P, V * H := Finset.sum_le_sum (fun p _ => by
        rw [abs_mul]
        exact mul_le_mul (hnum p) (hf p) (abs_nonneg _) hV)
      _ = _ := by simp [mul_assoc]
  have hden (f : P → ℚ) (hf : ∀ p, (f p).den ∣ D) (A : Finset P) :
      (∑ p ∈ A, (num p : ℚ) * f p).den ∣ D := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
      rw [Finset.sum_insert hp]
      exact (Rat.add_den_dvd_lcm _ _).trans
        (Nat.lcm_dvd ((Rat.mul_den_dvd _ _).trans (by simpa using hf p)) ih)
  have hvalue (f : P → ℚ) (hf : ∀ p, |(f p : ℝ)| ≤ H ∧ (f p).den ∣ D) :
      |((∑ p, (num p : ℚ) * f p : ℚ) : ℝ)| ≤ (Fintype.card P : ℝ) * V * H ∧
        (∑ p, (num p : ℚ) * f p).den ∣ D := by
    exact ⟨by simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hsum _ (fun p => (hf p).1),
      hden f (fun p => (hf p).2) _⟩
  refine ⟨?_, fun x hx _ => hvalue _ (ha.2.1 x hx), fun _ => hvalue _ ha.2.2.1, fun _ => hvalue _ ha.2.2.2⟩
  intro p j
  simpa only [sourceStageIntegralNormal, Int.cast_sum, Int.cast_mul] using hsum (fun p => (data.row p j : ℝ))
    (fun p => ha.1 p j)

theorem SourceStageArithmeticGate.normalized_bounded {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageArithmeticGate X P k) (Q : ℕ) (num : P → ℤ)
    {S : Set X} {D : ℕ} {H V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hnum : ∀ p, |(num p : ℝ)| ≤ V) (ha : a.Bounded S D H) :
    (a.normalized Q num).Bounded S D (max ((Q : ℝ) * H) ((Fintype.card P : ℝ) * V * H)) := by
  have hmono (data : SourceStageRationalLogData X Unit k) {M N : ℝ}
      (hm : data.Bounded S D M) (hle : M ≤ N) : data.Bounded S D N :=
    ⟨fun p j => (hm.1 p j).trans hle, fun x hx p => ⟨(hm.2.1 x hx p).1.trans hle, (hm.2.1 x hx p).2⟩,
      fun p => ⟨(hm.2.2.1 p).1.trans hle, (hm.2.2.1 p).2⟩,
      fun p => ⟨(hm.2.2.2 p).1.trans hle, (hm.2.2.2 p).2⟩⟩
  cases a with
  | rational data =>
    have hNat : ∀ _ : Unit, |(((Q : ℤ) : ℝ))| ≤ (Q : ℝ) := by simp
    have h := sourceStageIntegralNormal_bound data (fun _ => (Q : ℤ)) hH (Nat.cast_nonneg Q) hNat ha
    exact hmono _ (by simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using h) (le_max_left _ _)
  | logarithmic data =>
    exact hmono _ (sourceStageIntegralNormal_bound data num hH hV hnum ha) (le_max_right _ _)

def sourceStageScaledRows {X : Type*} {k n : ℕ} (R : SourceStageRows X k n) (q : ℝ) :
    SourceStageRows X k n where
  row i := q • R.row i
  base i x := q * R.base i x
  own i := q * R.own i
  clip := R.clip

def sourceStageScaledEndpoint (q : ℝ) (a : SourceStageEndpoint) : SourceStageEndpoint :=
  {a with scale := q * a.scale}

theorem sourceStageScaledEndpoint_holds (q : ℝ) (hq : 0 < q) (a : SourceStageEndpoint) (v m : ℝ) :
    (sourceStageScaledEndpoint q a).holds (q * v) m ↔ a.holds v m := by
  rcases a with ⟨(_ | _), (_ | _), s⟩ <;>
    simp [sourceStageScaledEndpoint, SourceStageEndpoint.holds, upperCondition, mul_left_comm m q,
      mul_le_mul_iff_right₀ hq, mul_lt_mul_iff_right₀ hq]

theorem SourceStageRows.hasWidth_scaled {X : Type*} {k n : ℕ} (R : SourceStageRows X k n)
    {allowed : ℤ → Prop} {i : Fin n} {band : List SourceStageEndpoint} {W : ℝ}
    (h : R.hasWidth allowed i band W) (q : ℝ) (hq : 0 < q) :
    (sourceStageScaledRows R q).hasWidth allowed i (band.map (sourceStageScaledEndpoint q)) (q * W) := by
  rcases h with ⟨center,c,hc⟩ | ⟨c,hc⟩
  · refine Or.inl ⟨fun x => q * center x, q * c, fun x m hm z hz => ?_⟩
    have he : q * R.row i (fun j => (z j : ℝ)) - q * center x - (m : ℝ) * (q * c) =
        q * (R.row i (fun j => (z j : ℝ)) - center x - (m : ℝ) * c) := by ring
    change |q * R.row i _ - q * center x - (m : ℝ) * (q * c)| ≤ _
    rw [he, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (hc x m hm z hz) hq.le
  · refine Or.inr ⟨q * c, fun v m hm hb => ?_⟩
    have hv : q * (v / q) = v := mul_div_cancel₀ _ hq.ne'
    have hb' : sourceStageBandHolds band (v / q) m := by
      intro a ha
      apply (sourceStageScaledEndpoint_holds q hq a (v / q) m).mp
      rw [hv]
      exact hb _ (List.mem_map_of_mem ha)
    have he : q * (v / q - (m : ℝ) * c) = v - (m : ℝ) * (q * c) := by
      rw [mul_sub, hv]
      ring
    rw [← he, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (hc (v / q) m hm hb') hq.le








end Erdos269Proof
end

/- Inlined local module SourceRootNormalizationBound. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A bounded initial chart needs one fixed polynomial for exact rational normalization. -/
namespace Erdos269Proof

noncomputable def sourceRootGridDenBound (r κ : ℕ) (c H : ℝ) : ℝ :=
  2 + (2 * (r : ℝ) / c) * (((r : ℝ) + 3) * H ^ 2) ^ ((r + 1) * (κ + 1))

noncomputable def sourceRootNormalizedHeight (r κ : ℕ) (c H : ℝ) : ℝ :=
  ((r : ℝ) * (H + 1) + 1) * sourceRootGridDenBound r κ c H * H

theorem sourceRootNormalizedHeight_polynomial (r κ : ℕ) {c : ℝ} (hc : 0 < c) :
    PolynomialUpperBound (sourceRootNormalizedHeight r κ c) := by
  have hr := polynomialUpperBound_const (r : ℝ) (Nat.cast_nonneg _)
  have hrc := polynomialUpperBound_const (2 * (r : ℝ) / c) (by positivity)
  have hrr := polynomialUpperBound_const ((r : ℝ) + 3) (by positivity)
  have h1 := polynomialUpperBound_const 1 zero_le_one
  have h2 := polynomialUpperBound_const 2 (by norm_num)
  let x := polynomialUpperBound_id
  exact (((hr.mul (x.add h1)).add h1).mul
    (h2.add (hrc.mul ((hrr.mul (x.pow 2)).pow ((r + 1) * (κ + 1)))))).mul x

theorem SourceStageArithmeticGate.Bounded.mono_height {X P : Type*} {k D : ℕ}
    {a : SourceStageArithmeticGate X P k} {samples : Set X} {H J : ℝ}
    (ha : a.Bounded samples D H) (hj : H ≤ J) : a.Bounded samples D J := by
  cases a
  all_goals
    exact ⟨fun p j => (ha.1 p j).trans hj,
      fun x hx p => ⟨(ha.2.1 x hx p).1.trans hj, (ha.2.1 x hx p).2⟩,
      fun p => ⟨(ha.2.2.1 p).1.trans hj, (ha.2.2.1 p).2⟩,
      fun p => ⟨(ha.2.2.2 p).1.trans hj, (ha.2.2.2 p).2⟩⟩

theorem SourceStageSignedGrid.initial_normalization_bounds
    {X R : Type*} [Fintype R] [DecidableEq R]
    {r k κ : ℕ} {roster : R → SourceStageArithmeticGate X (Fin r) k} {primes : Fin r → ℕ}
    {samples : Set X} {T : ℝ} (grid : SourceStageSignedGrid roster primes samples T)
    {D : ℕ} {H U c : ℝ} (hD : 0 < D) (hH : 1 ≤ H) (hT₀ : 0 ≤ T) (hU₀ : 0 ≤ U)
    (hDcap : (D : ℝ) ≤ H) (hT : T ≤ H) (hU : U ≤ H) (hk : k ≤ r) (hc : 0 < c)
    (hbudget : grid.HasBudget D H U 1 c (κ : ℝ)) (hlog : ∀ p, |Real.log (primes p)| ≤ U) :
    H ≤ sourceRootNormalizedHeight r κ c H ∧
      (grid.primeDen : ℝ) ≤ sourceRootGridDenBound r κ c H ∧
      ∀ l, (roster l).Bounded samples D H →
        ((roster l).normalized grid.primeDen grid.primeNum).Bounded samples D
          (sourceRootNormalizedHeight r κ c H) := by
  let F := (max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H)) ^ (r + 1)
  let E := ((r : ℝ) + 3) * H ^ 2
  let C := 2 * (r : ℝ) / c
  let B := sourceRootGridDenBound r κ c H
  let R₀ := (r : ℝ) * (H + 1)
  have hH₀ := zero_le_one.trans hH
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hMax₁ : 1 ≤ max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H) :=
    hD₁.trans (le_max_left _ _)
  have hF : 1 ≤ F := one_le_pow₀ hMax₁
  have hFp : 0 < F := zero_lt_one.trans_le hF
  have hHr : H ≤ H ^ 2 := by nlinarith only [mul_nonneg hH₀ (sub_nonneg.mpr hH)]
  have hE : H ≤ E := by
    dsimp only [E]
    nlinarith only [hHr, sq_nonneg H, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg H)]
  have hk' : (k : ℝ) ≤ r := by exact_mod_cast hk
  have hMax : max (D : ℝ) ((k : ℝ) * H * T + H + T * H + T * H) ≤ E := by
    apply max_le (hDcap.trans hE)
    have hprod : (k : ℝ) * H * T ≤ (r : ℝ) * H ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk' hH₀) hT hT₀ (by positivity)
    have ht : T * H ≤ H ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hT hH₀
    dsimp only [E]
    nlinarith only [hprod, ht, hHr]
  have hFcap : F ≤ E ^ (r + 1) := pow_le_pow_left₀ (zero_le_one.trans hMax₁) hMax _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hterm : (2 * (r : ℝ) * F) / (c * F ^ (-(κ : ℝ))) = C * F ^ (κ + 1) := by
    dsimp only [C]
    rw [Real.rpow_neg hFp.le, Real.rpow_natCast, pow_succ]
    field_simp [hc.ne', hFp.ne', pow_ne_zero κ hFp.ne']
  have hDen : (grid.primeDen : ℝ) ≤ B := by
    have hBound := hbudget.1
    simp only [Fintype.card_fin, inv_one] at hBound
    change (grid.primeDen : ℝ) ≤ 1 + max 1 (max 1 (2 * (r : ℝ) * F / (c * F ^ (-(κ : ℝ))))) at hBound
    rw [hterm, ← max_assoc, max_self] at hBound
    have hx : F ^ (κ + 1) ≤ E ^ ((r + 1) * (κ + 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hFp.le hFcap _
    have hy := mul_le_mul_of_nonneg_left hx hC
    have hz : 0 ≤ C * E ^ ((r + 1) * (κ + 1)) := by positivity
    have hmax : max 1 (C * F ^ (κ + 1)) ≤ 1 + C * E ^ ((r + 1) * (κ + 1)) :=
      max_le (le_add_of_nonneg_right hz) (hy.trans (le_add_of_nonneg_left zero_le_one))
    change (grid.primeDen : ℝ) ≤ 2 + C * E ^ ((r + 1) * (κ + 1))
    linarith only [hBound, hmax]
  have hB : 1 ≤ B := by
    change 1 ≤ 2 + C * E ^ ((r + 1) * (κ + 1))
    linarith only [show 0 ≤ C * E ^ ((r + 1) * (κ + 1)) by positivity]
  have hR : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hRH : 1 ≤ R₀ + 1 := le_add_of_nonneg_left hR
  have hBig : H ≤ sourceRootNormalizedHeight r κ c H :=
    le_mul_of_one_le_left hH₀ (one_le_mul_of_one_le_of_one_le hRH hB)
  have hNum (p : Fin r) : |(grid.primeNum p : ℝ)| ≤ (H + 1) * B := by
    have h := abs_sub_le (0 : ℝ) (Real.log (primes p)) ((grid.primeNum p : ℝ) / (grid.primeDen : ℝ))
    simp only [zero_sub, abs_neg] at h
    have ha := h.trans (add_le_add (hlog p) (hbudget.2.1 p))
    have hd : 0 < (grid.primeDen : ℝ) := by exact_mod_cast grid.primeDen_pos
    rw [abs_div, abs_of_pos hd] at ha
    exact ((div_le_iff₀ hd).mp ha).trans
      (mul_le_mul (add_le_add hU le_rfl) hDen hd.le (by positivity))
  refine ⟨hBig, hDen, fun l hl => ?_⟩
  apply ((roster l).normalized_bounded grid.primeDen grid.primeNum hH₀
    (show 0 ≤ (H + 1) * B by positivity) hNum hl).mono_height
  simp only [Fintype.card_fin]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right hDen hH₀).trans
      (by exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hB) hRH) hH₀)
  · change (r : ℝ) * ((H + 1) * B) * H ≤ (R₀ + 1) * B * H
    rw [← mul_assoc (r : ℝ) (H + 1) B]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hB)) hH₀

end Erdos269Proof

end

/- Inlined local module SourceStageNormalizedContinuedData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Normalization preserves the actual lattice chart fields used by the physical stage. -/
namespace Erdos269Proof

open scoped BigOperators

private theorem sourceStagePrimeCombination_injective {P : Type*} [Fintype P]
    (primes : P → ℕ) (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes) :
    Function.Injective (sourceStageLogCombination (fun p => Real.log (primes p))) := by
  intro a b hab
  have hzero : sourceStageLogCombination (fun p => Real.log (primes p)) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hs : ∑ p, (a - b) p • Real.log (primes p) = 0 := by
    simpa only [sourceStageLogCombination_apply, Rat.smul_def] using hzero
  exact sub_eq_zero.mp (funext ((Fintype.linearIndependent_iff.mp (prime_logs_linearIndependent primes hp hinj))
    (a - b) hs))

private theorem sourceStageRationalLogData_linear_base_of_evaluation {F P J : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype P]
    (Γ : Submodule ℤ F) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (basis : Module.Basis J ℤ Γ)
    {k : ℕ} (d : SourceStageRationalLogData Γ P k) (original rounded : P → ℝ)
    (hinj : Function.Injective (sourceStageLogCombination original))
    (hraw : (d.gate original).HasLinearBase (fun x : Γ => (x : F))) :
    (d.gate rounded).HasLinearBase (fun x : Γ => (x : F)) := by
  obtain ⟨L,hL⟩ := hraw
  have hadd (x y : Γ) : d.base (x + y) = d.base x + d.base y := by
    apply hinj
    rw [map_add]
    change (d.gate original).base (x + y) = (d.gate original).base x + (d.gate original).base y
    simp only [hL, Submodule.coe_add, map_add]
  have hzero : d.base 0 = 0 := by
    apply hinj
    rw [map_zero]
    change (d.gate original).base 0 = 0
    simp only [hL, Submodule.coe_zero, map_zero]
  let value : Γ →+ ℝ :=
    { toFun := fun x => sourceStageLogCombination rounded (d.base x)
      map_zero' := by simp [hzero]
      map_add' := fun x y => by rw [hadd, map_add] }
  let bR := basis.ofZLatticeBasis ℝ Γ
  let P := bR.constr ℝ (fun j => value (basis j))
  have heq : value.toIntLinearMap = (P.restrictScalars ℤ).comp Γ.subtype := by
    apply basis.ext
    intro j
    change value (basis j) = P ((basis j : Γ) : F)
    rw [← basis.ofZLatticeBasis_apply ℝ Γ j]
    exact (bR.constr_basis ℝ (fun j => value (basis j)) j).symm
  refine ⟨P, fun x => ?_⟩
  change value x = P (x : F)
  exact LinearMap.congr_fun heq x

theorem SourceStageArithmeticGate.normalized_linear_base {F P J : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype P]
    (Γ : Submodule ℤ F) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (basis : Module.Basis J ℤ Γ)
    {k : ℕ} (d : SourceStageArithmeticGate Γ P k) (primes : P → ℕ)
    (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes) {D : ℕ} (hD : 0 < D) (n : P → ℤ)
    (hraw : (d.gate (fun p => Real.log (primes p))).HasLinearBase (fun x : Γ => (x : F))) :
    ((d.normalized D n).gate (fun p => Real.log (primes p))).HasLinearBase (fun x : Γ => (x : F)) := by
  rw [d.normalized_gate hD]
  have hrounded : (sourceStageRoundedGate d D n).HasLinearBase (fun x : Γ => (x : F)) := by
    cases d with
    | rational data => exact hraw
    | logarithmic data =>
      change (data.gate (fun p => (n p : ℝ) / (D : ℝ))).HasLinearBase (fun x : Γ => (x : F))
      exact sourceStageRationalLogData_linear_base_of_evaluation Γ basis data
        (fun p => Real.log (primes p)) (fun p => (n p : ℝ) / (D : ℝ))
        (sourceStagePrimeCombination_injective primes hp hinj) hraw
  obtain ⟨L,hL⟩ := hrounded
  exact ⟨(D : ℝ) • L, fun x => by simp only [SourceStageGate.scalePositive, hL, LinearMap.smul_apply, smul_eq_mul]⟩

noncomputable def SourceStageRawChart.normalized {X P : Type*} [Fintype P] {k : ℕ}
    (chart : SourceStageRawChart X k) (saved : List (SourceStageArithmeticGate X P k))
    (D : ℕ) (n : P → ℤ) (logs : P → ℝ) : SourceStageRawChart X k :=
  ⟨saved.map (fun gate => (gate.normalized D n).gate logs), chart.masks, chart.points⟩

noncomputable def SourceStageContinuedData.normalized {F P J : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype P]
    (Γ : Submodule ℤ F) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (basis : Module.Basis J ℤ Γ)
    {k : ℕ} {chart : SourceStageRawChart Γ k} (data : SourceStageContinuedData chart (fun x : Γ => (x : F)))
    (saved : List (SourceStageArithmeticGate Γ P k)) (primes : P → ℕ)
    (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes) {D : ℕ} (hD : 0 < D) (n : P → ℤ)
    (hrows : saved.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) = chart.gates) :
    SourceStageContinuedData (chart.normalized saved D n (fun p => Real.log (primes p)))
      (fun x : Γ => (x : F)) where
  low := data.low
  high := data.high
  points := data.points
  linear := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    apply a.normalized_linear_base Γ basis primes hp hinj hD n
    apply data.linear
    rw [← hrows]
    exact List.mem_map_of_mem ha
  integrality := data.integrality
  frozen := data.frozen
  masks := data.masks
  period := data.period
  positive_period := data.positive_period
  own_period := data.own_period

theorem SourceStageSignedGrid.normalized_chart_count {X P : Type*} [Fintype P] {k : ℕ}
    (chart : SourceStageRawChart X k) (saved : List (SourceStageArithmeticGate X P k)) {primes : P → ℕ}
    {samples : Set X} {T : ℝ} (grid : SourceStageSignedGrid saved.get primes samples T)
    (hrows : saved.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) = chart.gates)
    (x : X) (hx : x ∈ samples) (h m : ℤ)
    (hz : ∀ z ∈ chart.points x h m, ∀ j, |(z j : ℝ)| ≤ T)
    (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) :
    (chart.normalized saved grid.primeDen grid.primeNum (fun p => Real.log (primes p))).count x h m =
      chart.count x h m :=
  (grid.normalized_count chart saved hrows x hx h m hz hh hm).2





end Erdos269Proof
end

/- Inlined local module SourceStageClippedGridClient. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The signed rounding applies to the exact count of a prepared clipped child. -/
namespace Erdos269Proof

open scoped BigOperators Classical

private def sourceStageArithmeticAxis {X P : Type*} {k : ℕ} (i : Fin k) (u edge : ℤ) :
    SourceStageArithmeticGate X P k :=
  .rational ⟨fun _ => Pi.single i u, fun _ _ => 0, fun _ => 0, fun _ => (edge : ℚ), .weak⟩

private theorem sourceStageArithmeticAxis_gate {X P : Type*} [Fintype P] {k : ℕ}
    (i : Fin k) (u edge : ℤ) (logs : P → ℝ) :
    (sourceStageArithmeticAxis (X := X) (P := P) i u edge).gate logs =
      ⟨(u : ℝ) • LinearMap.proj i, fun _ => 0, 0, (edge : ℝ), .weak⟩ := by
  simp only [sourceStageArithmeticAxis, SourceStageArithmeticGate.gate, SourceStageRationalLogData.gate,
    sourceStageLogCombination_apply, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    one_nsmul, Rat.cast_intCast, mul_one, Rat.cast_zero]
  congr 1
  apply LinearMap.ext
  intro z
  simp [logSourceFunctional_apply, logRow, Pi.single_apply, smul_eq_mul, ite_mul]

noncomputable def sourceStageArithmeticBoxGates {X P : Type*} {k : ℕ} (low high : Fin k → ℤ) :
    List (SourceStageArithmeticGate X P k) :=
  (List.finRange k).flatMap (fun i => [sourceStageArithmeticAxis i (-1) (-low i),
    sourceStageArithmeticAxis i 1 (high i)])

theorem sourceStageArithmeticBoxGates_exact {X P : Type*} [Fintype P] {k : ℕ}
    (low high : Fin k → ℤ) (logs : P → ℝ) :
    (sourceStageArithmeticBoxGates (X := X) (P := P) low high).map (SourceStageArithmeticGate.gate logs) =
      sourceStageBoxGates low high := by
  have hneg (i : Fin k) : (((-1 : ℤ) : ℝ) • LinearMap.proj i : (Fin k → ℝ) →ₗ[ℝ] ℝ) =
      -LinearMap.proj i := by
    apply LinearMap.ext
    intro z
    change (((-1 : ℤ) : ℝ) * z i) = -z i
    norm_num
  have hlow (i : Fin k) :
      (sourceStageArithmeticAxis (X := X) (P := P) i (-1) (-low i)).gate logs = sourceStageBoxLower low i := by
    rw [sourceStageArithmeticAxis_gate]
    unfold sourceStageBoxLower
    rw [hneg i, Int.cast_neg]
  have hhigh (i : Fin k) :
      (sourceStageArithmeticAxis (X := X) (P := P) i 1 (high i)).gate logs = sourceStageBoxUpper high i := by
    rw [sourceStageArithmeticAxis_gate]
    unfold sourceStageBoxUpper
    rw [Int.cast_one, one_smul]
  simp only [sourceStageArithmeticBoxGates, sourceStageBoxGates, List.map_flatMap, List.map_cons,
    List.map_nil, hlow, hhigh]

theorem sourceStageArithmeticBoxGates_bounded {X P : Type*} {k : ℕ}
    (low high : Fin k → ℤ) (row : P → Fin k → ℤ) (samples : Set X) (D : ℕ) {H : ℝ} (hH : 1 ≤ H)
    (hlow : ∀ j, |(low j : ℝ)| ≤ H) (hhigh : ∀ j, |(high j : ℝ)| ≤ H) :
    ∀ a ∈ sourceStageArithmeticBoxGates (X := X) (P := P) low high,
      a.ordinaryNormal row ∧ a.Bounded samples D H := by
  have h0 := zero_le_one.trans hH
  have bound (i : Fin k) (u edge : ℤ) (hu : |(u : ℝ)| ≤ H) (he : |(edge : ℝ)| ≤ H) :
      (sourceStageArithmeticAxis (X := X) (P := P) i u edge).Bounded samples D H := by
    refine ⟨fun p j => ?_, fun _ _ _ => by simpa using h0, fun _ => by simpa using h0,
      fun _ => ?_⟩
    · by_cases hj : j = i <;> simp [hj, hu, h0]
    · exact ⟨by simpa only [Rat.cast_intCast] using he, by rw [Rat.den_intCast]; exact one_dvd D⟩
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨trivial, bound i (-1) (-low i) (by simpa using hH) (by simpa using hlow i)⟩
  · exact ⟨trivial, bound i 1 (high i) (by simpa using hH) (hhigh i)⟩

noncomputable def sourceStageArithmeticCellGates {X P T : Type*} {k : ℕ}
    (cells : Finset T) (low high : T → Fin k → ℤ) : List (SourceStageArithmeticGate X P k) :=
  cells.toList.flatMap (fun t => sourceStageArithmeticBoxGates (low t) (high t))

theorem sourceStageArithmeticCellGates_exact {X P T : Type*} [Fintype P] {k : ℕ}
    (cells : Finset T) (low high : T → Fin k → ℤ) (logs : P → ℝ) :
    (sourceStageArithmeticCellGates (X := X) (P := P) cells low high).map
      (SourceStageArithmeticGate.gate logs) = sourceStageCellGates cells low high := by
  simp only [sourceStageArithmeticCellGates, sourceStageCellGates, List.map_flatMap,
    sourceStageArithmeticBoxGates_exact]

theorem sourceStageArithmeticCellGates_bounded {X P T : Type*} {k : ℕ}
    (cells : Finset T) (low high : T → Fin k → ℤ) (row : P → Fin k → ℤ) (samples : Set X)
    (D : ℕ) {H : ℝ} (hH : 1 ≤ H)
    (hlow : ∀ t ∈ cells, ∀ j, |(low t j : ℝ)| ≤ H) (hhigh : ∀ t ∈ cells, ∀ j, |(high t j : ℝ)| ≤ H) :
    ∀ a ∈ sourceStageArithmeticCellGates (X := X) (P := P) cells low high,
      a.ordinaryNormal row ∧ a.Bounded samples D H := by
  intro a ha
  obtain ⟨t,ht,ha'⟩ := List.mem_flatMap.mp ha
  have htm := Finset.mem_toList.mp ht
  exact sourceStageArithmeticBoxGates_bounded _ _ row samples D hH (hlow t htm) (hhigh t htm) a ha'

theorem SourceFrozenPolarData.leafCap_arithmetic {X F Phase R ι P : Type*}
    [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup Phase] [NormedSpace ℝ Phase]
    [Fintype R] [DecidableEq R] [Fintype P] {k : ℕ}
    (polar : SourceFrozenPolarData X F Phase R k) {U : Finset ι}
    (cell : SourceStageClipCell U) (clock : ι → Fin k → ℤ) (logs : P → ℝ)
    (row : P → Fin k → ℤ) (samples : Set X) (D : ℕ) {H : ℝ} (hH : 1 ≤ H)
    (hlo : ∀ S ∈ cell.val, ∀ j, |((polar.lowScaled - sourceStageOffset clock S) j : ℝ)| ≤ H)
    (hhi : ∀ S ∈ cell.val, ∀ j, |((polar.highScaled - sourceStageOffset clock S) j : ℝ)| ≤ H) :
    let caps : List (SourceStageArithmeticGate X P k) :=
      sourceStageArithmeticCellGates cell.val (fun S => polar.lowScaled - sourceStageOffset clock S)
        (fun S => polar.highScaled - sourceStageOffset clock S)
    caps.map (SourceStageArithmeticGate.gate logs) = polar.leafCap cell clock ∧
      ∀ a ∈ caps, a.ordinaryNormal row ∧ a.Bounded samples D H := by
  exact ⟨sourceStageArithmeticCellGates_exact _ _ _ logs,
    sourceStageArithmeticCellGates_bounded _ _ _ row samples D hH hlo hhi⟩

theorem SourceStageSignedGrid.clippedChild_count {X P : Type*} [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (caps : List (SourceStageGate X k)) (B : ℤ)
    (saved : List (SourceStageArithmeticGate X P fit.rank)) {primes : P → ℕ}
    {samples : Set X} {T : ℝ}
    (grid : SourceStageSignedGrid saved.get primes samples T)
    (hrows : saved.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) =
      (fit.clippedChild caps B).gates)
    (x : X) (h m : ℤ) (hd : domain x h m) (hx : x ∈ samples)
    (hcap : ∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ caps, g.holds x z h m)
    (hbox : chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m)
    (hz : ∀ z ∈ (fit.clippedChild caps B).points x h m, ∀ j, |(z j : ℝ)| ≤ T)
    (hh : |(h : ℝ)| ≤ T) (hm : |(m : ℝ)| ≤ T) :
    let child := fit.clippedChild caps B
    let rounded := fun l => sourceStageRoundedGate (saved.get l) grid.primeDen grid.primeNum
    chart.count x h m = sourceStageMaskValue child.masks x h m *
      ∑ z ∈ child.points x h m, predicateBit (∀ l : Fin saved.length,
        (rounded l).row (fun j => (z j : ℝ)) ≤
          sourceStageGateIntercept (rounded l) x h m + (grid.shiftNum l : ℝ) / grid.shiftDen) := by
  dsimp only
  rw [← fit.clipped_child_count caps B x h m hd hcap hbox]
  unfold SourceStageRawChart.count
  congr 1
  apply Finset.sum_congr rfl
  intro z hz'
  rw [sourceStageGate_product_eq, ← hrows, List.forall_mem_map, List.forall_mem_iff_get]
  apply congrArg predicateBit
  apply propext
  apply forall_congr'
  intro l
  exact grid.exact_gate x hx h m z (hz z hz') hh hm l

theorem sourceStage_clippedChild_grid {X P : Type*} [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) {primes : P → ℕ}
    {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation primes c κ)
    (saved caps : List (SourceStageArithmeticGate X P k)) (B : ℤ)
    (hne : 0 < (saved ++ caps).length)
    (hchart : saved.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) = chart.gates)
    (row : P → Fin k → ℤ) (samples : Set X) {D E : ℕ}
    (hD : 0 < D) (hE : 0 < E) {H T U tol : ℝ} (hH : 1 ≤ H)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (htol : 0 < tol) (hlogs : ∀ p, |Real.log (primes p)| ≤ U)
    (hsaved : ∀ a ∈ saved ++ caps, a.ordinaryNormal row ∧ a.Bounded samples D H)
    (hsec : ∀ i j, |(fit.sectionMap (Pi.basisFun ℤ (Fin fit.q) i) j : ℝ)| ≤ H)
    (hker : ∀ i j, |((fit.basis i : Fin k → ℤ) j : ℝ)| ≤ H)
    (hbase : ∀ x ∈ samples, ∀ j, |(fit.base x j : ℝ)| ≤ H ∧ (fit.base x j).den ∣ E)
    (hown : ∀ j, |(fit.own j : ℝ)| ≤ H ∧ (fit.own j).den ∣ E)
    (hscale : ∀ j, |(fit.scale j : ℝ)| ≤ H ∧ (fit.scale j).den ∣ E) :
    let cap := caps.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p)))
    let child := (saved ++ caps).map (SourceStageArithmeticGate.pullback fit)
    let height := max ((k : ℝ) * H ^ 2) (H + (fit.q : ℝ) * k * H ^ 3)
    let newRow (p : P) (j : Fin fit.rank) := ∑ i, row p i * (fit.basis j : Fin k → ℤ) i
    child.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) =
      (fit.clippedChild cap B).gates ∧
    (∀ a ∈ child, a.ordinaryNormal newRow ∧ a.Bounded samples (D * E) height) ∧
    ∃ grid : SourceStageSignedGrid child.get primes samples T,
      grid.HasBudget (D * E) height U tol c κ := by
  let child := (saved ++ caps).map (SourceStageArithmeticGate.pullback fit)
  let height := max ((k : ℝ) * H ^ 2) (H + (fit.q : ℝ) * k * H ^ 3)
  have hlen : 0 < child.length := by simpa only [child, List.length_map] using hne
  let : Nonempty (Fin child.length) := ⟨⟨0,hlen⟩⟩
  have hpos : 0 ≤ H := zero_le_one.trans hH
  have hheight : 1 ≤ height := hH.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ (fit.q : ℝ) * k * H ^ 3)).trans
    (le_max_right _ _))
  obtain ⟨hchild, hdata⟩ := sourceStage_clippedChild_arithmetic fit (fun p => Real.log (primes p))
    saved caps B hchart row hH hsaved hsec hker hbase hown hscale
  refine ⟨hchild, hdata, ?_⟩
  exact sourceStage_saved_rational_grid child.get hc hsep samples (Nat.mul_pos hD hE)
    hheight hT hU htol hlogs (fun l => (hdata (child.get l) (List.get_mem child l)).2)





end Erdos269Proof
end

/- Inlined local module SourceStageForwardFitHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A single polynomial bound for the actual fitted graph and its homogeneous child box. -/
namespace Erdos269Proof

open scoped BigOperators

def SourceStageArithmeticGate.IsRational {X P : Type*} {k : ℕ} : SourceStageArithmeticGate X P k → Prop
  | .rational _ => True
  | .logarithmic _ => False

theorem SourceStageArithmeticGate.normalized_isRational {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageArithmeticGate X P k) (D : ℕ) (n : P → ℤ) :
    (a.normalized D n).IsRational := by
  cases a <;> trivial

def sourceStageFitFieldBound (k : ℕ) (T : ℝ) : ℝ := T + 2 * T * ((k : ℝ) * T ^ 3 + T)

def sourceStageFitBoxBound (k q l : ℕ) (T : ℝ) : ℝ :=
  T * (k : ℝ) * ((Nat.factorial l : ℝ) *
    ((k : ℝ) * T ^ 2 + k * T * (1 + (q : ℝ) * T * T)) ^ l)

def sourceStageChildHeight (k q l : ℕ) (T : ℝ) : ℝ :=
  let U := sourceStageFitFieldBound k T
  1 + 2 * T ^ 4 + (k : ℝ) * U ^ 2 + (U + (q : ℝ) * k * U ^ 3) + sourceStageFitBoxBound k q l T

theorem sourceStageChildHeight_polynomial (k q l : ℕ) :
    PolynomialUpperBound (sourceStageChildHeight k q l) := by
  let x := polynomialUpperBound_id
  have pk := polynomialUpperBound_const (k : ℝ) (Nat.cast_nonneg _)
  have pq := polynomialUpperBound_const (q : ℝ) (Nat.cast_nonneg _)
  have pf := polynomialUpperBound_const (Nat.factorial l : ℝ) (Nat.cast_nonneg _)
  have p1 := polynomialUpperBound_const (1 : ℝ) zero_le_one
  have p2 := polynomialUpperBound_const (2 : ℝ) (by norm_num)
  have pu : PolynomialUpperBound (sourceStageFitFieldBound k) :=
    x.add ((p2.mul x).mul ((pk.mul (x.pow 3)).add x))
  have pb : PolynomialUpperBound (sourceStageFitBoxBound k q l) :=
    (x.mul pk).mul (pf.mul (((pk.mul (x.pow 2)).add
      ((pk.mul x).mul (p1.add ((pq.mul x).mul x)))).pow l))
  exact (((p1.add (p2.mul (x.pow 4))).add (pk.mul (pu.pow 2))).add
    (pu.add ((pq.mul pk).mul (pu.pow 3)))).add pb

private theorem sourceStageIntegerMap_size {k q : ℕ} (L : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (z : Fin k → ℤ) {B H : ℝ} (hB : 0 ≤ B) (hz : ∀ j, |(z j : ℝ)| ≤ H)
    (hL : ∀ j i, |(L (Pi.basisFun ℤ (Fin k) j) i : ℝ)| ≤ B) (i : Fin q) :
    |(L z i : ℝ)| ≤ (k : ℝ) * B * H := by
  have hr : z = ∑ j, z j • Pi.basisFun ℤ (Fin k) j := by
    symm
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℤ (Fin k)).sum_repr z
  have heq : L z i = ∑ j, z j * L (Pi.basisFun ℤ (Fin k) j) i := by
    conv_lhs => rw [hr]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [heq]
  push_cast
  calc
    _ ≤ ∑ j, |(z j : ℝ) * (L (Pi.basisFun ℤ (Fin k) j) i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, H * B := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hz j) (hL j i) (abs_nonneg _) ((abs_nonneg _).trans (hz j)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem SourceStageAffineFit.clippedChild_radius_bound {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) {B : ℤ} {T : ℝ} (hT : 0 ≤ T) (hB : |(B : ℝ)| ≤ T)
    (hQ : ∀ i j, |(fit.quotientMap (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤ T)
    (hsec : ∀ i j, |(fit.sectionMap (Pi.basisFun ℤ (Fin fit.q) i) j : ℝ)| ≤ T)
    (hker : ∀ i j, |((fit.basis i : Fin k → ℤ) j : ℝ)| ≤ T)
    (j : Fin fit.rank) :
    let C := sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    |(sourceStageBoxImageRadius C B j : ℝ)| ≤ sourceStageFitBoxBound k fit.q fit.rank T := by
  let C := sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
  have hC := fun i : Fin k =>
    sourceStage_fiber_coordinate_matrix_bound fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
      hT hT hT hQ hsec hker i j
  have H := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hC i)
  have hsum0 : (0 : ℝ) ≤ ∑ i : Fin k, |(C (Pi.basisFun ℤ (Fin k) i) j : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  change |(sourceStageBoxImageRadius C B j : ℝ)| ≤ _
  simp only [sourceStageBoxImageRadius, Int.cast_mul, Int.cast_sum, Int.cast_abs, abs_mul, abs_of_nonneg hsum0]
  unfold sourceStageFitBoxBound
  have hs := mul_le_mul hB H (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hT
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hs

theorem sourceStage_clippedChild_forward_bound {X P : Type*} [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (logs : P → ℝ)
    (saved caps : List (SourceStageArithmeticGate X P k)) (B : ℤ)
    (hrows : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates)
    (samples : Set X) {D Dfit : ℕ} (hD : 0 < D) (hDf : 0 < Dfit)
    (a b : SourceStageFitWitness chart domain) (hminor : a.h * b.m - b.h * a.m ≠ 0)
    (ha : a.x ∈ samples) (hb : b.x ∈ samples) {T : ℝ} (hT : 1 ≤ T)
    (hDcap : (D : ℝ) ≤ T) (hDfit : (Dfit : ℝ) ≤ T) (hB : |(B : ℝ)| ≤ T)
    (hsaved : ∀ g ∈ saved ++ caps, g.IsRational ∧ g.Bounded samples D T)
    (hQ : ∀ i j, |(fit.quotientMap (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤ T)
    (hsec : ∀ i j, |(fit.sectionMap (Pi.basisFun ℤ (Fin fit.q) i) j : ℝ)| ≤ T)
    (hker : ∀ i j, |((fit.basis i : Fin k → ℤ) j : ℝ)| ≤ T)
    (hbase : ∀ x ∈ samples, ∀ j, |(fit.base x j : ℝ)| ≤ T)
    (hbaseDen : ∀ x j, (fit.base x j).den ∣ Dfit)
    (haH : |(a.h : ℝ)| ≤ T) (hbH : |(b.h : ℝ)| ≤ T)
    (haM : |(a.m : ℝ)| ≤ T) (hbM : |(b.m : ℝ)| ≤ T)
    (hbox : ∀ x h m, domain x h m →
      chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    let cap := caps.map (SourceStageArithmeticGate.gate logs)
    let next := fit.clippedChild cap B
    let roster := (saved ++ caps).map (SourceStageArithmeticGate.pullback fit)
    let height := sourceStageChildHeight k fit.q fit.rank T
    let R := sourceStageBoxImageRadius
      (sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis) B
    roster.map (SourceStageArithmeticGate.gate logs) = next.gates ∧
      next.points = (fun _ _ m => sourceStageIntegerBox (-R) R m) ∧
      (∀ j, |(R j : ℝ)| ≤ height) ∧
      ∃ nextDen : ℕ, 0 < nextDen ∧ (nextDen : ℝ) ≤ height ∧
        ∀ g ∈ roster, g.IsRational ∧ g.Bounded samples nextDen height := by
  let U := sourceStageFitFieldBound k T
  let height := sourceStageChildHeight k fit.q fit.rank T
  let V := (k : ℝ) * T ^ 3 + T
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hTU : T ≤ U := by
    unfold U sourceStageFitFieldBound
    exact le_add_of_nonneg_right (by simpa only [V] using
      (show 0 ≤ 2 * T * V by positivity))
  have hU : 1 ≤ U := hT.trans hTU
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hproj (w : SourceStageFitWitness chart domain) (hw : w.x ∈ samples) (hm : |(w.m : ℝ)| ≤ T)
      (j : Fin fit.q) : |(fit.quotientMap w.z j : ℝ) - (fit.base w.x j : ℝ)| ≤ V := by
    have hz : ∀ i, |(w.z i : ℝ)| ≤ T ^ 2 := by
      intro i
      obtain ⟨hl,hu⟩ := (mem_sourceStageIntegerBox _ _ _ _).mp
        (hbox w.x w.h w.m w.inDomain w.inPoints) i
      have hz : |w.z i| ≤ w.m * B := abs_le.mpr ⟨by simpa only [mul_neg] using hl, hu⟩
      have hzR : |(w.z i : ℝ)| ≤ (w.m : ℝ) * (B : ℝ) := by exact_mod_cast hz
      calc
        _ ≤ |(w.m : ℝ) * (B : ℝ)| := hzR.trans (le_abs_self _)
        _ ≤ T ^ 2 := by rw [abs_mul, pow_two]; exact mul_le_mul hm hB (abs_nonneg _) hT0
    have h := sourceStageIntegerMap_size fit.quotientMap w.z hT0 hz hQ j
    apply (abs_sub _ _).trans
    have hab := add_le_add h (hbase w.x hw j)
    exact hab.trans_eq (by dsimp [V]; ring)
  obtain ⟨hE,hEcap,hEbase,hOwn,hScale⟩ := sourceStage_fit_cramer_budget fit a b hDf hbaseDen hminor
    hT0 hT0 hV haH hbH haM hbM (hproj a ha haM) (hproj b hb hbM)
  let E := Dfit * (a.h * b.m - b.h * a.m).natAbs
  have hboundU {g : SourceStageArithmeticGate X P k} (hg : g.Bounded samples D T) :
      g.Bounded samples D U := by
    cases g with
    | rational g =>
      exact ⟨fun p j => (hg.1 p j).trans hTU,
        fun x hx p => ⟨(hg.2.1 x hx p).1.trans hTU,(hg.2.1 x hx p).2⟩,
        fun p => ⟨(hg.2.2.1 p).1.trans hTU,(hg.2.2.1 p).2⟩,
        fun p => ⟨(hg.2.2.2 p).1.trans hTU,(hg.2.2.2 p).2⟩⟩
    | logarithmic g =>
      exact ⟨fun p j => (hg.1 p j).trans hTU,
        fun x hx p => ⟨(hg.2.1 x hx p).1.trans hTU,(hg.2.1 x hx p).2⟩,
        fun p => ⟨(hg.2.2.1 p).1.trans hTU,(hg.2.2.1 p).2⟩,
        fun p => ⟨(hg.2.2.2 p).1.trans hTU,(hg.2.2.2 p).2⟩⟩
  have hUfit : 2 * T * V ≤ U := by unfold U sourceStageFitFieldBound; dsimp [V]; linarith
  obtain ⟨hEq,hOut⟩ := sourceStage_clippedChild_arithmetic fit logs saved caps B hrows
    (0 : P → Fin k → ℤ) hU
    (fun g hg => ⟨by
        have hg' := (hsaved g hg).1
        cases g with
        | rational _ => trivial
        | logarithmic _ => exact hg'.elim,
      hboundU (hsaved g hg).2⟩)
    (fun i j => (hsec i j).trans hTU) (fun i j => (hker i j).trans hTU)
    (fun x hx j => ⟨(hbase x hx j).trans hTU, (hbaseDen x j).trans hEbase⟩)
    (fun j => ⟨(hOwn j).1.trans hUfit,(hOwn j).2⟩)
    (fun j => ⟨(hScale j).1.trans hUfit,(hScale j).2⟩)
  have hboxHeight : sourceStageFitBoxBound k fit.q fit.rank T ≤ height := by
    dsimp only [height, sourceStageChildHeight]
    have hpos : 0 ≤ 1 + 2 * T ^ 4 + (k : ℝ) * U ^ 2 + (U + (fit.q : ℝ) * k * U ^ 3) := by positivity
    linarith only [hpos]
  have hDc : ((D * E : ℕ) : ℝ) ≤ 2 * T ^ 4 := by
    rw [Nat.cast_mul]
    have hp : (E : ℝ) ≤ T * (2 * T * T) :=
      hEcap.trans (mul_le_mul_of_nonneg_right hDfit (by positivity))
    exact (mul_le_mul hDcap hp (Nat.cast_nonneg _) hT0).trans_eq (by ring)
  have hbaseRadius : 0 ≤ sourceStageFitBoxBound k fit.q fit.rank T := by
    unfold sourceStageFitBoxBound
    positivity
  have hHd : ((D * E : ℕ) : ℝ) ≤ height := hDc.trans (by
    dsimp only [height, sourceStageChildHeight]
    have h1 : 0 ≤ (k : ℝ) * U ^ 2 := by positivity
    have h2 : 0 ≤ U + (fit.q : ℝ) * k * U ^ 3 := by positivity
    linarith only [h1,h2,hbaseRadius])
  have hHgate : max ((k : ℝ) * U ^ 2) (U + (fit.q : ℝ) * k * U ^ 3) ≤ height := by
    dsimp only [height, sourceStageChildHeight]
    have h1 : 0 ≤ (k : ℝ) * U ^ 2 := by positivity
    have h2 : 0 ≤ U + (fit.q : ℝ) * k * U ^ 3 := by positivity
    exact max_le (by linarith [show 0 ≤ 2 * T ^ 4 by positivity])
      (by linarith [show 0 ≤ 2 * T ^ 4 by positivity])
  refine ⟨hEq,rfl,fun j => (fit.clippedChild_radius_bound hT0 hB hQ hsec hker j).trans hboxHeight,
    D * E,Nat.mul_pos hD hE,hHd,?_⟩
  intro g hg
  have hi := (hOut g hg).2
  obtain ⟨old,hold,heq⟩ := List.mem_map.mp hg
  subst g
  cases old with
  | logarithmic old => exact False.elim (hsaved _ hold).1
  | rational old =>
    exact ⟨trivial, fun p j => (hi.1 p j).trans hHgate,
      fun x hx p => ⟨(hi.2.1 x hx p).1.trans hHgate,(hi.2.1 x hx p).2⟩,
      fun p => ⟨(hi.2.2.1 p).1.trans hHgate,(hi.2.2.1 p).2⟩,
      fun p => ⟨(hi.2.2.2 p).1.trans hHgate,(hi.2.2.2 p).2⟩⟩




end Erdos269Proof
end

/- Inlined local module SourceStageRationalChartBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Arithmetic attached to the literal continued chart, its physical box and its saved base domain. -/
namespace Erdos269Proof

structure SourceStageRationalChartBounds {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k : ℕ} {embed : X → F} (chart : SourceStageRawChart X k)
    (data : SourceStageContinuedData chart embed) (samples : Set X) (H : ℝ) where
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_le : (denominator : ℝ) ≤ H
  coefficients : Fin chart.gates.length → SourceStageRationalLogData X Unit k
  gate_eq : ∀ i, (coefficients i).gate (fun _ => 1) = chart.gates.get i
  coefficient_bounds : ∀ i, (coefficients i).Bounded samples denominator H
  low_le : ∀ j, |(data.low j : ℝ)| ≤ H
  high_le : ∀ j, |(data.high j : ℝ)| ≤ H

namespace SourceStageRationalChartBounds

variable {X F : Type*} [AddCommGroup F] [Module ℝ F]
  {k : ℕ} {embed : X → F} {chart : SourceStageRawChart X k}
  {data : SourceStageContinuedData chart embed} {samples : Set X} {H : ℝ}
  (h : SourceStageRationalChartBounds chart data samples H)

def integerNormal (i : Fin chart.gates.length) : Fin k → ℤ := (h.coefficients i).row ()

theorem integerNormal_eq (i : Fin chart.gates.length) (j : Fin k) :
    (chart.gates.get i).row (Pi.single j 1) = (h.integerNormal i j : ℝ) := by
  classical
  rw [← h.gate_eq i]
  simp [integerNormal, SourceStageRationalLogData.gate, logSourceFunctional_apply,
    logRow, Pi.single_apply, mul_ite]

include h in
theorem row_bound (i : Fin chart.gates.length) (j : Fin k) :
    |(chart.gates.get i).row (Pi.single j 1)| ≤ H := by
  rw [h.integerNormal_eq i j]
  exact (h.coefficient_bounds i).1 () j

include h in
theorem base_bound (i : Fin chart.gates.length) (x : X) (hx : x ∈ samples) :
    |(chart.gates.get i).base x| ≤ H := by
  rw [← h.gate_eq i]
  simpa [SourceStageRationalLogData.gate, sourceStageLogCombination_apply] using
    ((h.coefficient_bounds i).2.1 x hx ()).1

include h in
theorem own_bound (i : Fin chart.gates.length) : |(chart.gates.get i).own| ≤ H := by
  rw [← h.gate_eq i]
  simpa [SourceStageRationalLogData.gate, sourceStageLogCombination_apply] using
    ((h.coefficient_bounds i).2.2.1 ()).1

include h in
theorem scale_bound (i : Fin chart.gates.length) : |(chart.gates.get i).scale| ≤ H := by
  rw [← h.gate_eq i]
  simpa [SourceStageRationalLogData.gate, sourceStageLogCombination_apply] using
    ((h.coefficient_bounds i).2.2.2 ()).1

noncomputable def of_saved {P : Type*} [Fintype P]
    (saved : List (SourceStageArithmeticGate X P k)) (logs : P → ℝ)
    {D : ℕ} (hD : 0 < D) (hDH : (D : ℝ) ≤ H)
    (hEq : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates)
    (hSaved : ∀ a ∈ saved, a.IsRational ∧ a.Bounded samples D H)
    (hLow : ∀ j, |(data.low j : ℝ)| ≤ H) (hHigh : ∀ j, |(data.high j : ℝ)| ≤ H) :
    SourceStageRationalChartBounds chart data samples H := by
  have hcoef (i : Fin chart.gates.length) :
      ∃ d : SourceStageRationalLogData X Unit k,
        d.gate (fun _ => 1) = chart.gates.get i ∧ d.Bounded samples D H := by
    have hm : chart.gates.get i ∈ saved.map (SourceStageArithmeticGate.gate logs) := by
      rw [hEq]
      exact List.get_mem chart.gates i
    obtain ⟨a,ha,hgate⟩ := List.mem_map.mp hm
    obtain ⟨hr,hb⟩ := hSaved a ha
    cases a with
    | rational d => exact ⟨d,hgate,hb⟩
    | logarithmic d => exact False.elim hr
  choose coefs hc using hcoef
  exact ⟨D,hD,hDH,coefs,fun i => (hc i).1,fun i => (hc i).2,hLow,hHigh⟩

end SourceStageRationalChartBounds

def SourceStageRationalChartBounds.mono_height {X F : Type*}
    [AddCommGroup F] [Module ℝ F] {k : ℕ} {chart : SourceStageRawChart X k}
    {embed : X → F} {data : SourceStageContinuedData chart embed} {samples : Set X}
    {H J : ℝ} (certificate : SourceStageRationalChartBounds chart data samples H) (hHJ : H ≤ J) :
    SourceStageRationalChartBounds chart data samples J where
  denominator := certificate.denominator
  denominator_pos := certificate.denominator_pos
  denominator_le := certificate.denominator_le.trans hHJ
  coefficients := certificate.coefficients
  gate_eq := certificate.gate_eq
  coefficient_bounds := fun i =>
    let b := certificate.coefficient_bounds i
    ⟨fun p j => (b.1 p j).trans hHJ,
      fun x hx p => ⟨(b.2.1 x hx p).1.trans hHJ,(b.2.1 x hx p).2⟩,
      fun p => ⟨(b.2.2.1 p).1.trans hHJ,(b.2.2.1 p).2⟩,
      fun p => ⟨(b.2.2.2 p).1.trans hHJ,(b.2.2.2 p).2⟩⟩
  low_le := fun j => (certificate.low_le j).trans hHJ
  high_le := fun j => (certificate.high_le j).trans hHJ




end Erdos269Proof
end

/- Inlined local module SourceRootNormalizedBoxed. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The initial exact rational replacement supplies both polar box axes and saved arithmetic. -/
namespace Erdos269Proof

theorem exists_sourceRoot_normalized_boxed
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Γ : Submodule ℤ F) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (basis : Module.Basis J ℤ Γ)
    {r k κ : ℕ} {chart : SourceStageRawChart Γ k}
    (data : SourceStageContinuedData chart (fun x : Γ => (x : F)))
    (saved : List (SourceStageArithmeticGate Γ (Fin r) k)) (hsaved : 0 < saved.length)
    (primes : Fin r → ℕ) (hp : ∀ p, (primes p).Prime) (hinj : Function.Injective primes)
    (hrows : saved.map (SourceStageArithmeticGate.gate (fun p => Real.log (primes p))) = chart.gates)
    {c : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation primes c (κ : ℝ))
    (samples : Set Γ) {D : ℕ} (hD : 0 < D) {H U T : ℝ}
    (hH : 1 ≤ H) (hDcap : (D : ℝ) ≤ H) (hU₀ : 0 ≤ U) (hU : U ≤ H)
    (hT₀ : 0 ≤ T) (hT : T ≤ H) (hk : k ≤ r) (hlogs : ∀ p, |Real.log (primes p)| ≤ U)
    (hArithmetic : ∀ gate ∈ saved, gate.Bounded samples D H)
    (hlow : ∀ j, |(data.low j : ℝ)| ≤ H) (hhigh : ∀ j, |(data.high j : ℝ)| ≤ H)
    (domain : SourceStageDomain Γ)
    (hDomain : ∀ x h m, domain x h m →
      x ∈ samples ∧ (∀ z ∈ chart.points x h m, ∀ j, |(z j : ℝ)| ≤ T) ∧
        |(h : ℝ)| ≤ T ∧ |(m : ℝ)| ≤ T) :
    ∃ replacement : SourceStageRawChart Γ k,
      ∃ cert : SourceStageContinuedData replacement (fun x : Γ => (x : F)),
      Nonempty (SourceStageCapAxes replacement cert.low cert.high) ∧
      Nonempty (SourceStageRationalChartBounds replacement cert samples
        (sourceRootNormalizedHeight r κ c H)) ∧
      replacement.gates.length = chart.gates.length + 2 * k ∧
      cert.period = data.period ∧ cert.integrality = data.integrality ∧ cert.frozen = data.frozen ∧
      ∀ x h m, domain x h m → chart.count x h m = replacement.count x h m := by
  classical
  let _ : Nonempty (Fin saved.length) := ⟨⟨0, hsaved⟩⟩
  obtain ⟨grid, hGrid⟩ := sourceStage_saved_rational_grid saved.get hc hsep samples hD
    hH hT₀ hU₀ (show (0 : ℝ) < 1 from zero_lt_one) hlogs
    (fun l => hArithmetic _ (List.get_mem saved l))
  obtain ⟨hBig, _, hBound⟩ :=
    grid.initial_normalization_bounds hD hH hT₀ hU₀ hDcap hT hU hk hc hGrid hlogs
  let logs := fun p => Real.log (primes p)
  let normal := fun gate : SourceStageArithmeticGate Γ (Fin r) k =>
    gate.normalized grid.primeDen grid.primeNum
  let cert := data.normalized Γ basis saved primes hp hinj grid.primeDen_pos grid.primeNum hrows
  let newSaved := saved.map normal ++ sourceStageArithmeticBoxGates cert.low cert.high
  have hNew : newSaved.map (SourceStageArithmeticGate.gate logs) = cert.boxedChart.gates := by
    simp only [newSaved, List.map_append, List.map_map, sourceStageArithmeticBoxGates_exact]
    rfl
  have hBounds : ∀ gate ∈ newSaved, gate.IsRational ∧
      gate.Bounded samples D (sourceRootNormalizedHeight r κ c H) := by
    intro gate hgate
    rcases List.mem_append.mp hgate with hgate | hgate
    · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hgate
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hraw
      exact ⟨(saved.get i).normalized_isRational _ _, hBound i (hArithmetic _ (List.get_mem saved i))⟩
    · refine ⟨?_, ?_⟩
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hgate
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact trivial
      · exact ((sourceStageArithmeticBoxGates_bounded cert.low cert.high
            (fun _ _ => 0) samples D hH hlow hhigh gate hgate).2).mono_height hBig
  refine ⟨cert.boxedChart, cert.boxedData, ⟨cert.boxedAxes⟩,
    ⟨SourceStageRationalChartBounds.of_saved newSaved logs hD (hDcap.trans hBig) hNew hBounds
      (fun j => (hlow j).trans hBig) (fun j => (hhigh j).trans hBig)⟩, ?_, rfl, rfl, rfl, ?_⟩
  · rw [cert.boxedChart_gates_length]
    simp only [SourceStageRawChart.normalized, List.length_map]
    have hlen := congrArg List.length hrows
    simpa only [List.length_map] using congrArg (fun n : ℕ => n + 2 * k) hlen
  · intro x h m hd
    obtain ⟨hx, hz, hh, hm⟩ := hDomain x h m hd
    exact (grid.normalized_chart_count chart saved hrows x hx h m hz hh hm).symm.trans
      (cert.boxedChart_count x h m).symm

end Erdos269Proof

end

/- Inlined local module SourceRootNativeChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Native bounded sections produce the same initial chart with a polynomial box. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section


theorem sourceRoot_intrinsic_periodic_chart_with_height {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (L : Submodule ℤ ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) × ℤ))
    (period : MainComplement (Fin r) i → ℝ) (box : MainComplement (Fin r) i → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : MainComplement (Fin r) i → ℤ) (e : ℤ)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    {B Mcap D : ℤ} (hB : 0 ≤ B) (hD0 : D ≠ 0) {q t : ℕ} (hq : 0 < q) (ht : t ≤ r+1+1)
    {H : ℝ} (hH : 0 ≤ H) (hBH : (B : ℝ) ≤ H) (hMH : (Mcap : ℝ) ≤ H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabel : ∀ a ∈ labels, |(a.1 : ℝ)| ≤ H ∧ 0 < a.2 ∧ a.2 ≤ Mcap) :
    let Γ := witnessIntegerLattice W
    let own := SourceRootOwnReal.integerOwn i W
    let p := sourceRootAugmentProjection L (sourceRootOwnProjection (ι := MainComplement (Fin r) i) own)
    let enc := sourceRootNativeEncode i W L
    let encP := sourceRootNativeProjectionCoordinates W
    let A := sourceRootNativeHeight r H
    let K := sourceRootNativeBoxHeight r H
    let crosses (x : Γ) (h m : ℤ) :=
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainCrossingSet period box ownPeriod θ d e m (own x + h)
    ∀ (bp : Module.Basis (Fin t) ℤ p.range) (N : SourceRootInitialSection p),
      N.rank ≤ r+r+1 → (hD : ∀ v : (Γ × ℤ) × ℤ, D • v ∈ p.range) →
      (((0 : Γ),(q : ℤ)),(0 : ℤ)) ∈ p.range →
      (∀ j k, |(encP (bp j : _) k : ℝ)| ≤ A) →
      (∀ j k, |(enc (N.sectionMap (bp j)) k : ℝ)| ≤ A) →
      (∀ j k, |(enc (N.basis j : L) k : ℝ)| ≤ A) →
      (∀ x ∈ bases, ∀ a ∈ labels, ∀ z ∈ crosses x a.1 a.2,
        ((((z, own x + a.1), x), a.2) ∈ L) ∧ ∀ j, |z j| ≤ B * a.2) →
      ∃ raw : SourceStageRawChart Γ N.rank,
        raw.gates.length = 2 + 4 * (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
          Fintype.card (MainComplement (Fin r) i)) ∧
        raw.gates = (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
          sourceRootInitialGates own N.sectionMap N.basis period box ownPeriod θ d e B D hD) ∧
        (∃ data : SourceStageContinuedData raw (fun x : Γ => (x : W)),
          data.frozen = [] ∧ data.period = q ∧ data.low = (fun _ => -K) ∧
          data.high = (fun _ => K) ∧
          data.integrality = [fun x h m => ((x,h),m) ∈ p.range]) ∧
        ∀ x ∈ bases, ∀ a ∈ labels, raw.count x a.1 a.2 = ((crosses x a.1 a.2).ncard : ℤ) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  intro Γ own p enc encP A K crosses bp N hk hD hqMem hImage hSection hKernel hinclude
  have hA : 0 ≤ A := by
    obtain ⟨_,_,_,h⟩ := sourceRootNativeHeight_polynomial r
    exact (h H hH).1
  obtain ⟨clip,hclip,hclipBound⟩ := sourceRoot_intrinsic_clip_height i W L bases labels
    hB hH hBH hMH hBase hLabel
  let S := (t : ℝ) * sourceRootCoordinateBound (r+1+1) t A H * A
  have hS : 0 ≤ S := by dsimp [S,sourceRootCoordinateBound]; positivity
  have hEval (x : Γ) (hx : x ∈ bases) (a : ℤ × ℤ) (ha : a ∈ labels)
      (hx' : ((x,a.1),a.2) ∈ p.range) (j : Fin (r+r+1)) :
      |(enc (N.sectionMap ⟨((x,a.1),a.2),hx'⟩) j : ℝ)| ≤ S := by
    let ep := encP.comp p.range.subtype
    have hep : Function.Injective ep :=
      (sourceRootNativeProjectionCoordinates_injective W).comp Subtype.coe_injective
    have hm : |(a.2 : ℝ)| ≤ H := by
      have hl := hLabel a ha
      rw [abs_of_pos (by exact_mod_cast hl.2.1 : (0 : ℝ) < a.2)]
      exact (by exact_mod_cast hl.2.2 : (a.2 : ℝ) ≤ Mcap).trans hMH
    exact sourceRoot_intrinsic_section_value_bound ep hep enc bp N.sectionMap ⟨_,hx'⟩
      hA hH hImage (sourceRoot_intrinsic_parameter_height W x a (hBase x hx) (hLabel a ha).1 hm)
      hSection hA j
  let K' := sourceRootNativeBoxTerm r N.rank t H
  let raw := sourceRootCrossingRaw period box ownPeriod θ d e Γ
  let tag := sourceRootCrossingBoundary box
  let rows := sourceRootOriginalRows (MainComplement (Fin r) i)
  let early := sourceRootStageChart p N.sectionMap N.sectionRight N.basis raw tag rows clip D hD
  have hEarly : ∀ x ∈ bases, ∀ a ∈ labels,
      early.points x a.1 a.2 ⊆ sourceStageIntegerBox (fun _ => -K') (fun _ => K') a.2 :=
    sourceRoot_raw_points_box_of_height p N.sectionMap N.sectionRight N.basis
      enc (sourceRootNativeEncode_injective i W L) raw tag rows clip D hD bases labels
      (fun a ha => (hLabel a ha).2.1) hA (by positivity : 0 ≤ H^2+2*H) hS
      hKernel hclipBound hEval
  have hK : K' ≤ K := sourceRootNativeBoxTerm_le r N.rank t hk ht H
  have hBox (x : Γ) (hx : x ∈ bases) (a : ℤ × ℤ) (ha : a ∈ labels) :
      early.points x a.1 a.2 ⊆ sourceStageIntegerBox (fun _ => -K) (fun _ => K) a.2 := by
    intro z hz
    have hsmall := (mem_sourceStageIntegerBox _ _ _ _).mp (hEarly x hx a ha hz)
    apply (mem_sourceStageIntegerBox _ _ _ _).mpr
    intro j
    have hm := mul_le_mul_of_nonneg_left hK (hLabel a ha).2.1.le
    have ⟨hl,hu⟩ := hsmall j
    simp only [mul_neg] at hl ⊢
    exact ⟨(neg_le_neg hm).trans hl, hu.trans hm⟩
  exact sourceRoot_initial_periodic_chart_with_box Γ own N.sectionMap N.sectionRight N.basis
    hD0 hD hq hqMem period box ownPeriod θ d e bases labels B K clip hclip hBox hinclude

end
end Erdos269Proof

end

/- Inlined local module SourceRootBoundedRetainedChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A periodic retained chart from the uniformly bounded intrinsic section. -/
namespace Erdos269Proof

open scoped Classical

structure SourceRootInitialNativeData {r k : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (L : Submodule ℤ ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) × ℤ))
    (raw : SourceStageRawChart (witnessIntegerLattice W) k)
    (period : MainComplement (Fin r) i → ℝ) (box : MainComplement (Fin r) i → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : MainComplement (Fin r) i → ℤ) (e B D : ℤ) (H : ℝ) where
  grid_positive : 0 < D
  grid : ∀ v : (witnessIntegerLattice W × ℤ) × ℤ, D • v ∈
    (sourceRootAugmentProjection L (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))).range
  sectionMap :
    (sourceRootAugmentProjection L (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))).range →ₗ[ℤ] L
  sectionRight :
    (sourceRootAugmentProjection L (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))).rangeRestrict.comp
      sectionMap = LinearMap.id
  basis : Module.Basis (Fin k) ℤ
    (sourceRootAugmentProjection L (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))).rangeRestrict.ker
  imageRank : ℕ
  imageRank_le : imageRank ≤ r+1+1
  imageBasis : Module.Basis (Fin imageRank) ℤ
    (sourceRootAugmentProjection L (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))).range
  imageHeight : ∀ j l, |(sourceRootNativeProjectionCoordinates W (imageBasis j : _) l : ℝ)| ≤ sourceRootNativeHeight r H
  sectionHeight : ∀ j l, |(sourceRootNativeEncode i W L (sectionMap (imageBasis j)) l : ℝ)| ≤ sourceRootNativeHeight r H
  basisHeight : ∀ j l, |(sourceRootNativeEncode i W L (basis j : L) l : ℝ)| ≤ sourceRootNativeHeight r H
  gates_exact :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    raw.gates = sourceRootInitialGates (SourceRootOwnReal.integerOwn i W) sectionMap basis period box
      ownPeriod θ d e B D grid



theorem sourceRoot_bounded_retained_chart {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (S : Set (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W))
    (anchor : ((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W)
    {m₀ q : ℤ} (hm₀ : 0 < m₀) (hq : 0 < q)
    (period : MainComplement (Fin r) i → ℝ) (box : MainComplement (Fin r) i → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : MainComplement (Fin r) i → ℤ) (e : ℤ)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    {B Mcap : ℤ} (hB : 0 ≤ B) {H : ℝ} (hH : 0 ≤ H) (hBH : (B : ℝ) ≤ H) (hMH : (Mcap : ℝ) ≤ H)
    (hS : ∀ z ∈ S, ∀ k, |(sourceRootFlatCoordinates i W z k : ℝ)| ≤ H)
    (ha : ∀ k, |(sourceRootFlatCoordinates i W anchor k : ℝ)| ≤ H) (hmHeight : |(m₀ : ℝ)| ≤ H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabel : ∀ a ∈ labels, |(a.1 : ℝ)| ≤ H ∧ 0 < a.2 ∧ a.2 ≤ Mcap) :
    let Γ := witnessIntegerLattice W
    let j := sourceRootSignedLift i W
    let V := Submodule.span ℝ (j '' S)
    let own := SourceRootOwnReal.integerOwn i W
    let pureOwn := sourceRootOwnProjection (ι := MainComplement (Fin r) i) own
    let hor := ((V.restrictScalars ℤ).comap j).map pureOwn
    let D := (hor.comap (LinearMap.inl ℤ Γ ℤ)).toAddSubgroup.index
    let L := sourceRootAffineLattice V j ((m₀ : ℝ)⁻¹ • j anchor)
    let p := sourceRootAugmentProjection L pureOwn
    let crossing x h m :=
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainCrossingSet period box ownPeriod θ d e m (own x + h)
    Function.Injective (horizontalProjection V) →
    (∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range) →
    0 < D → (0,q) ∈ hor →
    (∀ x ∈ bases, ∀ a ∈ labels, ∀ z ∈ crossing x a.1 a.2,
      ((((z, own x + a.1), x), a.2) ∈ L) ∧ ∀ k, |z k| ≤ B * a.2) →
    ∃ root : SourceRootRetainedChart (fun x : Γ => (x : W))
      (fun x h m => x ∈ bases ∧ (h,m) ∈ labels)
      (fun x h m => ((crossing x h m).ncard : ℤ)) (r - Module.finrank ℝ W - 1),
      root.data.period = q.toNat ∧
      root.raw.gates.length = 2 + 4 * (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
          Fintype.card (MainComplement (Fin r) i)) ∧
      root.data.integrality = [fun x h m => ((x,h),m) ∈ p.range] ∧
      root.data.low = (fun _ => -sourceRootNativeBoxHeight r H) ∧
      root.data.high = (fun _ => sourceRootNativeBoxHeight r H) ∧
      Nonempty (SourceRootInitialNativeData i W L root.raw period box ownPeriod θ d e B ((D : ℤ) * q * m₀) H) := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  intro Γ j V own pureOwn hor D L p crossing hOrdinary hHorizontal hD hperiod hinclude
  have hgrid := sourceRoot_augmented_grid_of_period V j pureOwn anchor hm₀.ne' hperiod
  have hD0 : (D : ℤ) * q * m₀ ≠ 0 := by positivity
  have hqnat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hqpos : 0 < q.toNat := by omega
  have hPeriodAug : (((0 : Γ), (q.toNat : ℤ)), (0 : ℤ)) ∈ p.range := by
    rw [hqnat]
    exact sourceRootMask_period_from_vertical V j _ pureOwn hperiod
  obtain ⟨n,hn,basis,t,ht,bp,N,hRankN,_,_,hImage,hSection,hKernel⟩ :=
    sourceRoot_intrinsic_bounded_data i W S anchor hm₀.ne' hH hS ha hmHeight
  have hRank := sourceRoot_augmented_signed_rank i W V ((m₀ : ℝ)⁻¹ • j anchor) hOrdinary hHorizontal
    hq hperiod N.basis
  obtain ⟨raw,hGates,hGatesExact,⟨data,hFrozen,hPeriod,hLow,hHigh,hMask⟩,hExact⟩ :=
    sourceRoot_intrinsic_periodic_chart_with_height i W L period box ownPeriod θ d e bases labels
      hB hD0 hqpos ht hH hBH hMH hBase hLabel bp N (by omega) hgrid hPeriodAug hImage hSection hKernel hinclude
  exact ⟨⟨N.rank,raw,data,hFrozen,by omega,fun x h m hx => hExact x hx.1 (h,m) hx.2⟩,
    hPeriod,hGates,hMask,hLow,hHigh,
    ⟨⟨by positivity,hgrid,N.sectionMap,N.sectionRight,N.basis,t,ht,bp,hImage,hSection,hKernel,hGatesExact⟩⟩⟩

end Erdos269Proof

end
