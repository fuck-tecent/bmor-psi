import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem omissionRestrictedAbsoluteKernel_average {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n) (mode : Erdos821.S2Core.TransferMode)
    (source : Bool) (extra : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → Prop)
    (s t : P.MemoryState (J + F.ell)) :
    ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          omissionRestrictedAbsoluteKernel A n rho theta i mode source O extra s t =
      Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
  classical
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  have hD : 0 < D := by
    dsimp [D]
    have hnonempty : Nonempty (OmissionChoices P (J + F.ell) F.ell) :=
      ⟨fun _ => ⟨omissionTail J F.ell, omissionTail_card J F.ell⟩⟩
    let : Nonempty (OmissionChoices P (J + F.ell) F.ell) := hnonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hinner (c : Erdos821.S2Core.EdgeChoice A s) :
      (∑ O : OmissionChoices P (J + F.ell) F.ell,
        if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
          omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) =
        if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
    by_cases hv : Erdos821.S2Core.edgeChoiceValid A mode i s t c
    · by_cases he : extra s t c
      · simp [hv, he]
      · simp [hv, he]
    · simp [hv]
  calc
    _ = D⁻¹ * ∑ O : OmissionChoices P (J + F.ell) F.ell,
        (D * Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)) *
          ∑ c : Erdos821.S2Core.EdgeChoice A s,
            if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
              omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
        rfl
    _ = Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          ∑ c : Erdos821.S2Core.EdgeChoice A s,
            if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
              omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
        calc
          _ = ∑ O : OmissionChoices P (J + F.ell) F.ell,
              D⁻¹ * ((D * Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)) *
                ∑ c : Erdos821.S2Core.EdgeChoice A s,
                  if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
                    omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) := by
            rw [Finset.mul_sum]
          _ = ∑ O : OmissionChoices P (J + F.ell) F.ell,
              Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
                ∑ c : Erdos821.S2Core.EdgeChoice A s,
                  if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
                    omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
            apply Finset.sum_congr rfl
            intro O hO
            have hscalar : D⁻¹ * (D * Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)) =
                Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) := by
              field_simp [ne_of_gt hD]
            calc
              _ = (D⁻¹ * (D * Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell))) *
                    (∑ c : Erdos821.S2Core.EdgeChoice A s,
                      if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
                        omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
                        ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) := by ring
              _ = _ := by rw [hscalar]
          _ = _ := (Finset.mul_sum _ _ _).symm
    _ = Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          ∑ O : OmissionChoices P (J + F.ell) F.ell,
            if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
              omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
        congr 1
        exact Finset.sum_comm
    _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro c hc
        exact hinner c
def edgeHasPromotion {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    {A : Model F P J m} {s : P.MemoryState (J + F.ell)} (c : Erdos821.S2Core.EdgeChoice A s) : Prop :=
  ∃ g : P.BigGroup, c.2.2.2.2.2.1 g ≠ ∅
def edgeHasStore {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    {A : Model F P J m} {s : P.MemoryState (J + F.ell)} (c : Erdos821.S2Core.EdgeChoice A s) : Prop :=
  ∃ g : P.BigGroup, c.2.2.2.2.1 g ≠ ∅
def edgeHasStoreOnly {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    {A : Model F P J m} {s : P.MemoryState (J + F.ell)} (c : Erdos821.S2Core.EdgeChoice A s) : Prop :=
  edgeHasStore c ∧ ¬ edgeHasPromotion c
abbrev EdgeTransferContext {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) :=
  Fin A.patternCount × P.Aux J × P.BigPermutations (J + F.ell)
theorem omissionOfPerm_combinePermutations {P: PrimeGroups} {J ell: ℕ}
    (πB : P.BigPermutations (J + ell)) (πS : SmallPermutations P (J + ell)) :
    omissionOfPerm P J ell (combinePermutations P πB πS) = omissionOfSmallPerm P J ell πS := by
  funext g
  apply Subtype.ext
  simp [omissionOfPerm, omissionOfSmallPerm, combinePermutations, g.property]
noncomputable def edgeContextOmissionEquiv {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (O : OmissionChoices P (J + F.ell) F.ell) :
    (Σ _ : EdgeTransferContext A, OmissionSmallFiber P J F.ell O) ≃
      Fin A.patternCount × P.Aux J × OmissionAssignmentFiber P J F.ell O where
  toFun x :=
    Prod.mk x.1.1 (Prod.mk x.1.2.1
      ⟨combinePermutations P x.1.2.2 x.2.1, by
        rw [omissionOfPerm_combinePermutations]
        exact x.2.2⟩)
  invFun y :=
    let z := omissionAssignmentFiberSplitEquiv P J F.ell O y.2.2
    Sigma.mk (Prod.mk y.1 (Prod.mk y.2.1 z.1)) z.2
  left_inv := by
    rintro ⟨⟨v, ⟨u, πB⟩⟩, ⟨πS, hπS⟩⟩
    have hB : (fun g : P.BigGroup => combinePermutations P πB πS g.val) = πB := by
      funext g
      simp [combinePermutations, g.property]
    have hS : (fun g : P.SmallGroup => combinePermutations P πB πS g.val) = πS := by
      funext g
      simp [combinePermutations, g.property]
    have hfiber :
        omissionAssignmentFiberSplitEquiv P J F.ell O
          ⟨combinePermutations P πB πS, by
            rw [omissionOfPerm_combinePermutations]
            exact hπS⟩ = (πB, ⟨πS, hπS⟩) := by
      apply Prod.ext
      · change (fun g : P.BigGroup => combinePermutations P πB πS g.val) = πB
        exact hB
      · apply Subtype.ext
        change (fun g : P.SmallGroup => combinePermutations P πB πS g.val) = πS
        exact hS
    dsimp
    rw [hfiber]
  right_inv := by
    rintro ⟨v, ⟨u, ⟨π, hπ⟩⟩⟩
    have hsplit := (omissionAssignmentFiberSplitEquiv P J F.ell O).left_inv ⟨π, hπ⟩
    have hperm := congrArg Subtype.val hsplit
    dsimp
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hperm
def promotionContextKernel {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    [Fintype (OmissionSmallFiber P J F.ell O)]
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
    Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
      ∑ πS : OmissionSmallFiber P J F.ell O,
        ∑ τ : P.Permutations (J + F.ell),
          ∑ tr : Erdos821.S2Core.TransferChoice s,
            let c : Erdos821.S2Core.EdgeChoice A s :=
              (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0
def storeOnlyContextKernel {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (r : MemoryParameters F) (theta : ℝ) (i : Fin n)
    (ctx : EdgeTransferContext A) (O : OmissionChoices P (J + F.ell) F.ell)
    [Fintype (OmissionSmallFiber P J F.ell O)]
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
    Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
      ∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : Erdos821.S2Core.TransferChoice s,
            let c : Erdos821.S2Core.EdgeChoice A s :=
              (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0
abbrev EdgeContextChoice {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (s : P.MemoryState (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) :=
  Σ _ : EdgeTransferContext A,
    OmissionSmallFiber P J F.ell O ×
      (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s)
noncomputable def edgeChoiceContextEquiv {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (s : P.MemoryState (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) :
    EdgeContextChoice A s O ≃
      {c : Erdos821.S2Core.EdgeChoice A s // omissionOfPerm P J F.ell c.1 = O} where
  toFun x :=
    let c : Erdos821.S2Core.EdgeChoice A s :=
      Prod.mk (combinePermutations P x.1.2.2 x.2.1.1)
        (Prod.mk x.2.2.1
          (Prod.mk x.1.1 (Prod.mk x.1.2.1 x.2.2.2)))
    ⟨c, by
      change omissionOfPerm P J F.ell (combinePermutations P x.1.2.2 x.2.1.1) = O
      rw [omissionOfPerm_combinePermutations]
      exact x.2.1.2⟩
  invFun y :=
    let c := y.1
    let z := (edgeContextOmissionEquiv A O).symm
      (Prod.mk c.2.2.1 (Prod.mk c.2.2.2.1 (Subtype.mk c.1 y.2)))
    Sigma.mk z.1 (Prod.mk z.2 (Prod.mk c.2.1 c.2.2.2.2))
  left_inv := by
    intro x
    have hctx := (edgeContextOmissionEquiv A O).left_inv (Sigma.mk x.1 x.2.1)
    exact congrArg
      (fun z : Σ c : EdgeTransferContext A, OmissionSmallFiber P J F.ell O =>
        (Sigma.mk z.1 (Prod.mk z.2 x.2.2) : EdgeContextChoice A s O)) hctx
  right_inv := by
    rintro ⟨c, hO⟩
    let q : Fin A.patternCount × P.Aux J × OmissionAssignmentFiber P J F.ell O :=
      Prod.mk c.2.2.1 (Prod.mk c.2.2.2.1 (Subtype.mk c.1 hO))
    have hctx := (edgeContextOmissionEquiv A O).right_inv q
    have hv := congrArg Prod.fst hctx
    have hrest := congrArg Prod.snd hctx
    have hu := congrArg Prod.fst hrest
    have hsource := congrArg Subtype.val (congrArg Prod.snd hrest)
    dsimp
    apply Subtype.ext
    apply Prod.ext
    · exact hsource
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact hv
        · apply Prod.ext
          · exact hu
          · rfl
noncomputable def edgeChoiceSourceTargetSwapEquiv {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (s : P.MemoryState (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) :
    {c : Erdos821.S2Core.EdgeChoice A s // omissionOfPerm P J F.ell c.1 = O} ≃
      {c : Erdos821.S2Core.EdgeChoice A s // omissionOfPerm P J F.ell c.2.1 = O} where
  toFun y :=
    ⟨(y.1.2.1, y.1.1, y.1.2.2), by
      change omissionOfPerm P J F.ell y.1.1 = O
      exact y.2⟩
  invFun y :=
    ⟨(y.1.2.1, y.1.1, y.1.2.2), by
      change omissionOfPerm P J F.ell y.1.2.1 = O
      exact y.2⟩
  left_inv := by
    intro y
    apply Subtype.ext
    rfl
  right_inv := by
    intro y
    apply Subtype.ext
    rfl
noncomputable def edgeChoiceTargetContextEquiv {F : FixedData} {P : PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (s : P.MemoryState (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) :
    EdgeContextChoice A s O ≃
      {c : Erdos821.S2Core.EdgeChoice A s // omissionOfPerm P J F.ell c.2.1 = O} :=
  (edgeChoiceContextEquiv A s O).trans (edgeChoiceSourceTargetSwapEquiv A s O)
theorem promotionContextKernel_sum {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (O : OmissionChoices P (J + F.ell) F.ell)
    [Fintype (OmissionSmallFiber P J F.ell O)]
    (s t : P.MemoryState (J + F.ell)) :
    (∑ ctx : EdgeTransferContext A,
      promotionContextKernel A r theta i ctx O s t) =
      omissionRestrictedAbsoluteKernel A n r.rho theta i .dirty true O
        (fun _ _ c => edgeHasPromotion c) s t := by
  classical
  let pred : Erdos821.S2Core.EdgeChoice A s → Prop :=
    fun c => omissionOfPerm P J F.ell c.1 = O
  let f : Erdos821.S2Core.EdgeChoice A s → ℝ := fun c =>
    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0
  let : Fintype (EdgeContextChoice A s O) := by
    dsimp [EdgeContextChoice]
    infer_instance
  have hflat :
      (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceContextEquiv A s O
                ⟨ctx, ⟨πS, ⟨τ, tr⟩⟩⟩).1) =
        ∑ x : EdgeContextChoice A s O,
          f (edgeChoiceContextEquiv A s O x).1 := by
    change (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceContextEquiv A s O
                ⟨ctx, (πS, (τ, tr))⟩).1) =
      ∑ x : Σ ctx : EdgeTransferContext A,
          OmissionSmallFiber P J F.ell O ×
            (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s),
        f (edgeChoiceContextEquiv A s O x).1
    calc
      _ = ∑ ctx : EdgeTransferContext A,
            ∑ q : OmissionSmallFiber P J F.ell O ×
              (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s),
              f (edgeChoiceContextEquiv A s O ⟨ctx, q⟩).1 := by
            apply Finset.sum_congr rfl
            intro ctx hctx
            calc
              _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                    ∑ q : P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s,
                      f (edgeChoiceContextEquiv A s O
                        ⟨ctx, (πS, q)⟩).1 := by
                    apply Finset.sum_congr rfl
                    intro πS hπS
                    rw [Fintype.sum_prod_type]
              _ = ∑ q : OmissionSmallFiber P J F.ell O ×
                      (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s),
                    f (edgeChoiceContextEquiv A s O ⟨ctx, q⟩).1 := by
                    rw [Fintype.sum_prod_type]
      _ = _ := by rw [Fintype.sum_sigma]
  have hsubtype :
      (∑ y : {c : Erdos821.S2Core.EdgeChoice A s // pred c}, f y.1) =
        ∑ c : Erdos821.S2Core.EdgeChoice A s, if pred c then f c else 0 := by
    calc
      _ = ∑ y ∈ Finset.univ.subtype pred, f y.1 := by simp
      _ = ∑ c ∈ Finset.univ.filter pred, f c :=
        Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := pred) f
      _ = _ := by
        rw [Finset.sum_filter]
  have hctx :
      (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceContextEquiv A s O
                ⟨ctx, (πS, (τ, tr))⟩).1) =
      (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              let c : Erdos821.S2Core.EdgeChoice A s :=
                (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) := by
    apply Finset.sum_congr rfl
    intro ctx hctx
    apply Finset.sum_congr rfl
    intro πS hπS
    apply Finset.sum_congr rfl
    intro τ hτ
    apply Finset.sum_congr rfl
    intro tr htr
    dsimp [edgeChoiceContextEquiv, f] <;> rfl
  have hsum :
      (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceContextEquiv A s O
                ⟨ctx, ⟨πS, ⟨τ, tr⟩⟩⟩).1) =
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c ∧ pred c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
    calc
      _ = ∑ x : EdgeContextChoice A s O,
            f (edgeChoiceContextEquiv A s O x).1 := hflat
      _ = ∑ y : {c : Erdos821.S2Core.EdgeChoice A s // pred c}, f y.1 := by
            apply Fintype.sum_equiv (edgeChoiceContextEquiv A s O)
            intro x
            rfl
      _ = ∑ c : Erdos821.S2Core.EdgeChoice A s, if pred c then f c else 0 := hsubtype
      _ = _ := by
            apply Finset.sum_congr rfl
            intro c hc
            by_cases hp : pred c <;> simp [hp, f]
  have hsumExplicit :
      (∑ ctx : EdgeTransferContext A,
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              let c : Erdos821.S2Core.EdgeChoice A s :=
                (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) =
      ∑ c : Erdos821.S2Core.EdgeChoice A s,
        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c ∧ pred c then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 :=
    hctx.trans hsum
  unfold promotionContextKernel omissionRestrictedAbsoluteKernel
  calc
    _ = (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ ctx : EdgeTransferContext A,
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                (let c : Erdos821.S2Core.EdgeChoice A s :=
                    (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
                 if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
                   ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) := by
          rw [← Finset.mul_sum]
    _ = (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c ∧ pred c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
          exact congrArg
            (fun x : ℝ =>
              (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
                Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) * x)
            hsumExplicit
    _ = _ := rfl
theorem storeOnlyContextKernel_sum {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (O : OmissionChoices P (J + F.ell) F.ell)
    [Fintype (OmissionSmallFiber P J F.ell O)]
    (s t : P.MemoryState (J + F.ell)) :
    (∑ ctx : EdgeTransferContext A,
      storeOnlyContextKernel A r theta i ctx O s t) =
      omissionRestrictedAbsoluteKernel A n r.rho theta i .dirty false O
        (fun _ _ c => edgeHasStoreOnly c) s t := by
  classical
  let pred : Erdos821.S2Core.EdgeChoice A s → Prop :=
    fun c => omissionOfPerm P J F.ell c.2.1 = O
  let f : Erdos821.S2Core.EdgeChoice A s → ℝ := fun c =>
    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0
  let : Fintype (EdgeContextChoice A s O) := by
    dsimp [EdgeContextChoice]
    infer_instance
  have hflat :
      (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceTargetContextEquiv A s O
                ⟨ctx, ⟨τS, ⟨π, tr⟩⟩⟩).1) =
        ∑ x : EdgeContextChoice A s O,
          f (edgeChoiceTargetContextEquiv A s O x).1 := by
    change (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceTargetContextEquiv A s O
                ⟨ctx, (τS, (π, tr))⟩).1) =
      ∑ x : Σ ctx : EdgeTransferContext A,
          OmissionSmallFiber P J F.ell O ×
            (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s),
        f (edgeChoiceTargetContextEquiv A s O x).1
    calc
      _ = ∑ ctx : EdgeTransferContext A,
            ∑ q : OmissionSmallFiber P J F.ell O ×
              (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s),
              f (edgeChoiceTargetContextEquiv A s O ⟨ctx, q⟩).1 := by
            apply Finset.sum_congr rfl
            intro ctx hctx
            calc
              _ = ∑ τS : OmissionSmallFiber P J F.ell O,
                    ∑ q : P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s,
                      f (edgeChoiceTargetContextEquiv A s O
                        ⟨ctx, (τS, q)⟩).1 := by
                    apply Finset.sum_congr rfl
                    intro τS hτS
                    rw [Fintype.sum_prod_type]
              _ = ∑ q : OmissionSmallFiber P J F.ell O ×
                      (P.Permutations (J + F.ell) × Erdos821.S2Core.TransferChoice s),
                    f (edgeChoiceTargetContextEquiv A s O ⟨ctx, q⟩).1 := by
                    rw [Fintype.sum_prod_type]
      _ = _ := by rw [Fintype.sum_sigma]
  have hsubtype :
      (∑ y : {c : Erdos821.S2Core.EdgeChoice A s // pred c}, f y.1) =
        ∑ c : Erdos821.S2Core.EdgeChoice A s, if pred c then f c else 0 := by
    calc
      _ = ∑ y ∈ Finset.univ.subtype pred, f y.1 := by simp
      _ = ∑ c ∈ Finset.univ.filter pred, f c :=
        Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := pred) f
      _ = _ := by rw [Finset.sum_filter]
  have hctx :
      (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceTargetContextEquiv A s O
                ⟨ctx, (τS, (π, tr))⟩).1) =
      (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              let c : Erdos821.S2Core.EdgeChoice A s :=
                (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) := by
    apply Finset.sum_congr rfl
    intro ctx hctx
    apply Finset.sum_congr rfl
    intro τS hτS
    apply Finset.sum_congr rfl
    intro π hπ
    apply Finset.sum_congr rfl
    intro tr htr
    dsimp [edgeChoiceTargetContextEquiv, edgeChoiceSourceTargetSwapEquiv,
      edgeChoiceContextEquiv, f] <;> rfl
  have hsum :
      (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              f (edgeChoiceTargetContextEquiv A s O
                ⟨ctx, ⟨τS, ⟨π, tr⟩⟩⟩).1) =
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c ∧ pred c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
    calc
      _ = ∑ x : EdgeContextChoice A s O,
            f (edgeChoiceTargetContextEquiv A s O x).1 := hflat
      _ = ∑ y : {c : Erdos821.S2Core.EdgeChoice A s // pred c}, f y.1 := by
            apply Fintype.sum_equiv (edgeChoiceTargetContextEquiv A s O)
            intro x
            rfl
      _ = ∑ c : Erdos821.S2Core.EdgeChoice A s, if pred c then f c else 0 := hsubtype
      _ = _ := by
            apply Finset.sum_congr rfl
            intro c hc
            by_cases hp : pred c <;> simp [hp, f]
  have hsumExplicit :
      (∑ ctx : EdgeTransferContext A,
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ π : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              let c : Erdos821.S2Core.EdgeChoice A s :=
                (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) =
      ∑ c : Erdos821.S2Core.EdgeChoice A s,
        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c ∧ pred c then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 :=
    hctx.trans hsum
  unfold storeOnlyContextKernel omissionRestrictedAbsoluteKernel
  calc
    _ = (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ ctx : EdgeTransferContext A,
          ∑ τS : OmissionSmallFiber P J F.ell O,
            ∑ π : P.Permutations (J + F.ell),
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                (let c : Erdos821.S2Core.EdgeChoice A s :=
                    (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
                 if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
                   ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) := by
          rw [← Finset.mul_sum]
          apply congrArg
            (fun x : ℝ =>
              (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
                Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) * x)
          apply Finset.sum_congr rfl
          intro ctx hctx
          rw [Finset.sum_comm]
    _ = (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c ∧ pred c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0 := by
          exact congrArg
            (fun x : ℝ =>
              (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
                Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) * x)
            hsumExplicit
    _ = _ := rfl
theorem promotionContextKernel_rowCost_le {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (s : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVpos : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (∑ t ∈ S, promotionContextKernel A r theta i ctx O s t *
        P.memoryWeight r.v t) ≤
      (Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 *
        P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)
  have hcombine :
      (∑ t ∈ S, promotionContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v t) =
        D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := by
    unfold promotionContextKernel
    have hMul (t : P.MemoryState (J + F.ell)) :
        (∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
          P.memoryWeight r.v t =
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ tr : Erdos821.S2Core.TransferChoice s,
              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                  P.memoryWeight r.v t else 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro πS hπS
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro tr htr
      by_cases hp : Erdos821.S2Core.edgeChoiceValid A .dirty i s t
          (combinePermutations P πB πS.1, τ, v, u, tr) ∧
          edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr)
      · simp [hp]
      · simp [hp]
    calc
      _ = D * H *
            ∑ t ∈ S,
              ∑ πS : OmissionSmallFiber P J F.ell O,
                ∑ τ : P.Permutations (J + F.ell),
                  ∑ tr : Erdos821.S2Core.TransferChoice s,
                    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                        P.memoryWeight r.v t else 0 := by
          calc
            _ = ∑ t ∈ S, D * H *
                  (∑ πS : OmissionSmallFiber P J F.ell O,
                    ∑ τ : P.Permutations (J + F.ell),
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                            edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0) := by
                apply Finset.sum_congr rfl
                intro t ht
                calc
                  _ = D * H *
                        ((∑ πS : OmissionSmallFiber P J F.ell O,
                          ∑ τ : P.Permutations (J + F.ell),
                            ∑ tr : Erdos821.S2Core.TransferChoice s,
                              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                          P.memoryWeight r.v t) := by ring
                  _ = D * H *
                        (∑ πS : OmissionSmallFiber P J F.ell O,
                          ∑ τ : P.Permutations (J + F.ell),
                            ∑ tr : Erdos821.S2Core.TransferChoice s,
                              if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                                  edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                                ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                                  (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                                  P.memoryWeight r.v t else 0) := by
                      exact congrArg (fun z : ℝ => D * H * z) (hMul t)
            _ = D * H *
                  ∑ t ∈ S,
                    ∑ πS : OmissionSmallFiber P J F.ell O,
                      ∑ τ : P.Permutations (J + F.ell),
                        ∑ tr : Erdos821.S2Core.TransferChoice s,
                          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                              (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                              edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                              (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                              P.memoryWeight r.v t else 0 := by
                rw [Finset.mul_sum]
      _ = D * H *
            ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ tr : Erdos821.S2Core.TransferChoice s,
                  ∑ t ∈ S,
                    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                        P.memoryWeight r.v t else 0 := by
          congr 1
          calc
            _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                  ∑ t ∈ S,
                    ∑ τ : P.Permutations (J + F.ell),
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                            edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := Finset.sum_comm
            _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                  ∑ τ : P.Permutations (J + F.ell),
                    ∑ t ∈ S,
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                            edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := by
                apply Finset.sum_congr rfl
                intro πS hπS
                exact Finset.sum_comm
            _ = ∑ πS : OmissionSmallFiber P J F.ell O,
                  ∑ τ : P.Permutations (J + F.ell),
                    ∑ tr : Erdos821.S2Core.TransferChoice s,
                      ∑ t ∈ S,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                            edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := by
                apply Finset.sum_congr rfl
                intro πS hπS
                apply Finset.sum_congr rfl
                intro τ hτ
                exact Finset.sum_comm
  have hpoint (πS : OmissionSmallFiber P J F.ell O)
      (τ : P.Permutations (J + F.ell)) :
      (∑ tr : Erdos821.S2Core.TransferChoice s,
        ∑ t ∈ S,
          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
              (combinePermutations P πB πS.1, τ, v, u, tr) ∧
              edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
              (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
              P.memoryWeight r.v t else 0) ≤
        fixedContextRowCost A r n theta i v u s
          (combinePermutations P πB πS.1) τ S := by
    unfold fixedContextRowCost
    apply Finset.sum_le_sum
    intro tr htr
    apply Finset.sum_le_sum
    intro t ht
    let c : Erdos821.S2Core.EdgeChoice A s :=
      (combinePermutations P πB πS.1, τ, v, u, tr)
    have hweight : 0 ≤ P.memoryWeight r.v t :=
      (Erdos821.P3Edge.memoryWeight_pos r t).le
    by_cases hdirty : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c
    · have hall : Erdos821.S2Core.edgeChoiceValid A .all i s t c := by
        rcases hdirty.1 with ⟨hraw, hmode⟩
        exact ⟨hraw, by simp [Erdos821.S2Core.transferModeAccept]⟩
      simp [c, hdirty, hall]
    · simp only [c, ite_eq_right hdirty]
      by_cases hall : Erdos821.S2Core.edgeChoiceValid A .all i s t c
      · have hall' : Erdos821.S2Core.edgeChoiceValid A .all i s t
            (combinePermutations P πB πS.1, τ, v, u, tr) := by
          simpa [c] using hall
        simpa [hall'] using mul_nonneg
          (norm_nonneg (Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
            (combinePermutations P πB πS.1, τ, v, u, tr))) hweight
      · have hall' : ¬ Erdos821.S2Core.edgeChoiceValid A .all i s t
            (combinePermutations P πB πS.1, τ, v, u, tr) := by
          simpa [c] using hall
        simp [hall']
  have hfactor : 0 ≤ D * H := by
    dsimp [D, H]
    exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hcompare :
      D * H * (
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0) ≤
        D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              fixedContextRowCost A r n theta i v u s
                (combinePermutations P πB πS.1) τ S := by
    apply mul_le_mul_of_nonneg_left _ hfactor
    apply Finset.sum_le_sum
    intro πS hπS
    apply Finset.sum_le_sum
    intro τ hτ
    exact hpoint πS τ
  have hrows :
      D * H * (∑ πS : OmissionSmallFiber P J F.ell O,
        ∑ τ : P.Permutations (J + F.ell),
          fixedContextRowCost A r n theta i v u s
            (combinePermutations P πB πS.1) τ S) ≤
      (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
        P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
    simpa [D, H] using fixedContextOmissionRowCost_le A r n theta i v u s πB O S
      hVlo hVpos htilted htiltedSum Cprom Csmall0 hCprom hCsmall0
  calc
    _ = D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := hcombine
    _ ≤ D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              fixedContextRowCost A r n theta i v u s
                (combinePermutations P πB πS.1) τ S := hcompare
    _ ≤ (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
          P.memoryWeight r.v s *
          ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
            (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
              Fintype.card P.SmallGroup)) /
          (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
        exact hrows
theorem edgeChoiceValid_dirty_iff {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (i : Fin n) (s t : P.MemoryState (J + F.ell))
    (c : Erdos821.S2Core.EdgeChoice A s) :
    Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ↔
      Erdos821.S2Core.rawEdgeValid A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) c.2.2.2.1
        (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 ∧
        (edgeHasStore c ∨ edgeHasPromotion c) := by
  simp [Erdos821.S2Core.edgeChoiceValid, Erdos821.S2Core.transferModeAccept, edgeHasStore, edgeHasPromotion, exists_or]
theorem absoluteDirty_choice_split {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) :
    (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c then
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) =
      (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) +
      (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) := by
  classical
  by_cases hv : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c
  · have hmode := (edgeChoiceValid_dirty_iff A i s t c).mp hv
    by_cases hp : edgeHasPromotion c
    · simp [hv, hp, edgeHasStoreOnly]
    · have hs : edgeHasStore c := hmode.2.resolve_right hp
      simp [hv, hp, hs, edgeHasStoreOnly]
  · simp [hv]
theorem absoluteMemoryEdgeKernel_dirty_split {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .dirty s t =
      Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) +
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) := by
  classical
  unfold Erdos821.S2Core.absoluteMemoryEdgeKernel
  have hsum :
      (∑ c : Erdos821.S2Core.EdgeChoice A s,
        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) =
      (∑ c : Erdos821.S2Core.EdgeChoice A s,
        ((if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) +
          (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0))) := by
    apply Finset.sum_congr rfl
    intro c hc
    exact absoluteDirty_choice_split A rho theta i s t c
  rw [hsum, Finset.sum_add_distrib, mul_add]
theorem absoluteMemoryEdgeKernel_dirty_omission_split {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .dirty s t =
      ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          omissionRestrictedAbsoluteKernel A n rho theta i .dirty true O
            (fun _ _ c => edgeHasPromotion c) s t +
      ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          omissionRestrictedAbsoluteKernel A n rho theta i .dirty false O
            (fun _ _ c => edgeHasStoreOnly c) s t := by
  have hprom := omissionRestrictedAbsoluteKernel_average A rho theta i .dirty true
    (fun _ _ c => edgeHasPromotion c) s t
  have hstore := omissionRestrictedAbsoluteKernel_average A rho theta i .dirty false
    (fun _ _ c => edgeHasStoreOnly c) s t
  calc
    _ = (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
          ∑ c : Erdos821.S2Core.EdgeChoice A s,
            (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) +
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
          ∑ c : Erdos821.S2Core.EdgeChoice A s,
            (if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0)) :=
      absoluteMemoryEdgeKernel_dirty_split A rho theta i s t
    _ = _ := by
      exact congrArg₂ (fun x y : ℝ => x + y) hprom.symm hstore.symm
def promotionOmissionAverageKernel {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
    ∑ O : OmissionChoices P (J + F.ell) F.ell,
      omissionRestrictedAbsoluteKernel A n rho theta i .dirty true O
        (fun _ _ c => edgeHasPromotion c) s t
def storeOnlyOmissionAverageKernel {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
    ∑ O : OmissionChoices P (J + F.ell) F.ell,
      omissionRestrictedAbsoluteKernel A n rho theta i .dirty false O
        (fun _ _ c => edgeHasStoreOnly c) s t
theorem promotionOmissionAverageKernel_nonneg {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ promotionOmissionAverageKernel A rho theta i s t := by
  unfold promotionOmissionAverageKernel
  apply mul_nonneg
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · apply Finset.sum_nonneg
    intro O hO
    exact omissionRestrictedAbsoluteKernel_nonneg A rho theta i .dirty true O
      (fun _ _ c => edgeHasPromotion c) s t
theorem storeOnlyOmissionAverageKernel_nonneg {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ storeOnlyOmissionAverageKernel A rho theta i s t := by
  unfold storeOnlyOmissionAverageKernel
  apply mul_nonneg
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · apply Finset.sum_nonneg
    intro O hO
    exact omissionRestrictedAbsoluteKernel_nonneg A rho theta i .dirty false O
      (fun _ _ c => edgeHasStoreOnly c) s t
theorem memoryEdgeKernel_dirty_omission_domination {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (phi : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1)
    (s t : P.MemoryState (J + F.ell)) :
    ‖Erdos821.S2Core.memoryEdgeKernel A n rho theta i .dirty phi s t‖ ≤
      ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          omissionRestrictedAbsoluteKernel A n rho theta i .dirty true O
            (fun _ _ c => edgeHasPromotion c) s t +
      ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          omissionRestrictedAbsoluteKernel A n rho theta i .dirty false O
            (fun _ _ c => edgeHasStoreOnly c) s t := by
  calc
    _ ≤ Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .dirty s t :=
      memoryEdgeKernel_norm_le A n rho theta i .dirty phi hphi s t
    _ = _ := absoluteMemoryEdgeKernel_dirty_omission_split A rho theta i s t
theorem normBound_of_finiteSchur {α: Type*} (mass w: α → ℝ)
    (K : α → α → ℝ) (R C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ a b, 0 ≤ K a b) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ a t, ∑ b ∈ t, K a b * w b ≤ R * w a)
    (hcol : ∀ b s, ∑ a ∈ s, mass a * K a b * w a ≤ C * mass b * w b) :
    NormBound mass (fun a b => (K a b : ℂ)) (Real.sqrt (R * C)) := by
  classical
  intro s t f g
  let U : ℝ := ∑ a ∈ s, mass a * ‖f a‖ ^ 2
  let V : ℝ := ∑ b ∈ t, mass b * ‖g b‖ ^ 2
  let S : Finset (α × α) := s.product t
  let rho (u : α × α) : ℝ := mass u.1 * K u.1 u.2 * ‖f u.1‖ * ‖g u.2‖
  let FF (u : α × α) : ℝ :=
    mass u.1 * K u.1 u.2 * w u.2 / w u.1 * ‖f u.1‖ ^ 2
  let GG (u : α × α) : ℝ :=
    mass u.1 * K u.1 u.2 * w u.1 / w u.2 * ‖g u.2‖ ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hV : 0 ≤ V := Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  have hFF (u : α × α) : 0 ≤ FF u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2))
      (hw u.2).le) (hw u.1).le) (sq_nonneg _)
  have hGG (u : α × α) : 0 ≤ GG u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2))
      (hw u.1).le) (hw u.2).le) (sq_nonneg _)
  have hsq (u : α × α) : rho u ^ 2 = FF u * GG u := by
    dsimp only [rho, FF, GG]
    field_simp [ne_of_gt (hw u.1), ne_of_gt (hw u.2)]
  have hFs : (∑ u ∈ S, FF u) ≤ R * U := by
    calc
      (∑ u ∈ S, FF u) = ∑ a ∈ s, ∑ b ∈ t, FF (a, b) := Finset.sum_product s t FF
      _ ≤ ∑ a ∈ s, R * (mass a * ‖f a‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro a _
        have ha : 0 ≤ mass a * ‖f a‖ ^ 2 / w a :=
          div_nonneg (mul_nonneg (hm a) (sq_nonneg _)) (hw a).le
        calc
          _ = (mass a * ‖f a‖ ^ 2 / w a) * (∑ b ∈ t, K a b * w b) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            dsimp only [FF]
            simp only [div_eq_mul_inv]
            ring
          _ ≤ (mass a * ‖f a‖ ^ 2 / w a) * (R * w a) :=
            mul_le_mul_of_nonneg_left (hrow a t) ha
          _ = R * (mass a * ‖f a‖ ^ 2) := by
            field_simp [ne_of_gt (hw a)]
      _ = R * U := (Finset.mul_sum s (fun a => mass a * ‖f a‖ ^ 2) R).symm
  have hGs : (∑ u ∈ S, GG u) ≤ C * V := by
    calc
      (∑ u ∈ S, GG u) = ∑ a ∈ s, ∑ b ∈ t, GG (a, b) := Finset.sum_product s t GG
      _ = ∑ b ∈ t, ∑ a ∈ s, GG (a, b) := Finset.sum_comm
      _ ≤ ∑ b ∈ t, C * (mass b * ‖g b‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro b _
        have hb : 0 ≤ ‖g b‖ ^ 2 / w b := div_nonneg (sq_nonneg _) (hw b).le
        calc
          _ = (‖g b‖ ^ 2 / w b) * (∑ a ∈ s, mass a * K a b * w a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            dsimp only [GG]
            simp only [div_eq_mul_inv]
            ring
          _ ≤ (‖g b‖ ^ 2 / w b) * (C * mass b * w b) :=
            mul_le_mul_of_nonneg_left (hcol b s) hb
          _ = C * (mass b * ‖g b‖ ^ 2) := by
            field_simp [ne_of_gt (hw b)]
      _ = C * V := (Finset.mul_sum t (fun b => mass b * ‖g b‖ ^ 2) C).symm
  have hcs : (∑ u ∈ S, rho u) ^ 2 ≤ (∑ u ∈ S, FF u) * (∑ u ∈ S, GG u) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun u _ => hFF u) (fun u _ => hGG u) (fun u _ => (hsq u).le)
  have hnormEntry (a b : α) :
      ‖(mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ = rho (a, b) := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hm a), abs_of_nonneg (hK a b)]
    dsimp only [rho]
    ring
  have hnorm :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ ≤
        ∑ u ∈ S, rho u := by
    calc
      _ ≤ ∑ a ∈ s, ‖∑ b ∈ t,
          (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑ b ∈ t,
          ‖(mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ :=
        Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
      _ = ∑ a ∈ s, ∑ b ∈ t, rho (a, b) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hnormEntry a b
      _ = ∑ u ∈ S, rho u := (Finset.sum_product s t rho).symm
  have hpos : 0 ≤ ∑ u ∈ S, rho u := Finset.sum_nonneg (fun u _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hm u.1) (hK u.1 u.2)) (norm_nonneg _))
      (norm_nonneg _))
  let B : ℝ := Real.sqrt (R * C) * Real.sqrt U * Real.sqrt V
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  have hBsq : B ^ 2 = (R * U) * (C * V) := by
    dsimp only [B]
    simp only [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), Real.sq_sqrt hU,
      Real.sq_sqrt hV]
    ring
  have hfinal :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * (K a b : ℂ) * g b‖ ^ 2 ≤ B ^ 2 := by
    calc
      _ ≤ (∑ u ∈ S, rho u) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hpos).mpr hnorm
      _ ≤ (∑ u ∈ S, FF u) * (∑ u ∈ S, GG u) := hcs
      _ ≤ (R * U) * (C * V) := mul_le_mul hFs hGs
        (Finset.sum_nonneg (fun u _ => hGG u)) (mul_nonneg hR hU)
      _ = B ^ 2 := hBsq.symm
  have hbound := (sq_le_sq₀ (norm_nonneg _) hB).mp hfinal
  simpa [U, V, B] using hbound
theorem normBound_average_sparseRows {α Ω: Type*} [Fintype Ω]
    (mass w : α → ℝ) (K : Ω → α → α → ℝ) (bad : α → Ω → Prop)
    (R C : ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ ω a b, 0 ≤ K ω a b) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ a ω t, ∑ b ∈ t, K ω a b * w b ≤ R * w a)
    (hcol : ∀ b ω s, ∑ a ∈ s, mass a * K ω a b * w a ≤ C * mass b * w b)
    (hbad : ∀ a, (Finset.univ.filter (bad a)).card ≤ B)
    (hzero : ∀ a ω, ¬ bad a ω → ∀ b, K ω a b = 0) :
    NormBound mass
      (fun a b => (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K ω a b : ℝ) : ℂ))
      (Real.sqrt ((R * ((B : ℝ) / (Fintype.card Ω : ℝ))) * C)) := by
  classical
  let d : ℝ := (Fintype.card Ω : ℝ)
  let δ : ℝ := (B : ℝ) / d
  let Kavg : α → α → ℝ := fun a b => d⁻¹ * ∑ ω, K ω a b
  have hd : 0 < d := by simpa [d] using hD
  have hdinv : 0 ≤ d⁻¹ := (inv_nonneg.mpr hd.le)
  have hδ : 0 ≤ δ := div_nonneg (Nat.cast_nonneg B) hd.le
  have hKavg (a b : α) : 0 ≤ Kavg a b :=
    mul_nonneg hdinv (Finset.sum_nonneg fun ω _ => hK ω a b)
  have hrowAvg (a : α) (t : Finset α) :
      (∑ b ∈ t, Kavg a b * w b) ≤ (R * δ) * w a := by
    let S : Finset Ω := Finset.univ.filter (bad a)
    have hrewrite :
        (∑ b ∈ t, Kavg a b * w b) =
          d⁻¹ * ∑ ω ∈ S, ∑ b ∈ t, K ω a b * w b := by
      calc
        _ = ∑ b ∈ t, d⁻¹ * ((∑ ω, K ω a b) * w b) := by
          apply Finset.sum_congr rfl
          intro b hb
          dsimp [Kavg]
          ring
        _ = d⁻¹ * ∑ b ∈ t, (∑ ω, K ω a b) * w b := (Finset.mul_sum _ _ _).symm
        _ = d⁻¹ * ∑ b ∈ t, ∑ ω, K ω a b * w b := by
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.sum_mul]
        _ = d⁻¹ * ∑ ω, ∑ b ∈ t, K ω a b * w b := by
          congr 1
          exact Finset.sum_comm
        _ = d⁻¹ * ∑ ω ∈ S, ∑ b ∈ t, K ω a b * w b := by
          congr 1
          symm
          apply Finset.sum_subset (by intro ω hω; simp)
          intro ω hω hωS
          have hnot : ¬ bad a ω := by simpa [S] using hωS
          have hzero' : ∀ b, K ω a b = 0 := fun b => hzero a ω hnot b
          simp [hzero']
    have hsum :
        (∑ ω ∈ S, ∑ b ∈ t, K ω a b * w b) ≤
          (B : ℝ) * (R * w a) := by
      calc
        _ ≤ ∑ ω ∈ S, R * w a :=
          Finset.sum_le_sum (fun ω hω => hrow a ω t)
        _ = (S.card : ℝ) * (R * w a) := by simp
        _ ≤ (B : ℝ) * (R * w a) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hR (hw a).le)
          exact_mod_cast (show S.card ≤ B by simpa [S] using hbad a)
    calc
      _ = d⁻¹ * ∑ ω ∈ S, ∑ b ∈ t, K ω a b * w b := hrewrite
      _ ≤ d⁻¹ * ((B : ℝ) * (R * w a)) := mul_le_mul_of_nonneg_left hsum hdinv
      _ = (R * δ) * w a := by
        dsimp [δ]
        field_simp [ne_of_gt hd]
  have hcolAvg (b : α) (s : Finset α) :
      (∑ a ∈ s, mass a * Kavg a b * w a) ≤ C * mass b * w b := by
    have hterm (a : α) :
        mass a * Kavg a b * w a = d⁻¹ * ∑ ω, mass a * K ω a b * w a := by
      calc
        _ = d⁻¹ * (mass a * (∑ ω, K ω a b) * w a) := by
          dsimp [Kavg]
          ring
        _ = d⁻¹ * ∑ ω, mass a * K ω a b * w a := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
    have hrewrite :
        (∑ a ∈ s, mass a * Kavg a b * w a) =
          d⁻¹ * ∑ ω, ∑ a ∈ s, mass a * K ω a b * w a := by
      calc
        _ = ∑ a ∈ s, d⁻¹ * ∑ ω, mass a * K ω a b * w a := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hterm a
        _ = d⁻¹ * ∑ a ∈ s, ∑ ω, mass a * K ω a b * w a :=
          (Finset.mul_sum _ _ _).symm
        _ = d⁻¹ * ∑ ω, ∑ a ∈ s, mass a * K ω a b * w a := by
          congr 1
          exact Finset.sum_comm
    have hsum :
        (∑ ω, ∑ a ∈ s, mass a * K ω a b * w a) ≤
          (Fintype.card Ω : ℝ) * (C * mass b * w b) := by
      calc
        _ ≤ ∑ ω, C * mass b * w b :=
          Finset.sum_le_sum (fun ω _ => hcol b ω s)
        _ = (Fintype.card Ω : ℝ) * (C * mass b * w b) := by simp
    calc
      _ = d⁻¹ * ∑ ω, ∑ a ∈ s, mass a * K ω a b * w a := hrewrite
      _ ≤ d⁻¹ * ((Fintype.card Ω : ℝ) * (C * mass b * w b)) := by
        exact mul_le_mul_of_nonneg_left hsum hdinv
      _ = C * mass b * w b := by
        dsimp [d]
        field_simp [ne_of_gt hd]
  have hRavg : 0 ≤ R * δ := mul_nonneg hR hδ
  simpa [Kavg, d, δ] using
    normBound_of_finiteSchur mass w Kavg (R * δ) C hm hw hKavg hRavg hC
      hrowAvg hcolAvg
theorem normBound_average_sparseCols {α Ω: Type*} [Fintype Ω]
    (mass w : α → ℝ) (K : Ω → α → α → ℝ) (bad : α → Ω → Prop)
    (R C : ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ ω a b, 0 ≤ K ω a b) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ a ω t, ∑ b ∈ t, K ω a b * w b ≤ R * w a)
    (hcol : ∀ b ω s, ∑ a ∈ s, mass a * K ω a b * w a ≤ C * mass b * w b)
    (hbad : ∀ b, (Finset.univ.filter (bad b)).card ≤ B)
    (hzero : ∀ b ω, ¬ bad b ω → ∀ a, K ω a b = 0) :
    NormBound mass
      (fun a b => (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K ω a b : ℝ) : ℂ))
      (Real.sqrt (R * (C * ((B : ℝ) / (Fintype.card Ω : ℝ))))) := by
  classical
  let d : ℝ := (Fintype.card Ω : ℝ)
  let δ : ℝ := (B : ℝ) / d
  let Kavg : α → α → ℝ := fun a b => d⁻¹ * ∑ ω, K ω a b
  have hd : 0 < d := by simpa [d] using hD
  have hdinv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hδ : 0 ≤ δ := div_nonneg (Nat.cast_nonneg B) hd.le
  have hKavg (a b : α) : 0 ≤ Kavg a b :=
    mul_nonneg hdinv (Finset.sum_nonneg fun ω _ => hK ω a b)
  have hrowAvg (a : α) (t : Finset α) :
      (∑ b ∈ t, Kavg a b * w b) ≤ R * w a := by
    have hrewrite :
        (∑ b ∈ t, Kavg a b * w b) =
          d⁻¹ * ∑ ω, ∑ b ∈ t, K ω a b * w b := by
      calc
        _ = ∑ b ∈ t, d⁻¹ * ((∑ ω, K ω a b) * w b) := by
          apply Finset.sum_congr rfl
          intro b hb
          dsimp [Kavg]
          ring
        _ = d⁻¹ * ∑ b ∈ t, (∑ ω, K ω a b) * w b := (Finset.mul_sum _ _ _).symm
        _ = d⁻¹ * ∑ b ∈ t, ∑ ω, K ω a b * w b := by
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.sum_mul]
        _ = d⁻¹ * ∑ ω, ∑ b ∈ t, K ω a b * w b := by
          congr 1
          exact Finset.sum_comm
    have hsum :
        (∑ ω, ∑ b ∈ t, K ω a b * w b) ≤
          (Fintype.card Ω : ℝ) * (R * w a) := by
      calc
        _ ≤ ∑ ω, R * w a := Finset.sum_le_sum (fun ω _ => hrow a ω t)
        _ = (Fintype.card Ω : ℝ) * (R * w a) := by simp
    calc
      _ = d⁻¹ * ∑ ω, ∑ b ∈ t, K ω a b * w b := hrewrite
      _ ≤ d⁻¹ * ((Fintype.card Ω : ℝ) * (R * w a)) :=
        mul_le_mul_of_nonneg_left hsum hdinv
      _ = R * w a := by
        dsimp [d]
        field_simp [ne_of_gt hd]
  have hcolAvg (b : α) (s : Finset α) :
      (∑ a ∈ s, mass a * Kavg a b * w a) ≤ (C * δ) * mass b * w b := by
    let S : Finset Ω := Finset.univ.filter (bad b)
    have hrewrite :
        (∑ a ∈ s, mass a * Kavg a b * w a) =
          d⁻¹ * ∑ ω ∈ S, ∑ a ∈ s, mass a * K ω a b * w a := by
      have hterm (a : α) :
          mass a * Kavg a b * w a = d⁻¹ * ∑ ω, mass a * K ω a b * w a := by
        calc
          _ = d⁻¹ * (mass a * (∑ ω, K ω a b) * w a) := by
            dsimp [Kavg]
            ring
          _ = d⁻¹ * ∑ ω, mass a * K ω a b * w a := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
      calc
        _ = ∑ a ∈ s, d⁻¹ * ∑ ω, mass a * K ω a b * w a := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hterm a
        _ = d⁻¹ * ∑ a ∈ s, ∑ ω, mass a * K ω a b * w a :=
          (Finset.mul_sum _ _ _).symm
        _ = d⁻¹ * ∑ ω, ∑ a ∈ s, mass a * K ω a b * w a := by
          congr 1
          exact Finset.sum_comm
        _ = d⁻¹ * ∑ ω ∈ S, ∑ a ∈ s, mass a * K ω a b * w a := by
          congr 1
          symm
          apply Finset.sum_subset (by intro ω hω; simp)
          intro ω hω hωS
          have hnot : ¬ bad b ω := by simpa [S] using hωS
          have hzero' : ∀ a, K ω a b = 0 := fun a => hzero b ω hnot a
          simp [hzero']
    have hsum :
        (∑ ω ∈ S, ∑ a ∈ s, mass a * K ω a b * w a) ≤
          (B : ℝ) * (C * mass b * w b) := by
      calc
        _ ≤ ∑ ω ∈ S, C * mass b * w b :=
          Finset.sum_le_sum (fun ω hω => hcol b ω s)
        _ = (S.card : ℝ) * (C * mass b * w b) := by simp
        _ ≤ (B : ℝ) * (C * mass b * w b) := by
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (mul_nonneg hC (hm b)) (hw b).le)
          exact_mod_cast (show S.card ≤ B by simpa [S] using hbad b)
    calc
      _ = d⁻¹ * ∑ ω ∈ S, ∑ a ∈ s, mass a * K ω a b * w a := hrewrite
      _ ≤ d⁻¹ * ((B : ℝ) * (C * mass b * w b)) :=
        mul_le_mul_of_nonneg_left hsum hdinv
      _ = (C * δ) * mass b * w b := by
        dsimp [δ]
        field_simp [ne_of_gt hd]
  have hCavg : 0 ≤ C * δ := mul_nonneg hC hδ
  simpa [Kavg, d, δ] using
    normBound_of_finiteSchur mass w Kavg R (C * δ) hm hw hKavg hR hCavg
      hrowAvg hcolAvg
theorem normBound_fintype_sum {α κ: Type*} [Fintype κ]
    (mass : α → ℝ) (K : κ → α → α → ℂ) (C : κ → ℝ)
    (hK : ∀ j, NormBound mass (K j) (C j)) :
    NormBound mass (fun a b => ∑ j, K j a b) (∑ j, C j) := by
  classical
  intro s t f g
  have hentry (a b : α) :
      (mass a : ℂ) * star (f a) * (∑ j, K j a b) * g b =
        ∑ j, (mass a : ℂ) * star (f a) * K j a b * g b := by
    calc
      _ = (mass a : ℂ) * star (f a) * ((∑ j, K j a b) * g b) := by ring
      _ = (mass a : ℂ) * star (f a) * (∑ j, K j a b * g b) := by rw [Finset.sum_mul]
      _ = ∑ j, (mass a : ℂ) * star (f a) * (K j a b * g b) := by
        rw [Finset.mul_sum]
      _ = ∑ j, (mass a : ℂ) * star (f a) * K j a b * g b := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hsum :
      (∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * (∑ j, K j a b) * g b) =
        ∑ j, ∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K j a b * g b := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ t, ∑ j,
            (mass a : ℂ) * star (f a) * K j a b * g b := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hentry a b
      _ = ∑ a ∈ s, ∑ j, ∑ b ∈ t,
            (mass a : ℂ) * star (f a) * K j a b * g b := by
          apply Finset.sum_congr rfl
          intro a ha
          exact Finset.sum_comm
      _ = ∑ j, ∑ a ∈ s, ∑ b ∈ t,
            (mass a : ℂ) * star (f a) * K j a b * g b := Finset.sum_comm
  calc
    _ = ‖∑ j, ∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K j a b * g b‖ := by rw [hsum]
    _ ≤ ∑ j, ‖∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K j a b * g b‖ := norm_sum_le _ _
    _ ≤ ∑ j, C j * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
          Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) :=
      Finset.sum_le_sum (fun j hj => hK j s t f g)
    _ = (∑ j, C j) * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
          Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := by
      calc
        _ = ∑ j, C j * (Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
              Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (∑ j, C j) *
              (Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
                Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)) := by
          rw [← Finset.sum_mul]
        _ = _ := by ring
theorem normBound_sum_contexts_sparseRows {α Ω κ: Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j a, (Finset.univ.filter (bad j a)).card ≤ B)
    (hzero : ∀ j a ω, ¬ bad j a ω → ∀ b, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K j ω a b : ℝ) : ℂ))
      (∑ j, Real.sqrt ((R j * ((B : ℝ) / (Fintype.card Ω : ℝ))) * C j)) := by
  classical
  apply normBound_fintype_sum mass
    (fun j a b => (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K j ω a b : ℝ) : ℂ))
    (fun j => Real.sqrt ((R j * ((B : ℝ) / (Fintype.card Ω : ℝ))) * C j))
  intro j
  exact normBound_average_sparseRows mass w (K j) (bad j) (R j) (C j) B hm hw
    (hK j) (hR j) (hC j) hD (hrow j) (hcol j) (hbad j) (hzero j)
theorem normBound_sum_contexts_sparseCols {α Ω κ: Type*} [Fintype Ω] [Fintype κ]
    (mass w : α → ℝ) (K : κ → Ω → α → α → ℝ) (bad : κ → α → Ω → Prop)
    (R C : κ → ℝ) (B : ℕ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hK : ∀ j ω a b, 0 ≤ K j ω a b)
    (hR : ∀ j, 0 ≤ R j) (hC : ∀ j, 0 ≤ C j)
    (hD : 0 < (Fintype.card Ω : ℝ))
    (hrow : ∀ j a ω t, ∑ b ∈ t, K j ω a b * w b ≤ R j * w a)
    (hcol : ∀ j b ω s, ∑ a ∈ s, mass a * K j ω a b * w a ≤ C j * mass b * w b)
    (hbad : ∀ j b, (Finset.univ.filter (bad j b)).card ≤ B)
    (hzero : ∀ j b ω, ¬ bad j b ω → ∀ a, K j ω a b = 0) :
    NormBound mass
      (fun a b => ∑ j,
        (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K j ω a b : ℝ) : ℂ))
      (∑ j, Real.sqrt (R j * (C j * ((B : ℝ) / (Fintype.card Ω : ℝ))))) := by
  classical
  apply normBound_fintype_sum mass
    (fun j a b => (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, K j ω a b : ℝ) : ℂ))
    (fun j => Real.sqrt (R j * (C j * ((B : ℝ) / (Fintype.card Ω : ℝ)))))
  intro j
  exact normBound_average_sparseCols mass w (K j) (bad j) (R j) (C j) B hm hw
    (hK j) (hR j) (hC j) hD (hrow j) (hcol j) (hbad j) (hzero j)
theorem normBound_of_pointwise_domination {α: Type*}
    (mass : α → ℝ) (K : α → α → ℂ) (H : α → α → ℝ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hH : ∀ a b, 0 ≤ H a b)
    (hdom : ∀ a b, ‖K a b‖ ≤ H a b)
    (hbound : NormBound mass (fun a b => (H a b : ℂ)) C) :
    NormBound mass K C := by
  classical
  intro s t f g
  let f' : α → ℂ := fun a => (‖f a‖ : ℝ)
  let g' : α → ℂ := fun b => (‖g b‖ : ℝ)
  have hterm (a b : α) :
      ‖(mass a : ℂ) * star (f a) * K a b * g b‖ ≤
        mass a * ‖f a‖ * H a b * ‖g b‖ := by
    have hmassNorm : ‖(mass a : ℂ)‖ = mass a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm a)]
    simp only [norm_mul, norm_star, hmassNorm]
    calc
      _ = ((mass a * ‖f a‖) * ‖K a b‖) * ‖g b‖ := by ring
      _ ≤ ((mass a * ‖f a‖) * H a b) * ‖g b‖ := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left (hdom a b)
            (mul_nonneg (hm a) (norm_nonneg (f a)))
        · exact norm_nonneg (g b)
  have htri :
      ‖∑ a ∈ s, ∑ b ∈ t,
          (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
        ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ := by
    calc
      _ ≤ ∑ a ∈ s, ‖∑ b ∈ t,
            (mass a : ℂ) * star (f a) * K a b * g b‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          _ ≤ ∑ b ∈ t,
              ‖(mass a : ℂ) * star (f a) * K a b * g b‖ := norm_sum_le _ _
          _ ≤ _ := Finset.sum_le_sum (fun b hb => hterm a b)
  have hnonneg :
      0 ≤ ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    exact mul_nonneg (mul_nonneg (mul_nonneg (hm a) (norm_nonneg (f a)))
      (hH a b)) (norm_nonneg (g b))
  have hsum :
      ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f' a) * (H a b : ℂ) * g' b =
      ((∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ : ℝ) : ℂ) := by
    simp [f', g']
  have hbase := hbound s t f' g'
  rw [hsum] at hbase
  have hnorm :
      ‖((∑ a ∈ s, ∑ b ∈ t,
        mass a * ‖f a‖ * H a b * ‖g b‖ : ℝ) : ℂ)‖ =
      ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hnorm] at hbase
  have hbase' :
      ∑ a ∈ s, ∑ b ∈ t, mass a * ‖f a‖ * H a b * ‖g b‖ ≤
        C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
          Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2) := by
    simpa [f', g', Complex.norm_real, Real.norm_eq_abs] using hbase
  exact htri.trans hbase'
theorem normBound_of_two_positive_dominations {α: Type*}
    (mass : α → ℝ) (K : α → α → ℂ) (K₁ K₂ : α → α → ℝ)
    (C₁ C₂ : ℝ) (hm : ∀ a, 0 ≤ mass a)
    (hK₁ : ∀ a b, 0 ≤ K₁ a b) (hK₂ : ∀ a b, 0 ≤ K₂ a b)
    (hdom : ∀ a b, ‖K a b‖ ≤ K₁ a b + K₂ a b)
    (h₁ : NormBound mass (fun a b => (K₁ a b : ℂ)) C₁)
    (h₂ : NormBound mass (fun a b => (K₂ a b : ℂ)) C₂) :
    NormBound mass K (C₁ + C₂) := by
  have hsum : NormBound mass (fun a b => ((K₁ a b + K₂ a b : ℝ) : ℂ)) (C₁ + C₂) := by
    have hadd := Erdos821.S2Core.normBound_add mass
      (fun a b => (K₁ a b : ℂ)) (fun a b => (K₂ a b : ℂ)) C₁ C₂ h₁ h₂
    simpa [Complex.ofReal_add] using hadd
  exact normBound_of_pointwise_domination mass K (fun a b => K₁ a b + K₂ a b)
    (C₁ + C₂) hm (fun a b => add_nonneg (hK₁ a b) (hK₂ a b)) hdom hsum
theorem storeOnlyContextKernel_columnCost_le {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (t : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (∑ s ∈ S, P.memoryMass F J n s *
        storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v s) ≤
      (Erdos821.P3Edge.patternSup A ctx.1 *
        (A.pattern ctx.1).auxMass ctx.2.1 * P.memoryMass F J n t *
        P.memoryWeight r.v t *
        ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
          (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g =>
    lt_of_lt_of_le F.vMin_pos (hVlo g)
  have hfactor : 0 ≤ D * H := by
    dsimp [D, H]
    exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hmass (s : P.MemoryState (J + F.ell)) :
      0 ≤ P.memoryMass F J n s :=
    Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted s
  have hweight (s : P.MemoryState (J + F.ell)) :
      0 ≤ P.memoryWeight r.v s :=
    (Erdos821.P3Edge.memoryWeight_nonneg r s)
  have hinner (s : P.MemoryState (J + F.ell))
      (π : P.Permutations (J + F.ell))
      (τ : P.Permutations (J + F.ell)) :
      P.memoryMass F J n s *
          (∑ tr : Erdos821.S2Core.TransferChoice s,
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧
                edgeHasStoreOnly (π, τ, v, u, tr) then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, tr)‖
            else 0) * P.memoryWeight r.v s ≤
        ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            Erdos821.P3Edge.colSourceMapSum F r n theta i A t π τ v u
              B A_retr s := by
    rw [Finset.mul_sum, Finset.sum_mul]
    unfold Erdos821.S2Core.TransferChoice Erdos821.P3Edge.colSourceMapSum
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro B hB
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro A_retr hA
    apply Finset.sum_le_sum
    intro f hf
    let tr : Erdos821.S2Core.TransferChoice s := (B, ⟨A_retr, f⟩)
    by_cases hc : Erdos821.S2Core.edgeChoiceValid A .dirty i s t (π, τ, v, u, tr) ∧
        edgeHasStoreOnly (π, τ, v, u, tr)
    · have hall : Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, tr) := by
        rcases hc.1 with ⟨hraw, _⟩
        exact ⟨hraw, by simp [Erdos821.S2Core.transferModeAccept]⟩
      simp [tr, hc, hall]
    · simp only [tr, ite_eq_right hc]
      by_cases hall : Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, tr)
      · have hall' : Erdos821.S2Core.edgeChoiceValid A .all i s t
            (π, τ, v, u, B, ⟨A_retr, f⟩) := by simpa [tr] using hall
        simp only [ite_eq_left hall']
        simpa using mul_nonneg (mul_nonneg (hmass s)
          (norm_nonneg (Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
            (π, τ, v, u, B, ⟨A_retr, f⟩)))) (hweight s)
      · have hall' : ¬ Erdos821.S2Core.edgeChoiceValid A .all i s t
            (π, τ, v, u, B, ⟨A_retr, f⟩) := by simpa [tr] using hall
        simp [hall']
  have hpoint (s : P.MemoryState (J + F.ell)) :
      P.memoryMass F J n s * storeOnlyContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s ≤
        D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                    (combinePermutations P πB τS.1) v u B A_retr s := by
    unfold storeOnlyContextKernel
    calc
      _ = D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              (P.memoryMass F J n s *
                (∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                P.memoryWeight r.v s) := by
          calc
            _ = D * H *
                (P.memoryMass F J n s *
                  (∑ π : P.Permutations (J + F.ell),
                    ∑ τS : OmissionSmallFiber P J F.ell O,
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                  P.memoryWeight r.v s) := by ring
            _ = D * H *
                (∑ π : P.Permutations (J + F.ell),
                  P.memoryMass F J n s *
                    (∑ τS : OmissionSmallFiber P J F.ell O,
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                    P.memoryWeight r.v s) := by
                apply congrArg (fun z : ℝ => D * H * z)
                rw [Finset.mul_sum, Finset.sum_mul]
            _ = D * H *
                (∑ π : P.Permutations (J + F.ell),
                  ∑ τS : OmissionSmallFiber P J F.ell O,
                    (P.memoryMass F J n s *
                      (∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
                      P.memoryWeight r.v s)) := by
                apply congrArg (fun z : ℝ => D * H * z)
                apply Finset.sum_congr rfl
                intro π hπ
                rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                    (combinePermutations P πB τS.1) v u B A_retr s := by
          apply mul_le_mul_of_nonneg_left _ hfactor
          apply Finset.sum_le_sum
          intro π hπ
          apply Finset.sum_le_sum
          intro τS hτS
          exact hinner s π (combinePermutations P πB τS.1)
  have hsumBound :
      (∑ s ∈ S, P.memoryMass F J n s * storeOnlyContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s) ≤
        D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              fixedContextColumnCost A r n theta i v u t π
                (combinePermutations P πB τS.1) S := by
    have hReorder :
        (∑ s ∈ S,
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                    (combinePermutations P πB τS.1) v u B A_retr s) =
        ∑ π : P.Permutations (J + F.ell),
          ∑ τS : OmissionSmallFiber P J F.ell O,
            ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ s ∈ S,
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                    (combinePermutations P πB τS.1) v u B A_retr s := by
      calc
        _ = ∑ π : P.Permutations (J + F.ell),
              ∑ s ∈ S,
                ∑ τS : OmissionSmallFiber P J F.ell O,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                        (combinePermutations P πB τS.1) v u B A_retr s :=
            Finset.sum_comm
        _ = ∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ s ∈ S,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                        (combinePermutations P πB τS.1) v u B A_retr s := by
            apply Finset.sum_congr rfl
            intro π hπ
            exact Finset.sum_comm
        _ = ∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ s ∈ S,
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                        (combinePermutations P πB τS.1) v u B A_retr s := by
            apply Finset.sum_congr rfl
            intro π hπ
            apply Finset.sum_congr rfl
            intro τS hτS
            exact Finset.sum_comm
        _ = ∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ s ∈ S,
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                        (combinePermutations P πB τS.1) v u B A_retr s := by
            apply Finset.sum_congr rfl
            intro π hπ
            apply Finset.sum_congr rfl
            intro τS hτS
            apply Finset.sum_congr rfl
            intro B hB
            exact Finset.sum_comm
    calc
      _ ≤ ∑ s ∈ S,
          D * H *
            ∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    Erdos821.P3Edge.colSourceMapSum F r n theta i A t π
                      (combinePermutations P πB τS.1) v u B A_retr s :=
            Finset.sum_le_sum (fun s hs => hpoint s)
      _ = D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              fixedContextColumnCost A r n theta i v u t π
                (combinePermutations P πB τS.1) S := by
          rw [← Finset.mul_sum]
          exact congrArg (fun z : ℝ => D * H * z) (by
            calc
              _ = _ := hReorder
              _ = _ := by simp [fixedContextColumnCost])
  have hfinal := fixedContextOmissionColumnCost_le A r n theta i v u t πB O S
    hVlo hVhi htilted htiltedSum Cprom Csmall0 hCprom hCsmall0
  exact hsumBound.trans hfinal
theorem promotionContextKernel_columnCost_le {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (t : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (∑ s ∈ S, P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t *
        P.memoryWeight r.v s) ≤
      (Erdos821.P3Edge.patternSup A ctx.1 *
        (A.pattern ctx.1).auxMass ctx.2.1 * P.memoryMass F J n t *
        P.memoryWeight r.v t *
        ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
          (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g =>
    lt_of_lt_of_le F.vMin_pos (hVlo g)
  have hfactor : 0 ≤ D * H := by
    dsimp [D, H]
    exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hmass (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryMass F J n s :=
    Erdos821.P3Edge.memoryMass_nonneg F J n hVpos htilted s
  have hweight (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryWeight r.v s :=
    Erdos821.P3Edge.memoryWeight_nonneg r s
  have hinner (s : P.MemoryState (J + F.ell))
      (πS : OmissionSmallFiber P J F.ell O)
      (τ : P.Permutations (J + F.ell)) :
      P.memoryMass F J n s *
          (∑ tr : Erdos821.S2Core.TransferChoice s,
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
          P.memoryWeight r.v s ≤
        ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            Erdos821.P3Edge.colSourceMapSum F r n theta i A t
              (combinePermutations P πB πS.1) τ v u B A_retr s := by
    rw [Finset.mul_sum, Finset.sum_mul]
    unfold Erdos821.S2Core.TransferChoice Erdos821.P3Edge.colSourceMapSum
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro B hB
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro A_retr hA
    apply Finset.sum_le_sum
    intro f hf
    let tr : Erdos821.S2Core.TransferChoice s := (B, ⟨A_retr, f⟩)
    by_cases hc : Erdos821.S2Core.edgeChoiceValid A .dirty i s t
        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr)
    · have hall : Erdos821.S2Core.edgeChoiceValid A .all i s t
          (combinePermutations P πB πS.1, τ, v, u, tr) := by
        rcases hc.1 with ⟨hraw, _⟩
        exact ⟨hraw, by simp [Erdos821.S2Core.transferModeAccept]⟩
      simp [tr, hc, hall]
    · simp only [tr, ite_eq_right hc]
      by_cases hall : Erdos821.S2Core.edgeChoiceValid A .all i s t
          (combinePermutations P πB πS.1, τ, v, u, tr)
      · have hall' : Erdos821.S2Core.edgeChoiceValid A .all i s t
            (combinePermutations P πB πS.1, τ, v, u, B, ⟨A_retr, f⟩) := by
          simpa [tr] using hall
        simp only [ite_eq_left hall']
        simpa using mul_nonneg (mul_nonneg (hmass s)
          (norm_nonneg (Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
            (combinePermutations P πB πS.1, τ, v, u, B, ⟨A_retr, f⟩)))) (hweight s)
      · have hall' : ¬ Erdos821.S2Core.edgeChoiceValid A .all i s t
            (combinePermutations P πB πS.1, τ, v, u, B, ⟨A_retr, f⟩) := by
          simpa [tr] using hall
        simp [hall']
  have hpoint (s : P.MemoryState (J + F.ell)) :
      P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s ≤
        D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s := by
    unfold promotionContextKernel
    have hreshape :
        P.memoryMass F J n s *
            (∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
            P.memoryWeight r.v s =
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              (P.memoryMass F J n s *
                (∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                P.memoryWeight r.v s) := by
      calc
        _ = (∑ πS : OmissionSmallFiber P J F.ell O,
              P.memoryMass F J n s *
                (∑ τ : P.Permutations (J + F.ell),
                  ∑ tr : Erdos821.S2Core.TransferChoice s,
                    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0)) *
              P.memoryWeight r.v s := by
            rw [Finset.mul_sum]
        _ = ∑ πS : OmissionSmallFiber P J F.ell O,
              (P.memoryMass F J n s *
                (∑ τ : P.Permutations (J + F.ell),
                  ∑ tr : Erdos821.S2Core.TransferChoice s,
                    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0)) *
                P.memoryWeight r.v s := by
            rw [Finset.sum_mul]
        _ = ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                (P.memoryMass F J n s *
                  (∑ tr : Erdos821.S2Core.TransferChoice s,
                    if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                        edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                        (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                  P.memoryWeight r.v s) := by
            apply Finset.sum_congr rfl
            intro πS hπS
            rw [Finset.mul_sum, Finset.sum_mul]
    calc
      _ = D * H *
          (∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              (P.memoryMass F J n s *
                (∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                      edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                P.memoryWeight r.v s)) := by
          calc
            _ = D * H * (P.memoryMass F J n s *
                (∑ πS : OmissionSmallFiber P J F.ell O,
                  ∑ τ : P.Permutations (J + F.ell),
                    ∑ tr : Erdos821.S2Core.TransferChoice s,
                      if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                          (combinePermutations P πB πS.1, τ, v, u, tr) ∧
                          edgeHasPromotion (combinePermutations P πB πS.1, τ, v, u, tr) then
                        ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                          (combinePermutations P πB πS.1, τ, v, u, tr)‖ else 0) *
                P.memoryWeight r.v s) := by ring
            _ = _ := congrArg (fun z : ℝ => D * H * z) hreshape
      _ ≤ D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s := by
          apply mul_le_mul_of_nonneg_left _ hfactor
          apply Finset.sum_le_sum
          intro πS hπS
          apply Finset.sum_le_sum
          intro τ hτ
          exact hinner s πS τ
  have hsumBound :
      (∑ s ∈ S, P.memoryMass F J n s * promotionContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v s) ≤
        D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              fixedContextColumnCost A r n theta i v u t
                (combinePermutations P πB πS.1) τ S := by
    have hReorder :
        (∑ s ∈ S,
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s) =
        ∑ πS : OmissionSmallFiber P J F.ell O,
          ∑ τ : P.Permutations (J + F.ell),
            ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ s ∈ S,
                  Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                    (combinePermutations P πB πS.1) τ v u B A_retr s := by
      calc
        _ = ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ s ∈ S,
                ∑ τ : P.Permutations (J + F.ell),
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                        (combinePermutations P πB πS.1) τ v u B A_retr s :=
            Finset.sum_comm
        _ = ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ s ∈ S,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                        (combinePermutations P πB πS.1) τ v u B A_retr s := by
            apply Finset.sum_congr rfl
            intro πS hπS
            exact Finset.sum_comm
        _ = ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ s ∈ S,
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                        (combinePermutations P πB πS.1) τ v u B A_retr s := by
            apply Finset.sum_congr rfl
            intro πS hπS
            apply Finset.sum_congr rfl
            intro τ hτ
            exact Finset.sum_comm
        _ = ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ s ∈ S,
                      Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                        (combinePermutations P πB πS.1) τ v u B A_retr s := by
            apply Finset.sum_congr rfl
            intro πS hπS
            apply Finset.sum_congr rfl
            intro τ hτ
            apply Finset.sum_congr rfl
            intro B hB
            exact Finset.sum_comm
    calc
      _ ≤ ∑ s ∈ S,
          D * H *
            ∑ πS : OmissionSmallFiber P J F.ell O,
              ∑ τ : P.Permutations (J + F.ell),
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    Erdos821.P3Edge.colSourceMapSum F r n theta i A t
                      (combinePermutations P πB πS.1) τ v u B A_retr s :=
            Finset.sum_le_sum (fun s hs => hpoint s)
      _ = D * H *
          ∑ πS : OmissionSmallFiber P J F.ell O,
            ∑ τ : P.Permutations (J + F.ell),
              fixedContextColumnCost A r n theta i v u t
                (combinePermutations P πB πS.1) τ S := by
          rw [← Finset.mul_sum]
          exact congrArg (fun z : ℝ => D * H * z) (by
            calc
              _ = _ := hReorder
              _ = _ := by simp [fixedContextColumnCost])
  have hfinal := omissionSmallFiberAverage_le P J F.ell O πB
    (fun π τ => fixedContextColumnCost A r n theta i v u t π τ S)
    (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
      P.memoryMass F J n t * P.memoryWeight r.v t *
      ((Erdos821.P3Edge.colRevConst F m) ^ Fintype.card P.BigGroup *
        (Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
          Fintype.card P.SmallGroup))
    (fun πS τ => by
      simpa using fixedContextColumnCost_le A r n theta i v u t
        (combinePermutations P ctx.2.2 πS.1) τ S
        hVlo hVhi htilted htiltedSum Cprom Csmall0 hCprom hCsmall0)
  exact hsumBound.trans (by simpa [D, H] using hfinal)
set_option maxHeartbeats 1000000 in
theorem storeOnlyContextKernel_rowCost_le {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (s : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell)))
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVpos : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htiltedSum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val,
      tiltedMu F P n g.val p ≤ 2)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m →
      (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0) :
    (∑ t ∈ S, storeOnlyContextKernel A r theta i ctx O s t * P.memoryWeight r.v t) ≤
      (Erdos821.P3Edge.patternSup A ctx.1 * (A.pattern ctx.1).auxMass ctx.2.1 *
        P.memoryWeight r.v s *
        ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
          (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
            Fintype.card P.SmallGroup)) /
        (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
  classical
  let v := ctx.1
  let u := ctx.2.1
  let πB := ctx.2.2
  let D : ℝ := Fintype.card (OmissionChoices P (J + F.ell) F.ell)
  let H : ℝ := Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)
  have hfactor : 0 ≤ D * H := by
    dsimp [D, H]
    exact mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hMul (t : P.MemoryState (J + F.ell)) :
      (∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : Erdos821.S2Core.TransferChoice s,
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                (π, combinePermutations P πB τS.1, v, u, tr) ∧
                edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
          P.memoryWeight r.v t =
      ∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : Erdos821.S2Core.TransferChoice s,
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                (π, combinePermutations P πB τS.1, v, u, tr) ∧
                edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                (π, combinePermutations P πB τS.1, v, u, tr)‖ * P.memoryWeight r.v t
            else 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τS hτS
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro tr htr
    by_cases hp : Erdos821.S2Core.edgeChoiceValid A .dirty i s t
        (π, combinePermutations P πB τS.1, v, u, tr) ∧
        edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr)
    · simp [hp]
    · simp [hp]
  have hcombine :
      (∑ t ∈ S, storeOnlyContextKernel A r theta i ctx O s t *
          P.memoryWeight r.v t) =
        D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := by
    unfold storeOnlyContextKernel
    calc
      _ = ∑ t ∈ S,
          D * H *
            ((∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
              P.memoryWeight r.v t) := by
          apply Finset.sum_congr rfl
          intro t ht
          ring
      _ = D * H *
          ∑ t ∈ S,
            (∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ else 0) *
              P.memoryWeight r.v t := by
          rw [Finset.mul_sum]
      _ = D * H *
          ∑ t ∈ S,
            ∑ π : P.Permutations (J + F.ell),
              ∑ τS : OmissionSmallFiber P J F.ell O,
                ∑ tr : Erdos821.S2Core.TransferChoice s,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := by
          congr 1
          apply Finset.sum_congr rfl
          intro t ht
          exact hMul t
      _ = D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := by
          congr 1
          calc
            _ = ∑ π : P.Permutations (J + F.ell),
                  ∑ t ∈ S,
                    ∑ τS : OmissionSmallFiber P J F.ell O,
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := Finset.sum_comm
            _ = ∑ π : P.Permutations (J + F.ell),
                  ∑ τS : OmissionSmallFiber P J F.ell O,
                    ∑ t ∈ S,
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := by
                apply Finset.sum_congr rfl
                intro π hπ
                exact Finset.sum_comm
            _ = ∑ π : P.Permutations (J + F.ell),
                  ∑ τS : OmissionSmallFiber P J F.ell O,
                    ∑ tr : Erdos821.S2Core.TransferChoice s,
                      ∑ t ∈ S,
                        if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                            (π, combinePermutations P πB τS.1, v, u, tr) ∧
                            edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                            (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                            P.memoryWeight r.v t else 0 := by
                apply Finset.sum_congr rfl
                intro π hπ
                apply Finset.sum_congr rfl
                intro τS hτS
                exact Finset.sum_comm
  have hpoint (π : P.Permutations (J + F.ell))
      (τS : OmissionSmallFiber P J F.ell O) :
      (∑ tr : Erdos821.S2Core.TransferChoice s,
        ∑ t ∈ S,
          if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
              (π, combinePermutations P πB τS.1, v, u, tr) ∧
              edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
              (π, combinePermutations P πB τS.1, v, u, tr)‖ *
              P.memoryWeight r.v t else 0) ≤
        fixedContextRowCost A r n theta i v u s π
          (combinePermutations P πB τS.1) S := by
    unfold fixedContextRowCost
    apply Finset.sum_le_sum
    intro tr htr
    apply Finset.sum_le_sum
    intro t ht
    let c : Erdos821.S2Core.EdgeChoice A s :=
      (π, combinePermutations P πB τS.1, v, u, tr)
    have hweight' : 0 ≤ P.memoryWeight r.v t :=
      (Erdos821.P3Edge.memoryWeight_pos r t).le
    by_cases hsOnly : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c
    · have hall : Erdos821.S2Core.edgeChoiceValid A .all i s t c := by
        rcases hsOnly.1 with ⟨hraw, _⟩
        exact ⟨hraw, by simp [Erdos821.S2Core.transferModeAccept]⟩
      simp [c, hsOnly, hall]
    · simp only [c, ite_eq_right hsOnly]
      by_cases hall : Erdos821.S2Core.edgeChoiceValid A .all i s t c
      · have hall' : Erdos821.S2Core.edgeChoiceValid A .all i s t
            (π, combinePermutations P πB τS.1, v, u, tr) := by
          simpa [c] using hall
        simpa [hall'] using mul_nonneg
          (norm_nonneg (Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
            (π, combinePermutations P πB τS.1, v, u, tr))) hweight'
      · have hall' : ¬ Erdos821.S2Core.edgeChoiceValid A .all i s t
            (π, combinePermutations P πB τS.1, v, u, tr) := by
          simpa [c] using hall
        simp [hall']
  have hcompare :
      D * H *
          (∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0) ≤
        D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              fixedContextRowCost A r n theta i v u s π
                (combinePermutations P πB τS.1) S := by
    apply mul_le_mul_of_nonneg_left _ hfactor
    apply Finset.sum_le_sum
    intro π hπ
    apply Finset.sum_le_sum
    intro τS hτS
    exact hpoint π τS
  have hfinal := omissionSmallFiberTargetAverage_le P J F.ell O πB
    (fun π τ => fixedContextRowCost A r n theta i v u s π τ S)
    (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
      P.memoryWeight r.v s *
      ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
          Fintype.card P.SmallGroup))
    (fun τS π => by
      simpa using fixedContextRowCost_le A r n theta i v u s π
        (combinePermutations P ctx.2.2 τS.1) S
        hVlo hVpos htilted htiltedSum Cprom Csmall0 hCprom hCsmall0)
  calc
    _ = D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              ∑ tr : Erdos821.S2Core.TransferChoice s,
                ∑ t ∈ S,
                  if Erdos821.S2Core.edgeChoiceValid A .dirty i s t
                      (π, combinePermutations P πB τS.1, v, u, tr) ∧
                      edgeHasStoreOnly (π, combinePermutations P πB τS.1, v, u, tr) then
                    ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t
                      (π, combinePermutations P πB τS.1, v, u, tr)‖ *
                      P.memoryWeight r.v t else 0 := hcombine
    _ ≤ D * H *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τS : OmissionSmallFiber P J F.ell O,
              fixedContextRowCost A r n theta i v u s π
                (combinePermutations P πB τS.1) S := hcompare
    _ ≤ (Erdos821.P3Edge.patternSup A v * (A.pattern v).auxMass u *
          P.memoryWeight r.v s *
          ((Erdos821.P3Edge.bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
            (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^
              Fintype.card P.SmallGroup)) /
          (Fintype.card (P.BigPermutations (J + F.ell)) : ℝ) := by
        exact hfinal
def promotionContextBadOmission {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (i : Fin n)
    (ctx : EdgeTransferContext A) (s : P.MemoryState (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) : Prop :=
  ∃ idx : OldMemoryIndex s,
    PromotionWitness A (A.pattern ctx.1) (Erdos821.S2Core.edgeForward i) ctx.2.1 s ctx.2.2 idx O
theorem promotionContextKernel_zero_of_not_bad {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (s t : P.MemoryState (J + F.ell))
    (hbad : ¬ promotionContextBadOmission A i ctx s O) :
    promotionContextKernel A r theta i ctx O s t = 0 := by
  classical
  unfold promotionContextKernel
  have hsum :
      (∑ πS : OmissionSmallFiber P J F.ell O,
        ∑ τ : P.Permutations (J + F.ell),
          ∑ tr : Erdos821.S2Core.TransferChoice s,
            let c : Erdos821.S2Core.EdgeChoice A s :=
              (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro πS hπS
    apply Finset.sum_eq_zero
    intro τ hτ
    apply Finset.sum_eq_zero
    intro tr htr
    let c : Erdos821.S2Core.EdgeChoice A s :=
      (combinePermutations P ctx.2.2 πS.1, τ, ctx.1, ctx.2.1, tr)
    by_cases hp : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasPromotion c
    · obtain ⟨idx, hW⟩ := promotionWitness_of_validPromotion A i s t c hp.1 hp.2
      have hO : omissionOfPerm P J F.ell c.1 = O := by
        dsimp [c]
        rw [omissionOfPerm_combinePermutations]
        exact πS.property
      have hBig : (fun g : P.BigGroup => c.1 g.val) = ctx.2.2 := by
        funext g
        dsimp [c]
        simp [combinePermutations, g.property]
      rw [hBig] at hW
      have hW' :
          PromotionWitness A (A.pattern ctx.1) (Erdos821.S2Core.edgeForward i) ctx.2.1 s ctx.2.2 idx O := by
        simpa [c, combinePermutations, hO] using hW
      exact False.elim (hbad ⟨idx, hW'⟩)
    · simp [c, hp]
  rw [hsum]
  simp
def storeOnlyContextBadOmission {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (i : Fin n)
    (ctx : EdgeTransferContext A) (t : P.MemoryState (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) : Prop :=
  EdgeStoreOmissionWitness A i (A.pattern ctx.1) ctx.2.1 t ctx.2.2 O
theorem storeOnlyContextKernel_zero_of_not_bad {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (ctx : EdgeTransferContext A)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (s t : P.MemoryState (J + F.ell))
    (hbad : ¬ storeOnlyContextBadOmission A i ctx t O) :
    storeOnlyContextKernel A r theta i ctx O s t = 0 := by
  classical
  unfold storeOnlyContextKernel
  have hsum :
      (∑ π : P.Permutations (J + F.ell),
        ∑ τS : OmissionSmallFiber P J F.ell O,
          ∑ tr : Erdos821.S2Core.TransferChoice s,
            let c : Erdos821.S2Core.EdgeChoice A s :=
              (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
            if Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro π hπ
    apply Finset.sum_eq_zero
    intro τS hτS
    apply Finset.sum_eq_zero
    intro tr htr
    let c : Erdos821.S2Core.EdgeChoice A s :=
      (π, combinePermutations P ctx.2.2 τS.1, ctx.1, ctx.2.1, tr)
    by_cases hp : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧ edgeHasStoreOnly c
    · have hO : omissionOfPerm P J F.ell c.2.1 = O := by
        dsimp [c]
        rw [omissionOfPerm_combinePermutations]
        exact τS.property
      have hBig : (fun g : P.BigGroup => c.2.1 g.val) = ctx.2.2 := by
        funext g
        dsimp [c]
        simp [combinePermutations, g.property]
      have hWitness : EdgeStoreOmissionWitness A i (A.pattern ctx.1)
          ctx.2.1 t ctx.2.2 O := by
        refine ⟨s, c, rfl, rfl, ?_, hp.1, ?_, ?_⟩
        · intro g
          exact congrFun hBig g
        · rcases hp.2 with ⟨hstore, _⟩
          simpa [edgeHasStore] using hstore
        · exact hO.symm
      exact False.elim (hbad hWitness)
    · simp [c, hp]
  rw [hsum]
  simp
theorem promotionContextBadOmission_card_le_eventually (F: FixedData) (C₂: ℝ)
    (J m : ℕ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, 0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      ∀ n : ℕ, ∀ i : Fin n, ∀ ctx : EdgeTransferContext A,
        ∀ s : P.MemoryState (J + F.ell), P.memorySize s ≤ memoryCutoff x →
        (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
          promotionContextBadOmission A i ctx s O)).card ≤ memoryCutoff x := by
  obtain ⟨x₀, hbound⟩ := promotionWitness_bad_card_le_eventually F C₂ J m
  refine ⟨x₀, ?_⟩
  intro x hx P hAdm A hk hK n i ctx s hs
  simpa [promotionContextBadOmission] using hbound x hx P hAdm A hk hK
    (A.pattern ctx.1) (Erdos821.S2Core.edgeForward i) ctx.2.1 s ctx.2.2 hs
theorem storeOnlyContextBadOmission_card_le_eventually (F: FixedData)
    (C₂ : ℝ) (J m : ℕ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, 0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      ∀ n : ℕ, ∀ i : Fin n, ∀ ctx : EdgeTransferContext A,
        ∀ t : P.MemoryState (J + F.ell), P.memorySize t ≤ memoryCutoff x →
        (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
          storeOnlyContextBadOmission A i ctx t O)).card ≤ memoryCutoff x := by
  obtain ⟨x₀, hbound⟩ := edgeStoreBadOmission_card_le_eventually F C₂ J m
  refine ⟨x₀, ?_⟩
  intro x hx P hAdm A hk hK n i ctx t ht
  change (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
    EdgeStoreOmissionWitness A i (A.pattern ctx.1) ctx.2.1 t ctx.2.2 O)).card ≤
      memoryCutoff x
  exact hbound x hx P hAdm A hk hK n i (A.pattern ctx.1) ctx.2.1 t ctx.2.2 ht
theorem promotionOmissionAverageKernel_context_sum {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) :
    promotionOmissionAverageKernel A r.rho theta i s t =
      ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ ctx : EdgeTransferContext A,
          ∑ O : OmissionChoices P (J + F.ell) F.ell,
            promotionContextKernel A r theta i ctx O s t := by
  classical
  unfold promotionOmissionAverageKernel
  calc
    _ = ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          ∑ ctx : EdgeTransferContext A,
            promotionContextKernel A r theta i ctx O s t := by
      congr 1
      apply Finset.sum_congr rfl
      intro O hO
      exact (promotionContextKernel_sum A r theta i O s t).symm
    _ = _ := by
      congr 1
      exact Finset.sum_comm
theorem storeOnlyOmissionAverageKernel_context_sum {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (r : MemoryParameters F)
    (theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) :
    storeOnlyOmissionAverageKernel A r.rho theta i s t =
      ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ ctx : EdgeTransferContext A,
          ∑ O : OmissionChoices P (J + F.ell) F.ell,
            storeOnlyContextKernel A r theta i ctx O s t := by
  classical
  unfold storeOnlyOmissionAverageKernel
  calc
    _ = ((Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ)⁻¹) *
        ∑ O : OmissionChoices P (J + F.ell) F.ell,
          ∑ ctx : EdgeTransferContext A,
            storeOnlyContextKernel A r theta i ctx O s t := by
      congr 1
      apply Finset.sum_congr rfl
      intro O hO
      exact (storeOnlyContextKernel_sum A r theta i O s t).symm
    _ = _ := by
      congr 1
      exact Finset.sum_comm
end Erdos821.P3Rare
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
