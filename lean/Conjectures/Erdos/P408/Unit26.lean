import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit25
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

section
noncomputable section
open Filter
open Asymptotics
namespace Erdos821.S2Nondiv
open Erdos821.S2
open Erdos821.S2Core
theorem log_power_lt_exp_power_eventually (c C: ℝ) (hc: 0 < c) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, (L x) ^ C < Real.exp ((L x) ^ c) := by
  have hlittle : (fun t : ℝ => Real.log t) =o[atTop] fun t => t ^ c :=
    isLittleO_log_rpow_atTop hc
  let m : ℕ := Nat.ceil |C| + 1
  have hcoeff : |C| < (m : ℝ) := by
    dsimp [m]
    calc
      |C| ≤ (Nat.ceil |C| : ℝ) := Nat.le_ceil _
      _ < (Nat.ceil |C| : ℝ) + 1 := by linarith
      _ = ((Nat.ceil |C| + 1 : ℕ) : ℝ) := by simp
  have hbound : ∀ᶠ t : ℝ in atTop, (m : ℝ) * ‖Real.log t‖ ≤ ‖t ^ c‖ :=
    (isLittleO_iff_nat_mul_le').1 hlittle m
  have hlarge : ∀ᶠ t : ℝ in atTop,
      (m : ℝ) * ‖Real.log t‖ ≤ ‖t ^ c‖ ∧ 1 < t :=
    hbound.and (eventually_gt_atTop 1)
  obtain ⟨T, hT⟩ := (eventually_atTop.1 hlarge)
  refine ⟨Real.exp T, ?_⟩
  intro x hx
  have hTx : T ≤ L x := by
    change T ≤ Real.log x
    calc
      T = Real.log (Real.exp T) := by simp
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos T) hx
  have hT' := hT (L x) hTx
  rcases hT' with ⟨hTbound, hTpos⟩
  have hlogpos : 0 < Real.log (L x) := Real.log_pos hTpos
  have hLpos : 0 < L x := by linarith
  have hpowpos : 0 < (L x) ^ c := Real.rpow_pos_of_pos hLpos c
  have hTbound' : (m : ℝ) * Real.log (L x) ≤ (L x) ^ c := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlogpos, abs_of_pos hpowpos] using hTbound
  have hgap : C * Real.log (L x) < (L x) ^ c := by
    calc
      C * Real.log (L x) ≤ |C| * Real.log (L x) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt hlogpos)
      _ < (m : ℝ) * Real.log (L x) := mul_lt_mul_of_pos_right hcoeff hlogpos
      _ ≤ (L x) ^ c := hTbound'
  rw [Real.rpow_def_of_pos hLpos C]
  exact Real.exp_lt_exp.mpr (by simpa [mul_comm] using hgap)
theorem BigPrimeNondivTask_proof: BigPrimeNondivTask := by
  intro F C₂
  have hc : 0 < F.c := lt_trans (lt_trans F.a_pos F.ab) F.bc
  obtain ⟨x₀, hxlarge⟩ := log_power_lt_exp_power_eventually F.c C₂ hc
  refine ⟨x₀, ?_⟩
  intro x hx P hP k hk hsize g p hdiv
  have hAd := hP.2.2.2.2.2 g.val p.val p.property
  rw [g.property] at hAd
  have hpLower : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := hAd.1
  have hprimeLarge : (L x) ^ C₂ < (p.val : ℝ) :=
    lt_of_lt_of_le (hxlarge x hx) hpLower
  have hsize' : (|k| : ℝ) < (p.val : ℝ) := lt_of_le_of_lt hsize hprimeLarge
  have hdivAbs : (p.val : ℤ) ∣ |k| := (dvd_abs _ _).2 hdiv
  have hdivBound : (p.val : ℤ) ≤ |k| := Int.le_of_dvd hk hdivAbs
  have hdivBound' : (p.val : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast hdivBound
  linarith
end Erdos821.S2Nondiv
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
structure RemainingP3Proofs : Prop where
  boundary : EmptyBoundaryMassTask
  rare : ∀ (F : FixedData) (r : MemoryParameters F), MemoryRareTask F r
  high : ∀ (F : FixedData) (r : MemoryParameters F), HighRankMemoryTask F r
  fullNorm : ∀ (F : FixedData) (r : MemoryParameters F), FullMemoryNormTask F r
  reconstruction : HistoryReconstructionTask
  residues : ResidueFactorizationTask
  physicalPaths : PhysicalPathExpansionTask
  absoluteRoot : AbsoluteClosedRootTask
  crt : Erdos821.Blueprint.Graph.uniform_residue_replacement_statement
theorem concrete_transference_proofs (h: RemainingP3Proofs): MemoryTransferenceProofs := by
  exact {
    ghostParameters := Erdos821.S2Gpar.GhostAnalyticParametersTask_proof
    emptyBoundary := h.boundary
    nondiv := Erdos821.S2Nondiv.BigPrimeNondivTask_proof
    absoluteEdge := MemoryEdgeAbsoluteTask_proof
    fullMemory := fun F r => concrete_full_memory_estimate F r h.boundary (h.rare F r)
      (h.high F r) (h.fullNorm F r)
    structureProofs := historyStructure_of_reconstruction h.reconstruction
    ghostWeights := Erdos821.P3Gw.SpanGhostWeightTask_proof
    markWeights := Erdos821.P3Mark.SpanMarkWeightTask_proof
    spanSum := SpanSumTask_proof
    residues := h.residues
    physicalPaths := h.physicalPaths
    absoluteRoot := h.absoluteRoot
    crt := h.crt }
theorem local_transference_of_remaining (hAssembly: LocalTransferenceAssemblyTask)
    (h : RemainingP3Proofs) : Erdos821.Blueprint.Graph.local_transference_statement :=
  hAssembly (concrete_transference_proofs h)
theorem transference_inputs_of_remaining (hAbs: AbsolutePhysicalPacketTask)
    (hAssembly : LocalTransferenceAssemblyTask) (h : RemainingP3Proofs) :
    Erdos821.Blueprint.TransferenceInputs :=
  transferenceInputs_of_local hAbs (local_transference_of_remaining hAssembly h)
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Empty
theorem sum_pi_prod {ι: Type*} [Fintype ι] [DecidableEq ι] {β: ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {R : Type*} [CommSemiring R]
    (f : ∀ i, β i → R) :
    (∑ x : ∀ i, β i, ∏ i, f i (x i)) = ∏ i, ∑ b, f i b := by
  classical
  calc
    _ = ∑ x ∈ Fintype.piFinset (fun i => (Finset.univ : Finset (β i))),
        ∏ i, f i (x i) := by simp [Fintype.piFinset_univ]
    _ = _ := by
      rw [← Finset.prod_univ_sum (fun i => (Finset.univ : Finset (β i))) f]
def zeroCoordinatesEquiv {α: Type*} [DecidableEq α] {β: α → Type*}
    [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] [∀ a, Zero (β a)]
    (S : α → Prop) [DecidablePred S] :
    {x : (a : α) → β a // ∀ a, S a → x a = 0} ≃
      (∀ a : {a : α // ¬ S a}, β a.1) where
  toFun x := (Equiv.piEquivPiSubtypeProd S β x.1).2
  invFun z := ⟨(Equiv.piEquivPiSubtypeProd S β).symm ((fun _ => 0), z), by
    intro a ha
    simp [Equiv.piEquivPiSubtypeProd, ha]
  ⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    by_cases ha : S a
    · simp [Equiv.piEquivPiSubtypeProd, ha, x.2 a ha]
    · simp [Equiv.piEquivPiSubtypeProd, ha]
  right_inv z := by
    funext a
    simp [Equiv.piEquivPiSubtypeProd, a.2]
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem sum_zeroCoordinates {α: Type*} [DecidableEq α] [Fintype α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] [∀ a, Zero (β a)]
    (S : α → Prop) [DecidablePred S] :
    (∑ x : (a : α) → β a,
      if ∀ a, S a → x a = 0 then (1 : ℝ) else 0) =
      ∏ a : {a : α // ¬ S a}, (Fintype.card (β a.1) : ℝ) := by
  classical
  let C : ((a : α) → β a) → Prop := fun x => ∀ a, S a → x a = 0
  have hcard : (Finset.univ.filter C).card = Fintype.card {x : (a : α) → β a // C x} := by
    exact (Fintype.card_of_subtype (Finset.univ.filter C) (by intro x; simp)).symm
  calc
    _ = ((Finset.univ.filter C).card : ℝ) := by simp [C]
    _ = (Fintype.card {x : (a : α) → β a // C x} : ℝ) := by exact_mod_cast hcard
    _ = (Fintype.card ((a : {a : α // ¬ S a}) → β a.1) : ℝ) := by
      exact_mod_cast Fintype.card_congr (zeroCoordinatesEquiv S)
    _ = _ := by simp [Fintype.card_pi]
theorem group_zeroAverage_eq (P: PrimeGroups) (g: P.Group) (M: ℕ)
    (a : Fin M → P.Prime g) (ha : Function.Injective a) :
    (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ)⁻¹ *
      (∑ y : (p : P.Prime g) → ZMod p.val,
        if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
      ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
  classical
  let S : P.Prime g → Prop := fun p => ∃ i, a i = p
  have hcond (y : (p : P.Prime g) → ZMod p.val) :
      (∀ p, S p → y p = 0) ↔ ∀ i, y (a i) = 0 := by
    constructor
    · intro h i
      exact h (a i) ⟨i, rfl⟩
    · intro h p hp
      obtain ⟨i, rfl⟩ := hp
      exact h i
  have hcount := sum_zeroCoordinates (α := P.Prime g)
      (β := fun p => ZMod p.val) S
  have hcount' :
      (∑ y : (p : P.Prime g) → ZMod p.val,
        if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
        ∏ p : {p : P.Prime g // ¬ S p},
          (Fintype.card (ZMod p.val) : ℝ) := by
    simpa only [hcond] using hcount
  let e : Fin M ≃ {p : P.Prime g // S p} :=
    { toFun := fun i => ⟨a i, (show S (a i) from ⟨i, rfl⟩)⟩
      invFun := fun p => Classical.choose p.property
      left_inv := fun i =>
        ha (Classical.choose_spec (show ∃ j, a j = a i from ⟨i, rfl⟩))
      right_inv := fun p => by
        apply Subtype.ext
        exact Classical.choose_spec p.property }
  have hsel :
      (∏ p : {p : P.Prime g // S p}, (p.val.val : ℝ)) =
        ∏ i : Fin M, ((a i).val : ℝ) := by
    symm
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hsplit :
      (∏ p : {p : P.Prime g // S p}, (p.val.val : ℝ)) *
        ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) =
          ∏ p : P.Prime g, (p.val : ℝ) := by
    have h := Fintype.prod_subtype_mul_prod_subtype S
      (fun p : P.Prime g => (Fintype.card (ZMod p.val) : ℝ))
    simpa using h
  have hcard :
      (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ) =
        (∏ i : Fin M, ((a i).val : ℝ)) *
          ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) := by
    calc
      _ = ∏ p : P.Prime g, (Fintype.card (ZMod p.val) : ℝ) := by simp [Fintype.card_pi]
      _ = ∏ p : P.Prime g, (p.val : ℝ) := by simp [ZMod.card]
      _ = _ := by rw [← hsplit, hsel]
  have hcomp : 0 < ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (P.prime g p.val.val p.val.property).pos
  have hlist : 0 < ∏ i : Fin M, ((a i).val : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast (P.prime g (a i).val (a i).property).pos
  rw [hcount']
  rw [hcard]
  simp only [ZMod.card]
  rw [Finset.prod_inv_distrib]
  field_simp [hcomp.ne', hlist.ne']
theorem local_small_group_mass_le_one (P: PrimeGroups) (g: P.Group) (M: ℕ)
    (hV : 0 < P.V g) :
    (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ)⁻¹ *
      (P.V g) ^ (-(M : ℤ)) *
        (∑ a : Fin M → P.Prime g, ∑ y : (p : P.Prime g) → ZMod p.val,
          if Function.Injective a ∧ (∀ i, y (a i) = 0) then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let Y := (p : P.Prime g) → ZMod p.val
  let cardY : ℝ := (Fintype.card Y : ℝ)
  have hcardNat : 0 < Fintype.card Y := by
    exact Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have hcard : 0 < cardY := by simpa [cardY] using hcardNat
  have havg (a : Fin M → P.Prime g) (ha : Function.Injective a) :
      ∑ y : Y, (if (∀ i, y (a i) = 0) then (1 : ℝ) else 0) =
        cardY * ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
    have h := group_zeroAverage_eq P g M a ha
    have h' : (Fintype.card Y : ℝ)⁻¹ *
        (∑ y : Y, if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
          ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
      simpa [Y] using h
    calc
      _ = (Fintype.card Y : ℝ) *
          ((Fintype.card Y : ℝ)⁻¹ *
            ∑ y : Y, (if (∀ i, y (a i) = 0) then (1 : ℝ) else 0)) := by
          field_simp [hcard.ne']
      _ = cardY * ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
          rw [h']
  have hsum :
      (∑ a : Fin M → P.Prime g, ∑ y : Y,
        if Function.Injective a ∧ (∀ i, y (a i) = 0) then (1 : ℝ) else 0) =
      cardY * ∑ a : Fin M → P.Prime g,
        if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0 := by
    calc
      _ = ∑ a : Fin M → P.Prime g,
          if ha : Function.Injective a then
            ∑ y : Y, if ∀ i, y (a i) = 0 then (1 : ℝ) else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : Function.Injective a <;> simp [ha]
      _ = ∑ a : Fin M → P.Prime g,
          if ha : Function.Injective a then
            cardY * ∏ i : Fin M, ((a i).val : ℝ)⁻¹
          else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : Function.Injective a
        · simp only [dite_eq_left ha]
          rw [havg a ha]
        · simp [ha]
      _ = cardY * ∑ a : Fin M → P.Prime g,
          if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : Function.Injective a <;> simp [ha]
  have hVeq : (∑ p : P.Prime g, (p.val : ℝ)⁻¹) = P.V g := by
    change (∑ p : P.primes g, (p : ℝ)⁻¹) = ∑ p ∈ P.primes g, (p : ℝ)⁻¹
    exact Finset.sum_coe_sort (P.primes g) (fun p : ℕ => (p : ℝ)⁻¹)
  have hlabels :
      (∑ a : Fin M → P.Prime g,
        if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0) ≤
        (P.V g) ^ M := by
    calc
      _ ≤ ∑ a : Fin M → P.Prime g, ∏ i : Fin M, ((a i).val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : Function.Injective a
        · simp [ha]
        · simp only [ite_eq_right ha]
          positivity
      _ = (P.V g) ^ M := by
        calc
          _ = ∏ i : Fin M, P.V g := by
            calc
              _ = ∏ i : Fin M, ∑ p : P.Prime g, (p.val : ℝ)⁻¹ :=
                sum_pi_prod (fun (_ : Fin M) (p : P.Prime g) => (p.val : ℝ)⁻¹)
              _ = ∏ i : Fin M, P.V g := by
                apply Finset.prod_congr rfl
                intro i hi
                exact hVeq
          _ = _ := by simp
  have hpow : (P.V g) ^ (-(M : ℤ)) = ((P.V g) ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  calc
    _ = (P.V g) ^ (-(M : ℤ)) *
        (∑ a : Fin M → P.Prime g,
          if Function.Injective a then ∏ i : Fin M, ((a i).val : ℝ)⁻¹ else 0) := by
      rw [hsum]
      dsimp [cardY]
      field_simp [hcard.ne']
      ring
    _ ≤ (P.V g) ^ (-(M : ℤ)) * (P.V g) ^ M :=
      mul_le_mul_of_nonneg_left hlabels (by positivity)
    _ = 1 := by
      rw [hpow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hV.ne')
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
abbrev SmallLabels (P: PrimeGroups) (M: ℕ) :=
  (g : P.SmallGroup) → Fin M → P.Prime g.val
abbrev SmallLocalResidues (P: PrimeGroups) (g: P.SmallGroup) :=
  (p : P.Prime g.val) → ZMod p.val
def smallLocalGood {P: PrimeGroups} {M: ℕ} (g: P.SmallGroup)
    (y : SmallLocalResidues P g) (a : Fin M → P.Prime g.val) : Prop :=
  Function.Injective a ∧ ∀ i, y (a i) = 0
def piProductEquiv {G: Type*} {A B: G → Type*} :
    ((∀ g : G, A g) × (∀ g : G, B g)) ≃ (∀ g : G, A g × B g) where
  toFun z g := (z.1 g, z.2 g)
  invFun z := (fun g => (z g).1, fun g => (z g).2)
  left_inv z := by cases z; rfl
  right_inv z := by funext g; exact Prod.eta (z g)
theorem prod_indicator_forall {G: Type*} [Fintype G] [DecidableEq G]
    (p : G → Prop) [DecidablePred p] :
    (if ∀ g, p g then (1 : ℝ) else 0) = ∏ g, if p g then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∀ g, p g
  · simp [h]
  · obtain ⟨g, hg⟩ := not_forall.mp h
    have hz : (∏ g, if p g then (1 : ℝ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ g)
      simp [hg]
    simp [h, hz]
theorem small_choice_sum_eq_prod (P: PrimeGroups) (M: ℕ) :
    (∑ y : P.SmallResidues, ∑ a : SmallLabels P M,
      if ∀ g : P.SmallGroup, smallLocalGood g (y g) (a g) then (1 : ℝ) else 0) =
    ∏ g : P.SmallGroup,
      ∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
        if smallLocalGood g y a then (1 : ℝ) else 0 := by
  classical
  let A : P.SmallGroup → Type := fun g => Fin M → P.Prime g.val
  let Y : P.SmallGroup → Type := fun g => SmallLocalResidues P g
  let e := piProductEquiv (G := P.SmallGroup) (A := Y) (B := A)
  let fPi : ((g : P.SmallGroup) → Y g) × ((g : P.SmallGroup) → A g) → ℝ :=
    fun z => if ∀ g : P.SmallGroup, smallLocalGood g (z.1 g) (z.2 g) then (1 : ℝ) else 0
  let f : P.SmallResidues → SmallLabels P M → ℝ := fun y a =>
    if ∀ g : P.SmallGroup, smallLocalGood g (y g) (a g) then (1 : ℝ) else 0
  have hpair :
      (∑ z : P.SmallResidues × SmallLabels P M, f z.1 z.2) =
        ∑ y : P.SmallResidues, ∑ a : SmallLabels P M, f y a :=
    Fintype.sum_prod_type' f
  calc
    _ = ∑ z : P.SmallResidues × SmallLabels P M, f z.1 z.2 := hpair.symm
    _ = ∑ z : (g : P.SmallGroup) → Y g × A g,
        if ∀ g : P.SmallGroup, smallLocalGood g (z g).1 (z g).2 then (1 : ℝ) else 0 := by
      exact Fintype.sum_equiv e fPi _ (by intro z; rfl)
    _ = ∑ z : (g : P.SmallGroup) → Y g × A g,
        ∏ g : P.SmallGroup,
          if smallLocalGood g (z g).1 (z g).2 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      exact prod_indicator_forall _
    _ = ∏ g : P.SmallGroup, ∑ z : Y g × A g,
        if smallLocalGood g z.1 z.2 then (1 : ℝ) else 0 := by
      exact sum_pi_prod (fun (g : P.SmallGroup) (z : Y g × A g) =>
        if smallLocalGood g z.1 z.2 then (1 : ℝ) else 0)
    _ = ∏ g : P.SmallGroup, ∑ a : Fin M → P.Prime g.val,
        ∑ y : SmallLocalResidues P g,
          if smallLocalGood g y a then (1 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro g _
      exact Fintype.sum_prod_type_right'
        (fun y : Y g => fun a : A g =>
          if smallLocalGood g y a then (1 : ℝ) else 0)
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
abbrev BigLabels (P: PrimeGroups) (M: ℕ) :=
  (g : P.BigGroup) → Fin M → P.Prime g.val
set_option maxHeartbeats 2000000 in
theorem big_label_sum_eq_prod (F: FixedData) (P: PrimeGroups) (n M: ℕ) :
    (∑ a : BigLabels P M,
      ∏ g : P.BigGroup, ∏ j : Fin M, tiltedMu F P n g.val (a g j)) =
      ∏ g : P.BigGroup,
        (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ^ M := by
  classical
  let β : P.BigGroup → Type := fun g => Fin M → P.Prime g.val
  let f : ∀ g : P.BigGroup, β g → ℝ := fun g a =>
    ∏ j : Fin M, tiltedMu F P n g.val (a j)
  calc
    _ = ∏ g : P.BigGroup, ∑ a : Fin M → P.Prime g.val,
        ∏ j : Fin M, tiltedMu F P n g.val (a j) := by
      change (∑ a : (g : P.BigGroup) → β g, ∏ g, f g (a g)) = _
      exact sum_pi_prod (ι := P.BigGroup) (β := β) f
    _ = ∏ g : P.BigGroup,
        (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ^ M := by
      apply Finset.prod_congr rfl
      intro g _
      calc
        _ = ∏ j : Fin M, ∑ p : P.Prime g.val, tiltedMu F P n g.val p :=
          sum_pi_prod (ι := Fin M) (β := fun _ => P.Prime g.val)
            (fun _ p => tiltedMu F P n g.val p)
        _ = _ := by simp
theorem one_sub_pow_lower {e: ℝ} (he: e ≤ 1) (k: ℕ) :
    1 - (k : ℝ) * e ≤ (1 - e) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he)
    calc
      1 - ((k + 1 : ℕ) : ℝ) * e ≤ (1 - (k : ℝ) * e) * (1 - e) := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg e)]
      _ ≤ (1 - e) ^ k * (1 - e) := hmul
      _ = (1 - e) ^ (k + 1) := (pow_succ _ _).symm
theorem big_label_product_le_two (P: PrimeGroups) (M: ℕ) (e: ℝ)
    (he1 : e ≤ 1 / 2)
    (hbudget : (M : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (S : P.BigGroup → ℝ)
    (hS : ∀ g, 0 ≤ S g ∧ S g ≤ (1 - e)⁻¹) :
    ∏ g : P.BigGroup, (S g) ^ M ≤ 2 := by
  classical
  have hpow :
      (∏ g : P.BigGroup, (S g) ^ M) ≤
        ((1 - e)⁻¹) ^ (M * Fintype.card P.BigGroup) := by
    calc
      _ ≤ ∏ g : P.BigGroup, ((1 - e)⁻¹) ^ M := by
        apply Finset.prod_le_prod₀
        · intro g _
          exact pow_nonneg (hS g).1 _
        · intro g _
          exact pow_le_pow_left₀ (hS g).1 (hS g).2 _
      _ = _ := by simp [pow_mul]
  let K : ℕ := M * Fintype.card P.BigGroup
  have hKe : (K : ℝ) * e ≤ 1 / 2 := by
    dsimp [K]
    rw [Nat.cast_mul]
    nlinarith [hbudget]
  have hbern := one_sub_pow_lower (by linarith [he1] : e ≤ 1) K
  have hden : 1 / 2 ≤ (1 - e) ^ K := by nlinarith [hbern, hKe]
  have hdenpos : 0 < (1 - e) ^ K := by linarith
  have hinv : ((1 - e)⁻¹) ^ K ≤ 2 := by
    rw [inv_pow]
    apply (inv_le_iff_one_le_mul₀ hdenpos).2
    nlinarith [hden]
  exact hpow.trans (by simpa [K] using hinv)
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open Filter Topology
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
set_option maxHeartbeats 600000 in
theorem tendsto_log_sq_exp_neg_rpow (F: FixedData) :
    Tendsto (fun x : ℝ => (L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c))) atTop (𝓝 0) := by
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hpow : Tendsto (fun x : ℝ => (L x) ^ F.c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp Real.tendsto_log_atTop
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 / F.c) 1 one_pos
  have hcomp := hbase.comp hpow
  have heq : (fun x : ℝ => (L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c))) =ᶠ[atTop]
      (fun x : ℝ => ((L x) ^ F.c) ^ (2 / F.c) * Real.exp (-((L x) ^ F.c))) := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with x hx
    have hp : (L x) ^ (2 : ℕ) = ((L x) ^ F.c) ^ (2 / F.c) := by
      calc
        (L x) ^ (2 : ℕ) = (L x) ^ (2 : ℝ) :=
          (Real.rpow_natCast (L x) 2).symm
        _ = (L x) ^ (F.c * (2 / F.c)) := by
          congr 1
          field_simp [hc.ne']
        _ = ((L x) ^ F.c) ^ (2 / F.c) :=
          Real.rpow_mul hx.le F.c (2 / F.c)
    rw [hp]
  have hcomp' : Tendsto
      (fun x : ℝ => ((L x) ^ F.c) ^ (2 / F.c) * Real.exp (-((L x) ^ F.c)))
      atTop (𝓝 0) := by
    change Tendsto
      (fun x : ℝ => ((L x) ^ F.c) ^ (2 / F.c) * Real.exp (-1 * ((L x) ^ F.c)))
      atTop (𝓝 0) at hcomp
    simpa [neg_one_mul] using hcomp
  exact hcomp'.congr' heq.symm
set_option maxHeartbeats 600000 in
theorem eventually_big_deficit_budget (F: FixedData) (M: ℕ) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ L x ∧ 0 ≤ T x ∧ T x ≤ L x ∧
      (N x : ℝ) + 1 ≤ 5 * L x ∧
      5 * (L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c)) < 1 / 2 ∧
      (M : ℝ) * F.C₀ * T x * ((N x : ℝ) + 1) / Real.exp ((L x) ^ F.c) ≤ 1 / 2 := by
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hdecay := tendsto_log_sq_exp_neg_rpow F
  have hscaled := hdecay.const_mul (5 * (M : ℝ) * F.C₀)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (5 * (M : ℝ) * F.C₀) * ((L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c))) < 1 / 2 :=
    hscaled.eventually (Iio_mem_nhds (by simp))
  have hsmallBase : ∀ᶠ x : ℝ in atTop,
      5 * (L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c)) < 1 / 2 := by
    simpa [mul_assoc] using (hdecay.const_mul 5).eventually
      (Iio_mem_nhds (by norm_num : (5 : ℝ) * 0 < 1 / 2))
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hsmall, hsmallBase, hLlarge] with x hsmall hsmallBase hL
  have hLpos : 0 < L x := by linarith
  have hTnonneg : 0 ≤ T x := Real.log_nonneg hL
  have hTle : T x ≤ L x := by
    dsimp [T]
    have hh := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hceil : (R x : ℝ) ≤ (L x) ^ ((52 : ℝ) / 100) + 1 := by
    dsimp [R]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hpowle : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by
    calc
      _ ≤ (L x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L x := by rw [Real.rpow_one]
  have hN : (N x : ℝ) + 1 ≤ 5 * L x := by
    rw [N]
    push_cast
    nlinarith [hceil, hpowle]
  have hTN : T x * ((N x : ℝ) + 1) ≤ 5 * (L x) ^ (2 : ℕ) := by
    calc
      _ ≤ L x * ((N x : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hTle (by positivity)
      _ ≤ L x * (5 * L x) :=
        mul_le_mul_of_nonneg_left hN hLpos.le
      _ = 5 * (L x) ^ (2 : ℕ) := by ring
  have hnum : (M : ℝ) * F.C₀ * T x * ((N x : ℝ) + 1) ≤
      (5 * (M : ℝ) * F.C₀) * (L x) ^ (2 : ℕ) := by
    calc
      _ = ((M : ℝ) * F.C₀) * (T x * ((N x : ℝ) + 1)) := by ring
      _ ≤ ((M : ℝ) * F.C₀) * (5 * (L x) ^ 2) :=
        mul_le_mul_of_nonneg_left hTN (mul_nonneg (Nat.cast_nonneg _) F.C₀_pos.le)
      _ = _ := by ring
  refine ⟨hL, hTnonneg, hTle, hN, hsmallBase, ?_⟩
  calc
    _ ≤ ((5 * (M : ℝ) * F.C₀) * (L x) ^ (2 : ℕ)) / Real.exp ((L x) ^ F.c) :=
      div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ = (5 * (M : ℝ) * F.C₀) * ((L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c))) := by
      rw [div_eq_mul_inv, Real.exp_neg]
      ring_nf
    _ ≤ 1 / 2 := le_of_lt hsmall
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
def labelSplitEquiv (P: PrimeGroups) (M: ℕ) :
    P.Labels M ≃ SmallLabels P M × BigLabels P M := by
  classical
  let splitInv : SmallLabels P M × BigLabels P M → P.Labels M := fun z g =>
    if h : P.big g = false then z.1 ⟨g, h⟩ else
      z.2 ⟨g, by
        cases hb : P.big g with
        | false => exact (h hb).elim
        | true => exact rfl⟩
  refine
    { toFun := fun a => (fun g => a g.val, fun g => a g.val)
      invFun := splitInv
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    funext g
    funext i
    dsimp [splitInv]
    by_cases h : P.big g = false
    · simp [h]
    · cases hb : P.big g <;> simp_all
  · rintro ⟨s, b⟩
    apply Prod.ext
    · funext g
      funext i
      dsimp [splitInv]
      simp [g.property]
    · funext g
      funext i
      dsimp [splitInv]
      simp [g.property]
theorem smallPhysical_split (P: PrimeGroups) (M: ℕ) (y: P.SmallResidues)
    (s : SmallLabels P M) (b : BigLabels P M) :
    P.smallPhysical y ((labelSplitEquiv P M).symm (s, b)) ↔
      ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) := by
  classical
  change (∀ g : P.SmallGroup,
      Function.Injective (fun i => (labelSplitEquiv P M).symm (s, b) g.val i) ∧
        ∀ i, y g ((labelSplitEquiv P M).symm (s, b) g.val i) = 0) ↔ _
  have hfun (g : P.SmallGroup) :
      (fun i => (labelSplitEquiv P M).symm (s, b) g.val i) = s g := by
    funext i
    simp [labelSplitEquiv, g.property]
  change (∀ g : P.SmallGroup,
      smallLocalGood g (y g)
        (fun i => (labelSplitEquiv P M).symm (s, b) g.val i)) ↔
    ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g)
  constructor <;> intro h g <;> simpa [hfun g] using h g
def bigLabelWeight (F: FixedData) (P: PrimeGroups) (n M: ℕ)
    (a : BigLabels P M) : ℝ :=
  ∏ g : P.BigGroup, ∏ j : Fin M, tiltedMu F P n g.val (a g j)
theorem full_label_sum_factor (F: FixedData) (P: PrimeGroups) (n M: ℕ)
    (y : P.SmallResidues) :
    (∑ a : P.Labels M,
      if P.smallPhysical y a then
        bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) =
      (∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) *
      ∑ b : BigLabels P M, bigLabelWeight F P n M b := by
  classical
  let E := labelSplitEquiv P M
  have hphys (a : P.Labels M) :
      P.smallPhysical y a ↔
        ∀ g : P.SmallGroup, smallLocalGood g (y g) ((E a).1 g) := by
    have hs := smallPhysical_split P M y (E a).1 (E a).2
    rw [E.symm_apply_apply a] at hs
    exact hs
  calc
    _ = ∑ z : SmallLabels P M × BigLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (z.1 g) then
          bigLabelWeight F P n M z.2 else 0 := by
      exact Fintype.sum_equiv E
        (fun a => if P.smallPhysical y a then bigLabelWeight F P n M (E a).2 else 0)
        (fun z => if ∀ g : P.SmallGroup, smallLocalGood g (y g) (z.1 g) then
          bigLabelWeight F P n M z.2 else 0)
        (by intro a; simp [hphys a])
    _ = ∑ s : SmallLabels P M, ∑ b : BigLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then
          bigLabelWeight F P n M b else 0 := by
      exact Fintype.sum_prod_type'
        (fun (s : SmallLabels P M) b => if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then
          bigLabelWeight F P n M b else 0)
    _ = (∑ s : SmallLabels P M,
          if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) *
        ∑ b : BigLabels P M, bigLabelWeight F P n M b := by
      calc
        _ = ∑ s : SmallLabels P M,
            if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then
              ∑ b : BigLabels P M, bigLabelWeight F P n M b else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) <;> simp [hs]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) <;> simp [hs]
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem fintype_sum_const_mul {α: Type*} [Fintype α] (c: ℝ) (f: α → ℝ) :
    (∑ x, c * f x) = c * ∑ x, f x := by
  classical
  exact (Finset.mul_sum (s := Finset.univ) f c).symm
theorem initial_boundary_mass_factorization (F: FixedData) (P: PrimeGroups)
    (J m n : ℕ) (A : Model F P J m)
    (hV : ∀ g, 0 < P.V g)
    (hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F n p.val) :
    Erdos821.S2Core.initialMemoryBoundaryMass A n =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        ((∑ y : P.SmallResidues, ∑ s : SmallLabels P (J + F.ell),
            if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) *
          ∑ b : BigLabels P (J + F.ell), bigLabelWeight F P n (J + F.ell) b) := by
  classical
  let M := J + F.ell
  let C : ℝ := (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    ∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℕ) : ℤ)
  have hCardNat : 0 < Fintype.card P.SmallResidues := by
    exact Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩
  have hCard : 0 < (Fintype.card P.SmallResidues : ℝ) := by exact_mod_cast hCardNat
  have hsmallProd : 0 < ∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℕ) : ℤ) := by
    apply Finset.prod_pos
    intro g _
    exact zpow_pos (hV g.val) _
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (inv_pos.mpr hCard) hsmallProd
  have htilt (g : P.BigGroup) (p : P.Prime g.val) :
      0 < tiltedMu F P n g.val p := by
    unfold tiltedMu
    have hp : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    exact inv_pos.mpr (mul_pos (mul_pos (hV g.val) hp) (hbase g p))
  have hweight (b : BigLabels P M) : 0 ≤ bigLabelWeight F P n M b := by
    apply Finset.prod_nonneg
    intro g _
    apply Finset.prod_nonneg
    intro j _
    exact (htilt g (b g j)).le
  have hterm (y : P.SmallResidues) (a : P.Labels M) :
      |P.memoryMass F J n (y, a, fun _ => 0)| =
        if P.smallPhysical y a then
          C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
    rw [Erdos821.S2Core.memoryMass_empty]
    by_cases hs : P.smallPhysical y a
    · rw [ite_eq_left hs]
      have hcoeff :
          (Fintype.card P.SmallResidues : ℝ)⁻¹ *
              (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) = C := by
        rfl
      have hbig :
          (∏ g : P.BigGroup, ∏ j : Fin (J + F.ell),
            tiltedMu F P n g.val (a g.val j)) =
              bigLabelWeight F P n M ((labelSplitEquiv P M a).2) := by
        rfl
      calc
        _ = |C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2)| := by
          rw [hcoeff, hbig]
        _ = _ := by
          rw [abs_of_nonneg (mul_nonneg hC.le (hweight _)), ite_eq_left hs]
    · simp [hs]
  unfold Erdos821.S2Core.initialMemoryBoundaryMass
  simp_rw [hterm]
  change
    (∑ y : P.SmallResidues, ∑ a : P.Labels M,
      if P.smallPhysical y a then
        C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) = _
  calc
    _ = ∑ y : P.SmallResidues, ∑ a : P.Labels M,
        C * (if P.smallPhysical y a then
          bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      by_cases hs : P.smallPhysical y a <;> simp [hs]
    _ = C * ∑ y : P.SmallResidues, ∑ a : P.Labels M,
        if P.smallPhysical y a then
          bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
      calc
        _ = ∑ y : P.SmallResidues, C * ∑ a : P.Labels M,
            if P.smallPhysical y a then
              bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          exact fintype_sum_const_mul C (fun a =>
            if P.smallPhysical y a then
              bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0)
        _ = _ := fintype_sum_const_mul C (fun y =>
          ∑ a : P.Labels M,
            if P.smallPhysical y a then
              bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0)
    _ = C * ((∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
          if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) *
        ∑ b : BigLabels P M, bigLabelWeight F P n M b) := by
      congr 1
      calc
        _ = ∑ y : P.SmallResidues,
            (∑ s : SmallLabels P M,
              if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) *
              ∑ b : BigLabels P M, bigLabelWeight F P n M b := by
          apply Finset.sum_congr rfl
          intro y _
          exact full_label_sum_factor F P n M y
        _ = _ := by rw [Finset.sum_mul]
    _ = _ := by
      simp [C, M]
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem small_boundary_factor_le_one (P: PrimeGroups) (M: ℕ)
    (hV : ∀ g, 0 < P.V g) :
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ))) *
      (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let localFactor (g : P.SmallGroup) : ℝ :=
    (Fintype.card (SmallLocalResidues P g) : ℝ)⁻¹ *
      (P.V g.val) ^ (-(M : ℤ)) *
      (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
        if smallLocalGood g y a then (1 : ℝ) else 0)
  have hcard : (Fintype.card P.SmallResidues : ℝ) =
      ∏ g : P.SmallGroup, (Fintype.card (SmallLocalResidues P g) : ℝ) := by
    simp [PrimeGroups.SmallResidues, SmallLocalResidues, Fintype.card_pi]
  have hcardInv : (Fintype.card P.SmallResidues : ℝ)⁻¹ =
      ∏ g : P.SmallGroup, (Fintype.card (SmallLocalResidues P g) : ℝ)⁻¹ := by
    rw [hcard]
    simp [Finset.prod_inv_distrib]
  have hsum := small_choice_sum_eq_prod P M
  have hfactor :
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ))) *
        (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
          if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) =
        ∏ g : P.SmallGroup, localFactor g := by
    rw [hsum, hcardInv]
    dsimp [localFactor]
    symm
    calc
      _ =
          (∏ g : P.SmallGroup,
            (Fintype.card (SmallLocalResidues P g) : ℝ)⁻¹ *
              (P.V g.val) ^ (-(M : ℤ))) *
            (∏ g : P.SmallGroup,
              ∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
                if smallLocalGood g y a then (1 : ℝ) else 0) := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by rw [Finset.prod_mul_distrib]
  have hlocal_le (g : P.SmallGroup) : localFactor g ≤ 1 := by
    dsimp [localFactor]
    change (Fintype.card ((p : P.Prime g.val) → ZMod p.val) : ℝ)⁻¹ *
        (P.V g.val) ^ (-(M : ℤ)) *
        (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
          if smallLocalGood g y a then (1 : ℝ) else 0) ≤ 1
    have hsumEq :
        (∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
          if smallLocalGood g y a then (1 : ℝ) else 0) =
        (∑ a : Fin M → P.Prime g.val, ∑ y : (p : P.Prime g.val) → ZMod p.val,
          if Function.Injective a ∧ (∀ i, y (a i) = 0) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : Function.Injective a ∧ (∀ i, y (a i) = 0)
      · simp [smallLocalGood, h]
      · simp [smallLocalGood, h]
    rw [hsumEq]
    exact local_small_group_mass_le_one P g.val M (hV g.val)
  have hlocal_nonneg (g : P.SmallGroup) : 0 ≤ localFactor g := by
    dsimp [localFactor]
    apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact zpow_nonneg (hV g.val).le _
    · apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro y _
      split_ifs <;> positivity
  rw [hfactor]
  calc
    ∏ g : P.SmallGroup, localFactor g ≤ ∏ _g : P.SmallGroup, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro g _
        exact hlocal_nonneg g
      · intro g _
        exact hlocal_le g
    _ = 1 := by simp
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem eta_unit_bounds (F: FixedData) (n: ℕ) (i: Fin (n + 1)) :
    0 ≤ eta F n i ∧ eta F n i ≤ 1 := by
  have hs : Real.sqrt F.q ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · simpa using F.q_lt.le
  have hv0 : 0 ≤ visitQ F.q n i := by
    unfold visitQ
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_of_lt F.q_pos
  have hv1 : visitQ F.q n i ≤ 1 := by
    unfold visitQ
    split_ifs
    · exact hs
    · exact le_of_lt F.q_lt
  unfold eta
  constructor <;> linarith
theorem baseline_prime_floor_of_admissible (F: FixedData) (P: PrimeGroups) (x: ℝ)
    (hP : P.Admissible F x) :
    ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - ((N x : ℝ) + 1) / Real.exp ((L x) ^ F.c) ≤
        baselinePrime F (N x) p.val := by
  intro g p
  let epsilon : ℝ := ((N x : ℝ) + 1) / Real.exp ((L x) ^ F.c)
  have hsum_nonneg : 0 ≤ ∑ i : Fin (N x + 1), eta F (N x) i := by
    apply Finset.sum_nonneg
    intro i _
    exact (eta_unit_bounds F (N x) i).1
  have hsum_le : ∑ i : Fin (N x + 1), eta F (N x) i ≤ (N x : ℝ) + 1 := by
    calc
      _ ≤ ∑ i : Fin (N x + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (eta_unit_bounds F (N x) i).2
      _ = (N x : ℝ) + 1 := by simp
  have hpInfo : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) ∧
      (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
    simpa [g.property] using hP.2.2.2.2.2 g.val p.val p.property
  have hpPos : 0 < (p.val : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hpInfo.1
  have hinv : (p.val : ℝ)⁻¹ ≤ (Real.exp ((L x) ^ F.c))⁻¹ :=
    (inv_le_inv₀ hpPos (Real.exp_pos _)).mpr hpInfo.1
  have hmass :
      (p.val : ℝ)⁻¹ * ∑ i : Fin (N x + 1), eta F (N x) i ≤ epsilon := by
    calc
      _ ≤ (Real.exp ((L x) ^ F.c))⁻¹ *
          ∑ i : Fin (N x + 1), eta F (N x) i :=
        mul_le_mul_of_nonneg_right hinv hsum_nonneg
      _ ≤ (Real.exp ((L x) ^ F.c))⁻¹ * ((N x : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = epsilon := by
        dsimp [epsilon]
        ring
  unfold baselinePrime
  dsimp [epsilon] at hmass ⊢
  linarith
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem big_tilted_sum_le_inv (F: FixedData) (P: PrimeGroups) (n: ℕ)
    (g : P.BigGroup) (e : ℝ) (hV : 0 < P.V g.val) (he : e < 1)
    (hfloor : ∀ p : P.Prime g.val, 1 - e ≤ baselinePrime F n p.val) :
    (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ (1 - e)⁻¹ := by
  classical
  have hden : 0 < 1 - e := by linarith
  have hVeq : (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) = P.V g.val := by
    change (∑ p : P.primes g.val, (p : ℝ)⁻¹) =
      ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
    exact Finset.sum_coe_sort (P.primes g.val) (fun p : ℕ => (p : ℝ)⁻¹)
  have hmuSum : (∑ p : P.Prime g.val, P.mu g.val p) = 1 := by
    calc
      _ = ∑ p : P.Prime g.val, (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [PrimeGroups.mu]
        ring
      _ = (P.V g.val)⁻¹ * ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
      _ = 1 := by rw [hVeq, inv_mul_cancel₀ hV.ne']
  have hterm (p : P.Prime g.val) :
      tiltedMu F P n g.val p ≤ P.mu g.val p * (1 - e)⁻¹ := by
    have hp : (p.val : ℝ) ≠ 0 := by
      exact_mod_cast (P.prime g.val p.val p.property).ne_zero
    have hpPos : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    have hbasePos : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by linarith) (hfloor p)
    have hratio : (baselinePrime F n p.val)⁻¹ ≤ (1 - e)⁻¹ :=
      (inv_le_inv₀ hbasePos hden).mpr (hfloor p)
    have htilt : tiltedMu F P n g.val p =
        P.mu g.val p * (baselinePrime F n p.val)⁻¹ := by
      unfold tiltedMu PrimeGroups.mu
      field_simp [hV.ne', hp, hbasePos.ne']
    rw [htilt]
    have hmuNonneg : 0 ≤ P.mu g.val p := by
      unfold PrimeGroups.mu
      positivity
    exact mul_le_mul_of_nonneg_left hratio hmuNonneg
  calc
    _ ≤ ∑ p : P.Prime g.val, P.mu g.val p * (1 - e)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = 1 * (1 - e)⁻¹ := by rw [← Finset.sum_mul, hmuSum]
    _ = (1 - e)⁻¹ := by ring
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem big_boundary_factor_le_two (F: FixedData) (P: PrimeGroups) (n M: ℕ)
    (e : ℝ) (hehalf : e ≤ 1 / 2)
    (hbudget : (M : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (hV : ∀ g, 0 < P.V g)
    (hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F n p.val) :
    (∑ b : BigLabels P M, bigLabelWeight F P n M b) ≤ 2 := by
  classical
  let S : P.BigGroup → ℝ := fun g => ∑ p : P.Prime g.val, tiltedMu F P n g.val p
  have htermPos (g : P.BigGroup) (p : P.Prime g.val) :
      0 < tiltedMu F P n g.val p := by
    have hp : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    have hbase : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by linarith [hehalf]) (hfloor g p)
    unfold tiltedMu
    exact inv_pos.mpr (mul_pos (mul_pos (hV g.val) hp) hbase)
  have hS (g : P.BigGroup) : 0 ≤ S g ∧ S g ≤ (1 - e)⁻¹ := by
    constructor
    · dsimp [S]
      apply Finset.sum_nonneg
      intro p hp
      exact (htermPos g p).le
    · exact big_tilted_sum_le_inv F P n g e (hV g.val)
        (by linarith [hehalf]) (hfloor g)
  change (∑ b : BigLabels P M,
    ∏ g : P.BigGroup, ∏ j : Fin M, tiltedMu F P n g.val (b g j)) ≤ 2
  rw [big_label_sum_eq_prod F P n M]
  exact big_label_product_le_two P M e hehalf hbudget S hS
theorem initial_boundary_mass_le_two_of_budget
    (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (e : ℝ) (hehalf : e ≤ 1 / 2)
    (hbudget : (J + F.ell : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (hV : ∀ g, 0 < P.V g)
    (hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F n p.val) :
    Erdos821.S2Core.initialMemoryBoundaryMass A n ≤ 2 := by
  classical
  let M : ℕ := J + F.ell
  let smallTerm : ℝ :=
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ))) *
      (∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0)
  let bigTerm : ℝ := ∑ b : BigLabels P M, bigLabelWeight F P n M b
  have hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F n p.val := by
    intro g p
    exact lt_of_lt_of_le (by linarith [hehalf]) (hfloor g p)
  have hfactor : Erdos821.S2Core.initialMemoryBoundaryMass A n = smallTerm * bigTerm := by
    rw [initial_boundary_mass_factorization F P J m n A hV hbase]
    dsimp [smallTerm, bigTerm, M]
    ring
  have hsmall_le : smallTerm ≤ 1 := by
    simpa [smallTerm, M] using small_boundary_factor_le_one P (J + F.ell) hV
  have hbudget' : (J + F.ell : ℕ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2 := by
    simpa [Nat.cast_add] using hbudget
  have hbig_le : bigTerm ≤ 2 := by
    simpa [bigTerm, M] using big_boundary_factor_le_two F P n (J + F.ell)
      e hehalf hbudget' hV hfloor
  have htermPos (g : P.BigGroup) (p : P.Prime g.val) :
      0 < tiltedMu F P n g.val p := by
    have hp : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    have hbaseP : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by linarith [hehalf]) (hfloor g p)
    unfold tiltedMu
    exact inv_pos.mpr (mul_pos (mul_pos (hV g.val) hp) hbaseP)
  have hcardSmall : 0 < (Fintype.card P.SmallResidues : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩)
  have hsmallProduct :
      0 ≤ ∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ)) := by
    apply Finset.prod_nonneg
    intro g hg
    exact zpow_nonneg (hV g.val).le _
  have hsmallSum :
      0 ≤ ∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro y hy
    apply Finset.sum_nonneg
    intro s hs
    split_ifs <;> positivity
  have hsmall0 : 0 ≤ smallTerm := by
    dsimp [smallTerm]
    exact mul_nonneg (mul_nonneg (by positivity) hsmallProduct) hsmallSum
  have hweight0 (b : BigLabels P M) : 0 ≤ bigLabelWeight F P n M b := by
    unfold bigLabelWeight
    apply Finset.prod_nonneg
    intro g hg
    apply Finset.prod_nonneg
    intro j hj
    exact (htermPos g (b g j)).le
  have hbig0 : 0 ≤ bigTerm := by
    dsimp [bigTerm]
    apply Finset.sum_nonneg
    intro b hb
    exact hweight0 b
  calc
    Erdos821.S2Core.initialMemoryBoundaryMass A n = smallTerm * bigTerm := hfactor
    _ ≤ 1 * bigTerm := mul_le_mul_of_nonneg_right hsmall_le hbig0
    _ ≤ 1 * 2 := mul_le_mul_of_nonneg_left hbig_le (by norm_num)
    _ = 2 := by norm_num
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.S2Empty
open Erdos821.Blueprint.Graph
theorem EmptyBoundaryMassTask_proof: Erdos821.S2Core.EmptyBoundaryMassTask := by
  intro F J
  let M : ℕ := J + F.ell
  have hEvent := eventually_big_deficit_budget F M
  rcases Filter.eventually_atTop.1 hEvent with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx P hP m A
  let e : ℝ := ((N x : ℝ) + 1) / Real.exp ((L x) ^ F.c)
  rcases hx₀ x hx with ⟨hL, hT, hTle, hN, hdecay, hbudgetRaw⟩
  have hePos : 0 < e := by
    dsimp [e]
    exact div_pos (by positivity) (Real.exp_pos _)
  have he0 : 0 ≤ e := hePos.le
  have hLsq : 5 * L x ≤ 5 * (L x) ^ (2 : ℕ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL)
      (show 0 ≤ 5 * L x by positivity)]
  have hehalf : e ≤ 1 / 2 := by
    dsimp [e]
    calc
      _ ≤ 5 * L x / Real.exp ((L x) ^ F.c) :=
        div_le_div_of_nonneg_right hN (Real.exp_pos _).le
      _ ≤ 5 * (L x) ^ (2 : ℕ) / Real.exp ((L x) ^ F.c) :=
        div_le_div_of_nonneg_right hLsq (Real.exp_pos _).le
      _ = 5 * (L x) ^ (2 : ℕ) * Real.exp (-((L x) ^ F.c)) := by
        rw [div_eq_mul_inv, Real.exp_neg]
      _ ≤ 1 / 2 := le_of_lt hdecay
  have hV : ∀ g, 0 < P.V g := by
    intro g
    exact lt_of_lt_of_le F.vMin_pos (hP.2.2.2.2.1 g).1
  have hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F (N x) p.val := by
    intro g p
    have h := baseline_prime_floor_of_admissible F P x hP g p
    simpa [e] using h
  have hcardBig : Fintype.card P.BigGroup = P.bigGroups.card := by
    unfold PrimeGroups.BigGroup PrimeGroups.bigGroups
    exact Fintype.card_of_subtype
      (Finset.univ.filter (fun g : P.Group => P.big g = true))
      (by intro g; simp)
  have hBigCard : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
    rw [hcardBig]
    exact hP.2.2.2.1
  have hbudget : (J + F.ell : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2 := by
    calc
      _ ≤ (J + F.ell : ℝ) * (F.C₀ * T x) * e := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hBigCard (by positivity)
        · exact he0
      _ = (J + F.ell : ℝ) * F.C₀ * T x *
          ((N x : ℝ) + 1) / Real.exp ((L x) ^ F.c) := by
        dsimp [e]
        ring
      _ ≤ 1 / 2 := by
        simpa [M, Nat.cast_add] using hbudgetRaw
  exact initial_boundary_mass_le_two_of_budget F P J m (N x) A e
    hehalf hbudget hV hfloor
end Erdos821.S2Empty
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3High
variable {β: Type*} [Fintype β]
def pathSumR (n: ℕ) (G: Fin (n + 1) → β → β → ℝ) (E: Fin n → β → β → ℝ)
    (u v : β → ℝ) : ℝ :=
  ∑ b : Fin (n + 1) → β, ∑ a : Fin (n + 1) → β,
    u (b 0) * (∏ i, G i (b i) (a i)) * (∏ i : Fin n, E i (a i.castSucc) (b i.succ)) *
      v (a (Fin.last n))
def applyR (K: β → β → ℝ) (h: β → ℝ): β → ℝ := fun s => ∑ t, K s t * h t
def tailR: (n: ℕ) → (Fin (n + 1) → β → β → ℝ) → (Fin n → β → β → ℝ) → (β → ℝ) → β → ℝ
  | 0, _, _, v => v
  | n + 1, G, E, v =>
      applyR (E 0) (applyR (G (Fin.succ 0)) (tailR n (fun i => G i.succ) (fun i => E i.succ) v))
theorem sum_fin_consR {M: Type*} [AddCommMonoid M] (n: ℕ) (f: (Fin (n + 1) → β) → M) :
    ∑ b : Fin (n + 1) → β, f b = ∑ b0 : β, ∑ b' : Fin n → β, f (Fin.cons b0 b') := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl
theorem pathSumR_eq: ∀ (n: ℕ) (G: Fin (n + 1) → β → β → ℝ) (E: Fin n → β → β → ℝ)
    (u v : β → ℝ), pathSumR n G E u v = ∑ s, ∑ t, u s * G 0 s t * tailR n G E v t := by
  intro n
  induction n with
  | zero =>
      intro G E u v
      unfold pathSumR
      rw [sum_fin_consR]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_unique]
      rw [sum_fin_consR]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_unique]
      simp [tailR, Fin.last, Finset.univ_eq_empty]
  | succ n ih =>
      intro G E u v
      unfold pathSumR
      rw [sum_fin_consR]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [sum_fin_consR (n := n + 1)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      have hih := ih (fun i => G i.succ) (fun i => E i.succ) (E 0 t) v
      simp only [pathSumR] at hih
      have hc : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ :=
        fun i => Fin.ext rfl
      have hrw : ∀ (b' a' : Fin (n + 1) → β),
          u ((Fin.cons s b' : Fin (n + 2) → β) 0) *
            (∏ i, G i ((Fin.cons s b' : Fin (n + 2) → β) i)
              ((Fin.cons t a' : Fin (n + 2) → β) i)) *
            (∏ i : Fin (n + 1), E i ((Fin.cons t a' : Fin (n + 2) → β) i.castSucc)
              ((Fin.cons s b' : Fin (n + 2) → β) i.succ)) *
            v ((Fin.cons t a' : Fin (n + 2) → β) (Fin.last (n + 1))) =
          u s * G 0 s t * (E 0 t (b' 0) * (∏ i, G i.succ (b' i) (a' i)) *
            (∏ i : Fin n, E i.succ (a' i.castSucc) (b' i.succ)) * v (a' (Fin.last n))) := by
        intro b' a'
        rw [Fin.prod_univ_succ (n := n), Fin.prod_univ_succ (n := n + 1)]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, hc]
        rw [← Fin.succ_last, Fin.cons_succ]
        ring
      simp_rw [hrw, ← Finset.mul_sum]
      rw [hih]
      congr 1
      simp only [tailR, applyR, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      apply Finset.sum_congr rfl
      intro t' _
      ring
theorem tailR_bound (w: β → ℝ) :
    ∀ (n : ℕ) (G : Fin (n + 1) → β → β → ℝ) (E : Fin n → β → β → ℝ)
      (cG : Fin (n + 1) → ℝ) (cE : Fin n → ℝ),
      (∀ i s t, 0 ≤ G i s t) → (∀ i s t, 0 ≤ E i s t) →
      (∀ i, 0 ≤ cG i) → (∀ i, 0 ≤ cE i) →
      (∀ i s, ∑ t, G i s t * w t ≤ cG i * w s) →
      (∀ i s, ∑ t, E i s t * w t ≤ cE i * w s) →
      ∀ v : β → ℝ, (∀ t, 0 ≤ v t) → (∀ t, v t ≤ w t) →
      ∀ t, 0 ≤ tailR n G E v t ∧
        tailR n G E v t ≤ (∏ i : Fin n, cG i.succ) * (∏ i, cE i) * w t := by
  intro n
  induction n with
  | zero =>
      intro G E cG cE _ _ _ _ _ _ v hv0 hvw t
      simpa [tailR, Finset.univ_eq_empty] using And.intro (hv0 t) (hvw t)
  | succ n ih =>
      intro G E cG cE hG hE hcG hcE hGr hEr v hv0 hvw
      have IH := ih (fun i => G i.succ) (fun i => E i.succ) (fun i => cG i.succ)
        (fun i => cE i.succ) (fun i => hG i.succ) (fun i => hE i.succ)
        (fun i => hcG i.succ) (fun i => hcE i.succ) (fun i => hGr i.succ)
        (fun i => hEr i.succ) v hv0 hvw
      set T := tailR n (fun i => G i.succ) (fun i => E i.succ) v with hT
      set K : ℝ := (∏ i : Fin n, cG i.succ.succ) * (∏ i : Fin n, cE i.succ) with hK
      have hK0 : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun i _ => hcG _)
        (Finset.prod_nonneg fun i _ => hcE _)
      have hinner : ∀ t', 0 ≤ applyR (G (Fin.succ 0)) T t' ∧
          applyR (G (Fin.succ 0)) T t' ≤ K * cG (Fin.succ 0) * w t' := by
        intro t'
        constructor
        · exact Finset.sum_nonneg fun t'' _ => mul_nonneg (hG _ _ _) (IH t'').1
        · calc applyR (G (Fin.succ 0)) T t' = ∑ t'', G (Fin.succ 0) t' t'' * T t'' := rfl
            _ ≤ ∑ t'', G (Fin.succ 0) t' t'' * (K * w t'') :=
                Finset.sum_le_sum fun t'' _ => mul_le_mul_of_nonneg_left (IH t'').2 (hG _ _ _)
            _ = K * ∑ t'', G (Fin.succ 0) t' t'' * w t'' := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ K * (cG (Fin.succ 0) * w t') := mul_le_mul_of_nonneg_left (hGr _ t') hK0
            _ = K * cG (Fin.succ 0) * w t' := by ring
      intro t
      have hprod : (∏ i : Fin (n + 1), cG i.succ) * (∏ i, cE i) =
          K * cG (Fin.succ 0) * cE 0 := by
        rw [Fin.prod_univ_succ (f := fun i : Fin (n + 1) => cG i.succ),
          Fin.prod_univ_succ (f := cE)]
        simp only [hK]
        ring
      have hKc : 0 ≤ K * cG (Fin.succ 0) := mul_nonneg hK0 (hcG _)
      constructor
      · exact Finset.sum_nonneg fun t' _ => mul_nonneg (hE _ _ _) (hinner t').1
      · change ∑ t', E 0 t t' * applyR (G (Fin.succ 0)) T t' ≤ _
        rw [hprod]
        calc ∑ t', E 0 t t' * applyR (G (Fin.succ 0)) T t'
            ≤ ∑ t', E 0 t t' * (K * cG (Fin.succ 0) * w t') :=
              Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left (hinner t').2 (hE _ _ _)
          _ = K * cG (Fin.succ 0) * ∑ t', E 0 t t' * w t' := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ K * cG (Fin.succ 0) * (cE 0 * w t) := mul_le_mul_of_nonneg_left (hEr 0 t) hKc
          _ = K * cG (Fin.succ 0) * cE 0 * w t := by ring
theorem pathSumR_le (w: β → ℝ) (n: ℕ)
    (G : Fin (n + 1) → β → β → ℝ) (E : Fin n → β → β → ℝ)
    (cG : Fin (n + 1) → ℝ) (cE : Fin n → ℝ)
    (hG : ∀ i s t, 0 ≤ G i s t) (hE : ∀ i s t, 0 ≤ E i s t)
    (hcG : ∀ i, 0 ≤ cG i) (hcE : ∀ i, 0 ≤ cE i)
    (hGr : ∀ i s, ∑ t, G i s t * w t ≤ cG i * w s)
    (hEr : ∀ i s, ∑ t, E i s t * w t ≤ cE i * w s)
    (u v : β → ℝ) (hu : ∀ s, 0 ≤ u s) (hv0 : ∀ t, 0 ≤ v t) (hvw : ∀ t, v t ≤ w t) :
    pathSumR n G E u v ≤ (∏ i, cG i) * (∏ i, cE i) * ∑ s, u s * w s := by
  rw [pathSumR_eq]
  have hT := tailR_bound w n G E cG cE hG hE hcG hcE hGr hEr v hv0 hvw
  set K : ℝ := (∏ i : Fin n, cG i.succ) * (∏ i, cE i) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Finset.prod_nonneg fun i _ => hcG _)
    (Finset.prod_nonneg fun i _ => hcE _)
  have hprod : (∏ i, cG i) * (∏ i, cE i) = cG 0 * K := by
    rw [Fin.prod_univ_succ (f := cG)]
    simp only [hK]
    ring
  rw [hprod, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  calc ∑ t, u s * G 0 s t * tailR n G E v t
      ≤ ∑ t, u s * G 0 s t * (K * w t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hT t).2
          (mul_nonneg (hu s) (hG _ _ _))
    _ = u s * K * ∑ t, G 0 s t * w t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ u s * K * (cG 0 * w s) := mul_le_mul_of_nonneg_left (hGr 0 s) (mul_nonneg (hu s) hK0)
    _ = cG 0 * K * (u s * w s) := by ring
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def ghostK (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (φ : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  if s.1 = t.1 ∧ s.2.1 = t.2.1 then
    ∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * φ s t c
      else 0
  else 0
def edgeK (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (φ : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ)
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
    if edgeChoiceValid A .all i s t c then
      ‖edgeChoiceCoefficient A n rho theta i s t c‖ * φ s t c else 0
def localFactorR (A: Model F P J m) (n: ℕ)
    (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ)
    (H : MemoryHistory A n) : ℝ :=
  Φ0 (H.before 0) * (∏ i, φG i (H.before i) (H.after i) (H.ghost i)) *
    ∏ i, φE i (H.after i.castSucc) (H.before i.succ) (H.edge i)
theorem norm_weight_eq {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n) (rho theta: ℝ) :
    ‖H.Weight rho theta‖ = |P.memoryMass F J n (H.before 0)| *
      (∏ i, |ghostChoiceWeight F n rho i (H.ghost i)|) *
      ∏ i, (edgeSymmetryFactor P (J + F.ell) *
        ‖edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ)
          (H.edge i)‖) := by
  simp only [S2Core.MemoryHistory.Weight, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))]
theorem abs_choice_sum (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ)
    (bf af : Fin (n + 1) → P.MemoryState (J + F.ell)) :
    ∑ c1 : (i : Fin (n + 1)) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          ‖(⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta‖ *
            localFactorR A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
      (if ∀ g, (bf 0).2.2 g = 0 then |P.memoryMass F J n (bf 0)| * Φ0 (bf 0) else 0) *
        (∏ i, ghostK F J n rho i (φG i) (bf i) (af i)) *
        (∏ i : Fin n, edgeK A n rho theta i (φE i) (af i.castSucc) (bf i.succ)) *
        (if ∀ g, (af (Fin.last n)).2.2 g = 0 then (1 : ℝ) else 0) := by
  set X0 : ℝ := if ∀ g, (bf 0).2.2 g = 0 then |P.memoryMass F J n (bf 0)| * Φ0 (bf 0) else 0
    with hX0
  set Y0 : ℝ := if ∀ g, (af (Fin.last n)).2.2 g = 0 then (1 : ℝ) else 0 with hY0
  let gT : (i : Fin (n + 1)) → GhostChoice (bf i) (af i) → ℝ := fun i c =>
    if (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧ ghostChoiceValid c then
      |ghostChoiceWeight F n rho i c| * φG i (bf i) (af i) c else 0
  let eT : (i : Fin n) → EdgeChoice A (af i.castSucc) → ℝ := fun i c =>
    if edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c then
      edgeSymmetryFactor P (J + F.ell) *
        ‖edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) c‖ *
          φE i (af i.castSucc) (bf i.succ) c else 0
  have hpt : ∀ (c1 : (i : Fin (n + 1)) → GhostChoice (bf i) (af i))
      (c2 : (i : Fin n) → EdgeChoice A (af i.castSucc)),
      (if (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid then
          ‖(⟨bf, af, c1, c2⟩ : MemoryHistory A n).Weight rho theta‖ *
            localFactorR A n Φ0 φG φE ⟨bf, af, c1, c2⟩ else 0) =
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 := by
    intro c1 c2
    by_cases h0 : ∀ g, (bf 0).2.2 g = 0
    · by_cases hn : ∀ g, (af (Fin.last n)).2.2 g = 0
      · by_cases hg : ∀ i, (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1 ∧
            ghostChoiceValid (c1 i)
        · by_cases he : ∀ i, edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) (c2 i)
          · have hV : (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := ⟨h0, hn, hg, he⟩
            rw [ite_eq_left hV, hX0, hY0, ite_eq_left h0, ite_eq_left hn]
            have hgT : ∀ i, gT i (c1 i) =
                |ghostChoiceWeight F n rho i (c1 i)| * φG i (bf i) (af i) (c1 i) :=
              fun i => ite_eq_left (hg i)
            have heT : ∀ i, eT i (c2 i) = edgeSymmetryFactor P (J + F.ell) *
                ‖edgeChoiceCoefficient A n rho theta i (af i.castSucc) (bf i.succ) (c2 i)‖ *
                  φE i (af i.castSucc) (bf i.succ) (c2 i) :=
              fun i => ite_eq_left (he i)
            rw [norm_weight_eq]
            simp only [hgT, heT, localFactorR, Finset.prod_mul_distrib]
            ring
          · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => he hV.2.2.2
            obtain ⟨i, hi⟩ := not_forall.mp he
            rw [ite_eq_right hV, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
            ring
        · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => hg hV.2.2.1
          obtain ⟨i, hi⟩ := not_forall.mp hg
          rw [ite_eq_right hV, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
          ring
      · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => hn hV.2.1
        rw [ite_eq_right hV, hY0, ite_eq_right hn]
        ring
    · have hV : ¬ (⟨bf, af, c1, c2⟩ : MemoryHistory A n).Valid := fun hV => h0 hV.1
      rw [ite_eq_right hV, hX0, ite_eq_right h0]
      ring
  have hG : ∀ i, ∑ c, gT i c = ghostK F J n rho i (φG i) (bf i) (af i) := by
    intro i
    unfold ghostK
    by_cases hag : (bf i).1 = (af i).1 ∧ (bf i).2.1 = (af i).2.1
    · rw [ite_eq_left hag]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ghostChoiceValid c
      · rw [ite_eq_left hc]
        exact ite_eq_left ⟨hag.1, hag.2, hc⟩
      · rw [ite_eq_right hc]
        exact ite_eq_right (fun h => hc h.2.2)
    · rw [ite_eq_right hag]
      apply Finset.sum_eq_zero
      intro c _
      exact ite_eq_right (fun h => hag ⟨h.1, h.2.1⟩)
  have hE : ∀ i, ∑ c, eT i c = edgeK A n rho theta i (φE i) (af i.castSucc) (bf i.succ) := by
    intro i
    unfold edgeK
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : edgeChoiceValid A .all i (af i.castSucc) (bf i.succ) c
    · rw [ite_eq_left hc]
      simp only [eT, ite_eq_left hc]
      ring
    · rw [ite_eq_right hc]
      simp only [eT, ite_eq_right hc, mul_zero]
  have hsplit : ∀ c1 : (i : Fin (n + 1)) → GhostChoice (bf i) (af i),
      ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        X0 * (∏ i, gT i (c1 i)) * (∏ i, eT i (c2 i)) * Y0 =
      (X0 * (∏ i, gT i (c1 i)) * Y0) * ∑ c2 : (i : Fin n) → EdgeChoice A (af i.castSucc),
        ∏ i, eT i (c2 i) := by
    intro c1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c2 _
    ring
  simp only [hpt, hsplit]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum gT,
    ← Fintype.prod_sum eT]
  simp only [hG, hE]
  ring
theorem tsum_truncR (A: Model F P J m) (n B: ℕ) (f: MemoryHistory A n → ℝ)
    (hf : ∀ H, ¬ H.Truncated B → f H = 0) :
    ∑' H, f H = ∑ d : BoundedHistoryData A n B, f (mkH d) := by
  have hs : Function.support f ⊆ {H : MemoryHistory A n | H.Truncated B} := by
    intro H hH
    by_contra h
    exact hH (hf H h)
  rw [← tsum_subtype_eq_of_support_subset hs, ← (truncEquiv A n B).tsum_eq, tsum_fintype]
  rfl
theorem history_sum_eq (A: Model F P J m) (n B: ℕ) (rho theta: ℝ)
    (Φ0 : P.MemoryState (J + F.ell) → ℝ)
    (φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ) :
    (∑ d : BoundedHistoryData A n B,
      (if (mkH d).Valid then ‖(mkH d).Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
        else 0)) =
      pathSumR n (fun i (s t : BoundedMemoryState P (J + F.ell) B) =>
          ghostK F J n rho i (φG i) s.val t.val)
        (fun i (s t : BoundedMemoryState P (J + F.ell) B) =>
          edgeK A n rho theta i (φE i) s.val t.val)
        (fun s => if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0)
        (fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0) := by
  unfold pathSumR
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  exact abs_choice_sum A n rho theta Φ0 φG φE (fun i => (b i).val) (fun i => (a i).val)
theorem ghostK_nonneg (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1))
    (φ : (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ)
    (hφ : ∀ s t c, 0 ≤ φ s t c) (s t : P.MemoryState (J + F.ell)) :
    0 ≤ ghostK F J n rho i φ s t := by
  unfold ghostK
  split_ifs
  · exact Finset.sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (hφ s t c)
      · exact le_rfl
  · exact le_rfl
theorem edgeK_nonneg (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (φ : (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ)
    (hφ : ∀ s t c, 0 ≤ φ s t c) (s t : P.MemoryState (J + F.ell)) :
    0 ≤ edgeK A n rho theta i φ s t := by
  unfold edgeK
  apply mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))
  exact Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (hφ s t c)
    · exact le_rfl
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3High
theorem relabel_sum_le {X Q: Type*} [DecidableEq X] (f: X → ℝ) (T S: Finset X)
    (Q' : Finset Q) (Φ : X → Q → X) (μ : Q → ℝ) (μ0 c : ℝ)
    (hfS : ∀ x ∈ S, 0 ≤ f x) (hfT : ∀ x ∈ T, 0 ≤ f x) (hμ0 : 0 ≤ μ0) (hc : 0 < c)
    (hmass : c ≤ ∑ p ∈ Q', μ p)
    (hmaps : ∀ x ∈ T, ∀ p ∈ Q', Φ x p ∈ S)
    (hinj : ∀ x1 ∈ T, ∀ p1 ∈ Q', ∀ x2 ∈ T, ∀ p2 ∈ Q',
      Φ x1 p1 = Φ x2 p2 → x1 = x2 ∧ p1 = p2)
    (hscale : ∀ x ∈ T, ∀ p ∈ Q', f x * μ p = f (Φ x p) * μ0) :
    ∑ x ∈ T, f x ≤ μ0 / c * ∑ x ∈ S, f x := by
  have hT0 : 0 ≤ ∑ x ∈ T, f x := Finset.sum_nonneg hfT
  have hinjOn : Set.InjOn (fun z : X × Q => Φ z.1 z.2) ↑(T ×ˢ Q') := by
    intro z1 hz1 z2 hz2 h
    rw [Finset.coe_product, Set.mem_prod] at hz1 hz2
    have := hinj z1.1 hz1.1 z1.2 hz1.2 z2.1 hz2.1 z2.2 hz2.2 h
    exact Prod.ext this.1 this.2
  have hsub : (T ×ˢ Q').image (fun z : X × Q => Φ z.1 z.2) ⊆ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product] at hz
    exact hmaps z.1 hz.1 z.2 hz.2
  have key : (∑ x ∈ T, f x) * c ≤ μ0 * ∑ x ∈ S, f x := by
    calc (∑ x ∈ T, f x) * c ≤ (∑ x ∈ T, f x) * ∑ p ∈ Q', μ p :=
          mul_le_mul_of_nonneg_left hmass hT0
      _ = ∑ z ∈ T ×ˢ Q', f z.1 * μ z.2 := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = ∑ z ∈ T ×ˢ Q', f (Φ z.1 z.2) * μ0 := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [Finset.mem_product] at hz
          exact hscale z.1 hz.1 z.2 hz.2
      _ = μ0 * ∑ y ∈ (T ×ˢ Q').image (fun z : X × Q => Φ z.1 z.2), f y := by
          rw [Finset.sum_image hinjOn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ μ0 * ∑ x ∈ S, f x := by
          apply mul_le_mul_of_nonneg_left _ hμ0
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hfS x hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups}
def relabelLabels {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M) (p: P.Prime g.val) :
    P.Labels M :=
  Function.update a g.val (Function.update (a g.val) h p)
def relabelState {M: ℕ} (g: P.BigGroup) (h: Fin M) (p: P.Prime g.val)
    (t : P.MemoryState M) : P.MemoryState M :=
  (t.1, relabelLabels t.2.1 g h p, t.2.2)
theorem relabelLabels_self {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M)
    (p : P.Prime g.val) : relabelLabels a g h p g.val h = p := by
  simp [relabelLabels]
theorem relabelLabels_ne_group {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M)
    (p : P.Prime g.val) (g' : P.Group) (hg : g' ≠ g.val) :
    relabelLabels a g h p g' = a g' := by
  simp [relabelLabels, Function.update_of_ne hg]
theorem relabelLabels_ne_slot {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M)
    (p : P.Prime g.val) (i : Fin M) (hi : i ≠ h) :
    relabelLabels a g h p g.val i = a g.val i := by
  simp [relabelLabels, Function.update_of_ne hi]
theorem relabelLabels_of_ne {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M)
    (p : P.Prime g.val) (g' : P.BigGroup) (i : Fin M) (hx : (g', i) ≠ (g, h)) :
    relabelLabels a g h p g'.val i = a g'.val i := by
  by_cases hg : g' = g
  · subst hg
    have hi : i ≠ h := fun hi => hx (by rw [hi])
    exact relabelLabels_ne_slot a g' h p i hi
  · have hg' : g'.val ≠ g.val := fun he => hg (Subtype.ext he)
    rw [relabelLabels_ne_group a g h p g'.val hg']
theorem relabelLabels_relabel {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M)
    (p q : P.Prime g.val) :
    relabelLabels (relabelLabels a g h q) g h p = relabelLabels a g h p := by
  funext g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · rw [relabelLabels_ne_slot _ g h p i hi, relabelLabels_ne_slot _ g h q i hi,
        relabelLabels_ne_slot _ g h p i hi]
  · rw [relabelLabels_ne_group _ g h p g' hg, relabelLabels_ne_group _ g h q g' hg,
      relabelLabels_ne_group _ g h p g' hg]
theorem relabelLabels_eq_self {M: ℕ} (a: P.Labels M) (g: P.BigGroup) (h: Fin M) :
    relabelLabels a g h (a g.val h) = a := by
  funext g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · rw [relabelLabels_ne_slot _ g h _ i hi]
  · rw [relabelLabels_ne_group _ g h _ g' hg]
theorem relabelState_relabel {M: ℕ} (g: P.BigGroup) (h: Fin M) (p q: P.Prime g.val)
    (t : P.MemoryState M) :
    relabelState g h p (relabelState g h q t) = relabelState g h p t := by
  simp only [relabelState, relabelLabels_relabel]
theorem relabelState_eq_self {M: ℕ} (g: P.BigGroup) (h: Fin M) (t: P.MemoryState M) :
    relabelState g h (t.2.1 g.val h) t = t := by
  simp only [relabelState, relabelLabels_eq_self]
theorem memoryWeight_relabelState {M: ℕ} (v: ℝ) (g: P.BigGroup) (h: Fin M)
    (p : P.Prime g.val) (t : P.MemoryState M) :
    P.memoryWeight v (relabelState g h p t) = P.memoryWeight v t := rfl
def relabelB {M B: ℕ} (g: P.BigGroup) (h: Fin M) (p: P.Prime g.val)
    (t : BoundedMemoryState P M B) : BoundedMemoryState P M B :=
  ⟨relabelState g h p t.val, t.property⟩
theorem permuteActive_relabel {M: ℕ} (τ: P.Permutations M) (g: P.BigGroup) (h: Fin M)
    (p : P.Prime g.val) (t : P.MemoryState M) :
    permuteActive τ (relabelState g (τ g.val h) p t) =
      relabelState g h p (permuteActive τ t) := by
  simp only [permuteActive, relabelState, Prod.mk.injEq, true_and, and_true]
  funext g' i
  show relabelLabels t.2.1 g (τ g.val h) p g' (τ g' i) = relabelLabels (P.act τ t.2.1) g h p g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · have hti : τ g.val i ≠ τ g.val h := fun he => hi ((τ g.val).injective he)
      rw [relabelLabels_ne_slot _ g _ p _ hti, relabelLabels_ne_slot _ g h p i hi]
      rfl
  · rw [relabelLabels_ne_group _ g _ p g' hg, relabelLabels_ne_group _ g h p g' hg]
    rfl
theorem prod_update_mul {ι: Type*} [Fintype ι] [DecidableEq ι] (f: ι → ℝ) (x: ι) (a: ℝ) :
    (∏ y, Function.update f x a y) * f x = (∏ y, f y) * a := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ x),
    Finset.prod_eq_mul_prod_sdiff_singleton x f (fun hx => (hx (Finset.mem_univ x)).elim)]
  ring
theorem tilted_prod_relabel (F: FixedData) (n: ℕ) {M: ℕ}
    (cond : P.BigGroup × Fin M → Prop) (a : P.Labels M) (g : P.BigGroup) (h : Fin M)
    (p : P.Prime g.val) (hc : ¬ cond (g, h)) :
    (∏ x : P.BigGroup × Fin M,
        if cond x then (1 : ℝ) else tiltedMu F P n x.1.val (relabelLabels a g h p x.1.val x.2)) *
      tiltedMu F P n g.val (a g.val h) =
    (∏ x : P.BigGroup × Fin M,
        if cond x then (1 : ℝ) else tiltedMu F P n x.1.val (a x.1.val x.2)) *
      tiltedMu F P n g.val p := by
  let f : P.BigGroup × Fin M → ℝ := fun x =>
    if cond x then (1 : ℝ) else tiltedMu F P n x.1.val (a x.1.val x.2)
  have hpt : (fun x : P.BigGroup × Fin M =>
      if cond x then (1 : ℝ) else tiltedMu F P n x.1.val (relabelLabels a g h p x.1.val x.2)) =
      Function.update f (g, h) (tiltedMu F P n g.val p) := by
    funext x
    by_cases hx : x = (g, h)
    · subst hx
      simp only [Function.update_self, ite_eq_right hc, relabelLabels_self]
    · rw [Function.update_of_ne hx]
      simp only [f]
      rcases x with ⟨g', i⟩
      rw [relabelLabels_of_ne a g h p g' i hx]
  have hf : f (g, h) = tiltedMu F P n g.val (a g.val h) := ite_eq_right hc
  rw [hpt, ← hf]
  exact prod_update_mul f (g, h) _
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
theorem eta_bounds (F: FixedData) (n: ℕ) (i: Fin (n + 1)) :
    0 ≤ eta F n i ∧ eta F n i ≤ 1 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt F.q := Real.sqrt_nonneg _
  have hsqrt_lt_one : Real.sqrt F.q < 1 := by
    have h := Real.sqrt_lt_sqrt F.q_pos.le F.q_lt
    simpa only [Real.sqrt_one] using h
  have hq_nonneg : 0 ≤ F.q := F.q_pos.le
  unfold eta visitQ
  split_ifs <;> constructor <;> nlinarith [F.q_lt]
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
theorem baselinePrime_eq_sum_div (F: FixedData) (n p: ℕ) :
    baselinePrime F n p = 1 - (∑ i : Fin (n + 1), eta F n i) / (p : ℝ) := by
  unfold baselinePrime
  congr 1
  ring
theorem baselinePrime_bounds_of_cutoff (F: FixedData) (P: PrimeGroups) (x: ℝ)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2)
    (g : P.BigGroup) (p : P.Prime g.val) :
    1 / 2 ≤ baselinePrime F n p.val ∧ baselinePrime F n p.val ≤ 1 := by
  rcases hP with ⟨_, _, _, _, hV, hPrime⟩
  have hpRange := hPrime g.val p.val p.property
  simp only [g.property, ite_true] at hpRange
  have hpstar : Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := hpRange.1
  have hpPos : 0 < (p.val : ℝ) := by
    exact_mod_cast (P.prime g.val p.val p.property).pos
  let e : ℝ := ∑ i : Fin (n + 1), eta F n i
  have he : 0 ≤ e := by
    dsimp [e]
    exact Finset.sum_nonneg (fun i _ => (eta_bounds F n i).1)
  have heLe : e ≤ (n + 1 : ℝ) := by
    dsimp [e]
    calc
      (∑ i : Fin (n + 1), eta F n i) ≤ ∑ i : Fin (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (eta_bounds F n i).2)
      _ = (n + 1 : ℝ) := by simp
  have hTwoE : 2 * e ≤ (p.val : ℝ) := by
    calc
      2 * e ≤ 2 * ((n + 1 : ℝ)) := by nlinarith
      _ ≤ Real.exp ((L x) ^ F.c) := by nlinarith
      _ ≤ (p.val : ℝ) := hpstar
  have hbaseEq : baselinePrime F n p.val = 1 - e / (p.val : ℝ) := by
    dsimp [e]
    rw [baselinePrime_eq_sum_div]
  have hdivNonneg : 0 ≤ e / (p.val : ℝ) := div_nonneg he hpPos.le
  have hdivLe : e / (p.val : ℝ) ≤ 1 / 2 :=
    (div_le_iff₀ hpPos).2 (by nlinarith)
  rw [hbaseEq]
  constructor <;> linarith
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
lemma reciprocalPrime_sum_eq_V (P: PrimeGroups) (g: P.BigGroup) :
    (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) = P.V g.val := by
  classical
  simp only [PrimeGroups.V, PrimeGroups.Prime]
  change (∑ p ∈ (P.primes g.val).attach, (p.1 : ℝ)⁻¹) =
    ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
  exact Finset.sum_attach (P.primes g.val) (fun p : ℕ => (p : ℝ)⁻¹)
lemma reciprocalTilt_sum_eq_one (P: PrimeGroups) (g: P.BigGroup)
    (hV : 0 < P.V g.val) :
    (∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹) = 1 := by
  calc
    (∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹) =
        ∑ p : P.Prime g.val, (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mul_inv_rev]
      ring
    _ = (P.V g.val)⁻¹ * ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
      rw [← Finset.mul_sum]
    _ = 1 := by rw [reciprocalPrime_sum_eq_V, inv_mul_cancel₀ hV.ne']
theorem tiltedMu_factor (F: FixedData) (P: PrimeGroups) (n: ℕ)
    (g : P.BigGroup) (p : P.Prime g.val) :
    tiltedMu F P n g.val p =
      (P.V g.val * (p.val : ℝ))⁻¹ * (baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu
  rw [mul_inv_rev]
  ring
theorem tiltedMu_atom_bound (F: FixedData) (P: PrimeGroups) (n: ℕ)
    (g : P.BigGroup) (p : P.Prime g.val) (Pstar : ℝ)
    (hV : F.vMin ≤ P.V g.val) (hp : Pstar ≤ (p.val : ℝ))
    (hPstarPos : 0 < Pstar) (hbase : 1 / 2 ≤ baselinePrime F n p.val) :
    tiltedMu F P n g.val p ≤ 2 / (F.vMin * Pstar) := by
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hV
  have hpPos : 0 < (p.val : ℝ) := by
    exact_mod_cast (P.prime g.val p.val p.property).pos
  have hbasePos : 0 < baselinePrime F n p.val := by linarith
  have hden : F.vMin * Pstar * (1 / 2) ≤
      P.V g.val * (p.val : ℝ) * baselinePrime F n p.val := by
    calc
      F.vMin * Pstar * (1 / 2) ≤ P.V g.val * (Pstar * (1 / 2)) := by
        calc
          F.vMin * Pstar * (1 / 2) = F.vMin * (Pstar * (1 / 2)) := by ring
          _ ≤ P.V g.val * (Pstar * (1 / 2)) :=
            mul_le_mul_of_nonneg_right hV (mul_nonneg hPstarPos.le (by norm_num))
      _ ≤ P.V g.val * ((p.val : ℝ) * baselinePrime F n p.val) := by
        apply mul_le_mul_of_nonneg_left _ hVpos.le
        exact mul_le_mul hp hbase (by norm_num) hpPos.le
      _ = P.V g.val * (p.val : ℝ) * baselinePrime F n p.val := by ring
  have hdenPos : 0 < F.vMin * Pstar * (1 / 2) :=
    mul_pos (mul_pos F.vMin_pos hPstarPos) (by norm_num)
  calc
    tiltedMu F P n g.val p =
        1 / (P.V g.val * (p.val : ℝ) * baselinePrime F n p.val) := by
          simp [tiltedMu, mul_assoc]
    _ ≤ 1 / (F.vMin * Pstar * (1 / 2)) :=
          one_div_le_one_div_of_le hdenPos hden
    _ = 2 / (F.vMin * Pstar) := by field_simp [ne_of_gt F.vMin_pos, ne_of_gt hPstarPos]
theorem tiltedMu_group_mass_bounds (F: FixedData) (P: PrimeGroups) (x: ℝ)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2)
    (g : P.BigGroup) :
    (∀ p : P.Prime g.val, 0 < tiltedMu F P n g.val p ∧
      tiltedMu F P n g.val p ≤ 2 / (F.vMin * Real.exp ((L x) ^ F.c))) ∧
    1 ≤ (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ∧
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2 := by
  have hAdm := hP
  rcases hP with ⟨_, _, _, _, hV, hPrime⟩
  have hVmin : F.vMin ≤ P.V g.val := (hV g.val).1
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVmin
  have hBase (p : P.Prime g.val) := baselinePrime_bounds_of_cutoff F P x n hAdm hcut g p
  have hPstar (p : P.Prime g.val) :
      Real.exp ((L x) ^ F.c) ≤ (p.val : ℝ) := by
    have h := hPrime g.val p.val p.property
    simp only [g.property, ite_true] at h
    exact h.1
  have hpos (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
    rw [tiltedMu_factor F P n g p]
    have hpPos : 0 < (p.val : ℝ) := by
      exact_mod_cast (P.prime g.val p.val p.property).pos
    exact mul_pos (inv_pos.mpr (mul_pos hVpos hpPos))
      (inv_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) (hBase p).1))
  have hAtom (p : P.Prime g.val) := tiltedMu_atom_bound F P n g p
    (Real.exp ((L x) ^ F.c)) hVmin (hPstar p) (Real.exp_pos _) (hBase p).1
  have hfactor (p : P.Prime g.val) :
      tiltedMu F P n g.val p =
        (P.V g.val * (p.val : ℝ))⁻¹ * (baselinePrime F n p.val)⁻¹ :=
    tiltedMu_factor F P n g p
  have hInvLower (p : P.Prime g.val) :
      1 ≤ (baselinePrime F n p.val)⁻¹ := by
    have hbasePos : 0 < baselinePrime F n p.val :=
      lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) (hBase p).1
    simpa using one_div_le_one_div_of_le hbasePos (hBase p).2
  have hInvUpper (p : P.Prime g.val) :
      (baselinePrime F n p.val)⁻¹ ≤ 2 := by
    simpa using (one_div_le_one_div_of_le
      (by norm_num : 0 < (1 / 2 : ℝ)) (hBase p).1)
  have hmuBaseNonneg (p : P.Prime g.val) :
      0 ≤ (P.V g.val * (p.val : ℝ))⁻¹ := by positivity
  constructor
  · intro p
    exact ⟨hpos p, hAtom p⟩
  constructor
  · calc
      1 = ∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹ :=
        (reciprocalTilt_sum_eq_one P g hVpos).symm
      _ ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p :=
        Finset.sum_le_sum fun p _ => by
          rw [hfactor p]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hInvLower p) (hmuBaseNonneg p)
  · calc
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤
          ∑ p : P.Prime g.val, 2 * (P.V g.val * (p.val : ℝ))⁻¹ :=
        Finset.sum_le_sum fun p _ => by
          rw [hfactor p]
          calc
            (P.V g.val * (p.val : ℝ))⁻¹ * (baselinePrime F n p.val)⁻¹ ≤
                (P.V g.val * (p.val : ℝ))⁻¹ * 2 :=
              mul_le_mul_of_nonneg_left (hInvUpper p) (hmuBaseNonneg p)
            _ = 2 * (P.V g.val * (p.val : ℝ))⁻¹ := by ring
      _ = 2 := by
        calc
          (∑ p : P.Prime g.val, 2 * (P.V g.val * (p.val : ℝ))⁻¹) =
              2 * ∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹ := by
            rw [← Finset.mul_sum]
          _ = 2 := by rw [reciprocalTilt_sum_eq_one P g hVpos]; ring
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
theorem tiltedMu_power_sum_bound (F: FixedData) (P: PrimeGroups) (x: ℝ)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2)
    (g : P.BigGroup) (k : ℕ) (hk : 1 ≤ k) :
    (∑ p : P.Prime g.val, (tiltedMu F P n g.val p) ^ k) ≤
      2 * (2 / (F.vMin * Real.exp ((L x) ^ F.c))) ^ (k - 1) := by
  have hm := tiltedMu_group_mass_bounds F P x n hP hcut g
  let a : ℝ := 2 / (F.vMin * Real.exp ((L x) ^ F.c))
  have hden : 0 < F.vMin * Real.exp ((L x) ^ F.c) :=
    mul_pos F.vMin_pos (Real.exp_pos _)
  have haPos : 0 < a := by dsimp [a]; exact div_pos two_pos hden
  have ha : 0 ≤ a := haPos.le
  have hsum : (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2 := hm.2.2
  calc
    (∑ p : P.Prime g.val, (tiltedMu F P n g.val p) ^ k) ≤
        ∑ p : P.Prime g.val, a ^ (k - 1) * tiltedMu F P n g.val p := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 ≤ tiltedMu F P n g.val p := (hm.1 p).1.le
      have hpA : tiltedMu F P n g.val p ≤ a := by
        simpa [a] using (hm.1 p).2
      have hpow : (tiltedMu F P n g.val p) ^ (k - 1) ≤ a ^ (k - 1) :=
        pow_le_pow_left₀ hp0 hpA _
      calc
        (tiltedMu F P n g.val p) ^ k =
            (tiltedMu F P n g.val p) ^ (k - 1) * tiltedMu F P n g.val p := by
          calc
            _ = (tiltedMu F P n g.val p) ^ ((k - 1) + 1) :=
              (congrArg (fun j : ℕ => (tiltedMu F P n g.val p) ^ j)
                (Nat.sub_add_cancel hk)).symm
            _ = _ := by rw [pow_succ]
        _ ≤ a ^ (k - 1) * tiltedMu F P n g.val p :=
          mul_le_mul_of_nonneg_right hpow hp0
    _ = a ^ (k - 1) * ∑ p : P.Prime g.val, tiltedMu F P n g.val p := by
      rw [← Finset.mul_sum]
    _ ≤ a ^ (k - 1) * 2 :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg ha _)
    _ = 2 * (2 / (F.vMin * Real.exp ((L x) ^ F.c))) ^ (k - 1) := by
      simp [a, mul_comm]
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
theorem tiltedMass_avoiding_finite_set_ge_half (F: FixedData) (P: PrimeGroups) (x: ℝ)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2)
    (g : P.BigGroup) (forbidden : Finset (P.Prime g.val)) (m : ℕ)
    (hcard : forbidden.card ≤ m)
    (hsmall : m * (2 / (F.vMin * Real.exp ((L x) ^ F.c))) ≤ 1 / 2) :
    (∑ p ∈ Finset.univ.filter (fun p : P.Prime g.val => p ∉ forbidden),
      tiltedMu F P n g.val p) ≥ 1 / 2 := by
  classical
  have hm := tiltedMu_group_mass_bounds F P x n hP hcut g
  let a : ℝ := 2 / (F.vMin * Real.exp ((L x) ^ F.c))
  have hden : 0 < F.vMin * Real.exp ((L x) ^ F.c) :=
    mul_pos F.vMin_pos (Real.exp_pos _)
  have ha : 0 ≤ a := (div_pos two_pos hden).le
  have htotal : 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p := hm.2.1
  have hbad : (∑ p ∈ forbidden, tiltedMu F P n g.val p) ≤ m * a := by
    calc
      (∑ p ∈ forbidden, tiltedMu F P n g.val p) ≤ ∑ p ∈ forbidden, a :=
        Finset.sum_le_sum fun p hp => by simpa [a] using (hm.1 p).2
      _ = (forbidden.card : ℝ) * a := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * a := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ha
  have hbad' : (∑ p ∈ forbidden, tiltedMu F P n g.val p) ≤ 1 / 2 := by
    calc
      _ ≤ (m : ℝ) * a := hbad
      _ = m * (2 / (F.vMin * Real.exp ((L x) ^ F.c))) := by simp [a]
      _ ≤ 1 / 2 := hsmall
  have hsplit : (∑ p : P.Prime g.val, tiltedMu F P n g.val p) =
      (∑ p ∈ Finset.univ.filter (fun p : P.Prime g.val => p ∈ forbidden),
        tiltedMu F P n g.val p) +
      ∑ p ∈ Finset.univ.filter (fun p : P.Prime g.val => p ∉ forbidden),
        tiltedMu F P n g.val p := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun p : P.Prime g.val => p ∈ forbidden)]
  have hfilter : Finset.univ.filter (fun p : P.Prime g.val => p ∈ forbidden) = forbidden := by
    ext p
    simp
  have hbadEq : (∑ p ∈ forbidden, tiltedMu F P n g.val p) =
      (∑ p ∈ Finset.univ.filter (fun p : P.Prime g.val => p ∈ forbidden),
        tiltedMu F P n g.val p) := by rw [hfilter]
  rw [← hbadEq] at hsplit
  rw [hsplit] at htotal
  linarith
end Erdos821.S2High
end
end

section
noncomputable section
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups} {J ell m: ℕ}
def coefficientSup (ν: Pattern P J ell m): ℝ :=
  sSup (Set.range (fun z : P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J =>
    ‖ν.coefficient z.1 z.2.1 z.2.2‖))
theorem coefficientSup_nonneg (ν: Pattern P J ell m): 0 ≤ coefficientSup ν := by
  classical
  let α := P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J
  by_cases hα : Nonempty α
  · obtain ⟨z⟩ := hα
    have hbdd : BddAbove (Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖)) :=
      (Set.finite_range _).bddAbove
    have hz : ‖ν.coefficient z.1 z.2.1 z.2.2‖ ∈
        Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) := ⟨z, rfl⟩
    exact (norm_nonneg _).trans (le_csSup hbdd hz)
  · have hRange : Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    unfold coefficientSup
    rw [hRange]
    simp
def majorantPattern (ν: Pattern P J ell m): Pattern P J ell m :=
  { ν with
    coefficient := fun _ _ _ => (coefficientSup ν : ℂ)
    coefficient_aux_ext := by
      intro a b u v huv
      rfl }
theorem majorantPattern_sup (ν: Pattern P J ell m) :
    sSup (Set.range (fun z : P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J =>
      ‖(majorantPattern ν).coefficient z.1 z.2.1 z.2.2‖)) = coefficientSup ν := by
  classical
  let α := P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J
  have hnonneg := coefficientSup_nonneg ν
  have hnorm : ‖(coefficientSup ν : ℂ)‖ = coefficientSup ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  by_cases hα : Nonempty α
  · let : Nonempty α := hα
    have hRange : Set.range (fun _ : α => ‖(coefficientSup ν : ℂ)‖) =
        {coefficientSup ν} := by
      apply Set.ext
      intro y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, rfl⟩
        exact hnorm
      · intro hy
        subst y
        obtain ⟨z⟩ := hα
        exact ⟨z, hnorm⟩
    change sSup (Set.range (fun z : α => ‖(coefficientSup ν : ℂ)‖)) = coefficientSup ν
    rw [hRange]
    simp
  · have hRange : Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    have hMajRange : Set.range (fun z : α => ‖(coefficientSup ν : ℂ)‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    change sSup (Set.range (fun z : α => ‖(coefficientSup ν : ℂ)‖)) =
      sSup (Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖))
    rw [hMajRange, hRange]
def majorantModel {F: FixedData} (A: Model F P J m): Model F P J m :=
  { A with pattern := fun i => majorantPattern (A.pattern i) }
theorem majorantModel_patternMass {F: FixedData} (A: Model F P J m) :
    (majorantModel A).patternMass = A.patternMass := by
  classical
  simp only [Model.patternMass, majorantModel]
  apply Finset.sum_congr rfl
  intro i hi
  exact majorantPattern_sup (A.pattern i)
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.S2High Erdos821.P3Lowrank
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def muHat (F: FixedData) (P: PrimeGroups) (n: ℕ) (g: P.BigGroup) (v: ℕ): ℝ :=
  if hv : v ∈ P.primes g.val then tiltedMu F P n g.val ⟨v, hv⟩ else 0
theorem muHat_nonneg (F: FixedData) (P: PrimeGroups) (n: ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (g : P.BigGroup) (v : ℕ) : 0 ≤ muHat F P n g v := by
  unfold muHat
  split_ifs with hv
  · exact (hμ g ⟨v, hv⟩).le
  · exact le_rfl
theorem muHat_of_mem (F: FixedData) (P: PrimeGroups) (n: ℕ) (g: P.BigGroup)
    (p : P.Prime g.val) : muHat F P n g p.val = tiltedMu F P n g.val p := by
  unfold muHat
  rw [dite_eq_left p.property]
def edgeFresh (A: Model F P J m) {s: P.MemoryState (J + F.ell)} (c: EdgeChoice A s)
    (x : P.BigGroup × Fin (J + F.ell)) : Prop :=
  ¬ (A.pattern c.2.2.1).shared x.1.val x.2 ∧ x.2 ∉ c.2.2.2.2.2.1 x.1
def edgeSlotCond (A: Model F P J m) {s: P.MemoryState (J + F.ell)}
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) (t : P.MemoryState (J + F.ell))
    (c : EdgeChoice A s) (x : P.BigGroup × Fin (J + F.ell)) : Prop :=
  edgeFresh A c x ∧ ((permuteActive c.2.1 t).2.1 x.1.val x.2).val = vals x
def edgeMult (A: Model F P J m) (Sl: Finset (P.BigGroup × Fin (J + F.ell)))
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ :=
  fun _ t c => if ∀ x ∈ Sl, edgeSlotCond A vals t c x then 1 else 0
theorem norm_imaginaryPower (k: ℕ) (ζ: ℝ): ‖imaginaryPower k ζ‖ = 1 := by
  unfold imaginaryPower
  rw [show (ζ : ℂ) * (Real.log k : ℂ) * Complex.I = ((ζ * Real.log k : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
theorem coefficient_le_sup {ell: ℕ} (ν: Pattern P J ell m) (a b: P.BigLabels (J + ell))
    (u : P.BigAux J) : ‖ν.coefficient a b u‖ ≤ coefficientSup ν := by
  unfold coefficientSup
  exact le_csSup (Set.finite_range _).bddAbove ⟨(a, b, u), rfl⟩
theorem norm_coef_major (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ =
      |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
        (permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) := by
  have hsup := coefficientSup_nonneg (A.pattern c.2.2.1)
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    change ‖((coefficientSup (A.pattern c.2.2.1) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    change ‖((coefficientSup (A.pattern c.2.2.1) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]
theorem norm_coef_le_major (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ := by
  rw [norm_coef_major]
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _
theorem rawEdgeValid_relabel (A: Model F P J m) (ν: Pattern P J F.ell m) (fwd: Bool)
    (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val)
    (hv : rawEdgeValid A ν fwd u ss tt tr) (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g)
    (hban : ∀ i ∈ ν.changed g.val, u g.val i ≠ p) :
    rawEdgeValid A ν fwd u ss (relabelState g h p tt) tr := by
  dsimp only [rawEdgeValid] at hv ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  refine ⟨h1, ?_, ?_, ?_, h5, ?_⟩
  · intro g'
    have hne : g'.val ≠ g.val := by
      intro he
      have h1' := g'.property
      have h2' := g.property
      rw [he] at h1'
      rw [h1'] at h2'
      exact Bool.false_ne_true h2'
    change Function.Injective (relabelLabels tt.2.1 g h p g'.val) ∧
      ∀ i, tt.1 g' (relabelLabels tt.2.1 g h p g'.val i) = 0
    rw [relabelLabels_ne_group _ g h p _ hne]
    exact h2 g'
  · intro g' i hsh'
    change ss.2.1 g' i = relabelLabels tt.2.1 g h p g' i
    by_cases hg : g' = g.val
    · subst hg
      have hi : i ≠ h := fun hi => hsh (hi ▸ hsh')
      rw [relabelLabels_ne_slot _ g h p i hi]
      exact h3 _ i hsh'
    · rw [relabelLabels_ne_group _ g h p g' hg]
      exact h3 g' i hsh'
  · intro g' i hi j
    refine ⟨(h4 g' i hi j).1, ?_⟩
    change u g' i ≠ relabelLabels tt.2.1 g h p g' j
    by_cases hg : g' = g.val
    · subst hg
      by_cases hj : j = h
      · subst hj
        rw [relabelLabels_self]
        exact hban i hi
      · rw [relabelLabels_ne_slot _ g h p j hj]
        exact (h4 _ i hi j).2
    · rw [relabelLabels_ne_group _ g h p g' hg]
      exact (h4 g' i hi j).2
  · intro g'
    obtain ⟨a1, a2, a3, a4, a5⟩ := h6 g'
    refine ⟨a1, a2, a3, ?_, a5⟩
    intro i
    obtain ⟨b1, b2, b3⟩ := a4 i
    refine ⟨?_, b2, b3⟩
    change _ = relabelLabels tt.2.1 g h p g'.val i.val
    have hx : (g', i.val) ≠ (g, h) := by
      intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hih⟩ := he
      exact hpr (hih ▸ i.property)
    rw [relabelLabels_of_ne _ g h p g' i.val hx]
    exact b1
def edgeRest (rho: ℝ) (ν: Pattern P J F.ell m) (u: P.Aux J)
    (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss) : ℝ :=
  ν.auxMass u * (∏ g : P.BigGroup, (P.V g.val) ^ (-((tr.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J ss.1 * smallDamping F J tt.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card))
theorem rawEdgeWeight_eq (A: Model F P J m) (n: ℕ) (rho: ℝ) (ν: Pattern P J F.ell m)
    (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss) :
    rawEdgeWeight A n rho ν u ss tt tr =
      freshBigFactor F n ν tr.2.1 tt.2.1 * edgeRest rho ν u ss tt tr := by
  unfold rawEdgeWeight edgeRest
  ring
theorem freshBigFactor_relabel (n: ℕ) (ν: Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin (J + F.ell))) (a : P.Labels (J + F.ell))
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ prom g) :
    freshBigFactor F n ν prom (relabelLabels a g h p) * tiltedMu F P n g.val (a g.val h) =
      freshBigFactor F n ν prom a * tiltedMu F P n g.val p := by
  have key := tilted_prod_relabel F n
    (fun x : P.BigGroup × Fin (J + F.ell) => ν.shared x.1.val x.2 ∨ x.2 ∈ prom x.1)
    a g h p (by simp only [not_or]; exact ⟨hsh, hpr⟩)
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
  unfold freshBigFactor
  convert key
theorem rawEdgeWeight_relabel (A: Model F P J m) (n: ℕ) (rho: ℝ) (ν: Pattern P J F.ell m)
    (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g) :
    rawEdgeWeight A n rho ν u ss (relabelState g h p tt) tr *
        tiltedMu F P n g.val (tt.2.1 g.val h) =
      rawEdgeWeight A n rho ν u ss tt tr * tiltedMu F P n g.val p := by
  rw [rawEdgeWeight_eq, rawEdgeWeight_eq]
  have hR : edgeRest rho ν u ss (relabelState g h p tt) tr = edgeRest rho ν u ss tt tr := rfl
  have hF := freshBigFactor_relabel n ν tr.2.1 tt.2.1 g h p hsh hpr
  change freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
      edgeRest rho ν u ss (relabelState g h p tt) tr * tiltedMu F P n g.val (tt.2.1 g.val h) = _
  rw [hR]
  calc freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
        edgeRest rho ν u ss tt tr * tiltedMu F P n g.val (tt.2.1 g.val h)
      = (freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
          tiltedMu F P n g.val (tt.2.1 g.val h)) * edgeRest rho ν u ss tt tr := by ring
    _ = (freshBigFactor F n ν tr.2.1 tt.2.1 * tiltedMu F P n g.val p) *
          edgeRest rho ν u ss tt tr := by rw [hF]
    _ = _ := by ring
def eterm (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell)) : ℝ :=
  if edgeChoiceValid (majorantModel A) .all i s t c then
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ else 0
theorem eterm_nonneg (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell)) :
    0 ≤ eterm A n rho theta i s c t := by
  unfold eterm
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl
theorem eterm_relabel (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell))
    (x : P.BigGroup × Fin (J + F.ell)) (p : P.Prime x.1.val) (hfr : edgeFresh A c x)
    (hval : edgeChoiceValid (majorantModel A) .all i s t c)
    (hban : ∀ j ∈ (A.pattern c.2.2.1).changed x.1.val, c.2.2.2.1 x.1.val j ≠ p) :
    edgeChoiceValid (majorantModel A) .all i s (relabelState x.1 (c.2.1 x.1.val x.2) p t) c ∧
    eterm A n rho theta i s c t * tiltedMu F P n x.1.val p =
      eterm A n rho theta i s c (relabelState x.1 (c.2.1 x.1.val x.2) p t) *
        tiltedMu F P n x.1.val (t.2.1 x.1.val (c.2.1 x.1.val x.2)) := by
  have hval' : edgeChoiceValid (majorantModel A) .all i s
      (relabelState x.1 (c.2.1 x.1.val x.2) p t) c := by
    refine ⟨?_, trivial⟩
    have hv1 := hval.1
    change rawEdgeValid (majorantModel A) ((majorantModel A).pattern c.2.2.1) (edgeForward i)
      c.2.2.2.1 (permuteActive c.1 s)
      (permuteActive c.2.1 (relabelState x.1 (c.2.1 x.1.val x.2) p t)) c.2.2.2.2
    rw [permuteActive_relabel]
    exact rawEdgeValid_relabel _ _ _ _ _ _ _ x.1 x.2 p hv1 hfr.1 hfr.2 hban
  refine ⟨hval', ?_⟩
  unfold eterm
  rw [ite_eq_left hval, ite_eq_left hval', norm_coef_major, norm_coef_major, permuteActive_relabel]
  have hW := rawEdgeWeight_relabel A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
    (permuteActive c.2.1 t) c.2.2.2.2 x.1 x.2 p hfr.1 hfr.2
  have hW' := congrArg abs hW
  rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _)] at hW'
  change _ * tiltedMu F P n x.1.val (t.2.1 x.1.val (c.2.1 x.1.val x.2)) = _ at hW'
  calc |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
          (permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) *
        tiltedMu F P n x.1.val p
      = (|rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
          (permuteActive c.2.1 t) c.2.2.2.2| * tiltedMu F P n x.1.val p) *
          coefficientSup (A.pattern c.2.2.1) := by ring
    _ = _ := by rw [← hW']; ring
theorem edge_single (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n) (B: ℕ) (v: ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (Q : P.MemoryState (J + F.ell) → Prop) (x : P.BigGroup × Fin (J + F.ell))
    (hQ : ∀ p t, Q (relabelState x.1 (c.2.1 x.1.val x.2) p t) ↔ Q t) (vx : ℕ) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val ∧ (edgeFresh A c x ∧ ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx)
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
  have hf0 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      0 ≤ eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    fun t => mul_nonneg (eterm_nonneg _ _ _ _ _ _ _ _) (pow_nonneg hv _)
  have hR0 : 0 ≤ ∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) :=
    Finset.sum_nonneg fun t _ => by
      split_ifs
      · exact hf0 t
      · exact le_rfl
  have hRHS0 : 0 ≤ 2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) :=
    mul_nonneg (mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)) hR0
  by_cases hfr : edgeFresh A c x
  swap
  · rw [Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hfr h.2.1)]
    exact hRHS0
  by_cases hvx : vx ∈ P.primes x.1.val
  swap
  · have hz : ∀ t : BoundedMemoryState P (J + F.ell) B, ¬ (Q t.val ∧ (edgeFresh A c x ∧
        ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx)) := by
      intro t h
      apply hvx
      rw [← h.2.2]
      exact ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).property
    rw [Finset.sum_eq_zero fun t _ => ite_eq_right (hz t)]
    exact hRHS0
  let α : P.Prime x.1.val := ⟨vx, hvx⟩
  have hmu : muHat F P n x.1 vx = tiltedMu F P n x.1.val α := muHat_of_mem F P n x.1 α
  let k := c.2.1 x.1.val x.2
  let T := Finset.univ.filter (fun t : BoundedMemoryState P (J + F.ell) B =>
    Q t.val ∧ edgeChoiceValid (majorantModel A) .all i s t.val c ∧ t.val.2.1 x.1.val k = α)
  let S := Finset.univ.filter (fun t : BoundedMemoryState P (J + F.ell) B => Q t.val)
  let forb : Finset (P.Prime x.1.val) :=
    ((A.pattern c.2.2.1).changed x.1.val).image (c.2.2.2.1 x.1.val)
  let Q' := Finset.univ.filter (fun p : P.Prime x.1.val => p ∉ forb)
  have hforb : forb.card ≤ J := Finset.card_image_le.trans
    ((Finset.card_le_univ _).trans (Fintype.card_fin J).le)
  have hLHS : (∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val ∧ (edgeFresh A c x ∧ ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx)
        then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0)) =
      ∑ t ∈ T, eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hval : edgeChoiceValid (majorantModel A) .all i s t.val c
    · by_cases hc : Q t.val ∧ t.val.2.1 x.1.val k = α
      · rw [ite_eq_left ⟨hc.1, hfr, congrArg Subtype.val hc.2⟩, ite_eq_left ⟨hc.1, hval, hc.2⟩]
      · rw [ite_eq_right, ite_eq_right]
        · exact fun h => hc ⟨h.1, h.2.2⟩
        · exact fun h => hc ⟨h.1, Subtype.ext h.2.2⟩
    · have hf : eterm A n rho theta i s c t.val = 0 := by
        unfold eterm
        rw [ite_eq_right hval]
      rw [hf, zero_mul]
      split_ifs <;> rfl
  have hS : (∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0)) =
      ∑ t ∈ S, eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    (Finset.sum_filter _ _).symm
  have key := relabel_sum_le
    (fun t : BoundedMemoryState P (J + F.ell) B =>
      eterm A n rho theta i s c t.val * P.memoryWeight v t.val) T S Q'
    (fun t p => relabelB x.1 k p t) (tiltedMu F P n x.1.val) (tiltedMu F P n x.1.val α) (1 / 2)
    (fun t _ => hf0 t) (fun t _ => hf0 t) (hμ _ _).le (by norm_num) (hmassJ x.1 forb hforb)
    (by
      intro t ht p _
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, (hQ p t.val).mpr ht.2.1⟩)
    (by
      intro t1 ht1 p1 _ t2 ht2 p2 _ he
      have he' : relabelState x.1 k p1 t1.val = relabelState x.1 k p2 t2.val :=
        congrArg Subtype.val he
      have hp : p1 = p2 := by
        have h3 := congrArg (fun z : P.MemoryState (J + F.ell) => z.2.1 x.1.val k) he'
        change relabelLabels t1.val.2.1 x.1 k p1 x.1.val k =
          relabelLabels t2.val.2.1 x.1 k p2 x.1.val k at h3
        rwa [relabelLabels_self, relabelLabels_self] at h3
      refine ⟨?_, hp⟩
      apply Subtype.ext
      have h1 : t1.val.2.1 x.1.val k = α := (Finset.mem_filter.1 ht1).2.2.2
      have h2 : t2.val.2.1 x.1.val k = α := (Finset.mem_filter.1 ht2).2.2.2
      calc t1.val = relabelState x.1 k α (relabelState x.1 k p1 t1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState x.1 k α (relabelState x.1 k p2 t2.val) := by rw [he']
        _ = t2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    (by
      intro t ht p hp
      obtain ⟨-, -, hval, hlab⟩ := Finset.mem_filter.1 ht
      have hpf : p ∉ forb := (Finset.mem_filter.1 hp).2
      have hban : ∀ j ∈ (A.pattern c.2.2.1).changed x.1.val, c.2.2.2.1 x.1.val j ≠ p :=
        fun j hj he => hpf (Finset.mem_image.2 ⟨j, hj, he⟩)
      have hr := (eterm_relabel A n rho theta i hμ s c t.val x p hfr hval hban).2
      change eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p =
        eterm A n rho theta i s c (relabelState x.1 k p t.val) *
          P.memoryWeight v (relabelState x.1 k p t.val) * tiltedMu F P n x.1.val α
      rw [memoryWeight_relabelState, ← hlab]
      calc eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p
          = (eterm A n rho theta i s c t.val * tiltedMu F P n x.1.val p) *
              P.memoryWeight v t.val := by ring
        _ = _ := by rw [hr]; ring)
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n x.1.val α / (1 / 2) *
        ∑ t ∈ S, eterm A n rho theta i s c t.val * P.memoryWeight v t.val := key
    _ = _ := by ring
theorem edge_slots (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n) (B: ℕ) (v: ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin (J + F.ell)),
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ t : BoundedMemoryState P (J + F.ell) B,
          (if ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
            then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) =
          (if (∀ x ∈ S, edgeSlotCond A vals t.val c x) ∧ (edgeFresh A c y ∧
              ((permuteActive c.2.1 t.val).2.1 y.1.val y.2).val = vals y)
            then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
        intro t
        by_cases h1 : ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
        · rw [ite_eq_left h1, ite_eq_left ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
            h1 y (Finset.mem_insert_self y S)⟩]
        · rw [ite_eq_right h1, ite_eq_right]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl (fun t _ => hrw t)]
      have hQ : ∀ (p : P.Prime y.1.val) (t : P.MemoryState (J + F.ell)),
          (∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x) ↔
            (∀ x ∈ S, edgeSlotCond A vals t c x) := by
        intro p t
        have hx : ∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x ↔
            edgeSlotCond A vals t c x := by
          intro x hxS
          have hne : (x.1, x.2) ≠ (y.1, y.2) := by
            rw [Prod.mk.eta, Prod.mk.eta]
            rintro rfl
            exact hy hxS
          unfold edgeSlotCond
          rw [permuteActive_relabel]
          change edgeFresh A c x ∧
              (relabelLabels (permuteActive c.2.1 t).2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
          rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 hne]
        exact ⟨fun h x hxS => (hx x hxS).mp (h x hxS), fun h x hxS => (hx x hxS).mpr (h x hxS)⟩
      have hstep := edge_single A n rho theta i B v hv hμ hmassJ s c
        (fun t => ∀ x ∈ S, edgeSlotCond A vals t c x) y hQ (vals y)
      have hm0 : 0 ≤ 2 * muHat F P n y.1 (vals y) :=
        mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)
      calc _ ≤ 2 * muHat F P n y.1 (vals y) * ∑ t : BoundedMemoryState P (J + F.ell) B,
              (if ∀ x ∈ S, edgeSlotCond A vals t.val c x
                then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
            convert hstep
        _ ≤ 2 * muHat F P n y.1 (vals y) * ((∏ x ∈ S, 2 * muHat F P n x.1 (vals x)) *
              ∑ t : BoundedMemoryState P (J + F.ell) B,
                eterm A n rho theta i s c t.val * P.memoryWeight v t.val) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring
theorem absEdge_eq_eterm (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s, eterm A n rho theta i s c t :=
  rfl
theorem edge_row_constrained (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n) (B: ℕ)
    (v : ℝ) (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (Sl : Finset (P.BigGroup × Fin (J + F.ell))) (vals : P.BigGroup × Fin (J + F.ell) → ℕ)
    (s : P.MemoryState (J + F.ell)) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (edgeMult A Sl vals) s t.val * P.memoryWeight v t.val ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t.val *
          P.memoryWeight v t.val := by
  have hsym := edgeSymmetryFactor_nonneg P (J + F.ell)
  have hw : ∀ t : P.MemoryState (J + F.ell), 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv _
  have hle : ∀ t, edgeK A n rho theta i (edgeMult A Sl vals) s t ≤
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t c x then eterm A n rho theta i s c t else 0) := by
    intro t
    unfold edgeK
    apply mul_le_mul_of_nonneg_left _ hsym
    apply Finset.sum_le_sum
    intro c _
    unfold edgeMult
    by_cases hval : edgeChoiceValid A .all i s t c
    · have hval' : edgeChoiceValid (majorantModel A) .all i s t c := hval
      rw [ite_eq_left hval]
      by_cases hS : ∀ x ∈ Sl, edgeSlotCond A vals t c x
      · rw [ite_eq_left hS, ite_eq_left hS, mul_one]
        unfold eterm
        rw [ite_eq_left hval']
        exact norm_coef_le_major A n rho theta i s t c
      · rw [ite_eq_right hS, ite_eq_right hS, mul_zero]
    · rw [ite_eq_right hval]
      split_ifs
      · exact eterm_nonneg _ _ _ _ _ _ _ _
      · exact le_rfl
  calc ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (edgeMult A Sl vals) s t.val * P.memoryWeight v t.val
      ≤ ∑ t : BoundedMemoryState P (J + F.ell) B,
          (edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
            (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x then eterm A n rho theta i s c t.val
              else 0)) * P.memoryWeight v t.val :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hle t.val) (hw t.val)
    _ = edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
          ∑ t : BoundedMemoryState P (J + F.ell) B,
            (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
              then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> ring
    _ ≤ edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
          (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
            eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
          edge_slots A n rho theta i B v hv hμ hmassJ s c vals Sl) hsym
    _ = _ := by
        simp_rw [absEdge_eq_eterm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro c _
        ring
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups}
abbrev GT (P: PrimeGroups) {M: ℕ} (s: P.MemoryState M) (B: ℕ) :=
  (g : P.BigGroup) → Finset (Fin (s.2.2 g).card) × (Σ b : Fin (B + 1), Fin b.val → P.Prime g.val)
def gtTarget {M B: ℕ} (s: P.MemoryState M) (tr: GT P s B): P.MemoryState M :=
  (s.1, s.2.1, fun g => deleteMemoryIndices (s.2.2 g) (tr g).1 + zeroBirthBatch (tr g).2.2)
def gtValid {M B: ℕ} {s: P.MemoryState M} (tr: GT P s B): Prop :=
  ∀ g, (tr g).1 ⊆ zeroMemoryIndices (s.2.2 g)
def gtGroupWeight (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ}
    (s : P.MemoryState M) (g : P.BigGroup)
    (y : Finset (Fin (s.2.2 g).card) × (Σ b : Fin (B + 1), Fin b.val → P.Prime g.val)) : ℝ :=
  (-eta F n i / rho) ^ y.1.card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - y.1.card) *
    ((y.2.1.val.factorial : ℝ))⁻¹ *
    (-eta F n i * P.V g.val / rho) ^ y.2.1.val *
    ∏ h : Fin y.2.1.val, tiltedMu F P n g.val (y.2.2 h)
def gtWeight (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ}
    {s : P.MemoryState M} (tr : GT P s B) : ℝ :=
  ∏ g : P.BigGroup, gtGroupWeight F n rho i s g (tr g)
theorem card_le_memorySize {M: ℕ} (t: P.MemoryState M) (g: P.BigGroup) :
    (t.2.2 g).card ≤ P.memorySize t := by
  unfold PrimeGroups.memorySize
  exact Finset.single_le_sum (f := fun h => (t.2.2 h).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ g)
def gtEnc {M B: ℕ} (s t: P.MemoryState M) (ht: P.memorySize t ≤ B) (c: GhostChoice s t) :
    GT P s B :=
  fun g => (c.1 g, ⟨⟨(c.2.1 g).val, Nat.lt_succ_of_le
    ((Nat.le_of_lt_succ (c.2.1 g).isLt).trans ((card_le_memorySize t g).trans ht))⟩, c.2.2 g⟩)
theorem zeroBirthBatch_card' {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g) :
    (zeroBirthBatch p).card = b := by
  simp [zeroBirthBatch]
theorem gtTarget_card {M B: ℕ} (s: P.MemoryState M) (tr: GT P s B) (g: P.BigGroup) :
    ((gtTarget s tr).2.2 g).card = (s.2.2 g).card - (tr g).1.card + (tr g).2.1.val := by
  simp only [gtTarget, Multiset.card_add, deleteMemoryIndices_card, zeroBirthBatch_card']
def gtDec {M B: ℕ} (s: P.MemoryState M) (tr: GT P s B)
    (hb : P.memorySize (gtTarget s tr) ≤ B) :
    Σ t : BoundedMemoryState P M B, GhostChoice s t.val :=
  ⟨⟨gtTarget s tr, hb⟩, (fun g => (tr g).1, ⟨fun g => ⟨(tr g).2.1.val, by
    rw [gtTarget_card]; omega⟩, fun g => (tr g).2.2⟩)⟩
theorem ghost_sigma_ext {M B: ℕ} (s: P.MemoryState M) (t1 t2: BoundedMemoryState P M B)
    (c1 : GhostChoice s t1.val) (c2 : GhostChoice s t2.val) (ht : t1 = t2)
    (h1 : c1.1 = c2.1) (h2 : ∀ g, (c1.2.1 g).val = (c2.2.1 g).val)
    (h3 : ∀ g, HEq (c1.2.2 g) (c2.2.2 g)) :
    (⟨t1, c1⟩ : Σ t : BoundedMemoryState P M B, GhostChoice s t.val) = ⟨t2, c2⟩ := by
  subst ht
  obtain ⟨A1, b1, l1⟩ := c1
  obtain ⟨A2, b2, l2⟩ := c2
  simp only at h1 h2 h3
  subst h1
  have hb : b1 = b2 := funext fun g => Fin.ext (h2 g)
  subst hb
  have hl : l1 = l2 := funext fun g => eq_of_heq (h3 g)
  subst hl
  rfl
theorem ghost_transfer {M B: ℕ} (s: P.MemoryState M) (H: GT P s B → ℝ) :
    ∑ t : BoundedMemoryState P M B, ∑ c : GhostChoice s t.val,
        (if (s.1 = t.val.1 ∧ s.2.1 = t.val.2.1) ∧ ghostChoiceValid c
          then H (gtEnc s t.val t.property c) else 0) =
      ∑ tr : GT P s B,
        (if gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B then H tr else 0) := by
  rw [← Fintype.sum_sigma (fun x : Σ t : BoundedMemoryState P M B, GhostChoice s t.val =>
    if (s.1 = x.1.val.1 ∧ s.2.1 = x.1.val.2.1) ∧ ghostChoiceValid x.2
      then H (gtEnc s x.1.val x.1.property x.2) else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have htarget : ∀ x : Σ t : BoundedMemoryState P M B, GhostChoice s t.val,
      (s.1 = x.1.val.1 ∧ s.2.1 = x.1.val.2.1) ∧ ghostChoiceValid x.2 →
        gtTarget s (gtEnc s x.1.val x.1.property x.2) = x.1.val := by
    intro x hx
    exact Prod.ext hx.1.1 (Prod.ext hx.1.2 (funext fun g => (hx.2 g).2))
  refine Finset.sum_bij' (fun x _ => gtEnc s x.1.val x.1.property x.2)
    (fun tr htr => gtDec s tr (Finset.mem_filter.1 htr).2.2) ?hi ?hj ?li ?ri ?hh
  case hi =>
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun g => (hx'.2 g).1, ?_⟩
    rw [htarget x hx']
    exact x.1.property
  case hj =>
    intro tr htr
    have htr' := (Finset.mem_filter.1 htr).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨rfl, rfl⟩, fun g => ⟨htr'.1 g, rfl⟩⟩
  case li =>
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨t, c⟩ := x
    refine ghost_sigma_ext s _ t _ c ?_ rfl (fun _ => rfl) (fun _ => HEq.rfl)
    exact Subtype.ext (htarget ⟨t, c⟩ hx')
  case ri =>
    intro tr _
    rfl
  case hh =>
    intro x _
    rfl
def gtValAt {M B: ℕ} {s: P.MemoryState M} (tr: GT P s B) (x: P.BigGroup × Fin B): ℕ :=
  if hh : x.2.val < (tr x.1).2.1.val then ((tr x.1).2.2 ⟨x.2.val, hh⟩).val else 0
def gtSlotCond {M B: ℕ} {s: P.MemoryState M} (vals: P.BigGroup × Fin B → ℕ)
    (tr : GT P s B) (x : P.BigGroup × Fin B) : Prop :=
  x.2.val < (tr x.1).2.1.val ∧ gtValAt tr x = vals x
def ghostValAt {M B: ℕ} {s t: P.MemoryState M} (c: GhostChoice s t)
    (x : P.BigGroup × Fin B) : ℕ :=
  if hh : x.2.val < (c.2.1 x.1).val then ((c.2.2 x.1 ⟨x.2.val, hh⟩)).val else 0
def ghostSlotCond {M B: ℕ} {s t: P.MemoryState M} (vals: P.BigGroup × Fin B → ℕ)
    (c : GhostChoice s t) (x : P.BigGroup × Fin B) : Prop :=
  x.2.val < (c.2.1 x.1).val ∧ ghostValAt c x = vals x
def ghostMult {M B: ℕ} (Sl: Finset (P.BigGroup × Fin B)) (vals: P.BigGroup × Fin B → ℕ) :
    (s t : P.MemoryState M) → GhostChoice s t → ℝ :=
  fun _ _ c => if ∀ x ∈ Sl, ghostSlotCond vals c x then 1 else 0
def gtRelabel {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) : GT P s B :=
  Function.update tr g ((tr g).1, ⟨(tr g).2.1,
    if hh : h.val < (tr g).2.1.val then Function.update (tr g).2.2 ⟨h.val, hh⟩ p
    else (tr g).2.2⟩)
theorem gtRelabel_apply_self {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) :
    gtRelabel g h p tr g = ((tr g).1, ⟨(tr g).2.1,
      if hh : h.val < (tr g).2.1.val then Function.update (tr g).2.2 ⟨h.val, hh⟩ p
      else (tr g).2.2⟩) := by
  simp only [gtRelabel, Function.update_self]
theorem gtRelabel_apply_ne {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (g' : P.BigGroup) (hg : g' ≠ g) :
    gtRelabel g h p tr g' = tr g' := by
  simp only [gtRelabel, Function.update_of_ne hg]
theorem gtRelabel_fst {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (g' : P.BigGroup) :
    (gtRelabel g h p tr g').1 = (tr g').1 := by
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self]
  · rw [gtRelabel_apply_ne g h p tr g' hg]
theorem gtRelabel_batch {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (g' : P.BigGroup) :
    (gtRelabel g h p tr g').2.1 = (tr g').2.1 := by
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self]
  · rw [gtRelabel_apply_ne g h p tr g' hg]
theorem gtValid_relabel {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) : gtValid (gtRelabel g h p tr) ↔ gtValid tr := by
  unfold gtValid
  simp only [gtRelabel_fst]
theorem memorySize_gtTarget_relabel {M B: ℕ} (s: P.MemoryState M) (g: P.BigGroup)
    (h : Fin B) (p : P.Prime g.val) (tr : GT P s B) :
    P.memorySize (gtTarget s (gtRelabel g h p tr)) = P.memorySize (gtTarget s tr) := by
  unfold PrimeGroups.memorySize
  apply Finset.sum_congr rfl
  intro g' _
  rw [gtTarget_card, gtTarget_card, gtRelabel_fst, gtRelabel_batch]
def valOf {B: ℕ} {g: P.BigGroup} {k: ℕ}
    (y : Finset (Fin k) × (Σ b : Fin (B + 1), Fin b.val → P.Prime g.val)) (h : Fin B) : ℕ :=
  if hh : h.val < y.2.1.val then (y.2.2 ⟨h.val, hh⟩).val else 0
theorem gtValAt_eq {M B: ℕ} {s: P.MemoryState M} (tr: GT P s B) (x: P.BigGroup × Fin B) :
    gtValAt tr x = valOf (tr x.1) x.2 := rfl
end Erdos821.P3High
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
