import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C070AdaptiveStep
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C072Direct
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C073Abelian

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Charges.Charging
/-! # Counting subgroups and charging the individual bad-prime lists -/

noncomputable section

open OAI.Erdos3 Real

namespace Chowla.LocalLift

theorem charging {u w T j x : ℝ} {c : ℕ} (hu : 0 ≤ u) (hj : 0 ≤ j)
    (hx : 0 ≤ x) (ht : 1 ≤ T) (hT : T ≤ Real.exp u) :
    ∃ t : ℕ, 0 < t ∧
      2 * T * ((Minimax.subgroupBudget w : ℝ) * (1 : ℕ)) ≤ t ∧
      (t : ℝ) ≤ Real.exp (u + 2 + (w+4)^4) ∧
      2 * T * (((1 + Minimax.subgroupBudget w *
        (Transport.cap c j * ⌈Real.exp x⌉₊) : ℕ) : ℝ) + 1) ≤
        Real.exp (u + 3 + (w+4)^4 + ((j+c)^c+1) + (x+1)) := by
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₆ : 6 ≤ exp 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, exp_add, exp_add]
    exact (by norm_num : (6:ℝ) ≤ 2*2*2).trans
      (mul_le_mul (mul_le_mul h₂ h₂ (by norm_num) (exp_pos _).le) h₂
        (by norm_num) (by positivity))
  have hT₀ : 0 ≤ T := zero_le_one.trans ht
  have hw : 0 ≤ (w+4)^4 := by positivity
  let y := u + 1 + (w+4)^4
  let t := ⌈exp y⌉₊
  refine ⟨t, Nat.ceil_pos.mpr (exp_pos _), ?_, ?_, ?_⟩
  · rw [Nat.cast_one, mul_one]
    calc
      _ ≤ exp 1 * exp u * exp ((w+4)^4) :=
        mul_le_mul (mul_le_mul h₂ hT hT₀ (exp_pos _).le) (Minimax.subgroupBudget_le w)
          (Nat.cast_nonneg _) (by positivity)
      _ = exp y := by rw [← exp_add, ← exp_add, add_comm 1 u]
      _ ≤ (t:ℝ) := Nat.le_ceil _
  · have hy : 0 ≤ y := add_nonneg (add_nonneg hu zero_le_one) hw
    exact (ceil_exp_le_exp_add_one hy).trans (exp_le_exp.mpr (by unfold y; linarith))
  · let z := (w+4)^4 + ((j+c)^c+1) + (x+1)
    have hz : 0 ≤ z := by unfold z; positivity
    have hL : (Minimax.subgroupBudget w : ℝ) *
        ((Transport.cap c j : ℝ) * (⌈exp x⌉₊ : ℝ)) ≤ exp z := by
      unfold z
      rw [exp_add, exp_add, mul_assoc (exp _)]
      exact mul_le_mul (Minimax.subgroupBudget_le w)
        (mul_le_mul (Transport.cap_upper c hj) (ceil_exp_le_exp_add_one hx)
          (Nat.cast_nonneg _) (exp_pos _).le) (by positivity) (exp_pos _).le
    push_cast
    calc
      _ ≤ 2 * exp u * (3 * exp z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num))
          (by linarith [one_le_exp hz]) (by positivity) (by positivity)
      _ = 6 * exp u * exp z := by ring
      _ ≤ exp 3 * exp u * exp z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ (exp_pos _).le)
          (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; unfold z; ring

end Chowla.LocalLift
end

-- Chowla.LocalLift.Positive
/-! # Positive-kernel induction for the intrinsic lift comparison

For a fixed ambient trajectory, the induction creates at most one
central quotient child and a finite family of children indexed by
small rational subgroups, projected pairs and lattice refinements.
Their exceptional sets are fixed before any row or test is specified.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (progression Quality cap)
open Law (primes)
open Minimax (subgroupBudget subgroup_step)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q C t : ℕ} {p q T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {hs : 1 ≤ s} {g : Paths B.filtration}

set_option maxHeartbeats 1200000 in
theorem adapted_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) b.u)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hne : v ≠ 0) (hv : π v = 0) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ b.u)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp b.u) (hT : 1 ≤ T) (ht : T ≤ exp b.u)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2*T*(m+1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P*H) Q).Step
        (primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q) := by
  let := D.metricSpace
  have hu := sc.ge.trans b.start
  have hu₀ : 0 ≤ b.u := by linarith
  have hj := hu₀.trans ((Table.uz b).trans b.zj)
  have hx := hu₀.trans (Table.ux b)
  have hsmall : (verticalSize b.u+C)^C = b.w := b.small
  have hroom : exp ((verticalSize b.u+C)^C) ≤ H := by
    rw [hsmall]
    exact ((exp_le_exp.mpr (Table.wq b)).trans hr).trans (Nat.cast_le.mpr sc.length)
  obtain ⟨hH,_,_⟩ := Table.scales b sc hr
  obtain ⟨t,ht₀,he,hbound,hcount⟩ :=
    charging (c := moveExponent hs) (w := b.w) hu₀ hj hx hT ht
  refine ⟨_,hcount.trans (exp_le_exp.mpr b.count),?_⟩
  have hT' := zero_lt_one.trans_le hT
  have hT₀ : 0 ≤ 1/(2*T) := by positivity
  have hmean := A.mean_branch (P := P) (H := H) (ε := 1/(2*T)) (T := t) hu₀
    hz hne hv hsize hQ hq hg b.mean
  let R (K : LieSubalgebra ℚ L) :=
    A.orbit.factors (progression B.filtration.realification) g (P*H) Q
      (subgroupPaths D K) (Quality D.filtration D.basis H ⌈exp b.w⌉₊)
  have hall := Minimax.dichotomy (P := P) crit A w hw v hz hu hsize hq hT ht hroom hH g
  dsimp only at hall
  rw [hsmall] at hall
  exact subgroup_step D v (hu.trans b.uw) (A.source.1.trans b.uw) R hmean
    (fun K hK hvK => subgroup_branch b sc hr A hQ hq
      (hbound.trans (exp_le_exp.mpr b.prime)) hT₀ g K hK hvK hv)
    hT' ht₀ he hall

theorem positive_node (crit : StepDrop.Criterion.{0} s C) (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) p) (hinj : ¬Function.Injective π)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp p) (hT : 1 ≤ T) (ht : T ≤ exp p)
    (hg : g ∈ A.orbit.π.range) :
    ∃ m : ℕ, 2*T*(m+1) ≤ exp q ∧
      (A.orbit.problem (progression B.filtration.realification) g (P*H) Q).Step
        (primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q) := by
  obtain ⟨D',w,hw,A',Q',hQ',hq',hg',hstep⟩ := Minimax.rebase A sc.ge hg hQ hq P H
  have hp : 0 ≤ p := by linarith [sc.ge]
  obtain ⟨v,hne,hv,hz,hsize⟩ := A'.central (by positivity) hinj
  obtain ⟨m,hm,hm'⟩ := adapted_node crit b sc hr (A'.mono le_rfl b.basis)
    w hw v hne hv hz (fun i => (hsize i).trans b.line) hQ'
    (hq'.trans (exp_le_exp.mpr b.basis)) hT (ht.trans (exp_le_exp.mpr b.start)) hg'
  exact ⟨m,hm,hstep _ _ _ _ hm'⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.rank_zero (A : Data D B π k p) (hi : Function.Injective π) :
    Data D B π 0 p := by
  refine ⟨A.source,A.target,A.height,A.layers,?_⟩
  rw [LinearMap.ker_eq_bot.mpr (show Function.Injective π.toLinearMap from hi)]
  simp

theorem reduction (hs : 1 ≤ s) (hC : 2 ≤ C) (crit : StepDrop.Criterion.{0} s C)
    (k : ℕ) : ∃ m, 2 ≤ m ∧ Reduces s k m := by
  obtain ⟨t,ht,hzero⟩ := Comparison.zero s
  obtain ⟨m,hm,hbudget⟩ := limits s t C (moveExponent hs) (affineExponent s)
    (latticeExponent s) ht hC (moveExponent_two hs) (affineExponent_two s)
    (latticeExponent_two s)
  refine ⟨m,hm,?_⟩
  intro P H₀ H p T sc hT hT' hr E hE
  obtain ⟨hle,⟨b⟩⟩ := hbudget p sc.ge
  cases hE with
  | @intrinsic L M _ _ _ _ _ _ _ _ d e D B π A Q hQ hq g hg =>
    by_cases hi : Function.Injective π
    · exact Or.inl (Ranked.holds (.intrinsic (A.rank_zero hi) hQ hq hg) hzero sc hT hT'
        ((exp_le_exp.mpr hle).trans hr))
    exact Or.inr (positive_node crit b sc hr A hi hQ hq hT hT' hg)

theorem comparison_degree_zero (k : ℕ) :
    ∃ m, 2 ≤ m ∧ Comparison 0 k m := by
  obtain ⟨m,hm,h⟩ := Comparison.zero 0
  refine ⟨m,hm,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  have hzero (x : L) : x = 0 := by
    have hx : x ∈ D.filtration.layer 1 := by rw [D.filtration.one_eq_top]; exact Submodule.mem_top
    rw [show D.filtration.layer 1 = ⊥ from D.filtration.terminal] at hx
    simpa using hx
  have hπ : Function.Injective π := fun x y _ => (hzero x).trans (hzero y).symm
  exact h D B π p hp (A.rank_zero hπ) P H₀ H Q T hP hH hQ hT hq ht hi lo hroom g hg

theorem comparison_of_criterion (s k : ℕ)
    (h : ∃ C, 2 ≤ C ∧ StepDrop.Criterion.{0} s C) :
    ∃ m, 2 ≤ m ∧ Comparison s k m := by
  obtain ⟨C,hC,crit⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact comparison_degree_zero k
  exact kernel_induction s (reduction hs hC crit) k

end Chowla.LocalLift
end
end

-- Chowla.Pair.Comparison
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

/-- The conjugated product construction has all the quantitative and
equivariance properties required by the comparison. -/
theorem products (s : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ Products s a := by
  obtain ⟨a,ha,hcost⟩ := exists_productNiltestBudget_bound
  refine ⟨a,ha,?_⟩
  intro d G r A D hr hA hD hA' hD'
  obtain ⟨T,hT,_,horb,hev,hobs⟩ := Joint.exists_cross G hr A D hA hD hA' hD'
  refine ⟨T,Joint.view (fun _ : Bool => G),hT.mono (hcost r (by linarith)),?_,hobs,hev,?_⟩
  · exact productProjection_smul (fun _ : Bool => G.model)
  · intro i
    rw [horb]
    exact NilpotentLieFiltration.piRealOrbit_project_log (fun _ : Bool => G.model.filtration)
      (fun j => if j then D.orbit else A.orbit) i

/-- Full smallness, avoidance and splitting before using verticality. -/
theorem factorization {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact factor_of_products ha hprod hc h

/-- Nonabelian comparison on one edge with prescribed subgroup criterion. -/
theorem comparison {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact of_products ha hprod hc h

end Chowla.Pair
end
end

-- Chowla.Terminal.Induction
/-! # Induction with uniform degree and complexity losses -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

variable {a b B C : ℝ} {j : ℕ}

/-- The last step of the argument is uniform in the rational geometry
and in the number of vertices of the labelled graph. -/
structure Inputs (F : Filter Scene) : Prop where
  detector : ∀ s : ℕ, NativeDetector s
  vertical : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Chowla.Vertical.Reduction s c
  pair : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Pair.Comparison s c
  scalar : ∀ d : ℕ, Lift.Poly.LipschitzTheorem.{0} (d+1) 1
  alignment : ∀ s : ℕ, 1 ≤ s → ∃ c : ℕ, 2 ≤ c ∧ Forbidden.AlignedBound s c
  projection : ∀ s d : ℕ, 2 ≤ s → Projection F s d
  elimination : ∀ s d : ℕ, 2 ≤ s → Elimination F s d

theorem Inputs.vertical_drop (h : Inputs (scenes a b B C j))
    (hb : 0 < b) (s d k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  by_cases hs : 2 ≤ s
  · obtain ⟨c,_,hc⟩ := h.alignment s (by omega)
    exact Terminal.vertical_drop hb s d k n c hk hn
      (h.elimination s d hs) (h.projection s d hs) hc
  · exact ⟨0,0,Eventually.of_forall (fun _ _ hG => (hs hG.step).elim)⟩

theorem Inputs.descent (h : Inputs (scenes a b B C j))
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) :
    Descent (scenes a b B C j) := by
  intro s d k _
  obtain ⟨A,hA,hc⟩ := h.pair s
  obtain ⟨F,hF,hred⟩ := h.vertical s
  let K := ((k+1)*12+1)*F
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨S,M,hv⟩ := h.vertical_drop (by linarith) s d K A hK (by omega)
  refine ⟨max s S,max K M,hK.trans (le_max_left ..),?_⟩
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 1,hv,
    abelian_of_comparison hGRH ha hb hB hC j (s+1) K (h.scalar (s+1)),
    vertical_cases ha hb hB hC j s d A F k hF hred hc (h.detector s)]
    with D hx hv ha' hcases
  intro G hbad
  rcases hcases G hbad with hscalar | hdrop | ⟨G',hgraph⟩
  · exact (ha' hscalar).elim
  · exact hdrop.mono hx (le_max_left ..) (le_max_left ..)
  · exact (hv G' hgraph).mono hx (le_max_right ..) (le_max_right ..)

theorem all_descent (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b)
    (h : ∀ (a B C : ℝ) (j : ℕ), 0 < a → b ≤ B → 0 < C → Inputs (scenes a b B C j)) :
    AllDescent b := by
  intro a B ha hB
  exact Eventually.of_forall fun j C hC =>
    (h a B C j ha hB hC).descent hGRH ha hb hB hC

end Chowla.Terminal
end
end

-- Chowla.Vertical.Drop
/-! # Descending all invariant modes to one smaller model -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open Module LocalLift RationalFilteredNilmanifold

def dropExponent (s : ℕ) : ℕ := Classical.choose (exists_idealInvariant_niltest_budget.{0,0} s)

theorem dropExponent_two (s : ℕ) : 2 ≤ dropExponent s :=
  (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0,0} s)).1

def dropCost (s : ℕ) (p : ℝ) : ℝ :=
  (quotientHeight p + 2) ^ dropExponent s

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem dropCost_ge (s : ℕ) (hp : 0 ≤ p) : quotientHeight p ≤ dropCost s p :=
  le_power_budget (hp.trans (quotientHeight_ge hp))
    (show 1 ≤ dropExponent s by have := dropExponent_two s; omega)

private theorem dim_lt (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    {n : ℕ} (E : RationalFilteredNilmanifold (G.L ⧸ centralIdeal v hz) s n) : n < d := by
  let I := centralIdeal v hz
  have : Module.Finite ℚ G.L := Module.Finite.of_basis G.model.basis
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := central_mem v hz
    rw [he] at hm
    exact hv (by simpa using hm)
  have hq : finrank ℚ (G.L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ G.L :=
    I.toSubmodule.finrank_quotient_add_finrank
  have h₁ : finrank ℚ G.L = d := by rw [finrank_eq_card_basis G.model.basis,Fintype.card_fin]
  have h₂ : finrank ℚ (G.L ⧸ I) = n := by rw [finrank_eq_card_basis E.basis,Fintype.card_fin]
  omega

/-- A single rational kernel line suffices to descend every retained test.
The block cutoffs, multipliers and words are unchanged. -/
theorem many_drop (v : G.L) (hv : v ≠ 0) (hz : ∀ w : G.L, ⁅v,w⁆ = 0)
    (hp : 0 ≤ p) (hG : G.model.GeometryComplexityLE p)
    (hb : ∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ p)
    (h : D.Many (exp p) (fun u f => ∃ t : Nil G, Native G D.h p u f t ∧ Invariant G v t))
    (hcost : dropCost s p ≤ q) :
    ∃ n < d, ∃ E : Geometry s n,
      E.model.GeometryComplexityLE q ∧ D.Many (exp q) (NativeTest E D.h q) := by
  classical
  let I := centralIdeal v hz
  obtain ⟨n,_,B,hF,hΓ,hB,he⟩ := quotient_model G.model v I rfl hp hG hb
  let : FiniteDimensional ℚ (G.L ⧸ I) := B.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (G.L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (G.L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (G.L ⧸ I)) := realification_moduleTopology_t2 B.basis
  let E : Geometry s n := { L := G.L ⧸ I, model := B }
  have hq := (dropCost_ge s hp).trans hcost
  have hpq := (quotientHeight_ge hp).trans hq
  refine ⟨n,dim_lt (G:=G) v hv hz B,E,GeometryComplexityLE.mono B hB hq,?_⟩
  apply (h.mono (exp_le_exp.mpr hpq)).map
  rintro u f _ ⟨t,ht,hi⟩
  have hI : G.model.filtration.layer (s+1) ≤ I.toSubmodule :=
    by rw [G.model.filtration.terminal]; exact bot_le
  obtain ⟨U,_,hu,hU,_,heval,_⟩ := (Classical.choose_spec (exists_idealInvariant_niltest_budget.{0,0} s)).2
    G.model I hI B hF hΓ t (quotientHeight p) (hp.trans (quotientHeight_ge hp))
    (ht.complexity.mono (quotientHeight_ge hp)) hB (fun i j => he j i) hi
  obtain ⟨l,r,m,hl,hr,hu',hm,hmb,ψ,hψ,hψ',hf⟩ := ht.data
  refine ⟨U,hU.mono hcost,hu.le.trans ht.norm,l,r,m,hl,hr,hu',hm,
    hmb.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun n => ?_⟩
  change f n = if n ∈ Ico l r then ψ n * U.eval (fun _ => n) else 0
  rw [heval,hf]

end Chowla.Vertical
end
end

-- Chowla.Vertical.Reduction
/-! # Uniform vertical reduction at polynomial logarithmic cost -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

open RationalFilteredNilmanifold LocalLift

def kernelCost (p : ℝ) := (frequencyCost ((p+4)^14) + 4)^4

theorem kernelCost_ge {p : ℝ} (hp : 1 ≤ p) : modeCost ((p+4)^14) ≤ kernelCost p := by
  let a := (p+4)^14
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : modeCost a ≤ frequencyCost a := (le_add_of_nonneg_right ha).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hf := ha.trans ((modeCost_ge ha).trans hm)
  exact hm.trans ((show frequencyCost a ≤ frequencyCost a + 4 by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ frequencyCost a + 4) (by decide)))

theorem reduction_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → dropCost s (kernelCost p) ≤ (p+C)^C := by
  let a : Polynomial ℕ := (Polynomial.X + 4)^14
  let b := a^2 + 3*a + 4
  let c := a + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4
  let f := c + a + a^2
  let g := (f + 4)^4
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((((g+3)^51+2)^9 + 2) ^ dropExponent s)
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [dropCost,quotientHeight,kernelCost,frequencyCost,modeCost,a,b,c,f,g,
    Polynomial.eval₂_pow] using h p hp

/-- The terminal trichotomy. The cost is independent of ambient dimension,
the central basis, the number of blocks and the observable list. -/
theorem reduction (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Reduction s C := by
  obtain ⟨C,hC,hcost⟩ := reduction_bound s
  refine ⟨C,hC,?_⟩
  intro d G D p hp hd hy hG h
  let a := (p+4)^14
  have hpa : p ≤ a :=
    (show p ≤ p+4 by linarith).trans (le_self_pow₀ (by linarith : 1 ≤ p+4) (by decide))
  have hp₀ := zero_le_one.trans hp
  have hak : a ≤ kernelCost p := (modeCost_ge (hp₀.trans hpa)).trans (kernelCost_ge hp)
  have hpk := hpa.trans hak
  have hk₀ := hp₀.trans hpk
  have hcost' := hcost p hp₀
  have hkq := ((quotientHeight_ge hk₀).trans (dropCost_ge s hk₀)).trans hcost'
  by_cases hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0
  · exact Or.inl (many_abelian hd hy (many_mono h hpa) (hp.trans hpa)
      (GeometryComplexityLE.mono G.model hG hpa) hcomm ((kernelCost_ge hp).trans hkq))
  rcases many_central hd hy h hp hG hcomm (q:=kernelCost p) le_rfl with
    ⟨v,hv,hz,hb,hm⟩ | ⟨hr,hm⟩
  · exact Or.inr (Or.inl (many_drop v hv hz hk₀
      (GeometryComplexityLE.mono G.model hG hpk) hb hm hcost'))
  · refine Or.inr (Or.inr ⟨hcomm,hr,(hm.mono (exp_le_exp.mpr hkq)).map ?_⟩)
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hkq,ht'⟩

end Chowla.Vertical
end
end
