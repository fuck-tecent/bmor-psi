import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ActivationTransfer
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMeasure
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionMirror
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReadBaseline

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/FrobRead/Propagation.lean -/
section

/- # Propagating a read to a tap

Propagation step in Frobenius read extraction (`r:frobread`). -/

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Analytic lemma. `g n` accounts for powers through the `n`th,
e.g. the max of zero and the corresponding dilates of `f`. -/
private lemma FrobCover.tendsto_deficit {q : ℕ} {f : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hq : 0 < q) (hA : 0 ≤ A)
    (a : Pair) (ha : ∀ P, a P = ⟪v, P⟫_ℝ - A)
    {μ : Measure Plane} (hi : Integrable (fun P => (a P)⁺) μ)
    (g : ℕ → PL)
    (hg0 : ∀ n P, 0 ≤ g n P)
    (hg : ∀ n i : ℕ, i ≤ n → ∀ P, (q : ℝ) ^ i * f (((q : ℝ) ^ i)⁻¹ • P) ≤ g n P) :
    Tendsto (fun n => ∫ P, (a P - g n P)⁺ ∂μ) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero Plane ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · exact fun n => ((a.pl.continuous.sub
      (g n).continuous).max continuous_const).aestronglyMeasurable
  · refine fun n => Eventually.of_forall fun P => ?_
    rw [Real.norm_of_nonneg (posPart_nonneg _)]
    exact max_le_max_right _ (sub_le_self _ (hg0 n P))
  · refine Eventually.of_forall fun P => tendsto_const_nhds.congr' ?_
    simp only [ha]
    rcases le_or_gt ⟪v, P⟫_ℝ A with hP | hP
    · exact Eventually.of_forall fun n =>
        (posPart_eq_zero.mpr (sub_nonpos.mpr ((sub_nonpos.mpr hP).trans (hg0 n P)))).symm
    obtain ⟨i, hip⟩ := h P hP
    rw [real_inner_smul_right, inv_mul_le_iff₀ (by positivity)] at hip
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr
      ((sub_le_self _ hA).trans (hip.trans (hg n i hn P))))).symm

private lemma of_deficits {x y : EReal} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, x ≤ y + d n) : x ≤ y := by
  have ht : Tendsto (fun n => y + d n) atTop (𝓝 (y + (0 : ℝ))) :=
    (EReal.continuousAt_add (p := (y, (0 : ℝ))) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr hd))
  simpa using ge_of_tendsto' ht h

namespace Bose

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {K L X : Type}
    [Field K] [Finite L] [Finite X]

/- Frobenius read extraction (`r:frobread`). For a genuine prime-field
signal with a read satisfying a coverage condition, an exact label copy
can be produced with pressure loss bounded by `A * q / t`. -/
theorem press_frob (T : Bose (ZMod q) L X) (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    {z : L → ZMod q} {f : PL} (hz : T.Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      T.press P t w + (A * q / t : ℝ) := by
  have hcopy := T.press_copy_le_tap P ht w z v hA.le
  rw [Nat.card_eq_fintype_card, ZMod.card] at hcopy
  refine hcopy.trans (add_le_add_left ?_ _)
  -- Dilation by q^i using Frobenius. At fixed scale the max through n
  -- is available for all n.
  let G (i : ℕ) := f.rescale (((q : ℝ) ^ i)⁻¹)
  let g (n : ℕ) := 0 ⊔ finSup (fun i : Fin (n + 1) => G i)
  have h0 (n P') : 0 ≤ g n P' := le_max_left ..
  have hr (n) : T.Read (Signal.C z) (g n) := by
    refine .sup ?_ (.finSup fun i => ?_)
    · simpa only [Pair.pl_zero] using Read.tap (Taps.center (T := T) z)
    · have hzpow : z ^ q ^ (i : ℕ) = z := funext fun l => ZMod.pow_card_pow (z l)
      have hz' := hz.frob q i
      rwa [← map_pow, hzpow] at hz'
  -- Bounding the uncovered deficit by the positive part of the tap,
  -- integrable by the Bose measure calculation.
  let a : Pair := ⟨v, -A⟩
  have ha : a.b < 0 := neg_neg_of_pos hA
  refine of_deficits
    (h.tendsto_deficit (μ := bose t) (Fact.out : q.Prime).pos hA.le
      a (by intro X'; simp only [a, Pair.apply_def, sub_eq_add_neg])
      (integrable_pair_bose t ha) g h0 ?_)
    (fun n => Mask.Law.tap T P ht w a (hr n) (ha.trans_le (h0 n 0)))
  intro n i hi X'
  have hle : G i ≤ g n :=
    le_sup_of_le_right (le_finSup (fun j : Fin (n + 1) => G j) ⟨i, Nat.lt_succ_of_le hi⟩)
  simpa only [G, PL.rescale_apply, div_eq_inv_mul, inv_inv] using hle X'

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Splitting.lean -/
section

/- # Integer splitting theorem: statement

Exact additive bin decomposition, with holding cells and width bounds.
Uniform over previously existing data in the centered label tensor. -/

section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

/- The specification of a binary gate for cells `A,B`. -/
abbrev Binary (K : Type) [Field K] (Q : ℝ) (A B : Cell) : Prop :=
  ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q ^ 4 →
    (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
    Can S (1 / Q ^ 160) fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ A) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ B) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log Q)

/- Splitting availability at size parameter `Q`. -/
structure Splitting (K : Type) [Field K] [NumberField K] (Q : ℝ) : Prop where
  /- Fan split with common walls; the outputs sum in the ring
  itself, not just in a quotient. -/
  split {n : ℕ} (f : Fan n) (hn : n ≤ Q) : ∃ wall : Bin n → Cell,
    (∀ i P, P ∉ f.inside i → Q * ‖P‖ ≤ (wall i).support P) ∧
    ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q →
      (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
      Can S (1 / Q) fun T g (y : T.E → Bin n → 𝓞 K) =>
        (∀ e, ∑ i, y e i = x (g e)) ∧
        (∀ i, T.center.HoldsOn ↑(U ⊔ wall i) (fun e => y e i)) ∧
        ∀ e i, WidthLE (y e i) (h + 10000 * Real.log Q ^ 2)
  /- A binary split with specific tips, for the gap construction. -/
  gap : Binary K Q
    (Cell.seg !₂[3 * Q ^ 10, -(Q ^ 210)])
    (Cell.seg !₂[3 * Q ^ 10,   Q ^ 210])

/- Integer splitting theorem. -/
abbrev SplittingThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ Q ≥ C, Splitting K Q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Spectral.lean -/
section

/- # Spectral slicing

Compose affine cuts on a virtual spectral algebra to decompose each element
linearly among bins. Neither idempotence nor commutation of cuts required. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n) {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

/- Split any operator whose contribution is confined to the path so far. -/
private lemma decompose_aux {path : Finset Plane} {d : ℕ} (h : f.Search path d)
    (a : Module.End k A)
    (ha : ∀ j x, A.spec j (a x) ⊆ A.spec j x ∩ {P | ∀ v ∈ path, 0 ≤ P.coord v}) :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = a x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} := by
  induction h generalizing a with
  | leaf i hi =>
    refine ⟨fun b => if b = i then a else 0, ?_, ?_⟩
    · intro x
      simp [apply_ite (fun l : Module.End k A => l x)]
    intro b j x
    dsimp only
    split
    next e =>
      subst b
      intro P hp
      exact ⟨(ha j x hp).1, fun v hv => (ha j x hp).2 v (hi hv)⟩
    · simp
  | branch v _ _ _ plus minus =>
    obtain ⟨L, R, hLR, hL, hR⟩ := A.split v 0
    obtain ⟨p, hp, hp'⟩ := minus (L.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hL j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq, Momentum.coord_neg]
        simpa using hc
      · exact (ha j x hp0).2 w hw)
    obtain ⟨q, hq, hq'⟩ := plus (R.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hR j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq]; exact hc
      · exact (ha j x hp0).2 w hw)
    refine ⟨fun i => p i + q i, ?_, ?_⟩
    · intro x
      simpa only [LinearMap.add_apply, Finset.sum_add_distrib, hp, hq,
        LinearMap.comp_apply] using hLR (a x)
    · intro i j x
      exact (A.spec_add j (p i x) (q i x)).trans (Set.union_subset (hp' ..) (hq' ..))

/- Decompose the identity into bin operators, compatible with every level of spectra. -/
theorem decompose :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} :=
  decompose_aux f A (f.search (n + 2) (Nat.lt_two_pow_self.le)) LinearMap.id (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Tariff.lean -/
section

/- # Probe costs and depth

Internal axiomatic interface for Theorem `t:prules` (1), (2).
We include the convexity bound for probing a vector at varying common
scales in addition to a fixed probe list. This suffices here.

See `API` for the full interface including `t:prules` (3), (4). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type}

/- Costs of probe requests and resulting state of knowledge.
This interface specifies the rules for this calculus, but not yet
its relation to finite reads and actual tensor prices. -/
structure Tariff (q : ℕ) (T : View Plane E) where
  /- State of knowledge after a batch of probes. -/
  depth : Batch q E → Depth q E
  request {X : Batch q E} {x} {f : PL} : (x, f) ∈ X → (depth X).Has ((depth X).ι x) f
  holds (X) {V x} : T.center.Holds V x →
    (depth X).Has ((depth X).ι x) (fun P ↦ ⟪V, P⟫)
  /- On extending a batch, knowledge of genuine signals persists. (The
  extended algebras themselves need not be mapped into one another.) -/
  persist {X Y x g} (h : X ⊆ Y) :
    (depth X).Has ((depth X).ι x) g → (depth Y).Has ((depth Y).ι x) g
  /- Normalized cost of probing this batch (undefined/default outside
  `Good`, i.e., finite batches of valid probes). -/
  cost : Batch q E → ℝ
  empty : cost ∅ = 0
  mono {X Y} : Good Y → X ⊆ Y → cost X ≤ cost Y
  /- Depth obviates payment for that portion of a new probe. -/
  inc {X x f} {g : Plane → ℝ} : Good X → IsProbe f →
    Measurable g → (∀ P, 0 ≤ g P) →
    (depth X).Has ((depth X).ι x) g →
    cost (insert (x, f) X) ≤ cost X + ∫ P, max (f P - g P) 0 ∂radial
  convex {X f} (hX : Good X) (hf : IsProbe f) {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f)))

namespace Tariff

variable {q : ℕ} {T : View Plane E} (D : Tariff q T)

theorem nonneg {X} (hX : Good X) : 0 ≤ D.cost X :=
  D.empty ▸ D.mono hX (Set.empty_subset X)

/- Increment when adding many probes at the same profile `f`. -/
theorem inc_band {X f} {g : Plane → ℝ}
    (hX : Good X) (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) g) :
    D.cost (X ∪ singleBand x f) ≤
      D.cost X + Nat.card i * ∫ P, max (f P - g P) 0 ∂radial := by
  classical
  cases nonempty_fintype i
  let z : i → (E → ZMod q) × PL := fun a ↦ ((fun e ↦ x e a), f)
  let c := ∫ P, max (f P - g P) 0 ∂radial
  change D.cost (X ∪ Set.range z) ≤ D.cost X + Nat.card i * c
  suffices ∀ s : Finset i,
      D.cost (X ∪ z '' (s : Set i)) ≤ D.cost X + s.card * c by
    simpa [Nat.card_eq_fintype_card] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    have hgood : Good (X ∪ z '' (s : Set i)) :=
      hX.union ((Good.singleBand x hf).subset (Set.image_subset_range _ _))
    exact (D.inc hgood hf hg hg0 (D.persist Set.subset_union_left (hd a))).trans
      (add_le_add_left ih _)

theorem request_band {X f} {i : Type} (x : E → i → ZMod q)
    (h : singleBand x f ⊆ X) (a : i) :
    (D.depth X).Has ((D.depth X).ι (fun e ↦ x e a)) f :=
  D.request (h (singleBand_mem _ _ _))

end Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/API.lean -/
section

/- # Probe rules: specification

Version of Theorem `t:prules` for this proof. For any centered label tensor
(here passed as a View, center implicit) we get a tariff (probe costs and
depth; see `Tariff`) that can be compared to finite read costs and copy
prices.

We need this comparison only in two cases:

1. `t:prules` (3) for probing a vector (at common profiles).
2. `t:prules` (4) for a vector, shared depth bound, single shell and
   single target copy site.

The resulting contract is `Probes.Rulebook`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace

variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E]

/- Probe calculus over the centered `T`, with reference price `J`. -/
structure Rules (J : ColdPrice (ZMod q)) (T : View Plane E)
    extends Tariff q T where
  /- A vector read pays for any subordinate band of probes at a common
  profile, one per vector entry. -/
  compare {i : Type} [Finite i] (x : E → i → ZMod q) {f : PL}
    (hf : IsProbe f) (F : Profile) (h : ∀ P, f P ≤ F P) :
    cost (singleBand x f) ≤ J.readCost T x F
  /- If probes `X` give depth `g` for all components of `x`, an exact copy
  costs at most the probe cost plus deficits of depth on one shell. -/
  complete {X} (hX : Good X)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (depth X).Has ((depth X).ι (fun e ↦ x e a)) g)
    (V : Plane) (ρ : PL) (hh : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy V x) - J.center T ≤
      cost X + Nat.card i * ∫ P in ρ ⁻¹' Set.Icc 1 (q : ℝ), max (⟪V, P⟫ - g P) 0 ∂radial

/- Probe rules required for resonance. -/
def Rulebook : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (J : ColdPrice (ZMod q)),
    ∀ (E : Type) [Finite E] [Nonempty E] (T : View Plane E), Nonempty (Rules J T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Pad.lean -/
section

noncomputable section

open NumberField Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

section

/- Bounded width pad with a small-loss alphabet. -/
structure Pad (K : Type) [Field K] (Q h : ℝ) where
  /- small alphabet (group) -/
  G : Type
  /- large alphabet -/
  H : Type
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  [finiteH : Finite H]
  red : 𝓞 K →+ G
  rep : G → 𝓞 K
  red_rep (g) : red (rep g) = g
  /- encoding of the second piece -/
  tag : 𝓞 K → H
  tag_inj {x y : 𝓞 K} {g g' : G}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : tag (x - rep g) = tag (y - rep g')) :
    x - rep g = y - rep g'
  log_G : log (Nat.card G) ≤ Q ^ 6
  log_H : log (Nat.card H) ≤ log (Nat.card G) + 1 / Q ^ 496
  rep_width (g) : WidthLE (rep g) (h + 1000 * log Q)
  sub_width {x : 𝓞 K} (hx : WidthLE x h) (g) :
    WidthLE (x - rep g) (h + 1000 * log Q)

instance instPadGroupG :
    {K : Type} → [inst : Field K] → {Q h : ℝ} → (self : Pad K Q h) → AddCommGroup self.G :=
  @Pad.groupG

instance instPadFiniteG :
    ∀ {K : Type} [inst : Field K] {Q h : ℝ} (self : Pad K Q h), Finite self.G :=
  @Pad.finiteG

instance instPadFiniteH :
    ∀ {K : Type} [inst : Field K] {Q h : ℝ} (self : Pad K Q h), Finite self.H :=
  @Pad.finiteH

instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Nonempty P.H :=
  ⟨P.tag 0⟩

end

/- ## The two alphabets -/

variable (K : Type) [Field K] [NumberField K]

private abbrev Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

private abbrev coord := (RingOfIntegers.basis K).equivFun

/- Basis-coordinate reduction modulo `L`. -/
private def reduce (L : ℕ) : 𝓞 K →+ (Idx K → ZMod L) where
  toFun x i := coord K x i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

variable {K}

/- Representatives with coordinates in `[0,L)` (for `L ≠ 0`). -/
private def repr {L : ℕ} (g : Idx K → ZMod L) : 𝓞 K :=
  (coord K).symm (fun i => (g i).val)

variable {L : ℕ} [NeZero L]

private lemma reduce_repr (g : Idx K → ZMod L) :
    reduce K L (repr g) = g := by
  ext i
  change (coord K (repr g) i : ZMod L) = _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma repr_width (g : Idx K → ZMod L) :
    WidthLE (repr g) (log L + widthCoordCost K) := by
  apply WidthLE.of_coord
  intro i
  rw [exp_log (Nat.cast_pos.mpr (NeZero.pos L)), ← Module.Basis.equivFun_apply]
  change |(coord K (repr g) i : ℝ)| ≤ _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (g i).val_lt.le

/- For the second piece, simply reduce modulo a slightly larger `M`. -/
private lemma tag_inj {h : ℝ} {M : ℕ} (hM : L + 2 * exp (h + widthCoordCost K) ≤ M)
    {x y : 𝓞 K} {g g' : Idx K → ZMod L}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : reduce K M (x - repr g) = reduce K M (y - repr g')) :
    x - repr g = y - repr g' := by
  apply (coord K).injective
  ext i
  rw [← sub_eq_zero]
  apply Int.eq_zero_of_abs_lt_dvd (m := M)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun e i
  · have eval {z : 𝓞 K} (hz : WidthLE z h) :
        |(coord K z i : ℝ)| ≤ exp (h + widthCoordCost K) := by
      simpa [coord, Module.Basis.equivFun_apply] using hz.coord i
    rw [← Int.cast_lt (R := ℝ)]
    simp only [repr, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    have hv (z : ZMod L) : (z.val : ℝ) ∈ Set.Ico 0 (L : ℝ) :=
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr z.val_lt⟩
    obtain ⟨_, _⟩ := abs_le.mp (eval hx)
    obtain ⟨_, _⟩ := abs_le.mp (eval hy)
    obtain ⟨_, _⟩ := hv (g i)
    obtain ⟨_, _⟩ := hv (g' i)
    rw [abs_lt]
    constructor <;> linarith

/- ## Parameters -/

/- Choose `M` to extend `L` by twice the coordinate allowance, rounded up.
`L` is made sufficiently large for the log discrepancy to be tiny. -/
private lemma lengths {Q C h : ℝ} (hQ : 1000 ≤ Q)
    (hC : 0 < C) (hCQ : C ≤ log Q) (hh : 0 ≤ h) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ L + 2 * exp (h + C) ≤ M ∧
      log L ≤ h + 499 * log Q ∧ log M - log L ≤ 1 / Q ^ 497 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  let t := exp (h + C)
  have t1 : 1 ≤ t := one_le_exp (by linarith)
  let L := ⌈3 * t * Q ^ 497⌉₊
  let M := ⌈L + 2 * t⌉₊
  have l : 0 < L := by unfold L; positivity
  have m : 0 < M := by unfold M; positivity
  have l' : 0 < (L : ℝ) := Nat.cast_pos.mpr l
  have m' : 0 < (M : ℝ) := Nat.cast_pos.mpr m
  refine ⟨L, M, l, m, Nat.le_ceil _, ?_, ?_⟩
  · rw [log_le_iff_le_exp l']
    calc
      (L : ℝ) ≤ 3 * t * Q ^ 497 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 4 * t * Q ^ 497 := by
        linarith only [one_le_mul_of_one_le_of_one_le t1 (one_le_pow₀ (n := 497) q1)]
      _ ≤ Q * t * Q ^ 497 := by gcongr; linarith
      _ = exp (log Q + (h + C) + (497 : ℕ) * log Q) := by
        rw [exp_add, exp_add, exp_nat_mul, exp_log q0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith)
  · rw [← log_div m'.ne' l'.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one l'.ne', div_le_div_iff₀ l' (by positivity), one_mul]
    have me : (M : ℝ) < L + 2 * t + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ 3 * t * Q ^ 497 := by gcongr; linarith
      _ ≤ L := Nat.le_ceil _

variable (K)

private lemma log_card (n : ℕ) :
    log (Nat.card (Idx K → ZMod n)) = Nat.card (Idx K) * log n := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, log_pow]

/- Bounded-width pads exist. -/
theorem pads_exist :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ {h}, 0 ≤ h → h ≤ Q ^ 4 → Nonempty (Pad K Q h) := by
  refine ⟨max 1000 (max (exp (widthCoordCost K)) (Nat.card (Idx K))), ?_⟩
  intro Q hQ h h0 h4
  obtain ⟨q, hw⟩ := max_le_iff.mp hQ
  obtain ⟨hc, hd⟩ := max_le_iff.mp hw
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  have qlog : 0 ≤ log Q := log_nonneg q1
  have q2 : log 2 ≤ log Q := log_le_log (by norm_num) (by linarith)
  have c := (le_log_iff_exp_le q0).mpr hc
  obtain ⟨L, M, hl, hm, hM, hL, hgap⟩ := lengths q (widthCoordCost_pos K) c h0
  have : NeZero L := ⟨hl.ne'⟩
  have : NeZero M := ⟨hm.ne'⟩
  refine ⟨{
    G := Idx K → ZMod L
    H := Idx K → ZMod M
    red := reduce K L
    rep := repr
    red_rep := reduce_repr
    tag := reduce K M
    tag_inj := tag_inj hM
    log_G := ?_
    log_H := ?_
    rep_width g := (repr_width g).mono (by linarith)
    sub_width := ?_
  }⟩
  · rw [log_card, pow_succ Q 5, pow_succ' Q 4, mul_comm _ (log L)]
    have : log Q ≤ Q ^ 4 :=
      (log_le_self q0.le).trans (le_self_pow₀ q1 (by decide))
    have lm : log L ≤ 500 * Q ^ 4 := by linarith
    exact mul_le_mul (lm.trans (by gcongr; linarith)) hd (by positivity) (by positivity)
  · rw [log_card, log_card, add_comm, ← sub_le_iff_le_add, ← mul_sub]
    calc
      _ ≤ Nat.card (Idx K) * (1 / Q ^ 497) := by gcongr
      _ ≤ Q * (1 / Q ^ 497) := by gcongr
      _ = 1 / Q ^ 496 := by field_simp
  · intro x hx g
    apply (hx.sub (repr_width g)).mono
    rw [← max_add_add_right, max_le_iff]
    constructor <;> linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Presentation.lean -/
section

/- # Pricing the revealed tensor as the twist

Connect the presentations of the tensor in Theorem `t:mirrorbound`: prices via the
views of the central labels, and the explicit raw tensor given by twisting. We work
in nats here. -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Raw tensor after the reveal at site `b`. -/
abbrev rawAfter (q : ℕ) [Fact q.Prime] (n : ℕ) (S K₁ : Finset Plane)
    (b : Plane) : Raw (ZMod q) Plane :=
  Twist.mirrorRaw (ZMod q) (Subtype.val : K₁ → Plane) b S (ZMod q) n

variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane}

/- Place the labels into the explicit tensor coordinates. -/
def place (S K₁ : Finset Plane) (p : (Fin n → ZMod q) × (Equiv.Perm (Fin n))) :
    (Option K₁ → (Fin n → ZMod q)) × (S → (Equiv.Perm (Fin n))) :=
  (fun i => i.elim (permuted p) (fun _ => p.1), fun _ => p.2)

omit [Fact q.Prime] in
/- Equality at the origin already determines the whole label by shared controls. -/
lemma base_center (hs : 0 ∈ S) (hk : 0 ∈ K₁) :
    (baseView q n S K₁).center = baseView q n S K₁ :=
  sup_eq_left.mpr (by
    rintro s p p' ⟨hw, hp⟩ rfl
    exact Prod.ext (hw hk) (hp hs))

lemma place_view (b : Plane) :
    (rawAfter q n S K₁ b).lay.view.comap (place S K₁) =
    baseView q n S K₁ ⊔ View.copy b permuted := by
  refine View.ext fun s p p' => ?_
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨⟨fun h => hw (some ⟨s, h⟩) rfl, fun h => hp ⟨s, h⟩ rfl⟩, hw none⟩
  · rintro ⟨⟨hw, hp⟩, hb⟩
    constructor
    · rintro (_ | i) he
      · exact hb he
      · exact hw (he ▸ i.property)
    · intro i he
      exact hp (he ▸ i.property)

omit [Fact q.Prime] in
lemma place_eq (x : Option K₁ → (Fin n → ZMod q)) (y : S → (Equiv.Perm (Fin n))) (Y : (Fin n → ZMod q)) (π : (Equiv.Perm (Fin n))) :
    place S K₁ (Y, π) = (x, y) ↔
      Y = x none ∘ π ∧ (∀ i, x none ∘ π = x (some i)) ∧ y = (fun _ => π) := by
  constructor
  · intro h
    obtain rfl : (place S K₁ (Y, π)).1 = x := congrArg Prod.fst h
    obtain rfl : (place S K₁ (Y, π)).2 = y := congrArg Prod.snd h
    simp [place, permuted, Function.comp_assoc]
  · rintro ⟨rfl, hi, rfl⟩
    refine Prod.ext (funext ?_) rfl
    rintro (_ | i)
    · simp [place, permuted, Function.comp_assoc]
    exact hi i

/- Pushforward of coefficients reproduces the sum over permutations exactly:
for fixed permutation, the original word is forced by the permuted one. -/
lemma push_place (b : Plane) :
    View.push (place S K₁) 1 = (rawAfter q n S K₁ b).val := by
  funext ⟨x, y⟩
  rw [View.push_apply, Fintype.sum_prod_type_right]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  simp only [place_eq, ite_and, Pi.one_apply, tmul_apply]
  rw [Fintype.sum_ite_eq']
  split_ifs <;> simp

/- Price after reveal. -/
theorem center_after (J : PlanePrice (trivAV (ZMod q)))
    (hs : 0 ∈ S) (hk : 0 ∈ K₁) (b : Plane) :
    J.center (baseView q n S K₁ ⊔ View.copy b permuted) =
    J.real (rawAfter q n S K₁ b).lay (rawAfter q n S K₁ b).val := by
  unfold Price.center FlexPrice.real
  rw [View.center_sup_left, base_center hs hk,
    J.cost_realize _ _ (place_view b), push_place b]

/- Price before reveal. -/
theorem center_base (J : PlanePrice (trivAV (ZMod q)))
    (hs : 0 ∈ S) (hk : 0 ∈ K₁) :
    J.center (baseView q n S K₁) =
    Flat.width K₁ * (n * Real.log q) + Flat.width S * Real.log (Nat.card (Equiv.Perm (Fin n))) := by
  let Y := View.copies K₁ (id : (Fin n → ZMod q) → (Fin n → ZMod q))
  let P := View.copies S (id : (Equiv.Perm (Fin n)) → (Equiv.Perm (Fin n)))
  rw [Price.center, base_center hs hk]
  rw [show baseView q n S K₁ = Y.prod P by rfl, J.cost_prod_one Y P]
  rw [J.cost_copies ⟨0, hk⟩, J.cost_copies ⟨0, hs⟩, ← WithBot.coe_add, WithBot.unbotD_coe]
  simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistWire.lean -/
section

/- # Wire witness

Price estimates from the restriction in `systems` and from the capacity
bound. We run the main construction with wire dimension twice the vector
dimension, and compare to powers of an arbitrary wire later. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K : Type} [Field K] {S : Finset Plane}

section Comparison

variable {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane} {t : Obj K (Pages S) → ℝ} (h : CoreLaws p t)
include h

/- Upper bound by routing through the origin. -/
lemma wire_upper (hS : Controls S) (hp : p.d = dist) (D : Type) [Finite D] [Nonempty D] :
    t (spanWire K S D).obj ≤ 2 * bits D := by
  let x := (Raw.edge K tip 0 D).obj
  have hx : x ≠ 0 := Raw.edge_ne _ _ _ _
  have e : t (Obj.map (page1 S) x) = p x := by
    simpa [h.one] using h.mul_page1 one_ne_zero hx
  have r : (Obj.map (page1 S) x * Obj.map (page2 S) x).Res (spanWire K S D).obj := by
    simp only [x, ← Raw.map_obj, Raw.map_edge, ← page_eq hS.origin]
    exact edge_route _ _ _ _
  apply (h.res r).trans
  rw [h.mul_page2 (by simpa using hx) hx, e]
  simp [x, p.edge, hp, two_mul]

private lemma t_nonneg (x) : 0 ≤ t x :=
  h.zero.ge.trans (h.res (.zero x))

/- If dimension D costs r per bit, arbitrary wire price has a linear bound
with slope r. -/
lemma wire_compare (D : Type) [Finite D] [Nonempty D] (hD : 0 < bits D)
    (E : Type) [Finite E] [Nonempty E] :
    t (spanWire K S E).obj ≤
      (bits E + bits D) * (t (spanWire K S D).obj / bits D) := by
  have pw (x) (n : ℕ) : t (x^n) ≤ n * t x := by
    induction n with
    | zero => simp [h.one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (h.mul_le _ _).trans (by gcongr)
  let b := ⌈bits E / bits D⌉₊
  have res : ((spanWire K S D).obj ^ b).Res (spanWire K S E).obj := by
    unfold spanWire
    rw [Raw.edge_pow, Raw.edge_label, Raw.edge_label]
    apply Raw.label_le_bits
    rw [bits_fun, Nat.card_fin, ← div_le_iff₀ hD]
    exact Nat.le_ceil _
  have hb : (b : ℝ) ≤ bits E / bits D + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg _) hD.le)).le
  apply ((h.res res).trans (pw _ _)).trans
  rw [mul_div_left_comm, mul_comm _ ((_ + _) / _), add_div, div_self hD.ne']
  exact mul_le_mul_of_nonneg_right hb (t_nonneg h _)

end Comparison

section TypeEstimate

variable [PriceCorrespondence] [Finite K] [Nonempty ↥S]
variable {I X : Type} [Finite I] [Finite X] [Nonempty X]
variable (copy : CopyLaw) (htip : tip ∉ S) (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane)
include copy htip

/- Estimate via an individual type. -/
lemma wire_type (v : I → X → K) {n : ℕ} (hn : 0 < n)
    (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    2 * (p (cvType S v t) - wid p S * bits (WordsOf t)) ≤
      n * twistPrice p (spanWire K S (X ⊕ X)).obj := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨A, _, _, π, res⟩ := systems htip v t
  have hc := cost_le p copy π (spanWire K S (X ⊕ X)).obj
  have ne : (spanWire K S (X ⊕ X)).obj ≠ 0 := Raw.edge_ne _ _ _ _
  rw [cost_eq _ _ ne, bits_prod, bits_fun, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] at hc
  have h := p.res res
  rw [p.pow, p.pow, Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card A)
  linarith only [hc, h]

/- Controlled vector prices give wire lower bounds. -/
lemma wire_cv [Nonempty I] (v : I → X → K) (h : cv S v ≠ 0) :
    2 * (p (cv S v) - wid p S * bits I) ≤ twistPrice p (spanWire K S (X ⊕ X)).obj := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, t, _, ht⟩ := cv_select S v h p (half_pos hε)
  have hb : bits (WordsOf t) ≤ n * bits I := by
    let := Fintype.ofFinite I
    rw [show (n:ℝ) = Nat.card (Fin n) by simp, ← bits_fun, bits_le_iff, rpow_bits,
      Nat.cast_le]
    exact Fintype.card_subtype_le _
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ wid p S from p.width_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hb', ht, wire_type copy htip p v hn t]

end TypeEstimate

lemma cv_eq_controlled (S : Finset Plane) {I X : Type} [Fintype I] [Finite X]
    (v : I → X → K) : cv S v = Capacity.controlled S v := by
  rw [cv, tagObj, Capacity.controlled, Raw.obj_eq]
  refine Or.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2, h.1⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag S v (x, r) = ∑ i, if r = fun _ => i then v i x else 0
  simp [tag, finsum_eq_sum_of_fintype]

variable [PriceCorrespondence] [Finite K]

/- Wire witness `t:wire`. -/
lemma wire_price (copy : CopyLaw) (cap : Capacity.ControlledVectors)
    (hS : Controls S) (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) (hp : p.d = dist)
    (D : Type) [Finite D] [Nonempty D] :
    twistPrice p (spanWire K S D).obj = 2 * bits D := by
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  have h := twistPrice_laws (S := S) p copy
  refine le_antisymm (wire_upper h hS hp D) ?_
  rcases (bits_nonneg D).eq_or_lt with hz | hD
  · rw [← hz, mul_zero]
    exact t_nonneg h _
  let r := twistPrice p (spanWire K S D).obj / bits D
  rw [← le_div_iff₀ hD]
  by_contra! hr : r < 2
  -- Choose epsilon so the controlled vector rate would exceed r/2,
  -- then sufficiently large dimension to absorb doubling and rounding.
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 2 * (1 - ε) - r :=
    ⟨(2 - r) / 4, by linarith, by linarith⟩
  let bound := (1 + bits D) * r / (2 * (1 - ε) - r)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2:ℝ) ^ bound)
  have hK : ¬ NumberField K := fun _ => not_finite K
  obtain ⟨I, X, _, _, _, _, hcard, v, hv, hc⟩ := cap hK hS p hp ε hε N
  have hX : (1 + bits D) * r < bits X * (2 * (1 - ε) - r) := by
    rw [← div_lt_iff₀ hgap, ← not_le, bits_le_iff, not_le]
    exact hN.trans_le (by exact_mod_cast hcard)
  have be : bits (X ⊕ X) = 1 + bits X := by
    rw [bits_eq, bits_eq, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) (by positivity)]
    norm_num
  rw [← cv_eq_controlled] at hv hc
  have hwire : 2 * (p (cv S v) - wid p S * bits I) ≤ (1 + bits X + bits D) * r := by
    rw [← be]
    exact (wire_cv copy hS.tip_notMem p v hv).trans (wire_compare h D hD _)
  linarith only [hwire, hc, hX]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/FitAddPoint.lean -/
section

/- # Adding a point: fitting the spectral constraints

Interface for the first application of the fitting argument (ERH manuscript Lemma
`t:capacity`). Sites of type `Option Plane` are interpreted so that `some` embeds the
original plane, and `none` is the new point. -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Extend price `p` on the plane by a point whose distance to `tip` is at most `M`, and
whose addition to the controls `S` does not increase their width.

It suffices that the upper bounds obtained by multiplying the corresponding constraints
(the `M` bound for a binary wire, `wid p S` bound for a binary shared label, old-site
prices) pay for any individual old-site tensor they can produce by ordinary restriction.

Over finite fields or, more generally, fields which are not number fields (we will need
an ordinary-restriction comparison consequence of pointwise price comparisons; cf. the
`TensorPrice` conventions for `Price`). -/
def AddPoint : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane, p.d = dist →
      ∀ M : ℝ,
        (∀ x y : Obj K Plane, x ≠ 0 → y ≠ 0 → ∀ a b : ℕ,
          (Obj.map some y *
            (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
            (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x) →
          p x ≤ p y + a * wid p S + b * M) →
        ∃ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K (Option Plane),
          q.pull some = p ∧
          wid q (insert none (S.image some)) ≤ wid p S ∧
          q.d none (some tip) ≤ M

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacityCone.lean -/
section

noncomputable section

open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence Tensor OAI.LinearAlgebra.SpectralBooks
open scoped Classical RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

lemma width_inc {A : Finset Plane} (hA : A.Nonempty) (v : Plane) :
    Flat.width (insert v A) - Flat.width A =
    Real.sqrt (2 * Real.pi) * ∫ u, max (⟪u, v⟫ - support A hA u) 0 ∂stdGaussian Plane := by
  rw [Flat.width, Flat.width, dite_eq_left hA, dite_eq_left (Finset.insert_nonempty ..)]
  change meanWidth _ _ - meanWidth _ _ = _
  have h := meanWidth_insert_smul_sub A hA v zero_le_one
  have dc : (fun a b : Plane => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Plane) :=
    Subsingleton.elim _ _
  rw [dc] at h
  simpa using h

lemma width_inc_eq {A : Finset Plane} (hA : A.Nonempty) (S : Finset Plane) (v : Plane)
    (h : ∀ u : Plane, support A hA u < ⟪u, v⟫ → ∀ x ∈ S, ⟪u, x⟫ ≤ support A hA u) :
    Flat.width (insert v A) - Flat.width A =
      Flat.width (insert v (A ∪ S)) - Flat.width (A ∪ S) := by
  have hB : (A ∪ S).Nonempty := hA.mono Finset.subset_union_left
  rw [width_inc hA, width_inc hB]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp only
  have hle : support A hA u ≤ support _ hB u := by
    exact Finset.sup'_le hA _ fun x hx =>
      (A ∪ S).le_sup' (fun x => ⟪u, x⟫) (Finset.mem_union_left _ hx)
  rcases lt_or_ge (support A hA u) ⟪u, v⟫ with hlt | hge
  · have eq : support A hA u = support _ hB u := by
      apply hle.antisymm
      apply Finset.sup'_le hB
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact A.le_sup' (fun x => ⟪u, x⟫) hx
      · exact h _ hlt _ hx
    rw [eq]
  · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr (hge.trans hle))]

lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma cone {a u : Plane} {δ ε s : ℝ} (hδ : 0 < δ) (hs : |s| = 1)
    (hl : ⟪u, a⟫ < ⟪u, a + δ • !₂[s, ε]⟫)
    (hr : ⟪u, a + δ • !₂[2 * s, (0 : ℝ)]⟫ < ⟪u, a + δ • !₂[s, ε]⟫) :
    |u 0| < ε * u 1 := by
  rw [inner_add_right, real_inner_smul_right, lt_add_iff_pos_right] at hl
  rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hδ] at hr
  replace hl := pos_of_mul_pos_right hl hδ.le
  simp [inner_plane] at hl hr
  rw [← mul_one |u 0|, ← hs, ← abs_mul, abs_lt]
  constructor <;> linarith

lemma dominate {S : Finset Plane} (hS : Controls S) (a : Plane) (ha : 0 < a 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Plane, |u 0| < ε * u 1 → ∀ x ∈ S, ⟪u, x⟫ ≤ ⟪u, a⟫ := by
  obtain ⟨M, hM⟩ := (S.finite_toSet.image (fun x => |x 0 - a 0|)).bddAbove
  have hM' : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨0, hS.origin, rfl⟩)
  refine ⟨a 1 / (M + 1), by positivity, ?_⟩
  intro u hu x hx
  have hy : 0 < u 1 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hu) (by positivity)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hu
  have h : u 0 * (x 0 - a 0) ≤ a 1 * u 1 :=
    calc
      _ ≤ |u 0 * (x 0 - a 0)| := le_abs_self _
      _ ≤ |u 0| * (M + 1) := by
        rw [abs_mul]
        gcongr
        exact (hM ⟨x, hx, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)
      _ ≤ _ := hu.le
  rw [inner_plane, inner_plane]
  linear_combination h + u 1 * hS.lower x hx

/- Cone increment equality on the pair `a,b`. -/
lemma cone_increment {S : Finset Plane} (hS : Controls S) (a : Plane) (ha : 0 < a 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, |s| = 1 →
      let b := a + δ • !₂[2 * s, 0]
      let c := a + δ • !₂[s, ε]
      Flat.width {c, a, b} - Flat.width {a, b} =
        Flat.width (insert c ({a, b} ∪ S)) - Flat.width ({a, b} ∪ S) := by
  obtain ⟨ε, hε, h⟩ := dominate hS a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ s hs b c
  apply width_inc_eq (Finset.insert_nonempty ..)
  intro u hu x hx
  have hl (z : Plane) (hz : z ∈ ({a, b} : Finset Plane)) :
      ⟪u, z⟫ ≤ support {a, b} (Finset.insert_nonempty ..) u :=
    Finset.le_sup' (fun x => ⟪u, x⟫) hz
  have ha' := hl a (by simp)
  exact (h u (cone hδ hs (ha'.trans_lt hu) ((hl b (by simp)).trans_lt hu)) x hx).trans ha'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacityVertical.lean -/
section

/- # From upward steps to a vertical bound

We do the calculus part of the controlled vectors geometry. For the squared
distance to an outer point, it suffices that at each upper-half-plane point there's
a symmetric pair of tilted horizontal steps on which the average doesn't decrease.
Differentiating forces upward derivative nonnegative, hence quantitative gain a
unit above by CAT(0). -/

noncomputable section

open MeasureTheory Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel
open scoped Topology unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

/- There are upward directions with no drop on average at `a`. -/
def UpSteps (g : Plane → ℝ) (a : Plane) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    g a + g a ≤ g (a + δ • !₂[1, ε]) + g (a + δ • !₂[-1, ε])

lemma derivative_nonneg {g : Plane → ℝ} {a : Plane} {D : Plane →L[ℝ] ℝ}
    (h : UpSteps g a) (hd : HasFDerivAt g D a) : 0 ≤ D tip := by
  obtain ⟨ε, hε, H⟩ := h
  have sum : 0 ≤ D !₂[1, ε] + D !₂[-1, ε] := by
    have t := fun z => (hd.hasLineDerivAt z).tendsto_slope_zero_right
    apply ge_of_tendsto ((t _).add (t _))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← smul_add]
    exact smul_nonneg (inv_nonneg.mpr (le_of_lt hδ)) (by linarith [H δ hδ])
  have he : !₂[1, ε] + !₂[-1, ε] = (ε + ε) • tip := by
    ext i; fin_cases i <;> simp
  rw [← map_add, he, map_smul, smul_eq_mul] at sum
  exact nonneg_of_mul_nonneg_right sum (by positivity)

variable {X : Type} [MetricSpace X] [CAT.Space X] {f : Plane → X}

lemma sq_shift (hf : Isometry f) (o : X) (a : Plane) (t : I) :
    dist o (f (a + (t : ℝ) • tip)) ^ 2 ≤
      (1 - (t : ℝ)) * dist o (f a) ^ 2 + t * dist o (f (a + tip)) ^ 2 - (1 - (t : ℝ)) * t := by
  have d : dist (f a) (f (a + tip)) = 1 := by
    rw [hf.dist_eq, dist_self_add_right, norm_tip]
  have e : f (a + (t : ℝ) • tip) = CAT.chord (f a) (f (a + tip)) t := by
    apply CAT.eq_chord
    · rw [d, hf.dist_eq, dist_self_add_left, norm_smul, norm_tip, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
    · rw [d, hf.dist_eq, dist_add_left, dist_comm, dist_eq_norm,
        show tip - (t : ℝ) • tip = (1 - (t : ℝ)) • tip by rw [sub_smul, one_smul],
        norm_smul, norm_tip, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  rw [e]
  simpa only [d, one_pow, mul_one] using CAT.cn (f a) (f (a + tip)) t o

lemma shift_ge_one (hf : Isometry f) (o : X) (a : Plane)
    (h : UpSteps (fun z => dist o (f z) ^ 2) a)
    (hd : DifferentiableAt ℝ (fun z => dist o (f z)) a) :
    1 ≤ dist o (f (a + tip)) := by
  let g (z) := dist o (f z) ^ 2
  let D := fderiv ℝ g a
  have hd' : HasFDerivAt g D a := (hd.pow 2).hasFDerivAt
  have hder : D tip + g a + (1 - 0) ≤ g (a + tip) := by
    apply le_of_tendsto ((((hd'.hasLineDerivAt tip).tendsto_slope_zero_right).add_const _).add
      (tendsto_const_nhds.sub nhdsWithin_le_nhds))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [smul_eq_mul, ← le_sub_iff_add_le, ← le_sub_iff_add_le, inv_mul_le_iff₀ ht.1]
    dsimp only [g]
    linear_combination sq_shift hf o a ⟨t, ht.1.le, ht.2⟩
  apply le_of_sq_le_sq _ dist_nonneg
  change 1 ^ 2 ≤ g (a + tip)
  linarith [derivative_nonneg h hd', show 0 ≤ g a from sq_nonneg _]

lemma vertical (hf : Isometry f) (o : X)
    (h : ∀ a : Plane, 0 < a 1 → UpSteps (fun z => dist o (f z) ^ 2) a) :
    1 ≤ dist o (f tip) := by
  let U := {a : Plane | 0 < a 1}
  let E := {a | DifferentiableAt ℝ (fun z => dist o (f z)) a}
  let F := {a | 1 ≤ dist o (f (a + tip))}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hE : Dense E :=
    Measure.dense_of_ae (μ := volume)
      ((LipschitzWith.dist_right o).comp hf.lipschitzWith).ae_differentiableAt
  have hF : IsClosed F :=
    isClosed_le continuous_const (continuous_const.dist
      (hf.continuous.comp (continuous_id.add continuous_const)))
  have sub : closure (U ∩ E) ⊆ F :=
    closure_minimal (fun a ha => shift_ge_one hf o a (h a ha.1) ha.2) hF
  have h0 : (0 : Plane) ∈ F := by
    rw [← zero_smul ℝ tip]
    refine hF.mem_of_tendsto (show Tendsto (fun t : ℝ => t • tip) (𝓝[>] 0) _
      from Continuous.continuousWithinAt (by fun_prop)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub (hU.inter_closure ⟨by simpa [U] using (show 0 < t from ht), hE _⟩)
  simpa [F] using h0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacityExchange.lean -/
section

/- # Exchange forces separation

Here is the controlled vectors geometry bound (paragraph after proving the metric
extension claim within ERH `t:capacity`). We follow the cone increment exchange of the
manuscript. To extract angles, instead of passing to a tangent extension at a point of
the upper half-plane, we use two symmetric tilted steps at once. Submodularity and
the semiperimeter bound then suffice at finite scale: for `z` on the chord `a` to `o`,
and `c,c'` the tilted steps from `a`, we get
`dist a c + dist a c' ≤ dist c z + dist c' z`.
Using symmetry, we can then apply CAT(0) comparison for squared distances. -/

noncomputable section

open Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Topology unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K X : Type} [Field K] [DecidableEq X]

/- Marginal width. -/
def inc (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) (z : X) (A : Finset X) := wid p (insert z A) - wid p A

variable [WidthLaw] {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X} {S : Finset X}

lemma diminish {A B : Finset X} {z : X} (ha : A.Nonempty) (h : A ⊆ B) :
    inc p z B ≤ inc p z A :=
  WidthLaw.increment p ha h z

lemma exchange {a b c z : X} (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (hf : inc p z ({a, b} ∪ S) ≤ 0) :
    inc p z {a, b} ≤ inc p z {a, c} := by
  have e : inc p c {a, b} ≤ inc p c {z, a, b} :=
    calc
      _ = _ := h
      _ ≤ inc p c (insert z ({a, b} ∪ S)) := sub_le_sub
        (WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))
        (sub_nonpos.mp hf)
      _ ≤ _ := diminish (Finset.insert_nonempty ..)
        (Finset.insert_subset_insert _ Finset.subset_union_left)
  calc
    _ ≤ inc p z {c, a, b} := by
      unfold inc at *
      rw [Finset.insert_comm c z] at e
      linarith only [e]
    _ ≤ inc p z {a, c} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])

variable [MetricSpace X] (hd : p.d = dist)
include hd

lemma inc_le (a c z : X) :
    inc p z {a, c} ≤ (dist z a - dist a c + dist c z) / 2 := by
  have h := WidthLaw.triple p z a c
  rw [hd] at h
  rw [inc, WidthLaw.pair, hd]
  linarith only [h]

lemma opposite {a b b' : X} (hb : dist b b' = dist a b + dist a b') (z : X) :
    dist z a ≤ inc p z {a, b} + inc p z {a, b'} := by
  let A : Finset X := {z, a, b}
  let A' : Finset X := {z, a, b'}
  have hcap : {z, a} ⊆ A ∩ A' := by simp [A, A', Finset.insert_subset_iff]
  have hcup : {b, b'} ⊆ A ∪ A' := by simp [A, A', Finset.insert_subset_iff]
  have h := (add_le_add (WidthLaw.mono p hcup) (WidthLaw.mono p hcap)).trans
    (WidthLaw.submod p ((Finset.insert_nonempty ..).mono hcap))
  rw [WidthLaw.pair, WidthLaw.pair, hd, hb] at h
  rw [inc, inc, WidthLaw.pair, WidthLaw.pair, hd]
  dsimp only [A, A'] at h
  linarith only [h]

variable [CAT.Space X] {o : X} (hS : S.Nonempty) (ho : inc p o S ≤ 0)
include hS ho

lemma free (a b : X) (t : I) :
    inc p (CAT.chord a o t) ({a, b} ∪ S) ≤ 0 := by
  have hop : wid p (insert o ({a, b} ∪ S)) ≤ wid p ({a, b} ∪ S) :=
    sub_nonpos.mp ((diminish hS Finset.subset_union_right).trans ho)
  calc
    _ ≤ inc p (CAT.chord a o t) (insert o ({a, b} ∪ S)) := sub_le_sub
      (WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert ..))) hop
    _ ≤ inc p (CAT.chord a o t) {a, o} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
    _ ≤ 0 := (inc_le hd ..).trans (by
      rw [CAT.dist_chord_left, dist_comm o, CAT.dist_chord_right]
      exact le_of_eq (by ring))

lemma two_steps {a b b' c c' : X}
    (hb : dist b b' = dist a b + dist a b')
    (hc : dist a c = dist a c')
    (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (h' : inc p c' {a, b'} = inc p c' ({a, b'} ∪ S)) :
    dist o a ^ 2 + dist o a ^ 2 ≤ dist o c ^ 2 + dist o c' ^ 2 := by
  -- Exchange puts a lower bound on the sum of distances to the chord.
  have lower (t : I) :
      dist c a ^ 2 + dist c' a ^ 2 ≤
      dist c (CAT.chord a o t) ^ 2 + dist c' (CAT.chord a o t) ^ 2 := by
    let z := CAT.chord a o t
    have lo : dist a c + dist a c' ≤ dist c z + dist c' z := by
      have i := (exchange h (free hd hS ho _ _ t)).trans (inc_le hd a c z)
      have j := (exchange h' (free hd hS ho _ _ t)).trans (inc_le hd a c' z)
      linear_combination 2 * i + 2 * j + 2 * opposite hd hb z
    rw [hc] at lo
    rw [dist_comm c a, dist_comm c' a, hc]
    linarith only [pow_le_pow_left₀ (by positivity) lo 2,
      sq_nonneg (dist c z - dist c' z)]
  -- Compare to CAT(0), divide by the chord parameter and let it go to zero.
  rw [dist_comm o a, dist_comm o c, dist_comm o c']
  suffices 2 * (1 - 0) * dist a o ^ 2 ≤ dist c o ^ 2 + dist c' o ^ 2 by
    linarith only [this]
  apply le_of_tendsto (show Tendsto (fun t => 2 * (1 - t) * dist a o ^ 2) (𝓝[>] 0) _
    from Continuous.continuousWithinAt (by fun_prop))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let u : I := ⟨t, ht.1.le, ht.2⟩
  apply le_of_mul_le_mul_left _ ht.1
  have ht0 : 0 < t := ht.1
  linear_combination lower u + CAT.cn a o u c + CAT.cn a o u c'
    + t * sq_nonneg (dist c a) + t * sq_nonneg (dist c' a)

omit hS ho

/- A point free over the controls must be at least unit distance from the tip. -/
theorem separation {A : Finset Plane} (hA : Controls A)
    {f : Plane → X} (hf : Isometry f)
    (free : wid p (insert o (A.image f)) ≤ wid p (A.image f)) :
    1 ≤ dist o (f tip) := by
  apply vertical hf
  intro a ha
  obtain ⟨ε, hε, cone⟩ := cone_increment hA a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ
  let b (s : ℝ) := a + δ • !₂[2 * s, 0]
  let c (s : ℝ) := a + δ • !₂[s, ε]
  have eq (s : ℝ) (hs : |s| = 1) :
      inc p (f (c s)) {f a, f (b s)} = inc p (f (c s)) ({f a, f (b s)} ∪ A.image f) := by
    have e := WidthLaw.plane_image p f (by rw [hd]; exact hf.dist_eq)
    unfold inc
    simpa only [← e, Finset.image_insert, Finset.image_union, Finset.image_singleton]
      using cone δ hδ s hs
  refine two_steps hd ((show A.Nonempty from ⟨_, hA.origin⟩).image f) (sub_nonpos.mpr free)
    ?_ ?_ (eq 1 (by simp)) (eq (-1) (by simp))
  · simp only [hf.dist_eq, b, dist_add_left, dist_self_add_right]
    have opp : (!₂[2 * (-1), 0] : Plane) = -!₂[2 * 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [opp, smul_neg, norm_neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num [two_mul]
  · simp only [hf.dist_eq, dist_self_add_right, norm_smul]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacityContraction.lean -/
section

/- # Contracting a restriction at a new site

In extending a plane price by one site (named `none`) we have to ensure consistency
with all restrictions. A restriction from any tensor to a tensor supported on the
old sites factors through a contraction at the new site. When the input is a product of
a diagonal on `none` plus the control sites, and a wire from `none` to `tip` (along with
an arbitrary bystander on old sites), each such contraction is exactly a controlled
vector tensor (with bystander). -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

section Generic

variable {I A X Y : Type} (L : Layout I X) (M : Layout I Y)

lemma splitPure {k : ((A × X) × Y) → K}
    (hk : (((Layout.atom none A).prod (L.map some)).prod (M.map some)).Pure k) :
    ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, k ((a, x), y) = u a * w (x, y) := by
  rcases isEmpty_or_nonempty ((A × X) × Y) with h | ⟨⟨⟨a₀, x₀⟩, y₀⟩⟩
  · exact ⟨0, 0, (L.prod M).pure_const 0, fun a x y => isEmptyElim ((a, x), y)⟩
  obtain ⟨s, c, f, hf, hk⟩ := hk
  have piece (i : Option I) : ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, f i ((a, x), y) = u a * w (x, y) := by
    cases i with
    | none =>
      refine ⟨fun a => f none ((a, x₀), y₀), _, (L.prod M).pure_const 1, fun a x y => ?_⟩
      rw [mul_one]
      exact hf _ _ _ (by simp)
    | some i =>
      refine ⟨fun _ => 1, fun z => f (some i) ((a₀, z.1), z.2), ?_, ?_⟩
      · apply Layout.At.pure (s := i)
        intro z z' h
        apply hf
        simpa using h
      · intro a x y
        rw [one_mul]
        exact hf _ _ _ (by simp)
  choose u w hw eq using piece
  refine ⟨fun a => c * ∏ i ∈ s, u i a, _, Layout.pure_prod (s := s) (fun i _ => hw i), ?_⟩
  intro a x y
  dsimp only
  rw [hk]
  simp_rw [eq, Finset.prod_mul_distrib, ← mul_assoc]

/- Contract out one unused site in a restriction. -/
lemma contractRes [Fintype A] [Finite X] {T : A × X → K} {U : Y → K}
    (h : ((Layout.atom none A).prod (L.map some)).Res T (M.map some) U) :
    ∃ u : A → K, L.Res (fun x => ∑ a, T (a, x) * u a) M U := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨u, w, hw, hk⟩ := splitPure L M hk
  refine ⟨u, (Layout.res_iff ..).mpr ⟨w, hw, fun y => ?_⟩⟩
  rw [e, Fintype.sum_prod_type_right]
  simp_rw [hk, Finset.sum_mul, mul_assoc]

end Generic

section Controlled

variable (S : Finset Plane) (m d : Type)

def controlLayout : Layout Plane ((S → m) × d) :=
  (Layout.shared Subtype.val m).prod (Layout.atom tip d)

/- Permute the formats to expose `none`. -/
def exposeEquiv (X : Type) :
    ((X × (Option S → m)) × (d × d)) ≃
    (m × d) × (X × ((S → m) × d)) where
  toFun
  | ((x, f), (k, j)) => ((f none, k), (x, (f ∘ some, j)))
  invFun
  | ((c, k), (x, (g, j))) => ((x, Option.elim' c g), (k, j))
  left_inv := by
    rintro ⟨⟨x, f⟩, k, j⟩
    exact Prod.ext (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))) rfl
  right_inv := fun _ => rfl

abbrev supply [Finite m] [Finite d] (R : Raw K Plane) : Raw K (Option Plane) :=
  Raw.of
    ((Layout.atom none (m × d)).prod ((R.lay.prod (controlLayout S m d)).map some))
    (fun ((c, k), (x, (g, j))) => if g = (fun _ => c) ∧ k = j then R.val x else 0)

lemma supply_eq [Finite m] [Finite d] (R : Raw K Plane) :
    Obj.map some R.obj *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) m).obj *
        (Raw.edge K none (some tip) d).obj =
      (supply S m d R).obj := by
  rw [← Raw.map_obj, ← Raw.prod_obj, ← Raw.prod_obj]
  apply Raw.obj_eq.mpr
  refine .inl ⟨exposeEquiv S m d R.X, ?_, ?_⟩
  · rintro i ⟨⟨x, f⟩, k, j⟩ ⟨⟨x', f'⟩, k', j'⟩ h
    refine ⟨fun e => Prod.ext (h.1.2 none e) (h.2.1 e), fun a ea => ?_⟩
    refine ⟨h.1.1 a ea, fun s es => h.1.2 (some s) ?_, fun e => h.2.2 ?_⟩
    · exact ea.symm.trans (congrArg some es)
    · exact ea.symm.trans (congrArg some e)
  · rintro ⟨⟨x, f⟩, k, j⟩
    change R.val x * shared _ m K f * wire d K (k, j) =
      if f ∘ some = (fun _ => f none) ∧ k = j then R.val x else 0
    have h : (∀ a b, f a = f b) ↔ f ∘ some = (fun _ => f none) := by
      constructor
      · exact fun hf => funext fun s => hf _ _
      · intro hf
        have eq (a) : f a = f none := by
          cases a with
          | none => rfl
          | some s => exact congrFun hf s
        exact fun a b => (eq a).trans (eq b).symm
    simp only [shared, wire, h, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr and_comm rfl rfl

/- Contracting `none` leaves a controlled vector tensor on the plane. -/
theorem contract [Fintype m] [Fintype d] {r x : Obj K Plane}
    (h : (Obj.map some r *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) m).obj *
        (Raw.edge K none (some tip) d).obj).Res (Obj.map some x)) :
    ∃ v : m → d → K, (r * controlled S v).Res x := by
  obtain ⟨R, rfl⟩ := r.exists_rep
  obtain ⟨X, rfl⟩ := x.exists_rep
  rw [supply_eq, ← Raw.map_obj, Obj.res_obj] at h
  obtain ⟨u, hu⟩ := contractRes (R.lay.prod (controlLayout S m d)) X.lay h
  refine ⟨fun c j => u (c, j), ?_⟩
  change (R.lay.prod (controlLayout S m d)).Res
    (fun (x, (g, j)) => R.val x * ∑ c, if g = (fun _ => c) then u (c, j) else 0) X.lay X.val
  convert hu using 1
  funext ⟨x, g, j⟩
  dsimp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change R.val x * (if g = (fun _ => c) then u (c, j) else 0) =
    ∑ k, (if g = (fun _ => c) ∧ k = j then R.val x else 0) * u (c, k)
  by_cases e : g = (fun _ => c) <;> simp [e, ite_mul]

end Controlled

lemma bits_words (n : ℕ) : bits (Fin n → Fin 2) = n := by
  rw [bits_fun]
  norm_num [bits_eq]

/- Consistency or witness: if a lower-priced supply restricts to a higher-priced target
in the `add_point` test, there are expensive controlled vectors (even in large
dimension). To meet the dimension cutoff we first power the restriction and then add
a fixed number of padding wires, which amortizes their prescribed price into the gap. -/
theorem of_inconsistent {S : Finset Plane} {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane} {M : ℝ}
    {x y : Obj K Plane} {a b : ℕ} (hx : x ≠ 0)
    (h : (Obj.map some y *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
        (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x))
    (hgap : p y + a * wid p S + b * M < p x) (N : ℕ) :
    ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
      (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
      controlled S v ≠ 0 ∧ wid p S * bits m + M * bits d ≤ p (controlled S v) := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (N * M / (p x - (p y + a * wid p S + b * M)))
  rw [div_lt_iff₀ (sub_pos.mpr hgap)] at hn
  have h' := (h.pow n).mul
    (Obj.Res.one (pow_ne_zero N (Raw.edge_ne K none (some tip) (Fin 2))))
  rw [mul_one, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add, Raw.edge_pow, Raw.label_pow] at h'
  obtain ⟨v, hv⟩ := contract S _ _ h'
  refine ⟨Fin (a * n) → Fin 2, Fin (b * n + N) → Fin 2,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, v, ?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le)
  · exact right_ne_zero_of_mul (hv.ne (pow_ne_zero n hx))
  · have le := (p.res hv).trans (p.mul_le ..)
    rw [p.pow, p.pow] at le
    rw [bits_words, bits_words, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/FitFinite.lean -/
section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate TensorClass
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

variable {K S : Type} [Field K] [Nonempty S]

/- Support two objects on a common finite nonempty subset. -/
private lemma finite_pair (x y : Obj K S) :
    ∃ s : Finset S, Nonempty s ∧
      x ∈ Set.range (Obj.map (Subtype.val : s → S)) ∧
      y ∈ Set.range (Obj.map (Subtype.val : s → S)) := by
  classical
  let e : S := Classical.ofNonempty
  let s := insert e (x.finite_supp.toFinset ∪ y.finite_supp.toFinset)
  refine ⟨s, ⟨e, Finset.mem_insert_self ..⟩, (obj_range ..).mpr ?_, (obj_range ..).mpr ?_⟩ <;>
    intro i hi <;> exact ⟨⟨i, by simp [s, hi]⟩, rfl⟩

/- ## Comparison with overhead -/

private lemma compare_finite [Finite S] (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, q x ≤ q y) :
    ∃ n : ℕ, 0 < n ∧ ((coin K S * y) ^ n).Res (x ^ n) := by
  have tx : AsymptoticOrder {x} {y} := AsymptoticOrder.of_prices _ _ (Set.finite_singleton _) (.singleton hx)
    (Set.finite_singleton _) (.singleton hy) (by simpa using h)
  have base (z : Obj K S) : Obj.base (RingHom.id K) z = z := by
    obtain ⟨_, rfl⟩ := z.exists_rep
    rfl
  obtain ⟨n, hn, m, hm, res⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (PowerComparison.powers (x := x) (RingHom.id K) nf hy
        (by simpa only [base] using tx) 1 one_pos)).exists
  have hm' : m ≤ 2 ^ n := by
    rw [Real.rpow_one] at hm
    exact_mod_cast hm
  refine ⟨n, hn, tensorClass_le.mp ?_⟩
  rw [tensorClass_pow, tensorClass_pow, tensorClass_mul, coin, diag_fin, mul_pow,
    ← Nat.cast_pow]
  refine res.trans ?_
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact nsmul_le_nsmul_left (TensorClass.nonneg _) hm'

/- Comparison with overhead. First specify a finite set on which to share an auxiliary
binary label. Then take `m` arbitrarily large. After further powering, produce the target
from the source at the expense of one label per `m` copies. -/
lemma compare (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, q x ≤ q y) :
    ∃ s : Finset S, ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧
      (((Raw.label K (Subtype.val : s → S) (Fin 2)).obj * y ^ m) ^ n).Res ((x ^ m) ^ n) := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  refine ⟨s, fun m => ?_⟩
  simp only [ne_eq, Obj.map_eq_zero] at hx hy
  obtain ⟨n, hn, r⟩ :=
    compare_finite nf (pow_ne_zero m hx) (pow_ne_zero m hy) fun q => by
      obtain ⟨g, hg⟩ := Function.Injective.hasLeftInverse
        (Subtype.val_injective (p := (· ∈ s)))
      specialize h (q.pull g)
      rw [Price.pull_apply, Price.pull_apply, Obj.leftInverse_map hg x,
        Obj.leftInverse_map hg y] at h
      rw [q.pow, q.pow]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  refine ⟨n, hn, ?_⟩
  have eq : Obj.map (Subtype.val : s → S) (coin K s) = _ :=
    (Raw.map_obj ..).symm.trans (congrArg Raw.obj (Raw.map_label ..))
  simpa only [map_pow, map_mul, eq, Function.comp_id] using r.map Subtype.val

/- ## Approximate max -/

private lemma max_finite [Finite S] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (x y : Obj K S) :
    ∃ z, z.Res x ∧ z.Res y ∧ p z ≤ max (p x) (p y) + p.width id * bits Bool := by
  obtain ⟨_, _, L, t, hr, ht⟩ := (readingRules K S).exists_rep (cond · (tensorClass x) (tensorClass y))
  let z := (Raw.of L (∑ j, t j)).obj
  have hz : tensorClass z = tensorClass x + tensorClass y :=
    (direct L t hr).trans (by simp [ht])
  refine ⟨z, tensorClass_le.mp ?_, tensorClass_le.mp ?_, ?_⟩
  · rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _)
  · rw [hz]; exact le_add_of_nonneg_left (TensorClass.nonneg _)
  · obtain ⟨j, hj⟩ := p.summation L t id (by simp)
    refine hj.trans (add_le_add ?_ le_rfl)
    cases j
    · exact (p.res (tensorClass_le.mp (ht false).le)).trans (le_max_right _ _)
    · exact (p.res (tensorClass_le.mp (ht true).le)).trans (le_max_left _ _)

/- A max probe on arbitrary powers, bounded price overhead. -/
lemma max_probe (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (x y : Obj K S) :
    ∃ B, ∀ n : ℕ, ∃ z, z.Res (x ^ n) ∧ z.Res (y ^ n) ∧
      p z ≤ n * max (p x) (p y) + B := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  let i : s → S := Subtype.val
  let q := p.pull i
  refine ⟨q.width id * bits Bool, fun n => ?_⟩
  obtain ⟨z, hx, hy, h⟩ := max_finite q (x ^ n) (y ^ n)
  refine ⟨Obj.map i z, ?_, ?_, ?_⟩
  · rw [← map_pow]; exact hx.map i
  · rw [← map_pow]; exact hy.map i
  · rw [q.pow, q.pow, ← mul_max_of_nonneg _ _ (Nat.cast_nonneg _)] at h
    exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/FitTheorem.lean -/
section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

variable {K S : Type} [Field K]

section

/- A system of upper or lower price bounds, closed under products. -/
structure Bounds (K S : Type) [Field K] where
  rel : Obj K S → ℝ → Prop
  ne {x r} : rel x r → x ≠ 0
  one : rel 1 0
  mul {x y r u} : rel x r → rel y u → rel (x * y) (r + u)

instance : CoeFun (Bounds K S) (fun _ => Obj K S → ℝ → Prop) := ⟨Bounds.rel⟩

/- Consistency under ordinary tensor restriction. -/
def Consistent (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u → y.Res x → r ≤ u

/- An exact page. Both systems specify the price of every mapped nonzero tensor.
`A` of price `R` is a common anchor. -/
structure Page (L U : Bounds K S) (A : Obj K S) (R : ℝ) where
  space : Type
  nonempty : Nonempty space
  price : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K space
  site : space → S
  lower {x} : x ≠ 0 → L (Obj.map site x) (price x)
  upper {x} : x ≠ 0 → U (Obj.map site x) (price x)
  anchored : ∃ x, Obj.map site x = A ∧ price x = R

end

variable {L U : Bounds K S} {A T : Obj K S} {R M : ℝ}

private lemma Bounds.pow (B : Bounds K S) {x r} (hx : B x r) (n : ℕ) :
    B (x ^ n) (n * r) := by
  induction n with
  | zero => simpa using B.one
  | succ n ih => simpa [pow_succ, add_mul] using B.mul ih hx

private lemma Bounds.prod (B : Bounds K S) {ι : Type} (s : Finset ι)
    (x : ι → Obj K S) (r : ι → ℝ) (h : ∀ i, B (x i) (r i)) :
    B (∏ i ∈ s, x i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.one
  | insert i _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact B.mul (h i) ih

/- ## Consistency for comparison -/

private def Stronger (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u →
    (∀ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, q x ≤ q y) → r ≤ u

private lemma stronger (nf : ¬ NumberField K) (hc : Consistent L U)
    (o : S) (edges : ∀ s, ∃ r, U (Raw.edge K s o (Fin 2)).obj r) :
    Stronger L U := by
  intro x y r u hx hy cmp
  have : Nonempty S := ⟨o⟩
  obtain ⟨s, hs⟩ := compare nf (L.ne hx) (U.ne hy) cmp
  -- Pay for the overhead of the comparison
  choose c edge using edges
  let C := ∑ i : s, c i
  let z := ∏ i : s, (Raw.edge K i.val o (Fin 2)).obj
  have hz : U z C := U.prod _ _ _ fun i => edge i
  have rz := OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring (K := K) (S := S) |>.tree (Subtype.val : s → S)
    Subtype.val (fun _ : s => o) (fun _ h i j => (h i).trans (h j).symm) (Fin 2)
  -- Choose the powering so that this fixed overhead is affordable
  by_contra! he
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r - u))
  obtain ⟨n, hn, h⟩ := hs m
  have hp := hc (L.pow (L.pow hx m) n) (U.pow (U.mul hz (U.pow hy m)) n)
    (((rz.mul (.refl _)).pow n).trans h)
  rw [mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n)] at hp
  linarith only [hp, (div_lt_iff₀ (sub_pos.mpr he)).mp hm]

/- ## Penalties and the filter -/

/- A nonnegative function on prices which, after arbitrary amplification, can still
be charged to price differences with bounded difference of prescribed bounds. -/
private def Penalty (L U : Bounds K S) (f : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S → ℝ) : Prop :=
  (∀ q, 0 ≤ f q) ∧ ∃ B, ∀ n : ℕ,
    ∃ x y r u, L x r ∧ U y u ∧ u - r ≤ B ∧ ∀ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, n * f q ≤ q y - q x

private lemma penalty_zero : Penalty L U 0 :=
  ⟨fun _ => le_rfl, 0, fun _ => ⟨_, _, _, _, L.one, U.one, by simp, by simp⟩⟩

private lemma Penalty.add {f g} (hf : Penalty L U f) (hg : Penalty L U g) :
    Penalty L U (f + g) := by
  obtain ⟨f0, B, hf⟩ := hf
  obtain ⟨g0, C, hg⟩ := hg
  refine ⟨fun q => add_nonneg (f0 q) (g0 q), B + C, fun n => ?_⟩
  obtain ⟨_, _, _, _, x, y, b, ef⟩ := hf n
  obtain ⟨_, _, _, _, x', y', c, eg⟩ := hg n
  refine ⟨_, _, _, _, L.mul x x', U.mul y y', ?_, fun q => ?_⟩
  · rw [add_sub_add_comm]
    exact add_le_add b c
  · rw [q.mul (U.ne y) (U.ne y'), q.mul (L.ne x) (L.ne x'), add_sub_add_comm, Pi.add_apply, mul_add]
    exact add_le_add (ef q) (eg q)

private lemma Penalty.nsmul {f} (hf : Penalty L U f) (n : ℕ) :
    Penalty L U (n • f) := by
  induction n with
  | zero => simpa using penalty_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf

-- A fraction in the gap, with some room for overhead.
private lemma gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hR : 0 < R) (B : ℝ) :
    ∃ n m : ℕ, 0 < (n : ℝ) ∧ n * a + B < m * R ∧ m * R < n * b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + R) / (b - a))
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let x := (n * a + |B|) / R
  refine ⟨n, ⌊x⌋₊ + 1, hp, ?_, ?_⟩
  · push_cast
    exact lt_of_le_of_lt (add_le_add le_rfl (le_abs_self _))
      ((div_lt_iff₀ hR).mp (Nat.lt_floor_add_one x))
  · push_cast
    have hx : 0 ≤ x := by unfold x; positivity
    linarith only [(le_div_iff₀ hR).mp (Nat.floor_le hx),
      (div_lt_iff₀ (sub_pos.mpr hab)).mp hn]

/- Approximate target condition, even paying the penalty. -/
private lemma approx (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M)
    {f} (hf : Penalty L U f) {ε} (hε : 0 < ε) :
    ∃ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, q A = R ∧ q T + f q ≤ M + ε := by
  obtain ⟨hf0, B, cert⟩ := hf
  have hM : 0 ≤ M := hc L.one hT (fun q => by simpa using q.nonneg T)
  obtain ⟨n, m, hn, hm, hm'⟩ := gap hM (lt_add_of_pos_right M hε) hR B
  obtain ⟨x, y, r, u, hx, hy, bound, hf⟩ := cert n
  -- Lower-bounded product would beat the upper-bounded one, so
  -- witness a strict comparison at some price.
  have hb : u + n * M < r + m * R := by linarith only [hm, bound]
  have := mt (hc (L.mul hx (L.pow hA m)) (U.mul hy (U.pow hT n))) hb.not_ge
  push Not at this
  obtain ⟨p, hp⟩ := this
  -- Read off the inequality in terms of anchor, target, and penalty
  have split (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)
      (h : q (y * T ^ n) < q (x * A ^ m)) :
      n * (q T + f q) < m * q A := by
    rw [q.mul (U.ne hy) (U.ne (U.pow hT n)),
      q.mul (L.ne hx) (L.ne (L.pow hA m)), q.pow, q.pow] at h
    linarith only [h, hf q]
  -- Normalize at the anchor.
  have ha : 0 < p A := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hn.le (add_nonneg (p.nonneg T) (hf0 p))) (split p hp))
    (Nat.cast_nonneg _)
  let q := p.scale (R / p A) (div_pos hR ha).le
  have qa : q A = R := div_mul_cancel₀ R ha.ne'
  refine ⟨q, qa, ?_⟩
  have h := split q (mul_lt_mul_of_pos_left hp (div_pos hR ha))
  rw [qa] at h
  exact le_of_lt ((mul_lt_mul_iff_right₀ hn).mp (h.trans hm'))

private lemma selecting (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M) :
    ∃ l : Ultrafilter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S),
      (∀ᶠ q in (l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)), q A = R) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ q in (l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)), q T ≤ M + ε) ∧
      (∀ f, Penalty L U f → Tendsto f (l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)) (𝓝 0)) := by
  let I := {f // Penalty L U f} × {ε : ℝ // 0 < ε}
  have : Nonempty I := ⟨⟨0, penalty_zero⟩, ⟨1, one_pos⟩⟩
  let F (i : I) := principal {q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S | q A = R ∧ q T + i.1.val q ≤ M + i.2}
  have hd : Directed (· ≥ ·) F := by
    rintro ⟨⟨f, hf⟩, ε⟩ ⟨⟨g, hg⟩, δ⟩
    refine ⟨(⟨_, hf.add hg⟩, ⟨min ε.val δ.val, lt_min ε.property δ.property⟩),
      principal_mono.mpr ?_, principal_mono.mpr ?_⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_right (hg.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_left _ _)))⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_left (hf.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_right _ _)))⟩
  have : NeBot (iInf F) := iInf_neBot_of_directed' hd
    fun i => principal_neBot_iff.mpr (approx hc hA hR hT i.1.2 i.2.2)
  obtain ⟨l, hl⟩ := (iInf F).exists_ultrafilter_le
  have ev {f} (hf : Penalty L U f) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ q in (l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)), q A = R ∧ q T + f q ≤ M + ε :=
    le_principal_iff.mp (hl.trans (iInf_le F (⟨_, hf⟩, ⟨ε, hε⟩)))
  refine ⟨l, ((ev penalty_zero one_pos).mono fun _ h => h.1),
    (fun ε hε => (ev penalty_zero hε).mono fun _ h => by simpa using h.2), fun f hf => ?_⟩
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun q => hb.trans_le (hf.1 q),
    fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / b)
  filter_upwards [ev (hf.nsmul n) one_pos] with q hq
  by_contra! h
  have : n * b ≤ M + 1 := calc
    (n : ℝ) * b ≤ (n : ℝ) * f q := by gcongr
    _ = (n • f) q := by simp
    _ ≤ _ := (le_add_of_nonneg_left (q.nonneg T)).trans hq.2
  exact this.not_gt ((div_lt_iff₀ hb).mp hn)

/- ## Forcing convergence to page prices -/

private lemma Page.penalty (p : Page L U A R)
    {x y : Obj K p.space} (hy : y ≠ 0) (h : p.price x ≤ p.price y) :
    Penalty L U (fun q => max ((q.pull p.site) x - (q.pull p.site) y) 0) := by
  let := p.nonempty
  obtain ⟨B, hB⟩ := max_probe p.price x y
  refine ⟨fun _ => le_max_right .., B, fun n => ?_⟩
  obtain ⟨z, hx, hy', hz⟩ := hB n
  have hn := pow_ne_zero n hy
  refine ⟨_, _, _, _, p.lower hn, p.upper (hy'.ne hn), ?_, fun q => ?_⟩
  · rwa [max_eq_right h, ← Price.pow, ← sub_le_iff_le_add'] at hz
  · let q' := q.pull p.site
    change (n : ℝ) * max (q' x - q' y) 0 ≤ q' z - q' (y ^ n)
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub, ← q'.pow, ← q'.pow]
    exact max_le (sub_le_sub_right (q'.res hx) _) (sub_nonneg.mpr (q'.res hy'))

private lemma Page.tendsto_eval (p : Page L U A R) (hR : 0 < R)
    {l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)} (ha : ∀ᶠ q in l, q A = R)
    (hp : ∀ f, Penalty L U f → Tendsto f l (𝓝 0))
    (x : Obj K p.space) :
    Tendsto (fun q => (q.pull p.site) x) l (𝓝 (p.price x)) := by
  obtain ⟨a, ea, va⟩ := p.anchored
  have na : a ≠ 0 := by
    intro h
    exact hR.ne (by simpa [h] using va)
  have cmp (x y : Obj K p.space) (hy : y ≠ 0) (h : p.price x ≤ p.price y)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in l, (q.pull p.site) x - (q.pull p.site) y < ε :=
    ((hp _ (p.penalty hy h)).eventually (gt_mem_nhds hε)).mono
      fun _ h => (le_max_left ..).trans_lt h
  have anchor (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) : (q.pull p.site) a = q A := by
    rw [Price.pull_apply, ea]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun q => hb0.trans_le ((q.pull _).nonneg _)
    have nx : x ≠ 0 := by
      intro h
      exact (hb0.trans_lt hb).ne (by simp [h])
    obtain ⟨n, m, hn, hm, hm'⟩ := gap hb0 hb hR 0
    rw [add_zero] at hm
    have ev := cmp (a ^ m) (x ^ n) (pow_ne_zero n nx)
      (by simpa [Price.pow, va] using hm'.le) _ (sub_pos.mpr hm)
    filter_upwards [ha, ev] with q hq he
    rw [Price.pow, Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le
  · obtain ⟨n, m, hn, hm, hm'⟩ := gap (p.price.nonneg x) hb hR 0
    rw [add_zero] at hm
    have ev := cmp (x ^ n) (a ^ m) (pow_ne_zero m na)
      (by simpa [Price.pow, va] using hm.le) _ (sub_pos.mpr hm')
    filter_upwards [ha, ev] with q hq he
    rw [Price.pow, Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le

private lemma penalty_tight {x y : Obj K S} {r : ℝ} (hx : L x r) (hy : U y r)
    (h : y.Res x) :
    Penalty L U (fun q => q y - q x) := by
  refine ⟨fun q => sub_nonneg.mpr (q.res h), 0, fun n =>
    ⟨_, _, _, _, L.pow hx n, U.pow hy n, (sub_self _).le, fun q => ?_⟩⟩
  exact le_of_eq (by rw [q.pow, q.pow, mul_sub])

/- Main fitting lemma. See the module docstring. -/
theorem fit_prices (nf : ¬ NumberField K) (L U : Bounds K S)
    (hc : Consistent L U)
    (hA : L A R) (hR : 0 < R)
    (hT : U T M)
    (o : S)
    (star : ∀ s : S, (Raw.edge K s o (Fin 2)).obj = T ∨
        ∃ page : Page L U A R,
          s ∈ Set.range page.site ∧ o ∈ Set.range page.site) :
    ∃ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, q A = R ∧ q T ≤ M ∧
      (∀ page : Page L U A R, q.pull page.site = page.price) ∧
      (∀ {x y r}, L x r → U y r → y.Res x → q y = q x) := by
  have edges (s : S) : ∃ r, U (Raw.edge K s o (Fin 2)).obj r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · rw [h]
      exact ⟨_, hT⟩
    · have := p.upper (Raw.edge_ne K s b (Fin 2))
      rw [← Raw.map_obj, Raw.map_edge, hb] at this
      exact ⟨_, this⟩
  obtain ⟨l, ha, ht, hp⟩ := selecting (stronger nf hc o edges) hA hR hT
  -- The star bounds distances along the filter; hence we can take the limit.
  have radial (s : S) : ∃ r, ∀ᶠ q in (l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)), q.d s o ≤ r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · simp only [Price.d, h]
      exact ⟨_, ht 1 one_pos⟩
    · obtain ⟨r, hr⟩ := exists_gt (p.price.d s b)
      have conv := p.tendsto_eval hR ha hp (Raw.edge K s b (Fin 2)).obj
      refine ⟨r, (conv.eventually (ge_mem_nhds hr)).mono fun q hq => ?_⟩
      rwa [← hb, ← OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull]
  choose d hd using radial
  obtain ⟨q, hq⟩ := Price.ultralimit (fun x y => d x + d y) id l fun x y => by
    filter_upwards [hd x, hd y] with v hx hy
    have tri : v.d x y ≤ v.d x o + v.d o y :=
      (v.res (OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join x o y (Fin 2))).trans (v.mul_le _ _)
    exact tri.trans (add_le_add hx ((v.d_symm o y).le.trans hy))
  -- Interpretation at the limiting price
  have at_obj (x : Obj K S) : Tendsto (fun p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S => p x) (l : Filter (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S))
      (𝓝 (q x)) :=
    ((Price.continuous_eval x).tendsto q).comp hq
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (at_obj A) (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (at_obj T) (ht ε hε)
  · exact fun p => Price.ext fun x => tendsto_nhds_unique (at_obj _) (p.tendsto_eval hR ha hp x)
  · intro x y r hx hy h
    exact sub_eq_zero.mp (tendsto_nhds_unique ((at_obj y).sub (at_obj x))
      (hp _ (penalty_tight hx hy h)))

/- ## Building systems of bounds -/

namespace Bounds

section

/- Generate from two systems. -/
def join (B C : Bounds K S) : Bounds K S where
  rel z s := ∃ x y r u, B x r ∧ C y u ∧ x * y = z ∧ r + u = s
  ne := by
    rintro _ _ ⟨_, _, _, _, hx, hy, rfl, rfl⟩
    exact mul_ne_zero (B.ne hx) (C.ne hy)
  one := ⟨_, _, _, _, B.one, C.one, one_mul _, add_zero _⟩
  mul := by
    rintro _ _ _ _ ⟨_, _, _, _, x, y, rfl, rfl⟩ ⟨_, _, _, _, x', y', rfl, rfl⟩
    exact ⟨_, _, _, _, B.mul x x', C.mul y y', mul_mul_mul_comm .., add_add_add_comm ..⟩

lemma left {B C : Bounds K S} {x r} (hx : B x r) : B.join C x r :=
  ⟨_, _, _, _, hx, C.one, mul_one _, add_zero _⟩

lemma right {B C : Bounds K S} {x r} (hx : C x r) : B.join C x r :=
  ⟨_, _, _, _, B.one, hx, one_mul _, zero_add _⟩

/- Generate from a single bound. -/
def single {x : Obj K S} (hx : x ≠ 0) (r : ℝ) : Bounds K S where
  rel y u := ∃ n : ℕ, x ^ n = y ∧ n * r = u
  ne := by rintro _ _ ⟨n, rfl, rfl⟩; exact pow_ne_zero n hx
  one := ⟨0, pow_zero _, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨a + b, pow_add .., by rw [Nat.cast_add, add_mul]⟩

lemma has_single {x : Obj K S} {hx : x ≠ 0} {r : ℝ} : single hx r x r :=
  ⟨1, pow_one _, by simp⟩

/- Bounds prescribed by prices on a page. -/
def priced {X : Type} (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) (f : X → S) : Bounds K S where
  rel y r := ∃ x, x ≠ 0 ∧ Obj.map f x = y ∧ p x = r
  ne := by rintro _ _ ⟨x, hx, rfl, rfl⟩; simpa using hx
  one := ⟨1, one_ne_zero, map_one _, p.one⟩
  mul := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨y, hy, rfl, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, map_mul .., p.mul hx hy⟩

lemma has_priced {X : Type} {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X} {f : X → S} {x} (hx : x ≠ 0) :
    priced p f (Obj.map f x) (p x) :=
  ⟨x, hx, rfl, rfl⟩

end

end Bounds
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Implementation.lean -/
section

/- # Mask implementations of probe lists

Costs defined using increments in dummy-normalized pressure.

We take the supremum over all scales and implementations. Our notion
of implementation does not have to cover every request (cost is
controlled by the case where it does). Requests can also be repeated.
The mask profile must fall uniformly short of its target; the margin
can be arbitrarily small. This is easy to ensure and useful in
establishing exact bounds despite the errors in realizing depth. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E α : Type}

def Implements (X : Batch q E) (m : α → Mask) (x : α → E → ZMod q) : Prop :=
  ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∃ δ > 0, ∀ P, (m i).profile P ≤ f P - δ

variable {X : Batch q E} {m : α → Mask} {x : α → E → ZMod q}

theorem Implements.mono (h : Implements X m x) {Y : Batch q E}
    (hXY : X ⊆ Y) : Implements Y m x := by
  intro i
  obtain ⟨f, hf, hδ⟩ := h i
  exact ⟨f, hXY hf, hδ⟩

theorem Implements.neg (h : Implements X m x) (hX : Good X) (i : α) :
    (m i).profile 0 < 0 := by
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  exact (hb 0).trans_lt ((sub_lt_self _ hδ).trans_eq (hX.probes _ hf).zero)

open Filter Topology in
/- Extract a common margin for the whole implementation. -/
theorem Implements.margin [Finite α] (h : Implements X m x) :
    ∃ δ > 0, ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∀ P, (m i).profile P ≤ f P - δ := by
  refine ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
    (eventually_all.mpr ?_)).exists
  intro i
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  exact ⟨f, hf, fun P ↦ (hb P).trans (sub_le_sub_left hε.2 _)⟩

/- Arbitrarily close realizations of a profile with a positive margin. -/
theorem exists_mask (f : PL) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Mask, (∀ P, f P - ε ≤ m.profile P) ∧ ∃ δ > 0, ∀ P, m.profile P ≤ f P - δ := by
  obtain ⟨m, hlo, hhi⟩ := Mask.exists_profile (f - PL.const (ε / 2)) (half_pos hε)
  refine ⟨m, fun P ↦ ?_, ε / 2, half_pos hε, fun P ↦ (hhi P).le⟩
  simpa only [PL.sub_apply, PL.const_apply, sub_sub, add_halves] using hlo P

variable [Fact q.Prime] [Finite E]

/- Rates achieved by individual implementations. -/
def rates (J : ColdPrice (ZMod q)) (T : View Plane E) (X : Batch q E) : Set ℝ :=
  {v | ∃ t > 0, ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ x : α → E → ZMod q,
    Implements X m x ∧ v = J.pricing.maskPrice t T m x - J.center T}

variable {J : ColdPrice (ZMod q)} {T : View Plane E}

theorem rate_mem [Finite α] (J : ColdPrice (ZMod q)) (T : View Plane E)
    {t : ℝ} (ht : 0 < t) (h : Implements X m x) :
    J.pricing.maskPrice t T m x - J.center T ∈ rates J T X :=
  ⟨t, ht, α, inferInstance, m, x, h, rfl⟩

theorem rates_mono : Monotone (rates J T) := by
  rintro X Y hXY _ ⟨t, ht, α, _, m, x, h, rfl⟩
  exact rate_mem J T ht (h.mono hXY)

/- The tariff realizes the supremum-of-rates formula for costs. -/
def Tariff.Realizes (D : Tariff q T) (J : ColdPrice (ZMod q)) : Prop :=
  ∀ X, Good X → IsLUB (rates J T X) (D.cost X)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Reach.lean -/
section

/- # Approximate reach in Bose worlds

Starting point for the realization of radial probe depth.

We want to reason with arbitrary bounds `f` on depth without requiring
them piecewise linear, nonnegative, or even continuous. At realization
time we want an actual read at the positive part of such a bound, to
within some epsilon. The PL witness itself will not be fixed in advance,
so we phrase this locally, for a single Bose world. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {R E I J : Type} [CommRing R]

/- The bound `f`, and also 0, can be reached to within `ε` in `W`.
The zero signal is automatically readable at all PL targets, so in this
case we don't require even a PL profile high enough. -/
def Reach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  x = 0 ∨ ∃ v : PL, W.Read x v ∧ ∀ P, max (f P) 0 ≤ v P + ε

namespace Reach

variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

theorem zero : Reach W 0 f ε := .inl rfl

theorem rename (hx : Reach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    Reach V (Signal.rename e x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [map_zero]; exact zero
  · exact .inr ⟨v, h.read hr, hv⟩

theorem relax (hx : Reach W x f ε) (h : ε ≤ δ) : Reach W x f δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (hv P).trans (add_le_add_right h _)⟩

theorem lower (hx : Reach W x f ε) (h : ∀ P, g P ≤ max (f P) 0) : Reach W x g ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (max_le (h P) (le_max_right _ _)).trans (hv P)⟩

theorem sup (hf : Reach W x f ε) (hg : Reach W x g ε) :
    Reach W x (f ⊔ g) ε := by
  rcases hf with rfl | ⟨v, hr, hv⟩
  · exact zero
  rcases hg with rfl | ⟨u, hs, hu⟩
  · exact zero
  refine .inr ⟨_, hr.sup hs, fun P ↦ ?_⟩
  rw [PL.sup_apply, ← max_add_add_right]
  exact max_le
    (max_le_max ((le_max_left _ _).trans (hv P)) ((le_max_left _ _).trans (hu P)))
    (le_max_of_le_left ((le_max_right _ _).trans (hv P)))

theorem smul (hx : Reach W x f ε) (c : R) : Reach W (c • x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [smul_zero]; exact zero
  · exact .inr ⟨v, hr.smul c, hv⟩

theorem add_same (hx : Reach W x f ε) (hy : Reach W y f ε) :
    Reach W (x + y) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rwa [zero_add]
  rcases hy with rfl | ⟨u, hs, hu⟩
  · rw [add_zero]
    exact .inr ⟨v, hr, hv⟩
  refine .inr ⟨_, hr.add hs, fun P ↦ ?_⟩
  rw [PL.inf_apply, ← min_add_add_right]
  exact le_min (hv P) (hu P)

theorem sum {α : Type*} [Fintype α] {z : α → Signal R E I}
    (h : ∀ a, Reach W (z a) f ε) : Reach W (∑ a, z a) f ε :=
  Finset.sum_induction _ (fun x ↦ Reach W x f ε)
    (fun _ _ ↦ add_same) zero (fun a _ ↦ h a)

/- For genuine signals we can use any read, as central access
takes care of nonnegativity. -/
theorem genuine {z : E → R} {v : PL} (hr : W.Read (Signal.C z) v)
    (hε : 0 ≤ ε) (hf : ∀ P, f P ≤ v P + ε) :
    Reach W (Signal.C z) f ε := by
  have h₀ : W.Read (Signal.C z) 0 := by
    rw [← Pair.pl_zero]; exact .tap (.center z)
  refine .inr ⟨_, hr.sup h₀, fun P ↦ ?_⟩
  rw [PL.sup_apply, PL.zero_apply, ← max_add_add_right]
  exact max_le_max (hf P) (by simpa)

/- Given any PL cap `u`, obtain a read covering `f` to within ε,
up to that cap. (Useful because the signal could be zero and `f`
even greater than any PL function somewhere.) -/
theorem read (hx : Reach W x f ε) (u : PL) :
    ∃ v : PL, W.Read x v ∧ ∀ P, min (f P) (u P) ≤ v P + ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · refine ⟨u - PL.const ε, .zero _, fun P ↦ ?_⟩
    simp
  · exact ⟨v, hr, fun P ↦
      ((min_le_left _ _).trans (le_max_left _ _)).trans (hv P)⟩

theorem frob (hx : Reach W x f ε) (q j : ℕ) [Fact q.Prime] [CharP R q] :
    Reach W (x ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
      ((q : ℝ) ^ j * ε) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 ≤ (q : ℝ) ^ j := by positivity
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [zero_pow (by positivity)]; exact zero
  · refine .inr ⟨_, hr.frob q j, fun P ↦ ?_⟩
    rw [PL.rescale_apply, div_inv_eq_mul, mul_comm (v _), ← mul_add]
    simpa only [mul_max_of_nonneg _ _ h, mul_zero] using
      mul_le_mul_of_nonneg_left (hv (((q : ℝ) ^ j)⁻¹ • P)) h

end Reach

/- ## Multiplication within a world

For this, we require actual taps as opposed to mere reads. We'll use
masks to decompose general reachable signals into such terms. -/

/- Reach via taps rather than just reads. -/
def TapReach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  ∃ v : PL, W.Tapped x v ∧ ∀ P, max (f P) 0 ≤ v P + ε

namespace TapReach

variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

theorem reach (hx : TapReach W x f ε) : Reach W x f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact .inr ⟨v, hr.read, hv⟩

theorem rename (hx : TapReach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    TapReach V (Signal.rename e x) f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact ⟨v, h.tapped hr, hv⟩

theorem mul (hx : TapReach W x f ε) (hy : TapReach W y g δ) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    TapReach W (x * y) k (ε + δ) := by
  obtain ⟨v, hr, hv⟩ := hx
  obtain ⟨u, hs, hu⟩ := hy
  have h (P Q) : max (k (P + Q)) 0 ≤ v P + u Q + (ε + δ) := by
    rw [add_add_add_comm]
    exact le_trans (max_le
      ((hk P Q).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))) (add_le_add (hv P) (hu Q))
  have hc : v.FiniteConv u := ⟨-(ε + δ), fun P ↦
    neg_le_iff_add_nonneg.mpr ((le_max_right _ _).trans (h P (-P)))⟩
  refine ⟨_, hr.mul hs hc, fun R ↦ ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := hc.attain R
  rw [e]
  exact h P Q

end TapReach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Future.lean -/
section

/- # Free extensions of Bose worlds

A future extension of a Bose world adds masks at zero cost (path budget).
We work over all Bose systems as worlds; the connection to cost will
only be needed at the end, for finite-row worlds. To realize splits
and products of reaches we may need to pass to such extensions. -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

variable {R E I J K : Type} [CommRing R]
variable {W : Bose R E I} {V : Bose R E J} {U : Bose R E K}

/- `V` is a zero-budget path extension of `W` via `e`. -/
abbrev Future (W : Bose R E I) (V : Bose R E J) (e : I → J) : Prop :=
  W.Path V e 0

namespace Future

theorem refl (W : Bose R E I) : Future W W id := Bose.Path.refl W le_rfl

theorem trans {e : I → J} {d : J → K}
    (h : Future W V e) (g : Future V U d) : Future W U (d ∘ e) := by
  simpa only [add_zero] using Bose.Path.trans h g

/- A mask with strictly subordinate profile is free. -/
private theorem mask {x : Signal R E I} {v : PL} (hr : W.Read x v) (m : Mask)
    (hm : ∀ P, m.profile P < v P) : Future W (W.mask m x) Sum.inl := by
  have hz (P) : (m.profile P - v P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hm P).le)
  exact Bose.Path.mask m hr (hm 0) fun t _ ↦ by simp [hz]

end Future

namespace Reach

variable {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

/- Decompose into a finite sum of tap-reachable signals. Each piece also
gets the bonus of *one* of the given penalties. The family of penalties may
be chosen arbitrarily as long as one penalty at each point is nonpositive. -/
private theorem decompose (hx : Reach W x f ε) (h : ε < δ)
    {α : Type} [Finite α] [Nonempty α] (p : α → PL) (hp : ∀ P, ∃ i, p i P ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ β : Type, ∃ _ : Fintype β, ∃ z : β → Signal R E J,
        (∑ b, z b) = Signal.rename e x ∧
        ∀ b, ∃ i, TapReach V (z b) (fun P ↦ f P + p i P) δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact ⟨_, W, id, .refl W, Empty, inferInstance, Empty.elim, by simp, by simp⟩
  -- Mask with one group of clauses per penalty.
  obtain ⟨m, group, hlo, hhi⟩ := Mask.exists_approx (fun i ↦ v + (p i ⊔ 0)) (sub_pos.mpr h)
  have hm (P) : m.profile P < v P := by
    obtain ⟨i, hi⟩ := hp P
    simpa [hi] using hhi i P
  refine ⟨_, W.mask m x, _, .mask hr m hm, _, inferInstance, m.share Sum.inr _,
    m.sum_share .., fun b ↦ ⟨group b, m.clause b, ?_, fun P ↦ ?_⟩⟩
  · exact (W.applied_mask m x).tappedShare b
  · calc
      _ ≤ max (f P) 0 + max (p (group b) P) 0 :=
        max_le (add_le_add (le_max_left ..) (le_max_left ..))
          (add_nonneg (le_max_right ..) (le_max_right ..))
      _ ≤ _ := by
        have hb := hlo b P
        rw [PL.add_apply, PL.sup_apply, PL.zero_apply] at hb
        linarith only [hv P, hb]

/- Split a signal along two penalties. -/
theorem split (hx : Reach W x f ε) (h : ε < δ)
    (p q : PL) (hp : ∀ P, min (p P) (q P) ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ y, Reach V y (fun P ↦ f P + p P) δ ∧
        Reach V (Signal.rename e x - y) (fun P ↦ f P + q P) δ := by
  let r : Bool → PL := fun b ↦ if b then p else q
  have hr (P) : ∃ i, r i P ≤ 0 := (min_le_iff.mp (hp P)).elim
    (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨J, V, e, he, β, _, z, hsum, hz⟩ := hx.decompose h r hr
  choose i hi using hz
  refine ⟨_, V, e, he, ∑ b, if i b then z b else 0, sum fun b ↦ ?_, ?_⟩
  · cases hb : i b
    · exact zero
    · exact (hb ▸ hi b).reach
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine sum fun b ↦ ?_
  cases hb : i b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact (hb ▸ hi b).reach
  · simpa only [↓reduceIte, sub_self] using zero

/- Multiplication of reaches. Decompose each factor to multiply
pairs of taps instead of multiplying reads directly. -/
theorem mul (hx : Reach W x f ε) (hy : Reach W y g ε)
    (h : ε < δ / 2) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      Reach V (Signal.rename e (x * y)) k δ := by
  have hp : ∀ P, ∃ _ : Unit, (0 : PL) P ≤ 0 := fun _ ↦ ⟨(), le_rfl⟩
  obtain ⟨J, V, e, he, β, _, a, ea, ha⟩ := hx.decompose h (fun _ ↦ 0) hp
  obtain ⟨K, U, d, hd, γ, _, b, eb, hb⟩ :=
    (hy.rename he.embeds).decompose h (fun _ ↦ 0) hp
  simp only [exists_const, PL.zero_apply, add_zero] at ha hb
  refine ⟨_, U, _, he.trans hd, ?_⟩
  rw [map_mul, ← Signal.rename_rename, ← ea, map_sum,
      ← Signal.rename_rename, ← eb, Finset.sum_mul]
  apply sum
  intro i
  rw [Finset.mul_sum]
  refine sum fun j ↦ ?_
  simpa only [add_halves] using (((ha i).rename hd.embeds).mul (hb j) hk).reach

end Reach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/ComparisonSector.lean -/
section

/- # Finite reads in sectors

Lifting the baseline lower bound for a finite read up to pressures,
as used for `t:prules` part (3).
In one sector (from `n` copies with fixed degree totals) we perform the
`n` reads as a single vector read; the baseline therefore scales by `n`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]

/- Add a finite read to the label system. -/
def read (a : Graded K L X I) (z : L → G)
    (s : ι → Finset Plane) : Graded K (Shares ι z) X I where
  label := a.label.read z s
  row := a.row
  tap := a.tap
  score := a.score
  coeff l := a.coeff l.base

private abbrev batch (z : L → G) {n : ℕ} {D : Type} (l : (Fin n → L) × D) : Fin n → G :=
  z ∘ l.1

/- Same indexing for performing the read before or after
taking a sector. -/
private def interleave (ι : Type) [Finite ι] (z : L → G) (n : ℕ) (D : Type) :
    ((Fin n → Shares ι z) × D) ≃ Shares ι (batch (n := n) (D := D) z) where
  toFun x :=
    ⟨(fun j => (x.1 j).base, x.2), fun i j => (x.1 j).part i, by
      funext j
      rw [finsum_apply (Set.toFinite _) j]
      exact (x.1 j).sum_part⟩
  invFun y :=
    (fun j => ⟨y.base.1 j, fun i => y.part i j, by
      rw [← finsum_apply (Set.toFinite _) j, y.sum_part]; rfl⟩, y.base.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite X] [Finite I]
variable (a : Graded K L X I) (z : L → G) (s : ι → Finset Plane)

private lemma sectorView_read (n : ℕ) (d : Deg X I) :
    (a.read z s).sectorView n d =
      ((a.sectorView n d).read (batch z) s).comap (interleave ι z n _) := by
  unfold sectorView
  rw [show (a.read z s).label = a.label.read z s from rfl, View.center_read]
  refine View.ext fun v x y => ?_
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨⟨fun j => (hl j).1, hd⟩,
      fun h => funext fun i => funext fun j => congrFun ((hl j).2.1 h) i,
      fun i h => funext fun j => (hl j).2.2 i h⟩
  · rintro ⟨⟨hl, hd⟩, hc, hs⟩
    refine ⟨fun j => ⟨hl j, ?_, ?_⟩, hd⟩
    · exact fun h => funext fun i => congrFun (congrFun (hc h) i) j
    · exact fun i h => congrFun (hs i h) j

/- Adding a finite read costs at least its baseline. -/
lemma pressure_add_baseline_le [FiniteRead] [Field K]
    [Finite L] [Finite G] [Nonempty ι] (p : ColdPrice K) :
    a.pressure p.toPrice + p.baseline G s ≤ (a.read z s).pressure p.toPrice := by
  refine pressure_add_le rfl fun n _ d => ?_
  have hb : p.baseline (Fin n → G) s = n * p.baseline G s := by
    rw [p.baseline_eq, p.baseline_eq, Nat.card_fun, Nat.card_fin, Nat.cast_pow,
      Real.log_pow, mul_assoc]
  rw [← hb]
  refine (p.le_cost_read (a.sectorView n d) (a.sector n d) (batch z) s).trans_eq ?_
  exact (p.cost_equiv (interleave ι z n _) (sectorView_read a z s n d).symm
    (fun _ => rfl)).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X G ι : Type} [Field K] [AddCommGroup G] [Finite ι]
    (T : Bose K L X) (z : L → G) (s : ι → Finset Plane)

private lemma graded_read (t : ℝ) :
    ((T.comap Shares.base).setLabel (T.label.read z s)).graded t 1 =
      (T.graded t 1).read z s := by
  refine Graded.ext rfl rfl rfl rfl ?_
  funext l d
  change ((T.comap Shares.base).graded t 1).coeff l d = (T.graded t 1).coeff l.base d
  erw [graded_coeff, powers_comap]
  rfl

/- Pressure increase under a finite read is at least its baseline. -/
lemma press_add_baseline_le [FiniteRead] [Finite L] [Finite X]
    [Finite G] [Nonempty ι] (p : ColdPrice K) (t : ℝ) :
    T.press p.pricing t + p.baseline G s ≤
      ((T.comap Shares.base).setLabel (T.label.read z s)).press p.pricing t := by
  let U := T.map p.pricing.map
  change (U.graded t 1).pressure p.toPrice + _ ≤
    (((U.comap Shares.base).setLabel (U.label.read z s)).graded t 1).pressure p.toPrice
  rw [graded_read]
  exact Graded.pressure_add_baseline_le _ z s p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/ComparisonTaper.lean -/
section

/- # Filling a deficit on a momentum shell

PL probe profiles dominating an affine read on one shell (with a strict margin),
tapered to zero outside a small neighborhood. Their integrated deficits converge
to the desired shell deficit. This will be used for `t:prules`, part (4). -/

open Filter MeasureTheory Set OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

noncomputable section

variable {ρ : Plane → ℝ}

/- Positive homogeneous gauges control linear functionals. -/
private theorem exists_bound
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    (hc : Continuous ρ) (hp : ∀ X, X ≠ 0 → 0 < ρ X) (v : Plane) :
    ∃ C > 0, ∀ X, ⟪v, X⟫_ℝ ≤ C * ρ X := by
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hs (X) (hX : X ∈ Metric.sphere 0 1) : 0 < ρ X := by
    apply hp
    rintro rfl
    simp at hX
  obtain ⟨M, hM⟩ := (isCompact_sphere 0 1).bddAbove_image
    (f := fun X => ⟪v, X⟫_ℝ / ρ X)
    ((continuous_const.inner continuous_id).continuousOn.div
      hc.continuousOn (fun X hX => (hs X hX).ne'))
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right ..), fun X => ?_⟩
  by_cases h : X = 0
  · simp [h, h0]
  let a := ‖X‖⁻¹
  have ha : 0 < a := inv_pos_of_pos (norm_pos_iff.mpr h)
  have hX : a • X ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have H : ⟪v, a • X⟫_ℝ / ρ (a • X) ≤ M := hM ⟨_, hX, rfl⟩
  have h' := (div_le_iff₀ (hs _ hX)).mp (H.trans (le_max_left M 1))
  rw [real_inner_smul_right, hρ a ha.le, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' ha

/- Move a momentum into the shell by dividing by a power. -/
private theorem exists_on_shell
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    {q : ℝ} (hq : 1 < q) (X) (hX : 1 ≤ ρ X) :
    ∃ n : ℕ, ρ ((q ^ n)⁻¹ • X) ∈ Icc 1 q := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hX hq
  have hp := pow_pos (zero_lt_one.trans hq) n
  use n
  rw [hρ _ (inv_nonneg.mpr hp.le)]
  constructor
  · rwa [le_inv_mul_iff₀ hp, mul_one]
  · rw [inv_mul_le_iff₀ hp, ← pow_succ]
    exact hhi.le

variable {M q : ℝ}

/- Cost of the narrow cutoff. -/
private def distShell (q y : ℝ) : ℝ := max 0 (max (1 - y) (y - q))

private theorem distShell_pos {y : ℝ} (hy : y ∉ Icc 1 q) :
    0 < distShell q y := by
  apply lt_max_of_lt_right
  contrapose! hy
  rw [max_le_iff, sub_nonpos, sub_nonpos] at hy
  exact hy

/- Uniformly bounded by `M` (when `M ≥ 0`); on the shell in our application this is
`max 0 (x + ε)`;
off it, this eventually vanishes. -/
private def tapered (q M : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  max 0 (min (M - (2 * M + n) * distShell q y) (x + 1 / (n + 1)))

private theorem tapered_le (hM : 0 ≤ M) (n : ℕ) (x y : ℝ) :
    tapered q M n x y ≤ M :=
  max_le hM (min_le_of_left_le
    (sub_le_self _ (mul_nonneg (by positivity) (le_max_left ..))))

private theorem tapered_inside (n : ℕ) {x y : ℝ}
    (hy : y ∈ Icc 1 q) (hx : x ≤ M - 1) :
    tapered q M n x y = max 0 (x + 1 / (n + 1)) := by
  have hd : distShell q y = 0 :=
    max_eq_left (max_le (sub_nonpos.mpr hy.1) (sub_nonpos.mpr hy.2))
  rw [tapered, hd, mul_zero, sub_zero, min_eq_right]
  exact (add_le_add hx (div_le_self (by norm_num) (by simp))).trans (sub_add_cancel ..).le

private theorem tapered_small (hM : 0 ≤ M) (n : ℕ) {x y : ℝ} (hy : y ≤ 1 / 2) :
    tapered q M n x y = 0 := by
  apply max_eq_left
  apply min_le_of_left_le
  rw [sub_nonpos]
  calc
    M = 2 * M * (1 / 2) := by ring
    _ ≤ (2 * M + n) * distShell q y := by
      apply mul_le_mul _ _ (by norm_num) (by positivity)
      · simp
      · exact le_max_of_le_right (le_max_of_le_left (by linarith))

private theorem tapered_outside {x y : ℝ} (hy : y ∉ Icc 1 q) :
    ∀ᶠ n : ℕ in atTop, tapered q M n x y = 0 := by
  have ht : Tendsto (fun n : ℕ => 2 * M + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (M / distShell q y))] with n hn
  exact max_eq_left <| min_le_of_left_le <| sub_nonpos.mpr <|
    (div_le_iff₀ (distShell_pos hy)).mp hn

/- Integrated cost converges, with a closed shell on the right-hand side.
We do not need a geometric formula for its boundary. -/
private theorem tendsto_deficit
    (v : Plane) (hρ : Measurable ρ) (hM : 0 ≤ M)
    (hb : ∀ X, ρ X ∈ Icc 1 q → ⟪v, X⟫_ℝ ≤ M - 1)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {μ : Measure Plane} (hμ : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤)
    (f : ℕ → Plane → ℝ) (hf : ∀ n, Measurable (f n))
    (hf_eq : ∀ n X, f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X)) :
    Tendsto (fun n => ∫ X, max 0 (f n X - g X) ∂μ) atTop
      (𝓝 (∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ)) := by
  rw [← integral_indicator (hρ measurableSet_Icc)]
  apply tendsto_integral_of_dominated_convergence
    ((ρ ⁻¹' Ioi (1 / 2)).indicator fun _ => M)
  · exact fun n => (measurable_const.max ((hf n).sub hg)).aestronglyMeasurable
  · rw [integrable_indicator_iff (hρ measurableSet_Ioi)]
    exact integrableOn_const hμ.ne
  · refine fun n => Eventually.of_forall fun X => ?_
    rw [Real.norm_of_nonneg (le_max_left ..), hf_eq]
    by_cases h : X ∈ ρ ⁻¹' Ioi (1 / 2)
    · rw [indicator_of_mem h]
      exact max_le hM ((sub_le_self _ (hgn X)).trans (tapered_le hM ..))
    · rw [indicator_of_notMem h, tapered_small hM _ (not_lt.mp h)]
      exact max_le le_rfl (sub_le_self 0 (hgn X))
  · refine Eventually.of_forall fun X => ?_
    by_cases h : X ∈ ρ ⁻¹' Icc 1 q
    · rw [indicator_of_mem h]
      have hx : Tendsto (fun n : ℕ => ⟪v, X⟫_ℝ + 1 / (n + 1)) atTop
          (𝓝 ⟪v, X⟫_ℝ) := by
        simpa only [add_zero] using
          tendsto_const_nhds (x := ⟪v, X⟫_ℝ) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
      apply (tendsto_const_nhds.max (hx.sub tendsto_const_nhds)).congr
      intro n
      rw [hf_eq, tapered_inside _ h (hb X h), ← max_sub_sub_right, ← max_assoc,
        max_eq_left (sub_le_self 0 (hgn X))]
    · rw [indicator_of_notMem h]
      exact tendsto_const_nhds.congr' <| by
        filter_upwards [tapered_outside (M := M) (x := ⟪v, X⟫_ℝ) h] with n hn
        rw [hf_eq, hn, max_eq_left (sub_le_self 0 (hgn X))]

end

/- Deficit limit principle. In the intended application `s` is the cost of
adding an exact leg, `t` the probe cost before the deficit-filling requests and `k` the number of
lanes. If every strict covering probe allows us to bound `s` by `t` plus
the cost of filling in the deficit for that probe, then we also get the
bound using just the shell deficit. -/
theorem le_shell_of_le_probe
    {q : ℕ} (hq : (1 : ℝ) < q)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ X, X ≠ 0 → 0 < ρ X)
    {μ : Measure Plane} (hμ : ∀ U ∈ 𝓝 (0 : Plane), μ Uᶜ < ⊤)
    (v : Plane)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {s t k : ℝ}
    (H : ∀ (f : PL), 0 ≤ f → (∀ᶠ X in 𝓝 0, f X = 0) → (∃ M, ∀ X, f X ≤ M) →
        ∀ δ > 0, ∀ A > 0, FrobCover q (fun X => f X - δ) v A →
        s ≤ t + k * ∫ X, max 0 (f X - g X) ∂μ) :
    s ≤ t + k * ∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ := by
  obtain ⟨A, hA, hAv⟩ := exists_bound hρ ρ.continuous hp v
  let M : ℝ := A * q + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hb (X) (hX : ρ X ∈ Icc 1 (q : ℝ)) : ⟪v, X⟫_ℝ ≤ M - 1 := by
    rw [show M - 1 = A * q from add_sub_cancel_right ..]
    exact (hAv X).trans (mul_le_mul_of_nonneg_left hX.2 hA.le)
  let d := 0 ⊔ ((PL.const 1 - ρ) ⊔ (ρ - PL.const q))
  let f (n : ℕ) : PL := 0 ⊔ ((PL.const M - (2 * M + n) • d) ⊓ Pair.pl ⟨v, 1 / (n + 1)⟩)
  have hf (n : ℕ) (X) : f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X) := rfl
  -- Tapered deficit converges; plug in the strict-cover hypothesis termwise.
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hsmall : ρ ⁻¹' Iic (1 / 2) ∈ 𝓝 (0 : Plane) :=
    ρ.continuous.continuousAt (Iic_mem_nhds (by rw [h0]; norm_num))
  have hfinite : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤ := by
    rw [← compl_Iic, preimage_compl]
    exact hμ _ hsmall
  have ht := tendsto_deficit v ρ.continuous.measurable hM hb hgn hg hfinite (fun n => f n)
    (fun n => (f n).continuous.measurable) hf
  refine ge_of_tendsto' ((ht.const_mul k).const_add t) fun n => ?_
  apply H (f n) le_sup_left _ _ (1 / (n + 1)) (by positivity) A hA
  · intro X hX
    have hl : 1 ≤ ρ X := le_of_mul_le_mul_left (by simpa using hX.le.trans (hAv X)) hA
    obtain ⟨i, hi⟩ := exists_on_shell hρ hq X hl
    refine ⟨i, ?_⟩
    rw [le_sub_iff_add_le, hf, tapered_inside _ hi (hb _ hi)]
    exact le_max_right ..
  · filter_upwards [hsmall] with X hX
    rw [hf]
    exact tapered_small hM _ hX
  · exact ⟨M, fun X => (hf n X).le.trans (tapered_le hM ..)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end
