import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMask

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Increment.lean -/
section

/- # Universal increment

A linear model has row locations and taps at linear forms (`A`).
Suppose in system `T` we have taps for some signals `z` at the model's
row locations and for the corresponding `A`-combinations at its tap
locations. We want to add some new combinations (`B`) as taps. This
costs at most the same addition to the model. The bound is stated
without subtraction, avoiding any finiteness assumptions.

We add the enlarged model independently, giving fresh rows `y`. We can
then pass through the following transformations at no cost:

1. `A y, B y` → `A (y + z), B (y + z)` (row shift).
2. → `A y, B (y + z)` (use taps for `A z`).
3. → `A y, B z` (lowest-degree face in `y`).

This leaves the original model independent. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X Y I J : Type} [CommRing R] [Field K] [Fintype Y]

private lemma shift_lin (z : Y → Signal R L X) (c : Y → R) :
    Signal.shift z (Signal.lin c (fun y => Signal.var (.inr y))) =
      Signal.lin c (fun y => Signal.var (.inr y)) +
      Signal.rename Sum.inl (Signal.lin c z) := by
  simp [Signal.lin, Signal.shift_var, Signal.shiftVar, smul_add, Finset.sum_add_distrib]

lemma increment [Graded.Law] [Finite L] [Finite X] [Finite I] [Finite J]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
    (A : I → Y → R) (B : J → Y → R)
    (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
    (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t := by
  let linear (c : Y → R) : Signal R L (X ⊕ Y) := Signal.lin c (fun y => Signal.var (.inr y))
  let old (c : Y → R) : Signal R L (X ⊕ Y) := Signal.rename Sum.inl (Signal.lin c z)
  let u : BoseWeight K L (X ⊕ Y) := BoseWeight.rename Sum.inl w
  let start := (T.addRows r).addTaps (Sum.elim a b) (fun k => linear (Sum.elim A B k))
  let shifted := start.shift z
  let reset := ((T.addRows r).addTaps b (fun j => linear (B j) + old (B j))).addTaps a
    (fun i => linear (A i))
  let final := ((T.addTaps b (fun j => Signal.lin (B j) z)).addRows r).addTaps a
    (fun i => linear (A i))
  rw [model_addTaps, ← add_model_eq, ← add_model_eq]
  change final.press P t u ≤ start.press P t u
  -- Step 1: shift
  have h₁ : shifted.press P t u ≤ start.press P t u := by
    have e : T.Embeds start Sum.inl :=
      (T.embeds_addRows r).trans (embeds_addTaps _ _ _)
    exact shift_le_independent P ht start z (fun y => e.taps (hr y)) w
  -- Step 2: restore homogeneous A taps
  have h₂ : reset.press P t u ≤ shifted.press P t u := by
    have e : T.Embeds shifted Sum.inl := by
      refine ⟨Sum.inl_injective, le_rfl, fun _ => rfl, fun i => ?_⟩
      rw [← Signal.shift_rename z]
      exact Taps.tap (T := shifted) (.inl i)
    have taps k :
        shifted.Taps (linear (Sum.elim A B k) + old (Sum.elim A B k)) (Sum.elim a b k) := by
      unfold linear old
      rw [← shift_lin]
      exact Taps.tap (T := shifted) (.inr k)
    refine press_mono_same_rows P ht ?_ u
    refine embeds_id le_rfl rfl ?_
    rintro ((i | j) | i)
    · exact e.tap i
    · exact taps (.inr j)
    · have hi : shifted.Taps (linear (A i) + old (A i) - old (A i)) (a i) :=
        (taps (.inl i)).sub (e.taps (ha i))
      rw [add_sub_cancel_right] at hi
      exact hi
  -- Step 3: face at zero in B taps
  refine le_trans ?_ (h₂.trans h₁)
  let wt : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h (x) : wt (.inl x) = 0 := rfl
  refine press_face P t reset wt (Sum.elim (fun _ => 0) (fun _ => 1)) final.tap ?_
    (fun l => IsFace.rename_zero h (w l))
  intro l
  have hl c : IsFace wt 1 (series P l (linear c)) (series P l (linear c)) :=
    face_lin P l c (f := Sum.inr) (fun _ => rfl)
  rintro ((i | j) | i)
  · exact face_rename P l h (T.tap i)
  · change IsFace wt 0 (series P l (linear (B j) + old (B j))) (series P l (old (B j)))
    have hf : IsFace wt 0 (series P l (old (B j))) (series P l (old (B j))) :=
      face_rename P l h _
    rw [map_add]
    simpa only [zero_add] using ((hl (B j)).zero_lower zero_lt_one).add hf
  · exact hl (A i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Proof.lean -/
section

/- # Proof of the sector calculus -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h

theorem law : Law := ⟨laws⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Proof.lean -/
section

/- # Proof of the Bose laws -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

local instance instGradedLaw :
    Graded.Law :=
  @Graded.law

private theorem laws {R K : Type} [CommRing R] [Field K]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) : LawAt P t where
  press_empty := press_empty P t
  press_comap := press_comap P t
  press_prod T U w u := press_prod P t T U w u
  press_addRows T r w := press_addRows P t T r w ht
  press_mono := press_mono P ht
  press_convex := press_convex P t
  shift_le := shift_le P ht
  model_translate r a A s := model_translate P t r a A s
  affine_lower := affine_lower P t
  increment := increment P ht
  wire := wire P ht

theorem law : Law where
  at_scale := laws

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/ProofTap.lean -/
section

/- # Cost of adding taps

Upper increment bound starting with an arbitrary read. By
flattening out the read derivation we can pass to a pool of
summands. We perturb their placement intercepts and use the
path bound, then pass to the limit. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

variable {R K L X J : Type} [CommRing R] [Field K]

private lemma pool {T : Bose R L X} {z : Signal R L X} {g : PL} (h : T.Read z g) :
    ∃ (Y : Type) (_ : Finite Y) (x : Y → Signal R L X) (r : Y → Pair),
      (∀ y, T.Taps (x y) (r y)) ∧
      ∀ p, ∃ s : Finset Y, s.Nonempty ∧ (∑ y ∈ s, x y) = z ∧ ∀ y ∈ s, g p ≤ r y p := by
  induction h with
  | @tap z a ha =>
    exact ⟨Unit, inferInstance, fun _ => z, fun _ => a, fun _ => ha,
      fun _ => ⟨{()}, Finset.singleton_nonempty _, Finset.sum_singleton _ _, fun _ _ => le_rfl⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
    obtain ⟨s', _, hz', hg'⟩ := h' p
    refine ⟨s.disjSum s', ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩,
      by simp [Finset.sum_disjSum, hz, hz'], ?_⟩
    rintro (u | u) hu
    · exact (min_le_left ..).trans (hg u (Finset.inl_mem_disjSum.mp hu))
    · exact (min_le_right ..).trans (hg' u (Finset.inr_mem_disjSum.mp hu))
  | @sup z g g' _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    rcases le_total (g' p) (g p) with le | le
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
      refine ⟨s.disjSum ∅, ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, add_zero]
        exact hz
      · simpa [Sum.forall, max_eq_left le] using hg
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h' p
      refine ⟨Finset.disjSum ∅ s, ⟨.inr y, Finset.inr_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, zero_add]
        exact hz
      · simpa [Sum.forall, max_eq_right le] using hg
  | mono _ hle ih =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    refine ⟨Y, inferInstance, x, r, hx, fun p => ?_⟩
    obtain ⟨s, hs, hz, hg⟩ := h p
    exact ⟨s, hs, hz, fun y hy => (hle p).trans (hg y hy)⟩

private lemma tendsto_excess (a : EReal) {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Tendsto (fun ε => a + (↑(∫ p, (f p - (g p - ε))⁺ ∂bose t) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (a + (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal))) := by
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr h)
  have hi (ε : ℝ) (hε : ε ≤ δ) : Integrable (fun p => (f p - (g p - ε))⁺) (bose t) :=
    PL.integrable_excess (f := f) (g := g - PL.const ε)
      (show f 0 < g 0 - ε by linarith) t
  have ht : Tendsto (fun ε => ∫ p, (f p - (g p - ε))⁺ ∂bose t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, (f p - g p)⁺ ∂bose t)) := by
    have he0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ :=
      he0.eventually (ge_mem_nhds hδ)
    refine tendsto_integral_filter_of_dominated_convergence _
      (he.mono fun ε hε => (hi ε hε).aestronglyMeasurable) ?_ (hi δ le_rfl) ?_
    · refine he.mono fun ε hε => .of_forall fun p => ?_
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact max_le_max (sub_le_sub le_rfl (sub_le_sub le_rfl hε)) le_rfl
    · refine .of_forall fun p => ?_
      have hx : Tendsto (fun ε => g p - ε) (𝓝[>] (0 : ℝ)) (𝓝 (g p)) := by
        simpa using (he0.const_sub (g p))
      exact (tendsto_const_nhds.sub hx).max tendsto_const_nhds
  exact (EReal.continuousAt_add (p := (a, (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal)))
    (by simp) (by simp)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr ht))

/- Cost of adding a batch of taps in an arbitrary system. -/
lemma taps [Finite L] [Finite X] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h : T.Read z g) (h0 : env b 0 < g 0) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨Y, _, x, r, hx, hg⟩ := pool h
  let I := {s : Finset Y // s.Nonempty ∧ (∑ y ∈ s, x y) = z}
  -- It suffices to get the bound using g - ε.
  apply ge_of_tendsto (tendsto_excess _ h0 S.t)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < g 0 - env b 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h0))
  filter_upwards [self_mem_nhdsWithin, hd] with ε (hε : 0 < ε) hsmall
  -- Available even after making intercepts distinct.
  obtain ⟨r', hinj, hr⟩ := Pair.exists_b_injective_approx r hε
  refine S.path_bound T w b (g := g - PL.const ε) (show env b 0 < g 0 - ε by linarith)
    x r' hinj ?_ (fun s : I => s.val) (fun s => s.prop.1) (fun s => s.prop.2) ?_
  · exact fun y => (hx y).tapped.2 _ (fun p => (hr y p).2.le)
  · intro p
    obtain ⟨s, hs, hz, hlo⟩ := hg p
    exact ⟨⟨s, hs, hz⟩, fun y hy => (sub_le_sub (hlo y hy) le_rfl).trans (hr y p).1.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Proof.lean -/
section

/- # The mask theorem

We complete the proof of `Mask.Law`, using the general tap
upper bound obtained via extrusion.

* For the upper bound, pay for adding side rows using the
  scalar formula; then add the head taps.
* For the lower bound we have to know that the independent
  dummy system costs at least the dummy integral. We use
  *completion*: one by one, tap each side variable also at
  the head profile. By the tap upper bound this costs at most
  the increase in dummy integral. At full completion we are
  back in the case of independently tapped rows, where the
  scalar formula applies again. -/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose

namespace BoseInsertion.Setup

variable {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
  (S : Setup R K) (M : Mask)

/- ### Side costs -/

def side (p : Plane) : ℝ :=
  ∑ y, (M.sideProfile y p - M.row y p)

lemma topTap (y : M.Y) : TopTap (M.sideFacet y) (M.row y) :=
  ⟨⟨none, rfl⟩, fun
    | none => .refl _
    | some j => .inr (M.side_lt y j)⟩

lemma integrable_side (t : ℝ) : Integrable (side M) (bose t) :=
  integrable_finsetSum _ (fun y _ => (topTap M y).integrable t)

def facets (j : Σ y, Option (M.J y)) : Pair :=
  M.sideFacet j.1 j.2

lemma side_formula :
    (model M.row (facets M) (fun j => coord j.1)).press S.P S.t =
      (↑(∫ p, side M p ∂bose S.t) : EReal) := by
  unfold facets
  rw [← cost, S.diagonal]
  simp_rw [S.scalar_eq (topTap M _)]
  unfold side
  rw [integral_finsetSum]
  case hf => exact fun y _ => (topTap M y).integrable S.t
  exact (map_sum (⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm

lemma excess (a b : ℝ) : (a - b)⁺ = a - (a ⊓ b) := by
  rw [posPart_def, sub_inf, sub_self, sup_comm]

/- ### Mask upper bound -/

lemma upper (T : Bose R L X) (w : BoseWeight K L X)
    {z : Signal R L X} {g : PL} (hz : T.Read z g) (h0 : M.profile 0 < g 0) :
    (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) ≤
      T.press S.P S.t w + (M.dummy S.t : EReal) +
      (↑(∫ p, (M.profile p - g p)⁺ ∂bose S.t) : EReal) := by
  -- Before adding head taps, the head share can be read at the
  -- minimum of the input read and all side clauses.
  let c (i : Option M.Y) := i.elim g M.sideProfile
  let r := finInf c
  have rh : M.headProfile 0 < r 0 := by
    rw [PL.finInf_apply, lt_finInf_iff]
    rintro (_ | y)
    · rw [← M.profile_zero]; exact h0
    · exact (M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm
  -- Paying the side price plus head excess over r amounts
  -- to paying dummy plus whole-mask excess over g.
  have hcharge :
      (∫ p, side M p ∂bose S.t) + (∫ p, (M.headProfile p - r p)⁺ ∂bose S.t) =
        M.dummy S.t + (∫ p, (M.profile p - g p)⁺ ∂bose S.t) := by
    have e : M.headProfile ⊓ r = M.profile ⊓ g := by
      apply eq_of_forall_le_iff
      intro f
      simp only [r, Mask.profile, le_inf_iff, le_finInf_iff, Option.forall]
      rw [and_assoc, and_comm (b := f ≤ g)]
      rfl
    rw [← integral_add (integrable_side M _) (PL.integrable_excess rh _), Mask.dummy,
      ← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess h0 _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [M.dummyProfile_apply, excess, ← PL.inf_apply, e, PL.inf_apply, excess, side]
    abel
  -- U adds side rows + taps, V then adds head taps.
  let W := BoseWeight.rename (Sum.inl (β := M.Y)) w
  let U := (T.addRows M.row).addTaps (facets M) (fun j => Signal.var (.inr j.1))
  let x := M.share Sum.inr (Signal.rename Sum.inl z) none
  let V := U.addTaps M.head (fun _ => x)
  have hU : U.press S.P S.t W =
      T.press S.P S.t w + (↑(∫ p, side M p ∂bose S.t) : EReal) := by
    simpa only [S.side_formula, lin_coord] using
      S.law.press_addModel T M.row (facets M) (fun j => coord j.1) w
  have e : T.Embeds U Sum.inl := (T.embeds_addRows M.row).trans (embeds_addTaps ..)
  have e' : U.Embeds V id := embeds_addTaps ..
  have hs (y : M.Y) (i : Option (M.J y)) :
      U.Taps (Signal.var (.inr y)) (M.sideFacet y i) :=
    taps_addTaps (T.addRows M.row) (facets M) (fun j => Signal.var (.inr j.1)) ⟨y, i⟩
  have hr : U.Read x r := by
    have h : U.Read (∑ y : M.Y, Signal.var (.inr y)) r :=
      .sum fun y _ => .mono (.finSup fun i => .tap (hs y i)) (finInf_le c (.some y))
    exact ((e.read hz).sub h).mono (le_inf (finInf_le c none) le_rfl)
  have hv : (T.mask M z).Embeds V id := by
    rw [mask_embeds_iff Function.injective_id]
    refine ⟨e.trans e', ⟨fun _ => rfl, ?_⟩⟩
    rintro (i | ⟨y, i⟩)
    · exact taps_addTaps U M.head (fun _ => x) i
    · have h := e'.taps (hs y (.some i))
      rw [Signal.rename_id] at h
      exact h
  rw [add_assoc, ← EReal.coe_add, ← hcharge, EReal.coe_add, ← add_assoc, ← hU]
  exact (S.law.press_mono_id hv W).trans (S.taps U W M.head hr rh)

/- ### One-coordinate completion -/

section Complete

variable (y : M.Y)

/- Add copies of the head facets to the side clause `y`. -/
abbrev complete : Mask :=
  { M with
    J x := M.J x ⊕ { _i : M.I // x = y }
    finiteJ _ := inferInstance
    side x := Sum.elim (M.side x) (fun j => M.head j)
    side_lt x := Sum.rec (M.side_lt x) (fun j => M.head_lt j x) }

lemma le_complete (x : M.Y) :
    M.sideProfile x ≤ (complete M y).sideProfile x := by
  refine finSup_le ?_
  rintro (_ | j)
  · exact (complete M y).row_le x
  · exact (complete M y).side_le x (.inl j)

lemma complete_ne {x : M.Y} (h : x ≠ y) :
    (complete M y).sideProfile x = M.sideProfile x := by
  refine le_antisymm (finSup_le ?_) (le_complete M y x)
  rintro (_ | j | j)
  · exact M.row_le x
  · exact M.side_le x j
  · exact (h j.prop).elim

lemma complete_y :
    (complete M y).sideProfile y = M.sideProfile y ⊔ M.headProfile := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (_ | j | j)
    · exact le_sup_of_le_left (M.row_le y)
    · exact le_sup_of_le_left (M.side_le y j)
    · exact le_sup_of_le_right (M.head_le j)
  · exact sup_le (le_complete M y y) (finSup_le fun i =>
      (complete M y).side_le y (.inr ⟨i, rfl⟩))

lemma profile_eq :
    M.profile = M.sideProfile y ⊓ (complete M y).profile := by
  apply le_antisymm
  · refine le_inf (M.profile_le_side y) (le_finInf ?_)
    rintro (_ | x)
    · exact M.profile_le_head
    · exact (M.profile_le_side x).trans (le_complete M y x)
  · refine le_finInf ?_
    rintro (_ | x)
    · exact inf_le_of_right_le (complete M y).profile_le_head
    · rw [M.clause_some]
      by_cases h : x = y
      · subst x; exact inf_le_left
      rw [← complete_ne M y h]
      exact inf_le_of_right_le ((complete M y).profile_le_side x)

/- Profile at which we can already read the variable `y` before completing it,
in the dummy system. -/
def reach : PL := M.sideProfile y ⊔ (complete M y).profile

lemma reach_zero : M.headProfile 0 < reach M y 0 :=
  ((M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm).trans_le le_sup_left

-- head H; new profile f; old side s; new max(s,H)
-- dummy change = [max(s,H) - s] - [f - min(s,f)]
--              = (H - max(s, f))⁺
lemma charge (s H f : ℝ) (h : f ≤ H) :
    max s H - s - (f - min s f) = (H - max s f)⁺ := by
  rw [posPart_def]
  rw [show (0 : ℝ) = max s f - max s f by simp, max_sub_sub_right,
    max_left_comm, max_eq_left h]
  linear_combination max_add_min s f

lemma complete_side (p : Plane) :
    side (complete M y) p - side M p =
      max (M.sideProfile y p) (M.headProfile p) - M.sideProfile y p := by
  classical
  unfold side
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single y]
  · rw [complete_y, PL.sup_apply]
    exact sub_sub_sub_cancel_right ..
  · intro x hx
    rw [complete_ne M y hx]
    exact sub_self _

lemma complete_dummy (t : ℝ) :
    (complete M y).dummy t =
      M.dummy t + ∫ p, (M.headProfile p - reach M y p)⁺ ∂bose t := by
  unfold Mask.dummy
  rw [← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess (reach_zero M y) _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  rw [Mask.dummyProfile_apply, Mask.dummyProfile_apply, profile_eq M y, PL.inf_apply,
    reach, PL.sup_apply, ← charge _ (M.headProfile p) _ ((complete M y).profile_le_head p),
    ← complete_side]
  unfold side
  rw [show (complete M y).headProfile = M.headProfile from rfl]
  abel

variable {T : Bose R Unit M.Y}

lemma read_reach (h : M.Applied T id 0) :
    T.Read (Signal.var y) (reach M y) := by
  classical
  refine .sup (h.tappedShare (some y)).read ?_
  -- For the second read use the negative sum of all other shares.
  have e := M.sum_share (L := Unit) (R := R) id 0
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (some y), M.share_some, id_eq, add_eq_zero_iff_eq_neg] at e
  rw [e]
  refine Read.neg (.sum fun c _ => (h.tappedShare c).read.mono ?_)
  rcases c with ⟨_ | x, hx⟩
  · exact (complete M y).profile_le_head
  · exact ((complete M y).profile_le_side x).trans
      (complete_ne M y (fun he => hx (congrArg some he))).le

lemma applied_complete (h : M.Applied T id 0) :
    (complete M y).Applied (T.addTaps M.head fun _ => Signal.var y) id 0 := by
  have h' := h.rename (T.embeds_addTaps M.head fun _ => Signal.var y)
  rw [Function.id_comp, Signal.rename_id] at h'
  refine ⟨h.row, ?_⟩
  rintro (i | ⟨x, j | ⟨i, hx⟩⟩)
  · exact h'.head i
  · exact h'.side x j
  · change (T.addTaps M.head fun _ => Signal.var y).Taps (Signal.var x) (M.head i)
    rw [hx]
    exact taps_addTaps T M.head (fun _ => Signal.var y) i

end Complete

/- ### Mask lower bound -/

/- A system carrying the taps of a dummy mask must pay at
least the dummy integral. `l` enumerates any side rows that
might still need completion. -/
lemma dummy_le {T : Bose R Unit M.Y} (h : M.Applied T id 0) (l : List M.Y)
    (hl : ∀ y ∉ l, M.headProfile ≤ M.sideProfile y) :
    (M.dummy S.t : EReal) ≤ T.press S.P S.t := by
  induction he : l.length generalizing M with
  | zero =>
    -- All rows are complete. It's enough to pay for the side taps alone.
    obtain rfl := List.length_eq_zero_iff.mp he
    have ep : M.profile = M.headProfile := by
      refine le_antisymm M.profile_le_head (le_finInf ?_)
      rintro (_ | y)
      · exact le_rfl
      · exact hl y (by simp)
    have ed : (fun p => M.dummyProfile p) = side M := by
      funext p
      simp [M.dummyProfile_apply, ep, side]
    rw [Mask.dummy, ed, ← S.side_formula]
    apply S.law.press_mono_one (f := id)
    rw [model_embeds_iff _ _ _ Function.injective_id]
    simp only [lin_coord]
    exact ⟨h.row, fun j => h.sideFacet j.1 j.2⟩
  | succ n ih =>
    obtain _ | ⟨y, l⟩ := l
    · simp at he
    have hl' : ∀ x ∉ l, M.headProfile ≤ (complete M y).sideProfile x := by
      intro x hx
      by_cases e : x = y
      · rw [e, complete_y]; exact le_sup_right
      exact (hl x (by simpa [e] using hx)).trans (le_complete M y x)
    -- Induction gives the lower bound after completing y.
    -- The cost of doing so is at most the increase in dummy integral.
    have h₁ := ih (complete M y) (applied_complete M y h) l hl' (by simpa using he)
    rw [complete_dummy, EReal.coe_add] at h₁
    have h₂ := S.taps T 1 M.head (read_reach M y h) (reach_zero M y)
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (h₁.trans h₂)

/- Mask tap coefficients on the side variables. -/
def coeff : M.Tap → M.Y → R :=
  Sum.elim (fun _ _ => -1) (fun p => coord p.1)

omit [Finite L] [Finite X] in
lemma mask_tapSig (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    M.tapSig j z i =
      Signal.lin (coeff M i) (fun y => Signal.var (j y)) +
        Sum.elim (fun _ => z) (fun _ => 0) i := by
  cases i
  · simp [Mask.tapSig, coeff, Signal.lin, sub_eq_neg_add]
  · simp [Mask.tapSig, coeff]

lemma lower (T : Bose R L X) (w : BoseWeight K L X) (z : Signal R L X) :
    T.press S.P S.t w + (M.dummy S.t : EReal) ≤
      (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) := by
  -- The linear part of the new taps (in mask variables)
  -- is just the dummy model.
  let offset : M.Tap → Signal R L X := Sum.elim (fun _ => z) (fun _ => 0)
  have e : M.tapSig Sum.inr (Signal.rename Sum.inl z) =
      fun i => Signal.lin (coeff M i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (offset i) := by
    funext i
    rw [mask_tapSig]
    cases i <;> simp [offset]
  rw [mask, e]
  refine le_trans (add_le_add le_rfl ?_)
    (S.law.affine_lower T M.row M.tapLoc (coeff M) offset w)
  refine S.dummy_le M ⟨fun _ => rfl, fun i => ?_⟩ Finset.univ.toList (by simp)
  rw [mask_tapSig, show Sum.elim (fun _ => 0) (fun _ => 0) i =
    (0 : Signal R Unit M.Y) by cases i <;> rfl, add_zero]
  exact model_taps _ _ _ i

end BoseInsertion.Setup

open BoseInsertion

def maskSetup [Bose.Law] {R K : Type} [CommRing R] [Field K] (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) : Setup R K :=
  ⟨P, t, ht, Bose.Law.at_scale P ht⟩

/- Deduction of the mask theorem from the basic Bose pressure laws. -/
theorem Mask.law_of_bose [Bose.Law] : Mask.Law where
  lower T P _ ht w M z := (maskSetup P ht).lower M T w z
  upper T P _ ht w M _ _ hz hg := (maskSetup P ht).upper M T w hz hg
  tap T P _ ht w a _ _ hz ha := by
    have h := (maskSetup P ht).taps T w (fun _ : Unit => a) hz (by simpa [env_const] using ha)
    rw [env_const] at h
    exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Theorem.lean -/
section

/- # The mask law -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

/- Lower and upper pressure bounds for masks. -/
theorem law : Law := @law_of_bose Bose.law

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Law.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/- Coverage for one signal z. Suppose `max(0,g)` is already available.
This condition lets us additionally cover `f`, in the thermal-to-cold
comparison. The excess must be paid for, point by point, by some tag;
allow a finite list of tag witnesses, each with its own positive
margin δ. -/
def TagCover {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) (T : Bose R L X) (z : Signal R L X)
    (f g : PL) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (l : α → PL) (δ : α → ℝ),
      (∀ a, n a ≤ p ∧ T.Tag p (n a) z (l a) ∧ 0 < δ a) ∧
      (∀ P, max 0 (g P) < f P → ∃ a,
        f P ≤ max 0 (g P) + n a * D.beta ∧ f P + δ a ≤ l a P)

/- Compare normalized pressures of two mask families. Subject to
the coverage criterion, thermal pressure with the plus masks is no
higher than cold pressure with the minus masks (asymptotically). -/
class EnvelopeLaw : Prop where
  compare {R K L X ι : Type} [CommRing R] [Field K] [CharZero K]
    [Finite L] [Finite X] [Finite ι] {p : ℕ} [Fact p.Prime]
    (D : LocalData R K p) (T : Bose R L X)
    (plus minus : ι → Mask) (z : ι → Signal R L X)
    (hz : ∀ i, T.Taps (z i) 0) (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (minus i).profile) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Cancel.lean -/
section

/- # Mask cancellation in thermal comparisons -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L] [Finite X]
    {D : LocalData R K p} {T : Bose R L X} [Mask.Law]

/- Cancel a mask below an existing read. -/
lemma mask_cancel {M : Mask} {η : Signal R L X} {h : PL}
    (ht : T.Read η h) (hM : ∀ P, M.profile P < h P) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M η) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w := by
  refine Rel.mono (Rel.sub hb M.dummy) (fun t P _ ha => ?_) (fun t _ H ha => ?_)
  · rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact Mask.Law.lower _ _ ha.pos _ _ _
  · rw [EReal.sub_le_iff_le_add (by simp) (by simp)]
    refine (Mask.Law.upper _ _ ha.pos _ _ ht (hM 0)).trans ?_
    have he (P) : (M.profile P - h P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hM P).le)
    simp [he]

lemma mask_zero_cancel (M : Mask) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M 0) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w :=
  mask_cancel (.zero (M.profile + .const 1)) (by simp) hb

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Sides.lean -/
section

/- # Exchanging rows with taps

This file prepares the two sides of the exchange and demonstrates
the transposition identity: a mask with one tap and rows indexed by Y
turns into one row, taps indexed by Y and an exponential phase in the
weight. The coefficients agree up to legwise diagonal maps. No
positions, intercepts, absolute values etc. are needed for the
identity itself. We give formulas connecting the scores in terms
of the intercepts on both sides. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

variable {R K L X I Y : Type} [CommRing R] [Field K]

namespace Bose

/- A simple mask, with arbitrary intercepts. -/
def maskSide [Fintype Y] (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (z : Signal R L X) : Bose R L (X ⊕ Y) :=
  (T.addRows r).addTap a (Signal.rename Sum.inl z - ∑ y, Signal.var (.inr y))

/- Exchange the simple mask. (We must also insert the phase, below.) -/
def phaseSide [Finite Y] (T : Bose R L X) (b : Pair) (s : Y → Pair) :
    Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => b)).addTaps s (fun _ => Signal.var (.inr ()))

private lemma press_of_map_eq [Finite L] [Finite X] {P : Pricing R K} {φ : R →+* K}
    (T : Bose R L X) (h : P.map = φ) (t : ℝ) (w : BoseWeight K L X) :
    T.press P t w = ((T.map φ).graded t w).pressure P.price := by
  subst φ
  rfl

end Bose

namespace LocalData

variable {p : ℕ} (D : LocalData R K p)

/- Phase e(s^n z U) for the new row U. -/
def phaseWeight [Finite X] [CharZero K] (n : ℕ)
    (z : Signal R L X) (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Unit) :=
  BoseWeight.rename Sum.inl w *
    D.phase n (Signal.rename Sum.inl z * Signal.var (.inr ()))

/- ## Diagonal maps -/

section

variable (n : ℕ)

/- `(π s^n)^k/k!` -/
def markedCoeff (k : ℕ) : K :=
  D.coeff k * (D.s ^ n) ^ k

/- `(-π s^n)^j/j!` -/
def rowFactor (j : ℕ) : K :=
  (-1) ^ j * D.markedCoeff n j

private lemma markedCoeff_eq (k : ℕ) :
    D.markedCoeff n k = (D.pi * D.s ^ n) ^ k / k.factorial := by
  rw [markedCoeff, coeff, div_mul_eq_mul_div, mul_pow]

private lemma rowFactor_eq (j : ℕ) :
    D.rowFactor n j = (-(D.pi * D.s ^ n)) ^ j / j.factorial := by
  rw [rowFactor, markedCoeff_eq, ← mul_div_assoc, ← neg_pow]

variable [Fintype Y]

/- Exchange factor on the phase side; multiply by this factor to
return to mask coefficients. -/
def multiplier (d : Deg (X ⊕ Unit) (I ⊕ Y)) : K :=
  (∏ y, D.rowFactor n (d.2 (.inr y))) * (D.markedCoeff n (d.1 (.inr ())))⁻¹

lemma multiplier_block (d : Deg X I) (k : ℕ) (j : Y →₀ ℕ) :
    D.multiplier n (split.symm (d, Finsupp.single () k, j)) =
      (∏ y, D.rowFactor n (j y)) * (D.markedCoeff n k)⁻¹ := by
  change _ * (D.markedCoeff n (Finsupp.single () k ()))⁻¹ = _
  rw [Finsupp.single_eq_same]
  rfl

lemma pure_multiplier [Finite X] [Finite I] (a : Graded K L (X ⊕ Unit) (I ⊕ Y)) :
    a.degreeView.Pure (D.multiplier n) := by
  unfold multiplier
  refine View.Pure.mul (View.pure_prod fun y _ => ?_) ?_
  · exact View.Has.pure (s := a.tap (.inr y)) fun d e h =>
      congrArg _ (h.2 (.inr y) rfl)
  · exact View.Has.pure (s := a.row (.inr ())) fun d e h =>
      congrArg (fun k => (D.markedCoeff n k)⁻¹) (h.1 (.inr ()) rfl)

variable [Fact p.Prime] [CharZero K]

lemma markedCoeff_ne_zero (k : ℕ) : D.markedCoeff n k ≠ 0 :=
  mul_ne_zero (D.coeff_ne_zero _) (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))

lemma rowFactor_ne_zero (j : ℕ) : D.rowFactor n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (D.markedCoeff_ne_zero n _)

lemma multiplier_ne_zero (d : Deg (X ⊕ Unit) (I ⊕ Y)) :
    D.multiplier n d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => D.rowFactor_ne_zero n _)
    (inv_ne_zero (D.markedCoeff_ne_zero n _))

end

/- ## Comparing arrays -/

private lemma graded_coeff_map (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) :
    ((T.map D.φ).graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * D.image l (T.powers d.2)) := by
  erw [Bose.graded_coeff, Bose.powers_map, image_apply]

variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)

/- The mask-side array, at scale t. -/
def maskArray : Graded K L (X ⊕ Y) (T.I ⊕ Unit) :=
  ((T.maskSide a r z).map D.φ).graded t (BoseWeight.rename Sum.inl w)

/- The phase-side array. -/
def phaseArray [CharZero K] : Graded K L (X ⊕ Unit) (T.I ⊕ Y) :=
  ((T.phaseSide b s).map D.φ).graded t (D.phaseWeight n z w)

lemma press_maskSide [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) =
      (D.maskArray T t a r z w).pressure P.price :=
  Bose.press_of_map_eq (T.maskSide a r z) h t _

lemma press_phaseSide [CharZero K] [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.phaseSide b s).press P t (D.phaseWeight n z w) =
      (D.phaseArray T t n b s z w).pressure P.price :=
  Bose.press_of_map_eq (T.phaseSide b s) h t _

open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

-- Common factor in both arrays
private def common (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * D.image l (T.powers d.2)

private lemma maskArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).coeff l (split.symm (d, j, Finsupp.single () k)) =
      MvPowerSeries.coeff (sumIndex (d.1, j))
        (rename Sum.inl (common D T w l d) *
          (rename Sum.inl (D.image l z) - ∑ y, MvPowerSeries.X (.inr y)) ^ k) := by
  erw [maskArray, graded_coeff_map]
  change MvPowerSeries.coeff (sumIndex (d.1, j)) (_ * D.image l
    ((T.maskSide a r z).powers (d.2.sumElim (Finsupp.single () k)))) = _
  unfold maskSide
  erw [powers_addTap, powers_addRows]
  simp only [map_mul, map_pow, map_sub, map_sum, image_rename, image_var,
    BoseWeight.rename_apply, mul_assoc, common]

private lemma maskArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) =
      T.score t d - (∑ y, j y * (r y).b) / t + k * a.b / t := by
  change (T.maskSide a r z).score t (splitTap.symm (splitRows.symm (d, j), k)) = _
  unfold maskSide
  rw [score_addTap, score_addRows, Finsupp.sum_fintype _ _ (by simp)]

variable [CharZero K]

private lemma phaseArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).coeff l (split.symm (d, Finsupp.single () k, j)) =
      MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
        (rename Sum.inl (common D T w l d) *
          (PowerSeries.subst
            (rename Sum.inl (D.image l z) * MvPowerSeries.X (.inr ())) (D.exp n) *
            ∏ y, MvPowerSeries.X (.inr ()) ^ j y)) := by
  erw [phaseArray, graded_coeff_map, phaseWeight, Pi.mul_apply, BoseWeight.rename_apply]
  rw [phase_apply]
  change MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
    (_ * D.image l ((T.phaseSide b s).powers (d.2.sumElim j))) = _
  unfold phaseSide
  erw [powers_addTaps, powers_addRows, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul, map_prod, map_pow, image_rename, image_var, common]
  rw [mul_mul_mul_comm]

private lemma phaseArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
      T.score t d - k * b.b / t + (∑ y, j y * (s y).b) / t := by
  change (T.phaseSide b s).score t
    (splitTaps.symm (splitRows.symm (d, Finsupp.single () k), j)) = _
  unfold phaseSide
  rw [score_addTaps, score_addRows, Finsupp.sum_single_index (by simp),
    Finsupp.sum_fintype _ _ (by simp)]

lemma array_score_diff (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) -
      (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
    k * (a.b + b.b) / t - ∑ y, j y * ((r y).b + (s y).b) / t := by
  rw [maskArray_score, phaseArray_score, ← Finset.sum_div]
  simp only [mul_add, Finset.sum_add_distrib, add_div]
  abel

/- Single-copy diagonal identity, with no condition on leg positions. -/
lemma array_exchange [Fact p.Prime] (l : L) :
    ∀ e, (D.maskArray T t a r z w).coeff l e =
      (D.phaseArray T t n b s z w).coeff l (swap e) * D.multiplier n (swap e) := by
  refine forall_maskDegree fun d j k => ?_
  rw [swap_block, multiplier_block, maskArray_coeff, phaseArray_coeff, ← mul_assoc,
    ← div_eq_mul_inv, eq_div_iff (D.markedCoeff_ne_zero n k), mul_comm _ (D.markedCoeff n k),
    mul_comm _ (∏ y, D.rowFactor n (j y)), markedCoeff_eq]
  simp only [rowFactor_eq]
  exact exchange_coeff ..

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/TapLower.lean -/
section

/- # Cost of perturbing a tap

A consequence of the single tap upper bound: lowering a tap by h
changes pressure by at most O(h) if an existing read has a strict
intercept gap there. We need a uniform continuity statement. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter Topology

private lemma small_integral {f g : PL} (hfg : f 0 < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (k : PL) (_ : g ≤ k) (_ : f - .const h ≤ k) (t : ℝ),
      (∫ x, (f x - k x)⁺ ∂bose t) ≤ ε := by
  let S := {x | g x ≤ f x}
  have hs : Sᶜ ∈ 𝓝 (0 : Plane) :=
    (f.continuous.continuousAt.eventually_lt g.continuous.continuousAt hfg).mono
      fun _ hx => not_le.mpr hx
  have hfin := radial_lt_top hs
  obtain ⟨h, hh, hm⟩ := exists_pos_mul_lt he (radial.real S)
  refine ⟨h, hh, fun k hgk hfk t => ?_⟩
  have hl := bose_le_radial t S
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · calc
      _ ≤ h * (bose t).real S := by
        apply (le_abs_self _).trans
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const (hl.trans_lt hfin) fun x _ => ?_
        rw [Real.norm_of_nonneg (posPart_nonneg _)]
        exact max_le (sub_le_comm.mp (hfk x)) hh.le
      _ ≤ h * radial.real S := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hl) hh.le
      _ ≤ ε := by simpa [mul_comm] using hm.le
  · intro x hx
    exact posPart_eq_zero.mpr (sub_nonpos.mpr ((not_le.mp hx).le.trans (hgk x)))

/- Lower a tap's intercept by `h`, with pressure change bounded by
ε uniformly in prices, scale and weight. -/
lemma press_addTap_lower [Mask.Law] {R K L X : Type} [CommRing R] [Field K]
    [Finite L] [Finite X] {T : Bose R L X}
    {a : Pair} {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (P : Pricing R K) (t : ℝ) (_ : 0 < t) (w : BoseWeight K L X),
      (T.addTap a z).press P t w ≤
        (T.addTap ⟨a.site, a.b - h⟩ z).press P t w + ε := by
  obtain ⟨h, hh, hlo⟩ := small_integral (f := a.pl) (g := g) (by simpa using ha) he
  refine ⟨h, hh, fun P t ht w => ?_⟩
  let b : Pair := ⟨a.site, a.b - h⟩
  let U := T.addTap b z
  have emb : T.Embeds U id := embeds_addTaps ..
  have hu : U.Read z (g ⊔ b.pl) :=
    (show U.Read z g by simpa using emb.read hr).sup (.tap (taps_addTaps _ _ _ ()))
  calc
    _ ≤ (U.addTap a z).press P t w := by
      have emb' : (T.addTap a z).Embeds (U.addTap a z) id := by
        unfold addTap
        refine (emb.trans (embeds_addTaps ..)).addTaps ?_
        intro i
        simp only [Function.comp_id, Signal.rename_id]
        exact taps_addTaps _ _ _ ()
      simpa using (Law.at_scale P ht).press_mono emb' w
    _ ≤ _ := by
      apply (Mask.Law.tap U P ht w a hu (ha.trans_le (le_max_left ..))).trans
      refine add_le_add_right (EReal.coe_le_coe_iff.mpr
        (hlo (g ⊔ b.pl) le_sup_left ?_ t)) _
      apply le_sup_of_le_right
      intro x
      simp [b, Pair.apply_def, add_sub_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Pressure.lean -/
section

/- # The pressure cost of an exchange

* **Cold exchange**: Pressure stays the same (scores also stay
  the same).
* **Thermal exchange**: We may lower all intercepts of the simple
  mask by the charge nβ **and** perform the exchange. Any drop in
  pressure is o(1).

Here β is the rescaled charge per unit. The powers of the marker
in the diagonal maps are crucial: their thermal score pays exactly
for the lowering. Cost also arises from the single-leg exponential
coefficients. To bound this, we use the sublinear growth of their
valuation. As we only need o(1), we can proceed a little differently
from the proof in ERH: perturb one intercept down slightly, using a
continuity bound for changing just one tap, and then bound the total
cost via diagonal maps directly. We thus don't need to reason about
degrees of near-optimal sectors. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

namespace Pair

/- When turning a row into a tap or vice versa, negate intercept. -/
def dual (a : Pair) : Pair := ⟨a.site, -a.b⟩

variable (a : Pair)

@[simp] lemma dual_site : a.dual.site = a.site := rfl
@[simp] lemma dual_b : a.dual.b = -a.b := rfl

@[simp] lemma dual_dual : a.dual.dual = a := Pair.ext rfl (neg_neg _)

lemma dual_neg (x) : a.dual (-x) = -a x := by
  simp [apply_def, add_comm]

end Pair

namespace LocalData

variable {R K L X I Y : Type} [CommRing R] [Field K] {p : ℕ}

/- Dual of lowered pair, for use with thermal prices. -/
def loweredDual (D : LocalData R K p) (n : ℕ) (a : Pair) : Pair :=
  (a + Pair.mk 0 (-(n * D.beta))).dual

lemma loweredDual_site (D : LocalData R K p) (n : ℕ) (a : Pair) :
    (D.loweredDual n a).site = a.site := by simp [loweredDual]

@[simp] lemma loweredDual_zero (D : LocalData R K p) (a : Pair) :
    D.loweredDual 0 a = a.dual := by
  simp [loweredDual, show Pair.mk 0 0 = 0 from rfl]

lemma loweredDual_neg (D : LocalData R K p) (n : ℕ) (a : Pair) (x) :
    D.loweredDual n a (-x) = n * D.beta - a x := by
  simp [loweredDual, Pair.dual_neg, sub_eq_add_neg]

private lemma share_read {T : Bose R L X} {z : Signal R L X} {g : PL}
    {r : Y → Pair} {c : ℝ} (hz : T.Read z g) (hg : c < g 0)
    (hr : ∀ y, c < (r y).b) (s : Finset Y) :
    ∃ f, c < f 0 ∧
      (T.addRows r).Read (Signal.rename Sum.inl z - ∑ y ∈ s, Signal.var (.inr y)) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simpa using (T.embeds_addRows r).read hz⟩
  | @insert y s hy ih =>
    obtain ⟨f, hf, hz'⟩ := ih
    refine ⟨f ⊓ (r y).pl, by simpa using And.intro hf (hr y), ?_⟩
    rw [Finset.sum_insert hy, add_comm, ← sub_sub]
    exact hz'.sub (.tap (.row _))

variable [CharZero K] [Fact p.Prime]
    {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}

/- Lossless cold exchange. -/
lemma exchange_cold [Graded.Law] [Finite X] [Fintype Y] [Finite L]
    (ha : D.Admissible t P H)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide a r z).press H t (BoseWeight.rename Sum.inl w) =
      (T.phaseSide a.dual (fun y => (r y).dual)).press H t (D.phaseWeight n z w) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.cold_map, press_phaseSide _ _ _ _ _ _ _ _ ha.cold_map]
  refine (Law.press H.price).diagonal_eq _ _ swap (D.multiplier n) (D.multiplier_ne_zero n)
    (D.pure_multiplier n _) ?_ rfl (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · refine forall_maskDegree fun d j k => ?_
    rw [ha.cold, add_zero, swap_block, ← sub_eq_zero, array_score_diff]
    simp

variable [Fintype Y]

/- Log of the exchange factor for a valuation v. -/
private lemma log_multiplier (v : AbsoluteValue K ℝ) (n : ℕ) (d : Deg X I)
    (k : ℕ) (j : Y →₀ ℕ) :
    Real.log (v (D.multiplier n (split.symm (d, Finsupp.single () k, j)))) =
      (∑ y, (Real.log (v (D.coeff (j y))) + j y * (n * Real.log (v D.s)))) -
      (Real.log (v (D.coeff k)) + k * (n * Real.log (v D.s))) := by
  have hm (i : ℕ) : Real.log (v (D.markedCoeff n i)) =
      Real.log (v (D.coeff i)) + i * (n * Real.log (v D.s)) := by
    rw [markedCoeff, map_mul, Real.log_mul (v.ne_zero (D.coeff_ne_zero i))
      (v.ne_zero (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))),
      map_pow, map_pow, Real.log_pow, Real.log_pow]
  have hr (i : ℕ) : v (D.rowFactor n i) = v (D.markedCoeff n i) := by
    rw [rowFactor, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  rw [multiplier_block, map_mul, map_prod, map_inv₀]
  simp_rw [hr]
  have hz (i) := v.ne_zero (D.markedCoeff_ne_zero n i)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun _ _ => hz _) (inv_ne_zero (hz k)),
    Real.log_inv, Real.log_prod (fun _ _ => hz _)]
  simp only [hm, sub_eq_add_neg]

variable [Finite X] [Finite L]

private lemma exchange_perturbed [Graded.Law] (ha : D.Admissible t P H)
    {h C : ℝ} (hc : ∀ k, -Real.log (P.v (D.coeff k)) ≤ (h * k + C) / t)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide ⟨a.site, a.b - h⟩ r z).press P t (BoseWeight.rename Sum.inl w) ≤
      (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
        (D.phaseWeight n z w) + (↑(C / t) : EReal) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.hot_map, press_phaseSide _ _ _ _ _ _ _ _ ha.hot_map]
  refine (Law.press P.price).diagonal _ _ swap (D.multiplier n) (D.pure_multiplier n _)
    ?_ ?_ (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl)
      (fun y => (D.loweredDual_site n (r y)).symm) (fun _ => (D.loweredDual_site n a).symm)
  · exact le_refl _
  refine forall_maskDegree fun d j k _ => ?_
  rw [swap_block, log_multiplier, ha.hot_s, ← sub_le_iff_le_add', add_sub_right_comm,
    array_score_diff]
  have hr : (∑ y, (Real.log (P.v (D.coeff (j y))) + j y * (n * (D.beta / t)))) ≤
      ∑ y, j y * ((r y).b + (D.loweredDual n (r y)).b) / t := by
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [loweredDual, Pair.dual_b, Pair.add_b]
    linear_combination Real.log_nonpos (P.v.nonneg _) (ha.coeff_le_one (j y))
  simp only [loweredDual, Pair.dual_b, Pair.add_b] at hr ⊢
  linear_combination hr + hc k

open Filter

omit [CharZero K] [Fact p.Prime] in
lemma Rel.trans_left {f g f' : Pricing R K → ℝ → EReal} (h : D.Rel f g)
    (h' : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H,
      D.Admissible t P H → f' P t ≤ f P t + ε) :
    D.Rel f' g := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with t hm hn P H ha
  refine (hn P H ha).trans ((add_le_add_left (hm P H ha) _).trans ?_)
  rw [add_assoc, ← EReal.coe_add, add_halves]

/- Thermal exchange. We may replace a simple mask by its dual
after lowering, adding the corresponding phase to the weight. -/
lemma exchange_hot [Mask.Law] (D : LocalData R K p)
    {T : Bose R L X} {z : Signal R L X} {g : PL}
    (a : Pair) (r : Y → Pair) (n : ℕ)
    (hz : T.Read z g) (hg : a.b < g 0) (hr : ∀ y, a.b < (r y).b)
    (w : BoseWeight K L X) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H, D.Admissible t P H →
      (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) ≤
        (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
          (D.phaseWeight n z w) + ε := by
  intro ε hε
  obtain ⟨f, hf, hz'⟩ := share_read hz hg hr Finset.univ
  obtain ⟨h, hh, hlo⟩ :=
    Bose.press_addTap_lower (K := K) (a := a) hz' hf (half_pos hε)
  obtain ⟨C, _, hc⟩ := D.log_coeff_bound hh
  have he : ∀ᶠ t in atTop, C / t ≤ ε / 2 :=
    tendsto_const_nhds.div_atTop tendsto_id |>.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [he] with t ht P H ha
  refine (hlo P t ha.pos _).trans ?_
  apply le_trans (add_le_add_left (exchange_perturbed ha (hc ha) T a r n z w) _)
  rw [add_assoc, ← EReal.coe_add]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by linarith only [ht])) _

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Rescale.lean -/
section

/- # Rescaling rows

Suppose we multiply each row variable by a nonzero scalar, and every
tap polynomial scales by some nonzero scalar too. The pressure is
unchanged if we

* act on the **weight** (not taps) by this row substitution,
* increase each pair intercept (rows and taps alike) by scale times
  the log absolute value of its scalar.

This follows from diagonal sector laws. We'll use it to implement the
marker charge calculation on paired rows. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K]

namespace BoseWeight

/- Action of rescaling row variables. -/

def rescale (c : X → R) : BoseWeight R L X →+* BoseWeight R L X :=
  RingHom.pi fun l => (MvPowerSeries.rescale c).comp (Pi.evalRingHom _ l)

lemma rescale_apply (c : X → R) (w : BoseWeight R L X) (l : L) :
    rescale c w l = MvPowerSeries.rescale c (w l) := rfl

end BoseWeight

/- Increase the intercept by the cost of a scalar. -/

def Pricing.adjust (P : Pricing R K) (t : ℝ) (a : K) (J : Pair) : Pair :=
  ⟨J.site, J.b + Real.log (P.v a) * t⟩

@[simp]
lemma Pricing.adjust_one (P : Pricing R K) (t : ℝ) (J : Pair) :
    P.adjust t 1 J = J := by simp [adjust]

namespace Bose

open Graded

private def factor (c : X → K) (r : X →₀ ℕ) : K :=
  r.prod fun i n => c i ^ n

private lemma factor_ne_zero {c : X → K} (h : ∀ i, c i ≠ 0) (r) : factor c r ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

variable (P : Pricing R K)

private lemma sum_adjust (t : ℝ) {c : X → K} (h : ∀ i, c i ≠ 0) (J : X → Pair)
    (r : X →₀ ℕ) :
    r.sum (fun i n => n * (P.adjust t (c i) (J i)).b) =
      r.sum (fun i n => n * (J i).b) + Real.log (P.v (factor c r)) * t := by
  rw [factor, map_finsuppProd, Finsupp.log_prod]
  · simp only [Pricing.adjust, mul_add, ← mul_assoc, map_pow, Real.log_pow, Finsupp.sum,
      Finset.sum_add_distrib, Finset.sum_mul]
  · simp [h]

variable (T : Bose R L X) (w : BoseWeight K L X) {c : X → K} {u : T.I → K}

private lemma entry_rescale (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) (l : L) (d : Deg X T.I) :
    T.entry P (BoseWeight.rescale c w) l d =
      T.entry P w l d * (factor c d.1 * (factor u d.2)⁻¹) := by
  have he : MvPowerSeries.rescale c (series P l (T.powers d.2)) =
      factor u d.2 • series P l (T.powers d.2) := by
    simp only [powers, factor, map_prod, map_pow, h, smul_pow, Finsupp.prod,
      Finset.prod_smul]
  rw [← mul_assoc, mul_comm (T.entry ..) (factor ..), ← div_eq_mul_inv,
    eq_div_iff (factor_ne_zero hu _), entry, entry, factor.eq_def c,
    ← MvPowerSeries.coeff_rescale, map_mul (MvPowerSeries.rescale _), he, mul_smul_comm,
    map_smul, smul_eq_mul, BoseWeight.rescale_apply, mul_comm]

/- Invariance under simultaneous row rescaling and intercept adjustment. -/
theorem press_rescale [Graded.Law] [Finite L] [Finite X] {t : ℝ} (ht : t ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) :
    (T.place (fun i => P.adjust t (c i) (T.row i)) (fun i => P.adjust t (u i) (T.loc i))).press
        P t (BoseWeight.rescale c w) =
      T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).diagonal_eq _ _ (.refl _)
    (fun d => factor c d.1 * (factor u d.2)⁻¹)
    (fun d => mul_ne_zero (factor_ne_zero hc _) (inv_ne_zero (factor_ne_zero hu _)))
    ?_ (View.ext fun _ _ _ => Iff.rfl) rfl (entry_rescale P T w hu h) ?_
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite T.I
    simp only [factor, Finsupp.prod_pow]
    refine View.Pure.mul ?_ (View.Pure.hom ?_ invMonoidHom)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.row i).site) fun _ _ e => ?_
      exact congrArg _ (e.1 i rfl)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.loc i).site) fun _ _ e => ?_
      exact congrArg _ (e.2 i rfl)
  · intro d
    simp only [table, place, score, AddEquiv.refl_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_adjust P t hc, sum_adjust P t hu, ← div_eq_mul_inv, map_div₀,
      Real.log_div ((map_ne_zero _).mpr (factor_ne_zero hc _))
        ((map_ne_zero _).mpr (factor_ne_zero hu _))]
    field_simp
    ring

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Paired.lean -/
section

/- # Pressure invariances on paired rows

On the paired system (`u,v` at `A,B`, tap of `u` at `J`), pressure
is invariant under:

* translating `u,v` in the weight by signals tapped at the requisite
  pairs;
* scaling `u,v` in the weight accompanied by the corresponding
  intercept adjustments.

Together these will allow translating by **scaled** signals,
accounting for the scales by taps at improved intercepts. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation

variable {R K L X : Type} [CommRing R] [Field K]
  {T : Bose R L X} {A J B : Pair}
  (P : Pricing R K) {t : ℝ} {w : BoseWeight K L (X ⊕ Bool)}

section Translate

variable {z : Bool → Signal R L X}

private lemma embeds_shifted :
    T.Embeds ((T.paired A J B).shift z) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := by
    rw [← Signal.shift_rename z]
    exact Bose.Taps.tap (T := (T.paired A J B).shift z) (Sum.inl i)

lemma embeds (T : Bose R L X) (A J B : Pair) :
    T.Embeds (T.paired A J B) Sum.inl :=
  (T.embeds_addRows _).trans (Bose.embeds_addTaps ..)

/- The shifted system can restore the tap of u at J. -/
private lemma restore (hJ : T.Taps (z false) J) :
    (T.paired A J B).Embeds ((T.paired A J B).shift z) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i | _)
  · exact (embeds_shifted (T := T)).tap i
  · let V := (T.paired A J B).shift z
    have shifted : V.Taps (Signal.shift z (Signal.var (.inr false))) J :=
      Bose.Taps.tap (T := V) (Sum.inr ())
    change V.Taps (Signal.var (.inr false)) J
    simpa [Signal.shift_var, Signal.shiftVar] using shifted.sub (embeds_shifted.taps hJ)

variable [Bose.Law] [Finite X] [Finite L]

private lemma shift_le (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) ≤
      (T.paired A J B).press P t w := by
  have law := Bose.Law.at_scale P ht
  refine (law.press_mono_id (restore hJ) _).trans (law.shift_le _ z ?_ h0 w)
  intro i
  apply (embeds ..).taps
  cases i
  · exact hA
  · exact hB

/- Pressures equal after translating the paired rows in the weight. -/
lemma press_shift (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) =
      (T.paired A J B).press P t w := by
  refine le_antisymm (shift_le P ht hA hJ hB h0)
    (le_trans ?_ (shift_le P (z := -z) ht hA.neg hJ.neg hB.neg (by simp [h0])))
  have e : (fun i => Signal.map P.map ((-z) i)) = -(fun i => Signal.map P.map (z i)) :=
    funext fun _ => map_neg ..
  rw [e, BoseWeight.shift_neg_shift]
  simp [Signal.map_apply, h0]

end Translate

section Scale

/- Scaling factors for the paired rows. -/

def factors (a b : K) : X ⊕ Bool → K :=
  Sum.elim (fun _ => 1) (fun i => cond i b a)

lemma rescale_X (c : X → K) (i : X) :
    MvPowerSeries.rescale c (MvPowerSeries.X i) = c i • MvPowerSeries.X i := by
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_X (.smul_X _)]
  rfl

variable [Finite X]

lemma rescale_factors_rename (a b : K) (f : MvPowerSeries X K) :
    MvPowerSeries.rescale (factors a b) (MvPowerSeries.rename Sum.inl f) =
      MvPowerSeries.rename Sum.inl f := by
  rw [MvPowerSeries.rescale_eq_subst, SeriesBlocks.subst_rename_of_eq _ (.smul_X _)]
  exact fun _ => one_smul K _

lemma rescale_rename (a b : K) (w : BoseWeight K L X) :
    BoseWeight.rescale (factors a b) (BoseWeight.rename Sum.inl w) = BoseWeight.rename Sum.inl w :=
  funext fun _ => rescale_factors_rename ..

/- Scaling the paired rows in the weight preserves pressure
if we adjust their intercepts. -/
lemma press_rescale [Graded.Law] [Finite L] (ht : t ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (T.paired (P.adjust t a A) (P.adjust t a J) (P.adjust t b B)).press P t
        (BoseWeight.rescale (factors a b) w) =
      (T.paired A J B).press P t w := by
  let u : (T.paired A J B).I → K := Sum.elim (fun _ => 1) (fun _ => a)
  refine Eq.trans ?_ ((T.paired A J B).press_rescale P w ht (c := factors a b) (u := u) ?_ ?_ ?_)
  · refine congrArg (fun V => Bose.press V P t (BoseWeight.rescale (factors a b) w))
      (Bose.ext rfl (funext ?_) rfl (heq_of_eq (funext ?_)) HEq.rfl)
    · rintro (i | i)
      · exact (P.adjust_one _ _).symm
      · cases i <;> rfl
    · rintro (i | _)
      · exact (P.adjust_one _ _).symm
      · rfl
  · simp [factors, ha, hb]
  · rintro (i | _)
    · exact one_ne_zero
    · exact ha
  · rintro l (i | _)
    · change MvPowerSeries.rescale _ (Bose.series P l (Signal.rename Sum.inl (T.tap i))) =
        (1 : K) • Bose.series P l (Signal.rename Sum.inl (T.tap i))
      rw [Bose.series_rename, rescale_factors_rename, one_smul]
    · change MvPowerSeries.rescale (factors a b) (Bose.series P l (Signal.var (.inr false))) =
        a • Bose.series P l (Signal.var (.inr false))
      rw [Bose.series_var, rescale_X]
      rfl

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Separate.lean -/
section

/- # Separating phases

In the paired system we can replace

    e(S^(a+b) x y) e(-uv)

with

    e(-uv) e(S^a x v) e(S^b y u)

without changing pressure, if the row translations are available:
taps of `x` at u's pairs and `y` at v's pair, with intercepts
improved by `a β` and `b β`, respectively.

First scale u by `S^a` and v by `S^b` (in the weights) and do
the corresponding intercept adjustments, increasing intercepts by
`a β` and `b β` for thermal, zero for cold.

Now translate the scaled u by `-x` and v by `-y` in the first
scaled expression to obtain the second. This translation is with
integral signals, and preserves pressure thanks to the taps. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)

omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]

namespace LocalData

private lemma rescale_phase (c : X → K) (n m : ℕ) {x : Signal R L X} (hx : x.Vanishes)
    (h : ∀ l, MvPowerSeries.rescale c (D.image l x) = D.s ^ m • D.image l x) :
    BoseWeight.rescale c (D.phase n x) = D.phase (n + m) x := by
  funext l
  rw [BoseWeight.rescale_apply, MvPowerSeries.rescale_eq_subst,
    D.subst_phase n hx _ (.smul_X _), ← MvPowerSeries.rescale_eq_subst, h l, exp,
    subst_rescale _ ((D.hasSubst_image hx l).smul' _), smul_smul, mul_assoc,
    D.phase_eq_exp _ hx, pow_add]

private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) (n : ℕ) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.phase n x) =
      D.phase n (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_phase n hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, phase_apply, image_apply]

open PairedTranslation

variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)

/- Weight with two separated phases. -/

def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.phase a ((Signal.rename Sum.inl) x * (Signal.var (Sum.inr true))) * D.phase b ((Signal.rename Sum.inl) y * (Signal.var (Sum.inr false)))

variable {x y : Signal R L X}

private def offset (x y : Signal R L X) (i : Bool) : Signal R L X :=
  cond i (-y) (-x)

omit [Finite X] in
private lemma offset_vanishes (hx : x.Vanishes) (hy : y.Vanishes) (i) :
    (offset x y i).Vanishes := by
  cases i
  · exact hx.neg
  · exact hy.neg

/- The translation identity in scaled coordinates. -/
private lemma conjugate (hx : x.Vanishes) (hy : y.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (offset x y i))
        (BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b))
          (D.pairedWeight (w * D.phase (a + b) (x * y)))) =
      BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b)) (D.separated w a b x y) := by
  have hu : ((Signal.var (Sum.inr false)) : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have hv : ((Signal.var (Sum.inr true)) : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := hv.mul_left (-(Signal.var (Sum.inr false)))
  have hxv := hv.mul_left ((Signal.rename Sum.inl) x)
  have hyu := hu.mul_left ((Signal.rename Sum.inl) y)
  -- Rescale to the common tag a+b using the three eigenrelations.
  unfold separated pairedWeight
  simp only [map_mul (BoseWeight.rescale _), rescale_rename]
  rw [D.rescale_phase _ 0 (a + b) huv, zero_add, D.rescale_phase _ a b hxv,
    D.rescale_phase _ b a hyu, add_comm b a]
  · -- Shifting only affects the -uv phase; conclude by a polynomial identity.
    have hz := offset_vanishes hx hy
    have hz' := fun i => (hz i).map D.φ
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', map_mul,
      D.rename_phase _ (hx.mul_right y), map_mul, D.shift_phase hz _ huv]
    simp only [map_mul, map_neg, Signal.shift_var, Signal.shiftVar, Sum.elim_inr, offset,
      Bool.cond_false, Bool.cond_true, mul_assoc]
    rw [← D.phase_add _ hxv hyu, ← D.phase_add _ huv (hxv.add hyu),
      ← D.phase_add _ ((hx.rename _).mul_right _) ((hv.add (hy.rename _).neg).mul_left _)]
    congr 2
    ring
  rotate_right
  · intro l
    rw [map_mul, map_neg, image_var, image_var, map_mul, map_neg, rescale_X, rescale_X,
      ← smul_neg, smul_mul_smul_comm, pow_add]
    rfl
  all_goals
    intro l
    rw [map_mul, image_rename, image_var, map_mul, rescale_factors_rename, rescale_X,
      mul_smul_comm]
    rfl

section

variable [Fact p.Prime] [Finite L] [Bose.Law] {D w a b} {T : Bose R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x ⟨A.site, A.b + a * D.beta⟩)
  (hJ : T.Taps x ⟨J.site, J.b + a * D.beta⟩)
  (hB : T.Taps y ⟨B.site, B.b + b * D.beta⟩)

include hx hy hA hJ hB

private lemma press_separated {P : Pricing R K} {t : ℝ} (ht : 0 < t) (hm : P.map = D.φ)
    (hs : Real.log (P.v D.s) * t ≤ D.beta) :
    (T.paired A J B).press P t (D.pairedWeight (w * D.phase (a + b) (x * y))) =
      (T.paired A J B).press P t (D.separated w a b x y) := by
  have ha := pow_ne_zero a D.s_ne_zero
  have hb := pow_ne_zero b D.s_ne_zero
  have h {z : Signal R L X} {n : ℕ} {C : Pair} (hz : T.Taps z ⟨C.site, C.b + n * D.beta⟩) :
      T.Taps (-z) (P.adjust t (D.s ^ n) C) := by
    unfold Pricing.adjust
    rw [map_pow, Real.log_pow, mul_assoc]
    exact hz.neg.lower (add_le_add_right (mul_le_mul_of_nonneg_left hs n.cast_nonneg) _)
  conv_lhs =>
    rw [← press_rescale P ht.ne' ha hb,
      ← press_shift P (z := offset x y) ht (h hA) (h hJ) (h hB) (offset_vanishes hx hy)]
  rw [hm, D.conjugate w a b hx hy, press_rescale P ht.ne' ha hb]

/- Can prove a comparison by separating the product phase. -/
lemma balanced_of_separated (h : D.Balanced (T.paired A J B) (D.separated w a b x y)) :
    D.Balanced (T.paired A J B) (D.pairedWeight (w * D.phase (a + b) (x * y))) := by
  refine Rel.mono h (fun _ _ _ ha => ?_) (fun _ _ _ ha => ?_)
  · refine (press_separated hx hy hA hJ hB ha.pos ha.hot_map ?_).le
    rw [ha.hot_s, div_mul_cancel₀ _ ha.pos.ne']
  · refine (press_separated hx hy hA hJ hB ha.pos ha.cold_map ?_).ge
    rw [ha.cold, zero_mul]
    exact D.beta_pos.le

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Good.lean -/
section

/- # Elementary properties of good weights

Integral weights satisfy the comparison by the sectorwise inequality and
are therefore good. Good weights stay good on extension by rows and taps
and on multiplication by integral factors. -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X} {U : Bose R L Y} {w v : BoseWeight K L X}

lemma Integral.one : D.Integral (1 : BoseWeight K L X) :=
  fun {_ _ _} _ _ => IntegralSeries.one

lemma Integral.mul (hw : D.Integral w) (hv : D.Integral v) : D.Integral (w * v) :=
  fun {_ P _} ha l => (hw ha l).mul P.price.ultra (hv ha l)

variable [Finite X]

lemma Integral.rename (hw : D.Integral w) (e : X → Y) : D.Integral (BoseWeight.rename e w) :=
  fun {_ P _} ha l => (hw ha l).rename P.price.ultra e

variable [Finite L]

lemma Admissible.pressure_le {t P H} (ha : D.Admissible t P H)
    {I : Type} [Finite I] (a : Graded K L X I)
    (hi : ∀ l d, P.v (a.coeff l d) ≤ 1) :
    a.pressure P.price ≤ a.pressure H.price := by
  refine Graded.pressure_le_of_cost_le rfl fun n _ d => ha.bound _ fun i => ?_
  by_cases h : i ∈ Set.range (a.sectorView n d).encode
  · obtain ⟨j, rfl⟩ := h
    rw [(a.sectorView_separates n d).expand_encode, Graded.sector, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => P.v.nonneg _) (fun _ _ => hi _ _)
  · rw [View.expand_of_notMem _ _ h, map_zero]
    exact zero_le_one

lemma Admissible.press_le {t P H} (ha : D.Admissible t P H) (T : Bose R L X)
    (hi : ∀ l, IntegralSeries P.v (w l)) :
    T.press P t w ≤ T.press H t w := by
  have he : T.press H t w = ((T.map P.map).graded t w).pressure H.price :=
    congrArg (fun φ => ((T.map φ).graded t w).pressure H.price)
      (ha.cold_map.trans ha.hot_map.symm)
  rw [he]
  refine ha.pressure_le _ fun l d => ?_
  erw [Bose.graded_coeff, Bose.powers_map, Signal.map_apply, Bose.coe_map]
  refine (hi l).mul P.price.ultra ?_ d.1
  intro i
  rw [MvPowerSeries.coeff_map]
  exact P.integral _

lemma Integral.balanced (hw : D.Integral w) (T : Bose R L X) : D.Balanced T w :=
  Rel.of_le fun _ _ _ ha => ha.press_le T (hw ha)

lemma Integral.good (hw : D.Integral w) (T : Bose R L X) : D.Good T w := by
  intro Y _ U e _ v hv
  exact ((hw.rename e).mul hv).balanced U

namespace Good

lemma one : D.Good T 1 := Integral.one.good _

lemma balanced (h : D.Good T w) : D.Balanced T w := by
  simpa using h (.refl T) Integral.one

lemma rename [Finite Y] {e : X → Y} (h : D.Good T w) (he : T.Embeds U e) :
    D.Good U (BoseWeight.rename e w) := by
  intro Z _ V e' he' v hv
  rw [BoseWeight.rename_rename]
  exact h (he.trans he') hv

lemma mul (h : D.Good T w) (hi : D.Integral v) : D.Good T (w * v) := by
  intro Y _ U e he u hu
  rw [map_mul, mul_assoc]
  exact h he ((hi.rename e).mul hu)

/- Combine a finite family of insertions preserving goodness. -/
lemma mul_prod {ι : Type*} {s : Finset ι} {z : ι → BoseWeight K L X} (h : D.Good T w)
    (hi : ∀ i ∈ s, ∀ v, D.Good T v → D.Good T (v * z i)) :
    D.Good T (w * ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simpa
  | @insert _ _ ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc]
    rw [Finset.forall_mem_insert] at hi
    exact ih (hi.1 w h) hi.2

end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/PhaseIntegral.lean -/
section

/- # Integral phases

These are terminal cases of the reductions: valuation gain exactly
or more than compensating for the scaling. -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

lemma Admissible.image {D : LocalData R K p} {t P H}
    (ha : D.Admissible t P H) (l : L) (x : Signal R L X) :
    IntegralSeries P.v (D.image l x) := by
  intro d
  rw [image_apply, Signal.map_apply]
  simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact ha.integral _

variable [CharZero K] [hp : Fact p.Prime] (D : LocalData R K p) {x : Signal R L X}

/- No gain needed. -/
lemma integral_phase_unscaled (hx : x.Vanishes) : D.Integral (D.phase 0 x) := by
  intro t P H ha l
  exact (ha.image l x).subst P.price.ultra (D.hasSubst_image hx l)
    (D.integral_exp_zero P.price.ultra ha.lt_one)

/- An ordinary p-divisibility pays up to p units. -/
lemma integral_phase_divisible {n : ℕ} (hn : n ≤ p) (hx : x.Vanishes)
    (hd : (p : Signal R L X) ∣ x) : D.Integral (D.phase n x) := by
  intro t P H ha l
  have hi := D.integral_exp_zero P.price.ultra ha.lt_one
  rw [exp, pow_zero, mul_one] at hi
  have hs := (D.hasSubst_image hx l).smul' (D.s ^ n)
  rw [D.phase_eq_exp n hx, mul_smul, ← subst_rescale _ hs]
  refine IntegralSeries.subst P.price.ultra ?_ hs hi
  obtain ⟨y, rfl⟩ := hd
  rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]
  exact (ha.image l y).smul (D.av_p_mul_s_pow ha.lt_one hn)

/- Dwork gain after signal substitution. -/
lemma integral_phase_frob (hx : x.Vanishes) :
    D.Integral (D.phase 1 x * D.phase p (-(x ^ p))) := by
  intro t P H ha l
  rw [Pi.mul_apply, D.phase_eq_exp 1 hx, D.phase_eq_exp p (hx.pow hp.out.ne_zero).neg,
    ← subst_exp_add ((D.hasSubst_image hx l).smul' _)
      ((D.hasSubst_image (hx.pow hp.out.ne_zero).neg l).smul' _),
    pow_one, map_neg, map_pow, smul_neg, ← sub_eq_add_neg]
  have h := D.hasSubst_image hx l
  have ha' := (ha.image l x).subst P.price.ultra h (D.dwork_integral P.price.ultra ha.lt_one)
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' _) h, subst_sub h,
    subst_smul h, subst_smul h, subst_pow h, subst_X h] at ha'
  · exact ha'
  · simp [PowerSeries.smul_eq_C_mul, hp.out.ne_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Valid.lean -/
section

/- # Semantic invariant of a certificate

We will show a certificate implies validity: whenever paired with a test
signal at a suitable tapped profile, its phase can be inserted into any
good weight, obtaining a balanced weight. This implies even that the new
weight is good, by quantifying over tests also in larger systems.

Here we prove the easy rules (all but maximum, tap, read and two-sided
product). -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
  {D : LocalData R K p} {x y z η : Signal R L X} {f g : PL} {n : ℕ}

/- ## Test signals -/

/- Suitable for testing a tag n with profile f. -/
def Test (D : LocalData R K p) (T : Bose R L X) (n : ℕ) (f : PL)
    (η : Signal R L X) : Prop :=
  η.Vanishes ∧ ∃ g, T.Tapped η g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ P, n * D.beta + δ ≤ f P + g (-P)

namespace Test

lemma mono (h : D.Test T n f η) (hle : f ≤ g) : D.Test T n g η := by
  obtain ⟨h0, _, ht, _, hδ, h⟩ := h
  exact ⟨h0, _, ht, _, hδ, fun P => (h P).trans (add_le_add_left (hle P) _)⟩

lemma rename (h : D.Test T n f η) (he : T.Embeds U e) :
    D.Test U n f (Signal.rename e η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.rename _, _, he.tapped ht, h⟩

lemma smul (h : D.Test T n f η) (r : R) : D.Test T n f (r • η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.smul _, _, ht.smul _, h⟩

/- In testing an affine pair, there's a tap at the same site. -/
lemma of_pair {a : Pair} (h : D.Test T n a.pl η) :
    ∃ b, n * D.beta < a.b + b ∧ T.Taps η ⟨a.site, b⟩ := by
  obtain ⟨_, _, ht, δ, hδ, h⟩ := h
  refine ⟨n * D.beta + δ - a.b, by linarith, ht.2 _ fun P => ?_⟩
  specialize h (-P)
  rw [Pair.pl_apply, Pair.apply_def, inner_neg_right, neg_neg] at h
  rw [Pair.pl_apply, Pair.mk_apply]
  linarith

lemma of_const {c : ℝ} (h : D.Test T n (.const c) η) :
    ∃ d, n * D.beta < c + d ∧ T.Taps η ⟨0, d⟩ := by
  have h' : D.Test T n (Pair.mk 0 c).pl η := h.mono fun _ => by simp
  exact h'.of_pair

lemma mk_const {c d : ℝ} (h0 : η.Vanishes) (ht : T.Taps η ⟨0, d⟩)
    (h : n * D.beta < c + d) : D.Test T n (.const c) η :=
  ⟨h0, _, ht.tapped, _, sub_pos.mpr h, by simp⟩

lemma frob [hp : Fact p.Prime] (h : D.Test T 1 f η)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Test T p g (η ^ p) := by
  obtain ⟨h0, _, ht, δ, hδ, h⟩ := h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨h0.pow hp.out.ne_zero, _, ht.pow hp.out.pos, _, mul_pos hp' hδ, fun P => ?_⟩
  specialize hfg ((p : ℝ)⁻¹ • P)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp'.ne'] at hfg
  specialize h ((p : ℝ)⁻¹ • P)
  rw [Nat.cast_one, one_mul] at h
  rw [PL.rescale_apply, smul_neg, div_inv_eq_mul]
  linarith only [hfg, mul_le_mul_of_nonneg_left h hp'.le]

end Test

/- ## Validity -/

variable [CharZero K] [Finite L]

/- A signal x with tag n and profile f satisfies the phase conclusion in
all extensions. -/
def Valid (D : LocalData R K p) (T : Bose R L X) (n : ℕ)
    (x : Signal R L X) (f : PL) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃η⦄, D.Test U n f η →
      ∀ ⦃w⦄, D.Good U w →
        D.Balanced U (w * D.phase n (Signal.rename e x * η))

namespace Valid

lemma rename (hx : D.Valid T n x f) (he : T.Embeds U e) :
    D.Valid U n (Signal.rename e x) f := by
  intro _ _ _ _ he' _ h _ hw
  rw [Signal.rename_rename]
  exact hx (he.trans he') h hw

lemma good [Finite X] (hx : D.Valid T n x f) (hη : D.Test T n f η)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good T (w * D.phase n (x * η)) := by
  intro _ _ _ _ he _ hi
  rw [map_mul, D.rename_phase n (hη.1.mul_left x), map_mul, mul_right_comm]
  exact hx he (hη.rename he) ((hw.rename he).mul hi)

/- ## Linear operations -/

lemma mono (hx : D.Valid T n x f) (hle : g ≤ f) : D.Valid T n x g := by
  intro _ _ _ _ he _ hη _ hw
  exact hx he (hη.mono hle) hw

lemma smul (hx : D.Valid T n x f) (r : R) : D.Valid T n (r • x) f := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_smul, smul_mul_assoc, ← mul_smul_comm]
  exact hx he (hη.smul r) hw

lemma add (hx : D.Valid T n x f) (hy : D.Valid T n y g) :
    D.Valid T n (x + y) (f ⊓ g) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_add, add_mul, D.phase_add n (hη.1.mul_left _) (hη.1.mul_left _), ← mul_assoc]
  exact hy he (hη.mono inf_le_right) ((hx.rename he).good (hη.mono inf_le_left) hw)

/- One-sided product: test x against y times the given test signal. -/
lemma mul {c : ℝ} (hx : D.Valid T n x (.const c)) (hy : T.Taps y 0) :
    D.Valid T n (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [map_mul, mul_assoc]
  refine hx he (.mk_const (hη.1.mul_left _) ?_ hd) hw
  simpa using Bose.Taps.mul (a := 0) (he.taps hy) ht

/- ## Arithmetic rules -/

variable [Fact p.Prime]

lemma bottom : D.Valid T 0 x f := by
  intro _ _ _ _ _ _ hη _ hw
  exact (hw.mul (D.integral_phase_unscaled (hη.1.mul_left _))).balanced

lemma dvd (hx : (p : Signal R L X) ∣ x) (hn : n ≤ p) : D.Valid T n x f := by
  intro _ _ _ e _ η hη _ hw
  refine (hw.mul (D.integral_phase_divisible hn (hη.1.mul_left _) ?_)).balanced
  apply dvd_mul_of_dvd_left _ η
  simpa using map_dvd (Signal.rename e) hx

/- Frobenius reduction.

By divisibility we get validity at tag p on the actual p-th power, not
just on the read signal z. Test with η^p. The ratio between the desired
phase and the resulting phase is integral by Dwork. -/
lemma frob (hz : D.Valid T p z g) (hd : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Valid T 1 x f := by
  have hx : D.Valid T p (x ^ p) g := by
    rw [← sub_add_cancel (x ^ p) z]
    exact ((dvd hd le_rfl).add hz).mono (le_inf le_rfl le_rfl)
  intro _ _ _ e he _ hη w hw
  have h0 := hη.1.mul_left (Signal.rename e x)
  have h := hx he (hη.frob hfg) (hw.mul (D.integral_phase_frob h0))
  rw [map_pow, ← mul_pow, ← mul_assoc w, mul_right_comm, mul_assoc,
    D.phase_mul_neg p (h0.pow (Fact.out : p.Prime).ne_zero), mul_one] at h
  exact h

end Valid
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Maximum.lean -/
section

/- # The maximum rule

Given a test signal `η` for the maximum of two certified profiles,
a cost-free (after normalization) mask breaks it into test signals
for the individual profiles. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open OAI.NumberTheory.Transcendence.Tensor

private lemma splitting_mask {f g h : PL} {b : ℝ}
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ (f ⊔ g) P + h (-P)) :
    ∃ M : Mask, (∀ P, M.profile P < h P) ∧
      ∀ c, ∃ k : PL, (k = f ∨ k = g) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ k P + M.clause c (-P) := by
  obtain ⟨δ, hδ, hgap⟩ := hgap
  let K : Bool → PL := fun i => cond i g f
  -- Cover the two profiles separately by targeting b + δ - k(-P).
  obtain ⟨M, π, hlo, hhi⟩ := Mask.exists_approx
    (fun i => PL.const (b + δ) + (K i).rescale (-1)) (half_pos hδ)
  refine ⟨M, fun P => ?_, fun c => ?_⟩
  · specialize hgap (-P)
    rw [neg_neg, PL.sup_apply] at hgap
    have h₁ := hhi false P
    have h₂ := hhi true P
    simp [K] at h₁ h₂
    rcases max_choice (f (-P)) (g (-P)) with h | h <;> rw [h] at hgap <;> linarith
  · refine ⟨K (π c), by cases π c <;> simp [K], _, half_pos hδ, fun P => ?_⟩
    specialize hlo c (-P)
    simp at hlo
    linarith

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L]
  {D : LocalData R K p} {T : Bose R L X}

variable [CharZero K] {n : ℕ} {x : Signal R L X} {f g : PL}

lemma Valid.sup [Mask.Law] (hf : D.Valid T n x f) (hg : D.Valid T n x g) :
    D.Valid T n x (f ⊔ g) := by
  intro Y _ U e he η hη w hw
  obtain ⟨h0, _, ht, hgap⟩ := hη
  obtain ⟨M, hM, hs⟩ := splitting_mask hgap
  refine mask_cancel ht.read hM ?_
  let y := M.share Sum.inr (Signal.rename Sum.inl η)
  have hy0 (c) : (y c).Vanishes := by
    cases c with
    | none => exact (h0.rename _).sub (.sum (fun _ _ => .var _))
    | some a => exact .var _
  have hsplit : Signal.rename Sum.inl η = ∑ c, y c := (M.sum_share _ _).symm
  have hU := U.embeds_mask M η
  rw [map_mul, D.rename_phase n (h0.mul_left _), map_mul, Signal.rename_rename, hsplit,
    Finset.mul_sum, D.phase_sum n (fun c _ => (hy0 c).mul_left _)]
  refine Good.balanced ((hw.rename hU).mul_prod fun c _ _ hv => ?_)
  obtain ⟨k, hk, hc⟩ := hs c
  have hk' : D.Valid T n x k := hk.elim (fun e => e.symm ▸ hf) (fun e => e.symm ▸ hg)
  exact (hk'.rename (he.trans hU)).good
    ⟨hy0 c, _, (U.applied_mask M η).tappedShare c, hc⟩ hv

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Contraction.lean -/
section

/- # Contracting a graded degree

If the view is retained on the remaining degrees, we can sum out a degree
provided its score covers any multiplier. This is the contraction used
to delete individual phases. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I Y J B : Type} [Field K] {v : AbsoluteValue K ℝ} {p : PlanePrice v}
  [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
  [TopologicalSpace K] [DiscreteTopology K]

/- Degree contraction with diagonal factor.

The `HasSum` hypothesis just says the sum has finite support and the
expected value: we use the **discrete** topology on K. -/
theorem Laws.contract [AddCommMonoid B] (law : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (hsum : ∀ l e, HasSum (fun i => a.coeff l (r.symm (e, i)) * u (r.symm (e, i)))
      (b.coeff l e))
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    b.pressure p ≤ a.pressure p := by
  classical
  -- First pay for and insert the scalar multiplier.
  let a' := { a with
    score := (b.score.comp (AddMonoidHom.fst ..)).comp r.toAddMonoidHom
    coeff := fun l d => a.coeff l d * u d }
  have h₁ : a'.pressure p ≤ a.pressure p := by
    rw [← add_zero (a.pressure p), ← EReal.coe_zero]
    refine law.diagonal a a' (.refl _) u hu ?_ le_rfl (fun _ _ => rfl) ?_
    · rfl
    · rintro d
      change u d ≠ 0 → b.score (r d).1 + Real.log (v (u d)) ≤ a.score d + 0
      simpa using hscore (r d).1 (r d).2
  -- Now apply the indicator kernel.
  apply le_trans _ h₁
  let U : L → Deg X I → Deg Y J → ℕ := fun _ d e => if (r d).1 = e then 1 else 0
  let φ := Nat.castRingHom K
  have hs (l) (e) : HasSum (fun d => a'.coeff l d * φ (U l d e)) (b.coeff l e) := by
    let f (i) := r.symm (e, i)
    have hi : Function.Injective f := fun _ _ h => (Prod.mk.inj (r.symm.injective h)).2
    refine (hi.hasSum_iff ?_).mp ?_
    · intro d hd
      have hne : (r d).1 ≠ e := fun h =>
        hd ⟨(r d).2, by simp [f, ← h]⟩
      simp [U, hne]
    · simpa [Function.comp_def, f, U, a'] using hsum l e
  have hf (l) (e) := (hs l e).summable.hasFiniteSupport_of_discreteTopology
  rw [← add_zero (a'.pressure p), ← EReal.coe_zero]
  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one (by simp) (by simp))
    U hl ?_ hf ?_ ?_
  · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => hr h.2.1) (fun _ _ _ h => h.2.2)
  · intro l e
    rw [← (hs l e).tsum_eq, tsum_eq_finsum (hf l e)]
  · intro l d e h
    by_cases h' : (r d).1 = e
    · change b.score e ≤ b.score (r d).1 + 0
      rw [h', add_zero]
    · simp [U, h'] at h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Tap.lean -/
section

/- # Validity for actual taps

A matching tap in the system allows insertion and removal of a phase,
by tapping the signal and using the score of the tap to pay for
the coefficients of the exponential. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded

variable {R K L X : Type} [Field K]

namespace Bose

open scoped MvPowerSeries.WithPiTopology

/- Multiplying the weight by a series in a signal amounts to contracting
a tap of the signal. The discrete topology gives finite coefficient sums. -/
private lemma sum_tap [UniformSpace K] [DiscreteUniformity K]
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (l : L) (hz : PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : w' l = w l * PowerSeries.subst ↑(z l) f)
    (e : Deg X T.I) :
    HasSum (fun j => ((T.addTap a z).graded t w).coeff l (splitTap.symm (e, j)) *
      PowerSeries.coeff j f)
      ((T.graded t w').coeff l e) := by
  rw [graded_coeff, hw, mul_right_comm,
    ← PowerSeries.coe_substAlgHom hz, PowerSeries.substAlgHom_eq_aeval]
  convert! ((PowerSeries.hasSum_aeval hz.hasEval f).mul_left _).map
    (MvPowerSeries.coeff e.1) (MvPowerSeries.WithPiTopology.continuous_coeff K _) using 1
  funext j
  rw [graded_coeff, splitTap_symm, powers_addTap, Pi.mul_apply, Pi.pow_apply,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, ← mul_assoc, mul_comm]
  dsimp [Function.comp_apply]
  rw [mul_smul_comm, map_smul, smul_eq_mul]

variable [Finite L] [Finite X]

private lemma tap_contraction [Graded.Law] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (hz : ∀ l, PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : ∀ l, w' l = w l * PowerSeries.subst ↑(z l) f)
    (hc : ∀ j, Real.log (v (PowerSeries.coeff j f)) ≤ j * a.b / t) :
    (T.graded t w').pressure p ≤ ((T.addTap a z).graded t w).pressure p := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine (Graded.Law.press p).contract _ _ splitTap (fun d =>
    PowerSeries.coeff (splitTap d).2 f) ?_ le_rfl ?_ ?_ ?_
  · refine View.Has.pure (s := a.site) (fun _ _ h => ?_)
    exact congrArg (fun j => PowerSeries.coeff j f) (h.2 (.inr ()) rfl)
  · exact fun _ _ _ h => ⟨h.1, fun i => h.2 (.inl i)⟩
  · intro l e
    simp only [AddEquiv.apply_symm_apply]
    exact sum_tap T a z f t w w' l (hz l) (hw l) e
  · intro e j _
    rw [AddEquiv.apply_symm_apply]
    change T.score t e + Real.log (v (PowerSeries.coeff j f)) ≤
      (T.addTap a z).score t (splitTap.symm (e, j))
    rw [score_addTap]
    gcongr
    exact hc _

end Bose

namespace LocalData

variable [CommRing R] [CharZero K] [Finite L] [Bose.Law] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X}

private lemma insert_le [Finite X] (P : Pricing R K) (hP : P.map = D.φ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (w : BoseWeight K L X)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    (hc : ∀ j, Real.log (P.v (PowerSeries.coeff j (D.exp n))) ≤ j * a.b / t) :
    T.press P t (w * D.phase n z) ≤ T.press P t w := by
  have he : (T.addTap a z).press P t w = T.press P t w :=
    (Bose.Law.at_scale P ht).press_addTaps (fun _ => hz) w
  let r (U : Bose K L X) := (U.graded t w).pressure P.price
  change r ((T.addTap a z).map P.map) = _ at he
  rw [Bose.map_addTap] at he
  rw [← he]
  refine Bose.tap_contraction _ _ _ _ (D.exp n) _ _ _ ?_ ?_ hc
  · rw [hP]
    exact D.hasSubst_image h0
  · intro l
    rw [hP]
    rfl

variable [hp : Fact p.Prime]

private lemma insertion [Finite X] {w : BoseWeight K L X}
    (hw : D.Balanced T w)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    {n : ℕ} (ha : n * D.beta ≤ a.b) :
    D.Balanced T (w * D.phase n z) := by
  refine Rel.mono hw (fun t P H h => ?_) (fun t P H h => ?_)
  · refine insert_le _ h.hot_map h.pos _ _ hz h0 (fun j => ?_)
    rw [D.coeff_exp, map_mul, Real.log_mul (P.v.pos (D.coeff_ne_zero j)).ne'
      (P.v.pos (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))).ne',
      map_pow, map_pow, Real.log_pow, Real.log_pow, h.hot_s,
      ← mul_div_assoc, ← mul_div_assoc]
    refine (add_le_of_nonpos_left (Real.log_nonpos (P.v.nonneg _) (h.coeff_le_one j))).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) h.pos.le
  · have hb : 0 ≤ a.b := (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le).trans ha
    have hc (j : ℕ) (x : K) : Real.log (H.v x) ≤ j * a.b / t := by
      rw [h.cold]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) h.pos.le
    have h' := insert_le _ h.cold_map h.pos n (w * D.phase n z) hz.neg h0.neg
      (fun j => hc j _)
    rwa [mul_assoc, D.phase_mul_neg _ h0, mul_one] at h'

/- Tap case of validity. Match taps at the same site; the resulting tap
of the product has the intercept needed to pay for the scalar charge. -/
theorem Valid.tap {x : Signal R L X} {a : Pair} (hx : T.Taps x a) {n : ℕ} :
    D.Valid T n x a.pl := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨b, hb, ht⟩ := hη.of_pair
  exact insertion hw.balanced (Bose.Taps.mul (a := a.b) (he.taps hx) ht) (hη.1.mul_left _) hb.le

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/SimpleMask.lean -/
section

/- # Simple masks and coverage

The exchange argument uses simple masks, with each clause a
single affine function. Every PL profile negative at zero can
be **exactly** covered on its positive part by finitely many
simple masks with smaller or equal profiles. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open OAI.NumberTheory.Transcendence.Tensor

/- A mask with one affine function per clause. -/
structure SimpleMask where
  Y : Type
  [fintype : Fintype Y]
  head : Pair
  row : Y → Pair
  head_lt : ∀ y, head.b < (row y).b

instance instSimpleMaskFintype :
    (self : SimpleMask) → Fintype self.Y :=
  @SimpleMask.fintype

namespace SimpleMask

variable (F : SimpleMask)

/- The actual mask. -/
abbrev mask : Mask where
  Y := F.Y
  I := Unit
  J := fun _ => Empty
  row := F.row
  head := fun _ => F.head
  side := fun _ => Empty.elim
  head_lt := fun _ => F.head_lt
  side_lt := fun _ j => Empty.elim j

abbrev profile := F.mask.profile

lemma headProfile : F.mask.headProfile = F.head.pl :=
  finSup_const (ι := F.mask.I) F.head.pl

lemma sideProfile (y : F.Y) : F.mask.sideProfile y = (F.row y).pl :=
  le_antisymm
    (finSup_le (by
      rintro (_ | j)
      · exact le_rfl
      · exact Empty.elim j))
    (F.mask.row_le _)

lemma profile_zero : F.profile 0 = F.head.b := by
  rw [profile, Mask.profile_zero, headProfile, Pair.pl_apply, Pair.apply_zero]

lemma le_profile (P : Plane) (r : ℝ) :
    r ≤ F.profile P ↔ r ≤ F.head P ∧ ∀ y, r ≤ F.row y P := by
  rw [profile, Mask.profile, PL.finInf_apply, le_finInf_iff, Option.forall]
  change (r ≤ F.mask.headProfile P ∧ ∀ y, r ≤ F.mask.sideProfile y P) ↔ _
  simp [headProfile, sideProfile]

/- ### Exact coverage -/

private lemma facets (f : PL) (hf : f.Cvx) :
    ∃ s : Finset Pair, (∀ a : s, ∀ P, a.val P ≤ f P) ∧ (∀ P, ∃ a : s, a.val P = f P) := by
  obtain ⟨s, hs, rfl⟩ := hf
  refine ⟨s, fun a => Finset.le_sup' Pair.pl a.prop, fun P => ?_⟩
  obtain ⟨a, ha, e⟩ := s.exists_mem_eq_sup' hs (fun a => a P)
  exact ⟨⟨a, ha⟩, by rw [PL.sup'_apply]; exact e.symm⟩

/- Cover `f` from below, exactly on its positive part. -/
lemma cover (f : PL) (hf : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask),
      (∀ i, (F i).profile ≤ f) ∧
        ∀ P, 0 < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨g, h, hg, hh, rfl⟩ := f.exists_cvx_sub
  simp only [PL.sub_apply] at *
  obtain ⟨s, hs, es⟩ := facets g hg
  obtain ⟨t, ht, et⟩ := facets h hh
  obtain ⟨b₀, hb₀⟩ := et 0
  -- Each piece a-h is a minimum of facets a-b.
  -- Use 2*(a-b₀) for the head tap. This ensures a strict intercept
  -- gap, while remaining above a-h wherever a-h is positive.
  let F (a : s) : SimpleMask := {
    Y := t
    row b := a.val - b.val
    head := (2 : ℝ) • (a.val - b₀.val)
    head_lt b := by
      rw [← Pair.apply_zero, ← Pair.apply_zero (a.val - _), Pair.smul_apply,
        Pair.sub_apply, Pair.sub_apply, hb₀]
      linarith only [hf, hs a 0, ht b 0]
  }
  refine ⟨s, inferInstance, F, fun a P => ?_, fun P hp => ?_⟩
  · obtain ⟨b, eb⟩ := et P
    apply le_trans (((F a).le_profile P _).mp le_rfl |>.2 b)
    change (a.val - b.val) P ≤ g P - h P
    rw [Pair.sub_apply, eb]
    exact sub_le_sub_right (hs a P) _
  · obtain ⟨a, ea⟩ := es P
    refine ⟨a, ((F a).le_profile P _).mpr ?_⟩
    dsimp only [F]
    simp only [Pair.smul_apply, Pair.sub_apply, ea]
    exact ⟨by linarith only [hp, ht b₀ P], fun b => sub_le_sub_left (ht b P) _⟩

end SimpleMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Cover.lean -/
section

/- # From tag coverage to eligible simple masks

For the tag pressure inequality we want masks eligible for a specific
lowering `n * β`. We advance the construction of those masks out of the
coverage witnesses `LocalData.TagCover`, over a system that has the
minus profiles available. Their profiles will be
* high enough to give access to the plus profiles via reads, and
* low enough that lowering makes them free (under an existing read). -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Pressure.Exchange

variable {R K L X : Type} [CommRing R] [Field K]

/- Eligibility for the tag pressure inequality. -/
structure Bose.Eligible (T : Bose R L X) (p : ℕ) (z : Signal R L X)
    (F : SimpleMask) (n : ℕ) : Prop where
  read : T.Read z 0
  neg : F.head.b < 0
  small : n ≤ p
  gap : ∃ (l : PL) (δ : ℝ), T.Tag p n z l ∧ 0 < δ ∧ ∀ P, F.profile P + δ ≤ l P

namespace LocalData

variable {p : ℕ}

/- The mask lowered according to its tag. -/
abbrev lower (D : LocalData R K p) (F : SimpleMask) (n : ℕ) : Mask :=
  F.mask.shift (-(n * D.beta))

lemma lower_profile (D : LocalData R K p) (F : SimpleMask) (n : ℕ) (P) :
    (D.lower F n).profile P = F.profile P - n * D.beta :=
  (F.mask.shift_profile_apply _ _).trans (sub_eq_add_neg ..).symm

variable {D : LocalData R K p} {T : Bose R L X} {z : Signal R L X}

/- The covering family for a signal. -/
lemma TagCover.exists_eligible {f g : PL} (hf : D.TagCover T z f g)
    (hz : T.Read z 0) (hf0 : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask) (n : ι → ℕ),
      (∀ i, T.Eligible p z (F i) (n i)) ∧
      (∀ i, (D.lower (F i) (n i)).profile ≤ 0 ⊔ g) ∧
      ∀ P, max 0 (g P) < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨α, _, n, l, δ, hcert, hcover⟩ := hf
  let q a := f ⊓ (l a - .const (δ a)) ⊓ ((0 ⊔ g) + .const (n a * D.beta))
  have hq (a) (P) : q a P = min (min (f P) (l a P - δ a)) (max 0 (g P) + n a * D.beta) := rfl
  have hq0 (a) : q a 0 < 0 := by simp [hq, hf0]
  choose β hβ F hle hhit using fun a => SimpleMask.cover (q a) (hq0 a)
  refine ⟨Σ a, β a, inferInstance, fun i => F i.1 i.2, fun i => n i.1, ?_, ?_, ?_⟩
  · rintro ⟨a, j⟩
    obtain ⟨hs, hl, hδ⟩ := hcert a
    refine ⟨hz, ?_, hs, _, _, hl, hδ, fun P => ?_⟩
    · rw [← SimpleMask.profile_zero]
      exact (hle a j 0).trans_lt (hq0 a)
    · rw [← le_sub_iff_add_le]
      exact (hle a j P).trans (le_trans (min_le_left ..) (min_le_right ..))
  · rintro ⟨a, j⟩ P
    rw [lower_profile, sub_le_iff_le_add]
    exact (hle a j P).trans (min_le_right ..)
  · intro P hp
    obtain ⟨a, hg, hl⟩ := hcover P hp
    have h : f P ≤ q a P := le_min (le_min le_rfl (le_sub_iff_add_le.mpr hl)) hg
    obtain ⟨j, hj⟩ := hhit a P ((max_lt_iff.mp hp).1.trans_le h)
    exact ⟨⟨a, j⟩, h.trans hj⟩

end LocalData

lemma Bose.Eligible.lower_neg {p : ℕ} [Fact p.Prime] {T : Bose R L X}
    {z : Signal R L X} {F : SimpleMask} {n} (he : T.Eligible p z F n)
    (D : LocalData R K p) :
    (D.lower F n).profile 0 < 0 := by
  rw [LocalData.lower_profile, F.profile_zero]
  exact sub_neg.mpr (he.neg.trans_le (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le))

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/Envelope.lean -/
section

/- # Upper envelopes for mask families

A single nonnegative function (budget) can cover several masks
on the same signal: charge at most the integral of the budget,
not the sum of separate bounds. More generally we allow an arbitrary
finite collection of budgets each earmarked for a particular signal.
Each mask is either covered by an existing read, or by such a read
together with one budget for the signal.

We also give simpler formulations with an individual upper bound
for each mask, or when every mask is already covered by the existing
reads. In each case we can use as reference system either the base
system or the one after applying another family. -/

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]

-- Charge an expense to a budget. `can j` indicates budgets
-- earmarked for this signal. If no charge needed, no update.
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [ite_eq_left rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [ite_eq_right k.prop])

-- Once a mask has been added, we can strengthen the other reads
-- for the same signal and cover them with smaller budgets.
private def Covered (T : Bose R L X) (M : Mask) (x : Signal R L X)
    (b : γ → Plane → ℝ) (z : γ → Signal R L X) : Prop :=
  ∃ g, T.Read x g ∧ M.profile 0 < g 0 ∧
    (M.profile ≤ g ∨ ∃ j, x = z j ∧ ∀ p, M.profile p ≤ g p + b j p)

private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  -- Combine the reads of this signal.
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  -- Pay only the excess over G.
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  -- Strengthened read covers the mask with the reduced budget.
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)

section

variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)

include ht

/- Budget upper bound relative to the base system. -/
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | ind n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _

/- Budget upper bound relative to another mask family. -/
lemma normPress_le_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤
      T.normPress P t N y w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  apply T.normPress_compare P ht
  apply normPress_le_base_budget _ _ ht _ _ _ (fun j => Signal.rename Sum.inl (z j)) hb hpos
  intro i
  obtain ⟨g, hg, h0, h⟩ := hr i
  refine ⟨g, hg, h0, h.imp_right ?_⟩
  rintro ⟨j, hj, hj'⟩
  exact ⟨j, congrArg _ hj, hj'⟩

/- Upper bound with individual costs, relative to the base system. -/
lemma normPress_le_base_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, T.Read (x i) (g i)) (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.press P t w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) := by
  refine T.normPress_le_base_budget P ht w M x x (fun i => PL.integrable_excess (hg i) t)
    (fun _ _ => posPart_nonneg _) ?_
  exact fun i => ⟨g i, hr i, hg i, .inr ⟨i, rfl, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩⟩

/- Upper bound with individual costs, relative to another mask family. -/
lemma normPress_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.normPress P t N y w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) :=
  T.normPress_compare P ht w M x N y (normPress_le_base_sum _ _ ht _ _ _ hr hg)

lemma normPress_le_base_of_read [Finite α]
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.press P t w := by
  have h := T.normPress_le_base_budget P ht w M x (b := Empty.elim)
    Empty.elim isEmptyElim isEmptyElim
  rw [Fintype.sum_empty, EReal.coe_zero, add_zero] at h
  apply h
  intro i
  obtain ⟨g, hg, h0, hi⟩ := hr i
  exact ⟨g, hg, h0, .inl hi⟩

/- Domination comparison without error term. -/
lemma normPress_le_of_read [Finite α]
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.normPress P t N y w := by
  rw [← add_zero (T.normPress P t N y w)]
  apply T.normPress_compare P ht
  rw [add_zero]
  exact normPress_le_base_of_read _ _ ht _ _ _ hr

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Dominance.lean -/
section

/- # Price dominance implies pressure dominance

A price comparison on ordinary tensors over a common source coefficient ring,
as in reduction/specialization, lifts to the possibly infinite arrays of
Bose systems. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

variable {R K K' L X : Type} [CommRing R] [Field K] [Field K'] [Finite L] [Finite X]
  (T : Bose R L X)

/- The cost in a sector is a price on the image of an ordinary tensor
over the coefficient ring. -/
lemma sector_cost (P : Pricing R K) (t : ℝ) (w : BoseWeight R L X)
    (n : ℕ) (d : Deg X T.I) :
    let a := T.graded t w
    let b := (T.map P.map).graded t (BoseWeight.map P.map w)
    b.cost P.price n d =
      P.price.val (a.sectorView n d).layout (P.map ∘ (a.sectorView n d).expand (a.sector n d)) := by
  intro a b
  have h : b.sector n d = P.map ∘ a.sector n d :=
    funext (sector_map a b P.map (graded_map_coeff T t P.map w))
  rw [cost, h, Price.cost, View.expand_hom]
  rfl

variable (P : Pricing R K) (Q : Pricing R K') (t : ℝ)
  (h : ∀ {Y : Type} [Finite Y] (A : Layout Plane Y) (x : Y → R),
    P.price.val A (P.map ∘ x) ≤ Q.price.val A (Q.map ∘ x))

include h

lemma press_le_withWeight (w : BoseWeight R L X) :
    T.press P t (BoseWeight.map P.map w) ≤ T.press Q t (BoseWeight.map Q.map w) := by
  unfold press
  refine pressure_le_of_cost_le rfl fun n _ d => ?_
  exact (sector_cost T P t w n d).trans_le ((h _ _).trans_eq (sector_cost T Q t w n d).symm)

/- Pressure comparison by price comparison over the source ring. -/
lemma press_le : T.press P t ≤ T.press Q t := by
  simpa only [map_one] using press_le_withWeight T P Q t h 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end
