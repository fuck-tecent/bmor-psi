import Mathlib.LinearAlgebra.Lagrange
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMask2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ActivationTransfer2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/API.lean -/
section

/- # Upper bounds for mask price

Specializations of the envelope inequalities for normalized pressure. -/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

variable [Mask.Law] {R K L α β : Type} [CommRing R] [Field K]
  [Finite L] [Nonempty L] [Finite β]
  (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
  {N : β → Mask} (hN : ∀ i, (N i).profile 0 < 0) (y : β → L → R)
include ht hM

lemma maskPrice_le_center_add [Fintype α] :
    P.maskPrice t V M x ≤
      P.price.center V + ∑ i, ∫ p, ((M i).profile p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, P.coe_maskPrice ht V hM, EReal.coe_add,
    ← (Bose.Law.at_scale P ht).press_empty]
  simpa using (Bose.empty R V).normPress_le_base_sum P ht 1 M (fun i => Signal.C (x i))
    (fun _ => Bose.Read.tap (Bose.Taps.center _)) (by simpa using hM)

include hN

/- Comparison via reads in the reference family. -/
lemma maskPrice_le_of_read [Finite α]
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (M i).profile) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y := by
  rw [← EReal.coe_le_coe_iff, P.coe_maskPrice ht V hM, P.coe_maskPrice ht V hN]
  apply Bose.normPress_le_of_read _ _ ht
  intro i
  rw [Signal.rename_C]
  refine ⟨_, (hr i).sup (Bose.Read.tap (Bose.Taps.center _)), ?_, le_sup_left⟩
  simpa using hM i

/- Comparison up to a per-mask excess budget. -/
lemma maskPrice_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y +
      ∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, P.coe_maskPrice ht V hM,
    P.coe_maskPrice ht V hN]
  exact Bose.normPress_le_sum _ _ ht _ _ _ _ _
    (fun i => by rw [Signal.rename_C]; exact hr i) hg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Sensor.lean -/
section

/- # Product formula with sensor penalties

We apply the weighted ℓ¹ version of the archimedean sector estimate
to the simple affine taps of sensors. The result compares pressures
with the appropriate penalties on intercepts. For raw pressures;
normalization will require separate control of changes of dummies. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Tensor Arith
open Real MvPolynomial

private theorem head_budget {K X : Type} [Field K] (v : InfinitePlace K) (a : X → ℝ)
    (x : X) (h R : ℝ) (hx : a x = h + R) (z : 𝓞 K) (hz : v z ≤ exp h) :
    l1 (normIntegral v) (radius ∘ a) (C z - MvPolynomial.X x) <
      exp (h + R + exp (-R)) := by
  refine lt_of_le_of_lt (map_sub_le_add _ _ _) ?_
  rw [l1_C, l1_X, map_one, one_mul]
  change v z + exp (a x) < _
  rw [hx, exp_add (h + R)]
  calc
    _ ≤ exp h + exp (h + R) := by gcongr
    _ = exp (h + R) * (exp (-R) + 1) := by rw [mul_add, mul_one, ← exp_add]; ring_nf
    _ < _ := mul_lt_mul_of_pos_left (add_one_lt_exp (exp_pos _).ne') (exp_pos _)

variable {K A L : Type} [Field K] [Field A] (S : Sensors (𝓞 K) L)
  (V : View Plane L) (h R δ : S.I → ℝ)

private abbrev Rows := Empty ⊕ Σ i, (S.masks i).Y
private abbrev Taps := Empty ⊕ Σ i, (S.masks i).Tap

private def rowBudget : Rows S → ℝ :=
  Sum.elim Empty.elim fun y => h y.1 + R y.1

private def tapBudget : Taps S → ℝ :=
  Sum.elim Empty.elim fun y =>
    h y.1 + R y.1 + Sum.elim (fun _ => exp (-R y.1)) (fun _ => δ y.1) y.2

private theorem budget_ok (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i)) :
    ∀ v j l, l1 (normIntegral v) (radius ∘ rowBudget S h R) ((S.bose V).tap j l) <
      exp (tapBudget S h R δ j) := by
  intro v j l
  change Taps S at j
  rcases j with j | ⟨i, f | ⟨y, g⟩⟩
  · exact j.elim
  · -- Head tap
    let row (y : (S.masks i).Y) : Rows S := .inr ⟨i, y⟩
    change l1 (normIntegral v) (radius ∘ rowBudget S h R)
      ((Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z i)) -
        ∑ y, Signal.var (L := L) (R := 𝓞 K) (row y)) l) < _
    rw [Signal.rename_C]
    rw [Fintype.sum_unique]
    exact head_budget v _ (row default) _ _ rfl _ (hz i l v)
  · -- Side tap
    change l1 (normIntegral v) (radius ∘ rowBudget S h R) (X (Sum.inr ⟨i, y⟩)) <
      exp (h i + R i + δ i)
    rw [l1_X, map_one, one_mul]
    exact exp_lt_exp.mpr (lt_add_of_pos_right _ (hd i))

private theorem damp_bose (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (u : ℝ) (hu : 0 ≤ u) :
    damp (S.bose V) (rowBudget S h R) (tapBudget S h R δ) u =
      (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
        (fun i => u * δ i)).bose V := by
  let U := (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
      (fun i => u * δ i)).bose V
  change _ = (S.bose V).place U.row U.loc
  unfold damp
  congr 1
  · funext x
    change Rows S at x
    rcases x with x | ⟨i, y⟩
    · exact x.elim
    refine Pair.ext rfl ?_
    change (S.tent i).row.b - u * (h i + R i) =
      (S.tent i).row.b - max (u * (h i + R i)) 0
    rw [max_eq_left (mul_nonneg hu (hb i))]
  · funext j
    change Taps S at j
    rcases j with j | ⟨i, f | ⟨y, g⟩⟩
    · exact j.elim
    · refine Pair.ext rfl ?_
      change ((S.tent i).head f).b - u * (h i + R i + exp (-R i)) =
        ((S.tent i).head f).b - (max (u * (h i + R i)) 0 + max (u * exp (-R i)) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (exp_nonneg _)),
        ← mul_add]
    · refine Pair.ext rfl ?_
      change ((S.tent i).side g).b - u * (h i + R i + δ i) =
        ((S.tent i).side g).b - (max (u * (h i + R i)) 0 + max (u * δ i) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (hd i).le),
        ← mul_add]

variable [NumberField K] [Finite L]

/- Archimedean product formula bound for sensors, in terms of real values of the raw
pressures (including dummies). The constant is uniform in finite set,
scale, and shift parameter.

Here `h i` is a log-width bound, `R i` controls the common shift
versus the extra cost on the head (we can take that cost exactly
`exp (-R i)`), and `δ i` is a side error which can be taken arbitrarily
small (before passing to large display scale `t`). -/
theorem pf_sensor (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i))
    {H : ColdPrice A} {ι : K →+* A} (pf : H.ProductFormulaAt ι) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t : ℝ)
      (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (hc : 0 < c) (ht : 0 < t),
      let U := S.damp (fun i => c / M * (h i + R i)) (fun i => c / M * exp (-R i))
        (fun i => c / M * δ i)
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample ι (c / t) v → ℝ),
        (U.bose V).press (H.global ι) t = r →
        (∀ (v : s) (P : H.Sample ι (c / t) v),
          (S.bose V).press (P.pricing (div_pos hc ht).le) t = q v P) →
        ∃ P : ∀ v : s, H.Sample ι (c / t) v,
          M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + c / t * C := by
  obtain ⟨C, hC⟩ := pf_bose (S.bose V) (rowBudget S h R) (tapBudget S h R δ)
    (budget_ok S V h R δ hd hz) pf
  refine ⟨C, ?_⟩
  intro s M c t hm hM hc ht U r q hr hq
  refine hC s M (c / M) t (c / t) hm hM ?_ (div_pos hc ht) r q ?_ hq
  · rw [mul_div_cancel₀ _ hM.ne']
  · rw [damp_bose S V h R δ hb hd _ (div_pos hc hM).le]
    exact hr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Global.lean -/
section

/- # Deriving activation from thermal comparisons

We design a family of knobs giving small independent profile changes across
the sensors. For each knob we request gains near its center. This defines a
direction on knob space per finite place; a step in the negative direction
can be covered by the tags for that place. Together these directions have
gain at least `h + r` in every knob.

By `Thermal` and product formula we can control penalized cold cost by the
weighted sum of these step costs. The differentiation argument (`penalty_bound`)
then charges the gains against archimedean expenses. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open scoped Topology

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal : ℝ} {d u : T.I → ℝ}

/- A design of knobs and directions, with a common finite set of places. -/
private structure Design (S T : Sensors (𝓞 K) L) (V : View Plane L)
    (d : T.I → ℝ) (peak goal : ℝ) where
  Knob : Type
  [fin : Finite Knob]
  region : Set (Knob → ℝ)
  region_mem : region ∈ 𝓝 0
  tent : (Knob → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  mono {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (hle : θ ≤ φ) (j s) :
    (tent θ j).W s ≤ (tent φ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (j s) :
    ((tent θ j).lower r).W s = (tent φ j).W s
  D : Finset (FinPlace K)
  nonempty : D.Nonempty
  dir : FinPlace K → Knob → ℝ
  gain (i) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : FinPlace K) (c : ℝ) (hstep : φ = θ - c • dir v) (j) :
    Covered S V v c (T.z j) (tent θ j) (tent φ j)

local instance instDesignFin :
    ∀ {K L : Type} [inst : Field K] [inst_1 : NumberField K] {S T : Sensors (𝓞 K) L} {V : View Plane L} {d : T.I → ℝ} {peak goal : ℝ} (self : Design S T V d peak goal), Finite self.Knob :=
  @Design.fin

/- Build a design with a finite place set by taking the union over knobs. -/
private lemma design [Nonempty T.I] (hp : 0 < peak) (hg : 0 < goal)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) goal) :
    Nonempty (Design S T V d peak goal) := by
  classical
  -- Choose the uniform radii and margins, then bend.
  choose ρ hρ hex using gain
  choose δ hδ gains using hex
  let P := fun j => (perturb hp (hρ j) (half_pos (hδ j)) (window j)).some
  let Knob := Σ j, (P j).I
  -- Query the gains at every knob center.
  choose E n total cert using fun i : Knob =>
    gains i.1 ((P i.1).center i.2) ((P i.1).center_mem i.2)
  let D := Finset.univ.biUnion E
  let dir (v : FinPlace K) (i : Knob) : ℝ :=
    if v ∈ E i then (n i v : ℝ) * dLog v.resPrime else 0
  have totals (i : Knob) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    rw [← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · apply (total i).trans_eq
      exact Finset.sum_congr rfl fun v hv => by simp [dir, hv]
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
    · intro v _ hv; simp [dir, hv]
  have hD : D.Nonempty := by
    let i : Knob := ⟨Classical.ofNonempty, Classical.ofNonempty⟩
    contrapose! hg
    simpa [hg] using totals i
  -- Assemble the perturbed sensors.
  let slice (θ : Knob → ℝ) (j : T.I) := fun k => θ ⟨j, k⟩
  refine ⟨{
    Knob := Knob
    region := {θ | ∀ j, slice θ j ∈ (P j).region}
    region_mem := eventually_all.mpr fun j => by
      have hc : ContinuousAt (fun θ => slice θ j) 0 :=
        (continuous_pi (fun k => continuous_apply (⟨j, k⟩ : Knob))).continuousAt
      exact hc.eventually (P j).region_mem
    tent θ j := (P j).tent (slice θ j)
    cut h j := (P j).cut (h j)
    bound h j := (P j).bound (h j)
    anchor h j := (P j).anchor (h j)
    mono h h' hle j := (P j).mono (h j) (h' j) (fun _ => hle _)
    shift h h' _ hr hshift j := (P j).shift (h j) (h' j) hr (fun _ => hshift _)
    D := D
    nonempty := hD
    dir := dir
    gain := totals
    cover := ?_
  }⟩
  -- A single place step is covered by the requested tags.
  intro θ φ h h' v c hstep j
  refine ⟨{k : (P j).I // v ∈ E ⟨j, k⟩}, inferInstance,
    fun a => n ⟨j, a.1⟩ v,
    fun a g => ∀ q : Plane, q 0 ∈ Icc (d j) (u j) →
      |Real.log (q 0) - Real.log ((P j).center a.1)| ≤ ρ j →
      (T.tent j).W (q 0) + δ j ≤ g q,
    _, half_pos (hδ j), fun a => cert _ v a.2, ?_⟩
  intro q hq
  obtain ⟨k, loss, hopen⟩ := (P j).loss (h j) (h' j) (q 0)
  have hj : slice θ j k - slice φ j k = c * dir v ⟨j, k⟩ := by
    simp [hstep, slice]
  rw [hj] at loss
  have hv : v ∈ E ⟨j, k⟩ := by
    by_contra hn
    simp only [dir, ite_eq_right hn, mul_zero, sub_nonpos] at loss
    exact hq.not_ge (loss.trans (le_max_right ..))
  simp only [dir, ite_eq_left hv] at loss
  refine ⟨⟨k, hv⟩, (sub_le_iff_le_add'.mp loss).trans (add_le_add_left (le_max_right ..) _), ?_⟩
  obtain ⟨hs, close, hb⟩ := hopen ((le_max_left ..).trans_lt hq)
  intro g hreq
  apply le_trans _ (hreq q hs close)
  linarith only [hb]

/- Deduce the activation bound from the sensor laws and thermal comparison. -/
theorem law_of_thermal [Sensors.Law] (heat : Thermal) : Law := by
  constructor
  intro K A L _ _ _ _ _ _ H i hPF V S T U h r peak d u old hU hh hr hp hw window gain
  let R := r / 2
  have hR : 0 ≤ R := (half_pos hr).le
  rcases isEmpty_or_nonempty T.I with hempty | hT
  · have hle := S.bar_append_le (T := T) V (H.global i) (fun j => isEmptyElim j)
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr hle)).trans (mul_nonneg hp.le hU)
  -- Perturbed costs: monotonicity, convexity under uniform lowering.
  obtain ⟨f⟩ := design hp (add_pos_of_nonneg_of_pos hh hr) window gain
  let bent (θ : f.Knob → ℝ) := { T with tent := f.tent θ }
  let P := H.global i
  let B θ := (S ++ bent θ).bar V P
  let C θ t := (S ++ (bent θ).lower (fun _ => t)).bar V P
  have lower : Lowering f.region B C := by
    constructor
    · intro θ hθ φ hφ hle
      exact S.bar_append_mono V P (fun j => .inr
        ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.mono hθ hφ hle j s)⟩)
    · exact fun _ _ => Sensors.Law.convex ..
    · intro θ φ t hθ hφ ht hs
      apply le_antisymm
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).le⟩)
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, ((bent θ).lower (fun _ => t)).has j,
            fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).ge⟩)
  have hz : ∀ θ ∈ f.region, C θ peak ≤ S.bar V P := by
    intro θ hθ
    apply S.bar_append_le
    intro j s
    change ((f.tent θ j).lower peak).W s ≤ 0
    rw [Tent.W_lower, max_eq_left hp.le]
    exact sub_nonpos.mpr (f.bound hθ j s)
  have hb : ∀ θ ∈ f.region, (S ++ T).bar V P ≤ B θ := by
    intro θ hθ
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_, (bent θ).has j, fun s => ?_⟩
    rcases le_or_gt ((T.tent j).W s) 0 with hs | hs
    · exact le_max_of_le_right hs
    · exact le_max_of_le_left (f.anchor hθ j s hs)

  have : Nonempty f.D := f.nonempty.to_subtype
  let w (v : f.D) := v.val.place.weight
  have mass : 0 < ∑ v, w v :=
    Finset.sum_pos (fun v _ => v.val.place.weight_pos) Finset.univ_nonempty
  have gains : ∀ k, h + R + R ≤ ∑ v, w v * f.dir v k := by
    intro k
    rw [add_assoc, add_halves]
    exact (f.gain k).trans_eq (f.D.sum_attach (fun v => v.place.weight * f.dir v k)).symm
  -- Apply the differentiation lemma; finish with the product formula.
  rw [mul_assoc (4 : ℝ), Finset.mul_sum]
  simp_rw [mul_one_div]
  refine penalty_bound lower f.region_mem hp hz hb (add_nonneg hh hR) hR
    rfl mass (a := fun (v : f.D) => f.dir v) gains ?_
  intro θ hθ
  have hθ' := mem_of_mem_nhds hθ
  have near : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v : f.D, θ - c • f.dir v ∈ f.region := by
    rw [eventually_all]
    intro v
    have ct : ContinuousAt (fun c : ℝ => θ - c • f.dir v) 0 := by fun_prop
    exact ct.eventually (by simpa)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with c step (hc : 0 < c)
  refine Sensors.Law.pf (T := bent θ) (D := f.D) (d := d) (B := fun v => B (θ - c • f.dir v))
    hPF old hh hR hw (f.cut hθ') rfl mass hc ?_
  exact fun ε hε => eventually_all.mpr fun v =>
    heat H i V S (bent θ) (f.tent (θ - c • f.dir v)) v hc (f.cover hθ' (step v) v c rfl) ε hε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Statement.lean -/
section

/- # Statement: transfer from virtual spectral algebras -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

/- Transfer theorem (r:interface, with our certificate rules).

Goal: certify the label signal `z` at tag `n` on a profile clearing `g` on
`D`, via arbitrarily cheap virtual programs.

Suffices to show, for each `P ∈ D`, that `z` passes tag `n` there in all virtual
spectral algebras over the residue field which respect the initial constraints:
with constant gap `g P`, each tag on a label signal passes wherever a corresponding
certified profile clears this gap.

`π` is reduction; we just need a surjection onto a field, such that elements
reducing to zero are multiples of p. -/
def Theorem : Prop :=
  ∀ {R k L X : Type} [CommRing R] [Field k] [Finite X] (T : Bose R L X)
    (π : R →+* k) (_ : Function.Surjective π)
    {p m : ℕ} (_ : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (_ : n ≤ m)
    (D : Set Momentum) (_ : IsCompact D)
    (g : Momentum → ℝ) (_ : ContinuousOn g D) (_ : ∀ P ∈ D, 0 < g P),
    (∀ P ∈ D, ∀ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      (∀ y i f, T.Tag p i (Signal.C y) f →
        ∀ Q, (g P : EReal) < f.eval Q → A.Pass i (φ (π ∘ y)) Q) →
      A.Pass n (φ (π ∘ z)) P) →
    T.VTag p n z (fun f => ∀ P ∈ D, (g P : EReal) < f.eval P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Pools.lean -/
section

/- # Building pools of resolved signals

Starting from any finite set of signals tapped at the origin, we can build, to
any finite depth, increasing pools supporting basic ring operations and resolution
into prescribed cells. This is done by inexpensive mask additions. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set

variable {R L X Y : Type} [CommRing R] {T : Bose R L X}
  {C : Finset Cut} {H : ℝ}
  {S S' : Set (Signal R L X)}

structure Step (T : Bose R L X) (C : Finset Cut) (H : ℝ) (S S' : Set (Signal R L X)) : Prop where
  subset : S ⊆ S'
  operations (x : Signal R L X) (hx : x ∈ S) (y : Signal R L X) (hy : y ∈ S) :
    -x ∈ S' ∧ x + y ∈ S' ∧ x * y ∈ S'
  resolve (x : Signal R L X) (hx : x ∈ S) :
    ∃ u : Set C → Signal R L X,
      Resolution T H x u ∧ ∀ A : Finset (Set C), ∑ s ∈ A, u s ∈ S'

lemma Step.embeds (h : Step T C H S S') {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Step U C H (Signal.rename e '' S) (Signal.rename e '' S') where
  subset := image_mono h.subset
  operations := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_neg, ← map_add, ← map_mul]
    obtain ⟨hn, ha, hm⟩ := h.operations x hx y hy
    exact ⟨mem_image_of_mem _ hn, mem_image_of_mem _ ha, mem_image_of_mem _ hm⟩
  resolve := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hA⟩ := h.resolve x hx
    refine ⟨_, hu.embeds he, fun A => ?_⟩
    rw [← map_sum]
    exact mem_image_of_mem _ (hA A)

/- Finiteness and origin taps. -/
structure Pool (T : Bose R L X) (S : Set (Signal R L X)) : Prop where
  finite : S.Finite
  taps : ∀ x ∈ S, T.Taps x 0

lemma Pool.embeds (h : Pool T S) {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Pool U (Signal.rename e '' S) where
  finite := h.finite.image _
  taps := by
    rintro _ ⟨x, hx, rfl⟩
    exact he.taps (h.taps x hx)

lemma Pool.step (h : Pool T S)
    (hr : ∀ x ∈ S, ∃ u : Set C → Signal R L X, Resolution T H x u) :
    ∃ S', Pool T S' ∧ Step T C H S S' := by
  choose u hu using fun x : S => hr x x.property
  have := h.finite.to_subtype
  let A := (fun x => -x) '' S
  let B := image2 (· + ·) S S
  let D := image2 (· * ·) S S
  let E := range (fun p : S × Finset (Set C) => ∑ s ∈ p.2, u p.1 s)
  refine ⟨(S ∪ A) ∪ ((B ∪ D) ∪ E), ⟨?_, ?_⟩, (subset_union_left.trans subset_union_left), ?_, ?_⟩
  · exact (h.finite.union (h.finite.image _)).union
      (((h.finite.image2 _ h.finite).union (h.finite.image2 _ h.finite)).union (finite_range _))
  · rintro _ ((hx | ⟨x, hx, rfl⟩) | ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) | ⟨⟨x, I⟩, rfl⟩))
    · exact h.taps _ hx
    · exact (h.taps x hx).neg
    · exact (h.taps x hx).add (h.taps y hy)
    · simpa using! Taps.mul (s := 0) (a := 0) (b := 0) (h.taps x hx) (h.taps y hy)
    · exact .sum fun s _ => ((hu x).loc s).taps
  · intro x hx y hy
    exact ⟨.inl (.inr ⟨x, hx, rfl⟩),
      .inr (.inl (.inl ⟨x, hx, y, hy, rfl⟩)),
      .inr (.inl (.inr ⟨x, hx, y, hy, rfl⟩))⟩
  · exact fun x hx => ⟨_, hu ⟨x, hx⟩, fun I => .inr (.inr ⟨(⟨x, hx⟩, I), rfl⟩)⟩

/- Chain of pools to a specified depth. We only record the step properties;
the construction also ensures finiteness and origin taps at each step. -/
structure Chain (T : Bose R L X) (C : Finset Cut) (H : ℝ) (d : ℕ)
    (S : Set (Signal R L X)) where
  pool : ℕ → Set (Signal R L X)
  start : pool 0 = S
  mono : Monotone pool
  step : ∀ j < d, Step T C H (pool j) (pool (j + 1))

def Chain.cons {d : ℕ} (h : Step T C H S S') (c : Chain T C H d S') :
    Chain T C H (d + 1) S where
  pool j := Nat.casesOn j S c.pool
  start := rfl
  mono := by
    apply monotone_nat_of_le_succ
    rintro (_ | j)
    · exact h.subset.trans c.start.ge
    · exact c.mono (Nat.le_succ j)
  step := by
    rintro (_ | j) hj
    · change Step _ _ _ _ (c.pool 0)
      rw [c.start]
      exact h
    · exact c.step j (Nat.lt_of_succ_lt_succ hj)

variable [Nonempty C] {ε : ℝ}

/- One mask addition realizes a resolution, at arbitrarily low cost. -/
lemma resolve_one (hH : 0 < H) (hε : 0 < ε) {x : Signal R L X} (hx : T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∃ u : Set C → Signal R L Y, Resolution U H (Signal.rename e x) u := by
  obtain ⟨W, h⟩ := WallMask.exists_cheap (C := C) hH hε
  refine ⟨_, _, _, ?_, W.resolve (T.applied_mask W.M x) ((T.embeds_mask W.M x).taps hx)⟩
  have hr : T.Read x 0 := Pair.pl_zero ▸ Read.tap hx
  refine .mask W.M hr W.neg ?_
  simpa using! fun t (_ : 0 < t) => h t

/- Resolve a whole finite pool in a common extension. -/
lemma resolve_pool (hH : 0 < H) (hε : 0 < ε) (fin : S.Finite)
    (hz : ∀ x ∈ S, T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∀ y ∈ Signal.rename e '' S,
        ∃ u : Set C → Signal R L Y, Resolution U H y u := by
  induction S, fin using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨_, _, _, .refl _ hε.le, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨Y, U, e, he, h⟩ := ih (half_pos hε)
      (fun y hy => hz y (mem_insert_of_mem _ hy))
    obtain ⟨Z, V, f, hf, hx⟩ := resolve_one (C := C) hH (half_pos hε)
      (he.embeds.taps (hz x (mem_insert x S)))
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← Signal.rename_rename]
    rcases hy with rfl | hy
    · exact hx
    · obtain ⟨u, hu⟩ := h _ (mem_image_of_mem _ hy)
      exact ⟨_, hu.embeds hf.embeds⟩

lemma build_chain (hH : 0 < H) (hε : 0 < ε) (d : ℕ) (hS : Pool T S) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      Nonempty (Chain U C H d (Signal.rename e '' S)) := by
  induction d generalizing X ε with
  | zero =>
    exact ⟨_, _, _, .refl _ hε.le, ⟨⟨fun _ => _, rfl, monotone_const, by simp⟩⟩⟩
  | succ d ih =>
    obtain ⟨Y, U, e, he, hr⟩ := resolve_pool (C := C) hH (half_pos hε) hS.finite hS.taps
    obtain ⟨S', hS', step⟩ := (hS.embeds he.embeds).step hr
    obtain ⟨Z, V, f, hf, ⟨c⟩⟩ := ih (half_pos hε) hS'
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    have s := step.embeds hf.embeds
    simp only [image_image, Signal.rename_rename] at s
    exact ⟨c.cons s⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Statement.lean -/
section

/- # Low sensors: interface -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Primes NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/- Eventual existence of low sensors with:

* low total installation cost;
* bounded archimedean expenses;
* coverage for extracting the low residues;
* tag-m certificates on conjugate outputs under the eligibility conditions. -/
def Law : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n ∧
        S.Charged V P (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Accounts.lean -/
section

/- # Low sensor accounts

Envelope allowances for two comparisons, per low signal:

* Cost of installing its sensors (`install`).
* Loss from lowering all its sensors at once (`lower`), used to bound
  archimedean expenses. This uses the angular budget.

We also bound the entropy error per low signal. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open MeasureTheory Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/- ### Excess over cell support -/

private def excess (C : Cell) (u : ℝ) (P : Plane) : ℝ :=
  max (u * P 0 - C.support P) 0

private def mass (C : Cell) (u : ℝ) : ℝ :=
  ∫ P, excess C u P ∂angular

section
variable (C : Cell) (u : ℝ)

private lemma excess_nonneg (P : Plane) : 0 ≤ excess C u P :=
  le_max_right _ _

private lemma excess_homog (s : ℝ) (hs : 0 < s) (P : Plane) :
    excess C u (s • P) = s * excess C u P := by
  rw [excess, excess, PiLp.smul_apply, smul_eq_mul, C.homog_support s hs.le,
    mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_left_comm u]

private lemma excess_continuous : Continuous (excess C u) := by
  unfold excess; fun_prop

private lemma mass_nonneg : 0 ≤ mass C u :=
  integral_nonneg (excess_nonneg C u)

private lemma mass_zero : mass C 0 = 0 := by
  have : excess C 0 = fun _ => 0 := by
    ext P
    rw [excess, zero_mul]
    exact max_eq_right (sub_nonpos.mpr (C.support_nonneg_apply P))
  rw [mass, this, integral_zero]

private lemma mass_add {c : ℝ} (hc : 0 ≤ c) :
    mass C (u + c) ≤ mass C u + c := by
  have hi v := Continuous.integrable_angular (excess_continuous C v)
  have hf : Integrable (fun P : Plane => c * max (P 0) 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  calc
    _ ≤ ∫ P, excess C u P + c * max (P 0) 0 ∂angular := by
      refine integral_mono (hi _) ((hi u).add hf) (fun P => ?_)
      rw [excess, add_mul, add_sub_right_comm]
      exact max_le (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
        (add_nonneg (excess_nonneg ..) (mul_nonneg hc (le_max_right _ _)))
    _ = _ := by
      have hz : ∫ P : Plane, max (P 0) 0 ∂angular = 1 := by
        simpa using integral_posPart_inner_angular axis
      rw [integral_add (hi u) hf, integral_const_mul, hz, mul_one, mass]

private lemma mass_le (hu : 0 ≤ u) : mass C u ≤ u := by
  simpa only [zero_add, mass_zero] using mass_add C 0 hu
end

/- ### Restricting to widened bands -/

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E : Type} (r : Resolution) (a : Low Q E)
variable {B b : ℝ}

private lemma length_add_nonneg (hB : 0 ≤ B) :
    0 ≤ log Q.q + B * (8 * r.η) := by
  refine add_nonneg (log_nonneg ?_) ?_
  · exact_mod_cast Q.prime_q.one_lt.le
  · have := r.pos; positivity

private lemma allowance {u : ℝ} (hu : 0 ≤ u) (hcard : a.S.card ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ (log Q.q + B * (8 * r.η)) * mass a.cell u ∧
      ∀ (j : r.Index a.S) (P : Plane), 0 ≤ (r.tent a.v_pos j).W (P 0) →
        u * P 0 - a.cell.support P ≤ g P := by
  have hz : ∀ P : Plane, P 0 ≤ 0 → excess a.cell u P = 0 :=
    fun P h => max_eq_right (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hu h).trans (a.cell.support_nonneg_apply P)))
  obtain ⟨g, hg, hi, he, h⟩ := r.widen a.S a.v_pos (excess_continuous ..) (excess_homog _ _)
    (excess_nonneg _ _) hz
  refine ⟨g, hg, hi, ?_, fun j P hp => (le_max_left _ _).trans (h j P hp)⟩
  rw [he, a.fundamental.length]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg a.cell u)
  have := r.pos
  gcongr

/- ### Installation cost -/

/- Allowance above support for installing all low sensors on this signal. -/
lemma install (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hv : a.v ≤ B) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ a.charge + 1 / B ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ a.cell.support P + g P := by
  have hη := r.pos
  have hp := a.v_pos
  have hB := ht.bound_pos
  have hu : 0 ≤ (1 + 4 * r.η) * a.v := by positivity
  obtain ⟨g, hg, hi, he, h⟩ := r.allowance a hu hcard
  refine ⟨g, hg, hi, he.trans ?_, ?_⟩
  · -- Replacing the widened bands and slopes costs ≤ 1/B
    have hm : mass a.cell ((1 + 4 * r.η) * a.v) ≤ mass a.cell a.v + 4 * r.η * B := by
      rw [add_mul, one_mul]
      refine (mass_add a.cell a.v (by positivity)).trans ?_
      gcongr
    let D := B * (8 * r.η)
    calc
      _ ≤ (log Q.q + D) * (mass a.cell a.v + 4 * r.η * B) :=
        mul_le_mul_of_nonneg_left hm (r.length_add_nonneg hB.le)
      _ = a.charge + ((log Q.q + D) * (4 * r.η * B) + D * mass a.cell a.v) := by
        change _ = log Q.q * mass a.cell a.v + _
        ring
      _ ≤ _ := add_le_add_right
        ((add_le_add_right (mul_le_mul_of_nonneg_left ((mass_le _ _ hp.le).trans hv)
          (show 0 ≤ D by unfold D; positivity)) _).trans ht.cost_error) _
  · intro j P
    rcases le_total ((r.tent a.v_pos j).W (P 0)) 0 with hz | hz
    · exact hz.trans (add_nonneg (a.cell.support_nonneg_apply P) (hg P))
    · exact (r.ceiling _ j _).trans (sub_le_iff_le_add'.mp (h j P hz))

/- ### Paying for a joint intercept shift -/

lemma low_validCut (j : r.Index a.S) :
    (r.tent a.v_pos j).ValidCut (a.s / 2) :=
  r.validCut _ a.s_pos (fun _ => a.s_le) j

/- If one sensor exceeds support, the excess density at twice the destination
depth has a uniform lower bound there. -/
private lemma double {j : r.Index a.S} {P : Plane}
    (h : a.cell.support P < (r.tent a.v_pos j).W (P 0)) :
    a.s * a.v ≤ 4 * (2 * a.v * P 0 - a.cell.support P) := by
  have h0 := (a.cell.support_nonneg_apply P).trans_lt h
  have hx := lt_of_not_ge fun hx => h0.not_ge ((r.low_validCut a j).nonpos hx)
  have hp := a.v_pos
  have hp' := (half_pos a.s_pos).trans hx
  have hsup : a.cell.support P ≤ 3 / 2 * a.v * P 0 := by
    refine h.le.trans ((r.ceiling _ j _).trans ?_)
    gcongr
    exact r.factor_le
  linarith only [hsup, mul_le_mul_of_nonneg_left hx.le hp.le]

/- Lost-depth allowance over support and lowered sensors. -/
lemma lower (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) {α : ℝ} (hα : 0 ≤ α) :
    ∃ g : Plane → ℝ, (∀ P, 0 ≤ g P) ∧ Integrable g radial ∧
      (∫ P, g P ∂radial) ≤ α * b ^ 2 * a.budget ∧
      ∀ (j : r.Index a.S) (P : Plane),
        (r.tent a.v_pos j).W (P 0) ≤ max (a.cell.support P)
          (((r.tent a.v_pos j).lower (α * (a.h + 3 * b))).W (P 0)) + g P := by
  have hv := a.v_pos
  have hs := a.s_pos
  have hh := a.h_nonneg
  have hb : 0 ≤ b := by linarith only [ht.large]
  let δ := α * (a.h + 3 * b)
  let w := δ * 4 / (a.s * a.v)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  obtain ⟨f, hf, hi, he, h⟩ := r.allowance a (show 0 ≤ 2 * a.v by positivity) hcard
  have hn (P) := mul_nonneg hw (hf P)
  refine ⟨fun P => w * f P, hn, hi.const_mul w, ?_, ?_⟩
  · -- Factoring to match the budget
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he hw).trans ?_
    let M := mass a.cell (2 * a.v)
    let L := log Q.q + B * (8 * r.η)
    have hM : 0 ≤ M := mass_nonneg ..
    have hL : 0 ≤ L := r.length_add_nonneg ht.bound_pos.le
    have hh' : a.h + 3 * b ≤ 3 * b * (1 + a.h) := by nlinarith only [ht.large, hh]
    calc
      _ ≤ (α * (3 * b * (1 + a.h)) * 4 / (a.s * a.v)) * (L * M) := by
        change (_ * _ * 4 / _) * (L * M) ≤ _
        gcongr
      _ = α * (b * (L * 12)) * a.budget := by
        change _ = _ * ((1 + a.h) / a.s * (M / a.v))
        ring
      _ ≤ _ := by
        rw [sq]
        have := a.budget_nonneg
        gcongr
        exact ht.length
  · intro j P
    rcases lt_or_ge (a.cell.support P) ((r.tent a.v_pos j).W (P 0)) with hsup | hsup
    · have hd : a.s * a.v ≤ 4 * f P :=
        (r.double a hsup).trans (mul_le_mul_of_nonneg_left
          (h j P ((a.cell.support_nonneg_apply P).trans hsup.le)) (by norm_num))
      refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [Tent.W_lower, max_eq_left hδ]
      rw [← sub_le_iff_le_add', sub_sub_cancel]
      change δ ≤ δ * 4 / (a.s * a.v) * f P
      rw [div_mul_eq_mul_div, mul_assoc]
      exact (le_div_iff₀ (mul_pos hs hv)).mpr (mul_le_mul_of_nonneg_left hd hδ)
    · exact le_add_of_le_of_nonneg (hsup.trans (le_max_left _ _)) (hn P)

/- ### Entropy error -/

lemma entropy (ht : r.Tuned (log Q.q) B b)
    (hcard : a.S.card ≤ B) (hs : a.s⁻¹ ≤ B) :
    4 * (∑ _ : r.Index a.S, exp (-(3 * b)) / (a.s / 2)) ≤ 1 / B := by
  have hc : Fintype.card (r.Index a.S) ≤ log Q.q / r.η ^ 2 + B := by
    rw [← a.fundamental.length]
    exact (r.index_card_le a.S).trans (add_le_add_right hcard _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv, inv_div, div_eq_mul_inv, ← mul_assoc]
  refine le_trans ?_ ht.entropy
  have := a.s_pos
  have : 0 ≤ log Q.q / r.η ^ 2 + B := (Nat.cast_nonneg _).trans hc
  gcongr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Expense.lean -/
section

/- # Low sensor expenses

Apply the accounts via the grouped envelope bound, with one group per low
signal. We get:

* the excess normalized pressure after installing the sensors, at most the
  total charge plus n;
* the archimedean estimate r:lowarch, here in terms of the pressure drop
  possible when lowering intercepts, in the presence of arbitrary additional
  sensors. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open MeasureTheory Real NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Sensors

open Filter
variable [Mask.Law] [Sensors.Law]
variable {R L A : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]

private lemma bar_empty (V : View Plane L) (P : Pricing R A) :
    empty.bar V P = P.price.center V := by
  have : IsEmpty (empty (R := R) (L := L)).I := inferInstanceAs (IsEmpty Empty)
  refine tendsto_nhds_unique (Law.tendsto _ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [barFilter_pos] with t ht
  exact (P.maskPrice_empty ht V _ _).symm

/- Grouped allowance for comparing sensor costs: in passing from
reference T to S, profiles in S are paid to the extent that they
exceed existing reads in T. One allowance per group (sensors on
a common signal) suffices, by the envelope principle. -/
private lemma grouped
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    {ι : Type} [Fintype ι] (x : ι → L → R) (g : ι → Plane → ℝ)
    (hn : ∀ i X, 0 ≤ g i X) (hi : ∀ i, Integrable (g i) radial)
    (h : ∀ j, ∃ f, (T.bose V).Read (Signal.C (S.z j)) f ∧
      ((∀ X : Plane, (S.tent j).W (X 0) ≤ f X) ∨
        ∃ i, S.z j = x i ∧ ∀ X : Plane, (S.tent j).W (X 0) ≤ f X + g i X)) :
    S.bar V P ≤ T.bar V P + ∑ i, ∫ X, g i X ∂radial := by
  refine le_of_tendsto_of_tendsto (Law.tendsto _ _ _) ((Law.tendsto _ _ _).add_const _) ?_
  filter_upwards [barFilter_pos] with t ht
  suffices S.price V P t ≤ T.price V P t + ∑ i, ∫ X, g i X ∂OAI.NumberTheory.ExtendedRiemannHypothesis.bose t from
    this.trans (add_le_add_right (Finset.sum_le_sum fun i _ =>
      integral_mono_measure (bose_le_radial t) (.of_forall (hn i)) (hi i)) _)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, price, price, P.coe_maskPrice ht _ S.neg,
    P.coe_maskPrice ht _ T.neg]
  refine Bose.normPress_le_budget _ _ ht _ _ _ _ _ (fun i => Signal.C (x i))
    (fun i => (hi i).mono_measure (bose_le_radial t)) hn ?_
  intro j
  rw [Signal.rename_C]
  obtain ⟨f, hf, h⟩ := h j
  have h₀ : (T.bose V).Read (Signal.C (S.z j)) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  refine ⟨_, hf.sup h₀, (S.neg j).trans_le (le_max_right _ _), ?_⟩
  rcases h with h | ⟨i, he, h⟩
  · exact .inl fun X =>
      ((S.tent j).mask_profile X).le.trans ((h X).trans (le_max_left _ _))
  · exact .inr ⟨i, congrArg _ he, fun X => ((S.tent j).mask_profile X).le.trans
      ((h X).trans (add_le_add_left (le_max_left _ _) _))⟩

end Sensors

namespace LowSensors.Resolution

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {E ι : Type} [Fintype ι]
variable {r : Resolution} {b B M : ℝ} {n : ℕ}
variable {V : View Plane E} {lows : ι → Low Q E}
variable (ht : r.Tuned (log Q.q) B b) (hok : LowOK V n lows M B)

include hok

/- Read common to all comparison systems, on a given low signal. -/
private lemma read_support [Finite E] (S : Sensors (𝓞 K) E) (i : ι) :
    (S.bose V).Read (Signal.C (lows i).x) (lows i).cell.support :=
  Bose.Read.sup' _ (fun _ hx => .tap (.holds
    (hok.holds i _ ((lows i).cell.vertices_subset hx))))

include ht

private lemma error : ∑ _ : ι, (1 / B) ≤ n := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  exact (div_le_iff₀ ht.bound_pos).mpr hok.card

private lemma entropy_sum :
    4 * ∑ ij : (r.sensors lows).I, exp (-(3 * b)) / ((lows ij.1).s / 2) ≤ n := by
  change 4 * (∑ ij : Σ i, r.Index (lows i).S, _) ≤ _
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ =>
    r.entropy _ ht (hok.card_S_le i) (hok.inv_s_le i)).trans (error ht hok)

variable [Mask.Law] [Sensors.Law] [Finite E] [Nonempty E] {A : Type} [Field A]
variable (P : Pricing (𝓞 K) A)

/- Installation cost of low sensors. -/
lemma cost :
    (r.sensors lows).bar V P ≤ P.price.center V + charge lows + n := by
  choose g hn hi hc hg using fun i =>
    r.install _ ht (hok.card_S_le i) (hok.v_le i)
  refine (Sensors.grouped _ .empty _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · intro j
    exact ⟨_, read_support hok _ j.1, Or.inr ⟨j.1, rfl, hg _ j.2⟩⟩
  · rw [Sensors.bar_empty, add_assoc]
    refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [Finset.sum_add_distrib]
    exact add_le_add_right (error ht hok) _

/- The low sensors are charged for archimedean expenses with any allowance
at least n times (b² times the budget + 1). -/
lemma charged {U : ℝ} (hU : b ^ 2 * (n * M) + n ≤ U) :
    (r.sensors lows).Charged V P U := by
  have hb : 0 ≤ b := by linarith only [ht.large]
  refine ⟨fun j => (lows j.1).h, fun _ => 3 * b, fun j => (lows j.1).s / 2,
    fun j => (lows j.1).h_nonneg, fun _ => by positivity, fun j => (lows j.1).width,
    fun j => r.low_validCut (lows j.1) j.2, ?_⟩
  intro T α hα
  choose g hn hi hc hg using fun i => r.lower _ ht (hok.card_S_le i) hα
  let S := (r.sensors lows).lower (fun j => α * ((lows j.1).h + 3 * b))
  rw [sub_le_iff_le_add']
  refine (Sensors.grouped _ (S ++ T) _ _ (fun i => (lows i).x) g hn hi ?_).trans ?_
  · rintro (j | j)
    · refine ⟨_, (read_support hok _ j.1).sup
        (Sensors.Has.read V ((S.has j).inl T)), Or.inr ⟨j.1, rfl, fun X => ?_⟩⟩
      rw [PL.sup_apply, Tent.mask_profile]
      exact hg _ j.2 X
    · exact ⟨_, Sensors.Has.read V ((T.has j).inr S),
        Or.inl fun X => ((T.tent j).mask_profile X).ge⟩
  · refine add_le_add_right ((Finset.sum_le_sum fun i _ => hc i).trans ?_) _
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ?_) hα
    exact (add_le_add (mul_le_mul_of_nonneg_left hok.budget (sq_nonneg b))
      (entropy_sum ht hok)).trans hU

end LowSensors.Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Dilation.lean -/
section

/- # Momentum dilation

Normalization used in applying the transfer theorem for `r:eligible`.
Dilation by a positive scalar is a homeomorphism preserving momentum
addition and taking affine cuts to affine cuts. Thus we can pull back the
spectrum of a SpectralAlgebra along it. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace Momentum

variable {c : ℝ}

/- Common closure calculation: a homeomorphism under which a parametrization
is scaled preserves the closure of its range. -/
private lemma scale_closure {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace Y]
    (hc : 0 < c) (f : X → Y) (e : Y ≃ₜ Y) (h : ∀ x, e (f x) = f (c • x)) :
    e ⁻¹' closure (range f) = closure (range f) := by
  have hs : Function.Surjective (fun x : X => c • x) :=
    fun x => ⟨_, smul_inv_smul₀ hc.ne' x⟩
  have hi : e '' closure (range f) = closure (range f) := by
    rw [e.image_closure, ← range_comp,
      show e ∘ f = f ∘ (c • ·) from funext h, hs.range_comp]
  simpa only [hi] using preimage_image_eq (closure (range f)) e.injective

/- Positive dilation on extended reals. -/
def scaleE (hc : 0 < c) : EReal ≃o EReal :=
  (OrderIso.mulLeft₀ _ hc).withTopCongr.withBotCongr

lemma scaleE_coe (hc : 0 < c) (x : ℝ) : scaleE hc x = ↑(c * x) := by rfl

private def ambient (hc : 0 < c) : (Plane → EReal) ≃ₜ (Plane → EReal) :=
  .piCongrRight fun _ => (scaleE hc).toHomeomorph

private lemma ambient_eval (hc : 0 < c) (x : Plane) :
    ambient hc (evalMomentum x) = evalMomentum (c • x) := by
  funext u
  change scaleE hc (evalMomentum x u) = _
  simp only [evalMomentum, inner_smul_right, scaleE_coe]

/- Dilation homeomorphism of momentum space. -/
def dilation (hc : 0 < c) : Momentum ≃ₜ Momentum :=
  (ambient hc).sets (scale_closure hc _ _ (ambient_eval hc)).symm

lemma coord_dilation (hc : 0 < c) (P : Momentum) (u : Plane) :
    (dilation hc P).coord u = scaleE hc (P.coord u) := by rfl

lemma dilation_of (hc : 0 < c) (x : Plane) : dilation hc (of x) = of (c • x) :=
  Subtype.ext (ambient_eval hc x)

lemma dilation_zero (hc : 0 < c) : dilation hc 0 = 0 := by
  change dilation hc (of 0) = of 0
  simpa only [smul_zero] using dilation_of hc 0

lemma dilation_sumsTo (hc : 0 < c) (X Y Z : Momentum) :
    SumsTo (dilation hc X) (dilation hc Y) (dilation hc Z) ↔ SumsTo X Y Z := by
  let f (xy : Plane × Plane) := (of xy.1, of xy.2, of (xy.1 + xy.2))
  let e := (dilation hc).prodCongr ((dilation hc).prodCongr (dilation hc))
  change (X, Y, Z) ∈ e ⁻¹' closure (range f) ↔ (X, Y, Z) ∈ closure (range f)
  rw [scale_closure hc]
  intro xy
  simp [e, f, dilation_of, smul_add]

end Momentum

namespace SpectralAlgebra

open Momentum

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) {c : ℝ}

/- Pull the spectrum back by momentum dilation; for example a horizontal
coordinate of `c` becomes `1`. -/
def normalize (hc : 0 < c) : SpectralAlgebra k m where
  carrier := A
  spec i x := dilation hc ⁻¹' A.spec i x
  isClosed_spec i x := (A.isClosed_spec i x).preimage (dilation hc).continuous
  spec_bot x := by rw [A.spec_bot, preimage_empty]
  spec_mono {_ _} h {_} := preimage_mono (A.spec_mono h)
  spec_subset_last i {_} := preimage_mono (A.spec_subset_last i)
  spec_last_eq_empty := by
    simp [preimage_eq_empty_iff, (dilation hc).surjective.range_eq, A.spec_last_eq_empty]
  spec_one_subset P h := by
    apply (dilation hc).injective
    rw [dilation_zero]
    exact A.spec_one_subset h
  spec_add i x y := preimage_mono (A.spec_add i x y)
  spec_smul_subset i a x := preimage_mono (A.spec_smul_subset i a x)
  product {i x y P} h := by
    obtain ⟨X', Y', a, b, hsum, hx, hy, ha, hb, hab⟩ := A.product h
    obtain ⟨X, rfl⟩ := (dilation hc).surjective X'
    obtain ⟨Y, rfl⟩ := (dilation hc).surjective Y'
    rw [dilation_sumsTo] at hsum
    rw [← dilation_zero hc, (dilation hc).injective.ne_iff, (dilation hc).injective.ne_iff]
      at hab
    exact ⟨X, Y, a, b, hsum, hx, hy, ha, hb, hab⟩
  split u b := by
    obtain ⟨L, R, hadd, hL, hR⟩ := A.split u (c * b)
    refine ⟨L, R, hadd, ?_, ?_⟩
    · intro i x P h
      obtain ⟨hs, he⟩ := hL i x h
      rw [mem_ofPred, coord_dilation, ← scaleE_coe hc, OrderIso.le_iff_le] at he
      exact ⟨hs, he⟩
    · intro i x P h
      obtain ⟨hs, he⟩ := hR i x h
      rw [mem_ofPred, coord_dilation, ← scaleE_coe hc, OrderIso.le_iff_le] at he
      exact ⟨hs, he⟩

lemma normalize_pass (hc : 0 < c) (i : ℕ) (x : A) (P : Momentum) :
    (A.normalize hc).Pass i x P ↔ A.Pass i x (dilation hc P) := Iff.rfl

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Test.lean -/
section

/- # Invoking the tag test

Here we verify the hypothesis of transfer at an eligible horizontal coordinate
μ, i.e. when pμ is near some ℓ in the trimmed band. Given a spectral algebra
respecting certified tags at the gap μ · 3/4, we obtain a tag test by:

* dilating momenta, taking that coordinate to 1 and gap to 3/4;
* twisting reduction by inverse Frobenius.

The second step is crucial: we now get exactly the needed first tags for
the lows from their sensor installations using the Frobenius congruence. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum Filter Topology in
/- Evaluate a horizontal profile at a momentum with finite
horizontal coordinate. -/
lemma PL.eval_horizontal (f : PL) {g : ℝ → ℝ} (cg : Continuous g)
    (h : ∀ x, f x = g (x 0)) {P : Momentum} {s : ℝ} (hs : P.s = s) :
    f.eval P = g s := by
  have ht : Tendsto (fun Q : Momentum => Q.s.toReal) (𝓝 P) (𝓝 s) := by
    simpa [Function.comp_def, hs] using
      (EReal.tendsto_toReal (a := P.s) (by simp [hs]) (by simp [hs])).comp
        (continuous_s.tendsto P)
  refine tendsto_nhds_unique_of_frequently_eq (f.continuous_eval.tendsto P)
    (((continuous_coe_real_ereal.comp cg).tendsto s).comp ht)
    ((mem_closure_iff_frequently.mp (denseRange_of P)).mono ?_)
  rintro _ ⟨x, rfl⟩
  simp [h, EuclideanSpace.inner_single_left]

namespace Activation.LowSensors

open Momentum Primes Real NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
variable {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K} {h : Gal(K/ℚ)}
variable {μ ℓ ρ : ℝ}

private lemma dilate_gap (hμ : 0 < μ) {u : Plane} {P : Momentum}
    (hp : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    (↑(μ * (3 / 4)) : EReal) < (dilation hμ P).coord u := by
  rw [coord_dilation, ← scaleE_coe hμ, OrderIso.lt_iff_lt]
  exact hp

private lemma coord_dest {P : Momentum} {t : ℝ} (hs : P.s = t) (a : Low Q E) :
    P.coord a.dest = ↑(a.v * t) := by
  have haxis : axis = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [Low.dest, coord_smul, haxis, ← Momentum.s, hs, EReal.coe_mul]

private lemma q_ne (hv : s.m < v.resPrime.val) :
    (Q.q : ResidueField v.whole) ≠ 0 := by
  rw [← map_natCast (residue v.whole), ← map_natCast v.toWhole]
  rw [Ne, v.residue_toWhole_eq_zero, v.natCast_mem]
  have hq : Q.q ≤ s.m := by
    rw [s.m_pow]
    simpa using Nat.pow_le_pow_right Q.prime_q.pos (show 1 ≤ s.u from s.u_pos)
  exact Nat.not_dvd_of_pos_of_lt Q.prime_q.pos (hq.trans_lt hv)

/- First-tag certificate reaching the depth required by the low
condition of the tag test, after undoing momentum normalization. -/
private lemma first (hf : IsFrob v h⁻¹) (V : View Plane E)
    {a : Low Q E} (hr : Reaches S a ρ)
    (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    {P : Momentum} {x : ℝ} (hs : P.s = x) (hx : ℓ * x ∈ a.S.carrier) :
    ∃ f, ((S.map v.toWhole).bose V).Tag v.resPrime.val 1
        (Signal.C (v.toWhole ∘ (h • a.x))) f ∧
      (dilation hμ P).coord a.dest ≤ f.eval (dilation hμ P) := by
  -- The sensor will be evaluated at p μ x, close to ℓ x.
  let p : ℝ := v.resPrime.val
  have hp : 0 < p := Nat.cast_pos.mpr v.resPrime.property.pos
  have hx' := pos_of_mul_pos_right (a.S.pos_of_mem hx) hℓ.le
  have hd' : |log (p * (μ * x)) - log (ℓ * x)| ≤ ρ := by
    rw [← mul_assoc, log_mul (mul_pos hp hμ).ne' hx'.ne',
      log_mul hℓ.ne' hx'.ne', add_sub_add_right_eq_sub]
    exact hd
  obtain ⟨t, ht, hw⟩ := hr _ hx _ (mul_pos hp (mul_pos hμ hx')) hd'
  refine ⟨_, Sensors.Has.frobTag (t := t) V hf (by simpa using ht), ?_⟩
  -- Its profile rescaled by p reaches the destination.
  have hs' : (dilation hμ P).s = ↑(μ * x) := by
    rw [Momentum.s, coord_dilation, ← Momentum.s, hs, scaleE_coe]
  rw [coord_dest hs' a, PL.eval_horizontal _ (g := fun s => t.W (p * s) / p)
    ((t.continuous_W.comp (continuous_const.mul continuous_id)).div_const p) (by simp [p]) hs', EReal.coe_le_coe_iff, le_div_iff₀' hp, mul_left_comm]
  exact hw

/- The inverse Frobenius twist of each output passes the top tag
at an eligible momentum in any spectral algebra as in transfer. -/
lemma pass [Finite E] {ι : Type} [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y) (hr : ∀ i, Reaches S (lows i) ρ)
    (j : Fin n) (hf : IsFrob v h⁻¹) (hv : s.m < v.resPrime.val)
    {P : Momentum} (hs : P.s = μ) (hμ : 0 < μ)
    (hℓ : ℓ ∈ s.core.carrier) (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    (A : SpectralAlgebra (ResidueField v.whole) s.m)
    (φ : (E → ResidueField v.whole) →ₐ[ResidueField v.whole] A)
    (hφ : ∀ (z : E → v.whole) (i : ℕ) (f : PL),
      ((S.map v.toWhole).bose V).Tag v.resPrime.val i (Signal.C z) f →
      ∀ P', ↑(μ * (3 / 4)) < f.eval P' → A.Pass i (φ (residue _ ∘ z)) P') :
    A.Pass s.m (φ (residue _ ∘ v.toWhole ∘ (h • y j))) P := by
  let red := residue v.whole
  let test : TagTest Q s (A.normalize hμ) E :=
    { red := red.comp (v.toWhole.comp (MulSemiringAction.toRingHom _ _ h))
      φ := φ
      q_ne := q_ne hv
      l := ℓ
      mem := hℓ }
  suffices test.Good V lows by
    obtain ⟨P₀, rfl⟩ := (dilation hμ).surjective P
    have h₀ : P₀.s = 1 := by
      apply (scaleE hμ).injective
      rw [Momentum.s, ← coord_dilation, ← Momentum.s, hs, ← EReal.coe_one,
        scaleE_coe, mul_one]
    exact ha.tag test this j P₀ h₀
  constructor
  · -- Lift residue functions into the local valuation ring, preserving holdings.
    intro u x hx P' hgap
    obtain ⟨r, hr'⟩ := (show Function.Surjective red from residue_surjective).hasRightInverse
    rw [show x = red ∘ (r ∘ x) from funext fun e => (hr' _).symm]
    apply hφ (r ∘ x) _ (Pair.pl ⟨u, 0⟩)
    · exact .read (.tap (.holds (hx.map r)))
    · simpa using dilate_gap hμ hgap
  · intro i P' x hs' hx hgap
    obtain ⟨f, ht, hw⟩ := first hf V (hr i) hμ (s.core.pos_of_mem hℓ) hd hs' hx
    exact hφ _ _ f ht _ ((dilate_gap hμ hgap).trans_le hw)

end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Statement.lean -/
section

/- # High sensor theorem: statement -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor

/- Given an initial sensor family `S` satisfying an archimedean budget bound
and supplying the required certificates for signals `z` at the core band,
extend it cheaply to cover those signals at the auxiliary prime.

For all sufficiently large scales with prime excess; uniform in labels, lane
count, signals satisfying the width bound, and choice of auxiliary prime
(really any integer > 1 and not too large). -/
def Law : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (_ : Chebotarev K)
    (q : ℕ) (P : ScaleParams) (C : ℝ),
  ∃ D > 0, ∀ᶠ s in Scale.large q P,
    ∀ h : Gal(K/ℚ), s.Excess h →
    ∀ ell : ℕ, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
      (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
      0 ≤ height s (Module.finrank ℚ K) C →
      (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) C)) →
      S.Charged V (H.global i) (n * budget s) →
      (∀ j, Eligible s h⁻¹ V S (z j)) →
      ∃ T : Sensors (𝓞 K) L,
        (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
        (∀ j, T.CoversSmall (z j) ell (1 / 100) D) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + 3 * n

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Install.lean -/
section

/- # Installing a schedule

Given output signals and a shape template (assigning a tent to each batch),
extend a sensor family by the sensors from the schedule. For each block
we append one new sensor per batch per signal.

This file also contains cost-normalization arithmetic: a bound for the cost of
adding a block, expressed using the block length and ratio of scale bounds. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable {n : ℕ} {R L : Type}
variable (shape : Batch → Tent) (z : Fin n → L → R)

/- The new sensors for a block. -/
def fresh (block : Block) : Sensors R L where
  I := Fin block.length × Fin n
  tent i := shape (block.get i.1)
  z i := z i.2

/- All sensors present after the given installation history.
Includes the initial family. -/
def install (S : Sensors R L) : Hist → Sensors R L
  | [] => S
  | block :: hist => install S hist ++ fresh shape z block

variable {S : Sensors R L}

/- Any initial sensor remains installed. -/
lemma install_has_old (hist : Hist) {w : L → R} {t : Tent} (h : S.Has w t) :
    (install shape z S hist).Has w t := by
  induction hist with
  | nil => exact h
  | cons _ _ ih => exact ih.inl _

/- Every batch gives an installed sensor for every output. -/
lemma install_has (S : Sensors R L) (j : Fin n) {b : Batch} {hist : Hist}
    (hb : b ∈ hist.flatten) :
    (install shape z S hist).Has (z j) (shape b) := by
  induction hist with
  | nil => simp at hb
  | cons block hist ih =>
    rw [install]
    rw [List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      exact Sensors.Has.inr _ ⟨(i, j), rfl, rfl⟩
    · exact (ih hb).inl _

variable {r : Radius} {hist : Hist}

/- Translate coverage of batches into coverage by sensors. -/
lemma Covers.install_covers {ell : ℕ} {v D : ℝ} (hc : Covers r hist ell)
    (hsmall : ∀ b, (shape b).Small D)
    (hcore : ∀ b, ∀ x ∈ b.core r, v * x ≤ (shape b).W x)
    (S : Sensors R L) (j : Fin n) :
    (install shape z S hist).CoversSmall (z j) ell v D := by
  filter_upwards [hc] with x hx
  obtain ⟨k, b, hb, hx⟩ := hx
  exact ⟨k, shape b, install_has shape z S j hb, hsmall b, hcore b _ hx⟩

variable {block : Block} {lo hi : ℝ}

private lemma sum_inv_left (r : Radius) (hlo : 0 < lo)
    (hb : ∀ b ∈ block, lo ≤ b.scale) :
    ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r ≤
      n * (block.length * (2 / lo)) := by
  have card : Fintype.card (fresh shape z block).I = block.length * n := by
    change Fintype.card (Fin block.length × Fin n) = _
    simp
  calc
    _ ≤ ∑ _i : (fresh shape z block).I, 2 / lo := by
      refine Finset.sum_le_sum fun i _ => (div_le_div_iff₀ (Batch.left_pos ..) hlo).mpr ?_
      have mem : block.get i.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
      linarith [(block.get i.1).half_scale_le_left r, hb _ mem]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_mul]
      ring

/- Normalize the cost bound from a single application of the gain theorem.
The new-sensor part is scale invariant once the ratio of scales is fixed.
The old-budget part is multiplied by an upper bound on the new scales. -/
lemma normalize_bound (r : Radius) {before after U gain : ℝ} (hU : 0 ≤ U)
    (hg : 2 ≤ gain) (hn : 0 < n) (hlo : 0 < lo) (hhi : 0 < hi)
    (hb : ∀ b ∈ block, lo ≤ b.scale)
    (h : gain / 2 * (after - before) ≤ hi * (U + 4 * exp (-gain / 2) *
      ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r)) :
    after / n ≤ before / n + hi * (U / n) +
      8 * exp (-gain / 2) * block.length * (hi / lo) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases le_total after before with hab | hba
  · exact (div_le_div_of_nonneg_right hab hn'.le).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  rw [add_assoc, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hn']
  refine (le_mul_of_one_le_left (sub_nonneg.mpr hba)
    (show 1 ≤ gain / 2 by linarith)).trans (h.trans ?_)
  calc
    _ ≤ hi * (U + 4 * exp (-gain / 2) * (n * (block.length * (2 / lo)))) := by
      gcongr
      exact sum_inv_left shape z r hlo hb
    _ = _ := by field_simp; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Places.lean -/
section

/- # Assigning places and tags at a surplus

Select finite places for the two bands, with a different tag and different
Frobenius rule for each band. This file just verifies the weight accounting. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
private def places (B : Band) (g : Gal(K/ℚ)) (x : ℝ) : Finset (FinPlace K) :=
  (B.primes x).biUnion (frobPlaces g)

private lemma of_mem {B : Band} {g : Gal(K/ℚ)} {x : ℝ} {v : FinPlace K}
    (hv : v ∈ places B g x) : v.resPrime ∈ B.primes x ∧ IsFrob v g := by
  classical
  obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨rfl, h⟩ := mem_frobPlaces.mp hv
  exact ⟨hp, h⟩

private lemma accounting (B : Band) (g : Gal(K/ℚ)) (x : ℝ)
    (tag : FinPlace K → ℕ) (n : ℕ) (h : ∀ v ∈ places B g x, tag v = n) :
    ∑ v ∈ places B g x, v.place.weight * (tag v * dLog v.resPrime)
      = n * B.weight x (primeWeight g) := by
  classical
  have dis : (B.primes x : Set Nat.Primes).PairwiseDisjoint (frobPlaces g) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hi hj =>
      hne ((mem_frobPlaces.mp hi).1.symm.trans (mem_frobPlaces.mp hj).1)
  rw [places, Finset.sum_biUnion dis, Band.weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeWeight, mass, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(mem_frobPlaces.mp hv).1, h v (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)]
  ring

/- Select the places above primes from each of the two bands.
The core uses the given Frobenius and tag `m`; the boost uses identity
Frobenius and tag `1`. -/
lemma select_places (core boost : Band) (hd : Disjoint core.carrier boost.carrier)
    (g : Gal(K/ℚ)) (m : ℕ) (x : ℝ) :
    ∃ (D : Finset (FinPlace K)) (tag : FinPlace K → ℕ),
      (∑ v ∈ D, v.place.weight * (tag v * dLog v.resPrime)) =
        m * core.weight x (primeWeight g) + boost.weight x (primeWeight (1 : Gal(K/ℚ))) ∧
      ∀ v ∈ D,
        (tag v = m ∧ v.resPrime ∈ core.primes x ∧ IsFrob v g) ∨
        (tag v = 1 ∧ v.resPrime ∈ boost.primes x ∧ IsFrob v 1) := by
  classical
  let tag (v : FinPlace K) := if v ∈ places core g x then m else 1
  have dis : Disjoint (places core g x) (places boost 1 x) :=
    Finset.disjoint_left.mpr fun _ hv hv' => Set.disjoint_left.mp hd
      (core.mem_primes.mp (of_mem hv).1) (boost.mem_primes.mp (of_mem hv').1)
  have hm : ∀ v ∈ places core g x, tag v = m := fun _ hv => ite_eq_left hv
  have h1 : ∀ v ∈ places boost 1 x, tag v = 1 :=
    fun _ hv => ite_eq_right (Finset.disjoint_left.mp dis.symm hv)
  refine ⟨places core g x ∪ places boost 1 x, tag, ?_, ?_⟩
  · rw [Finset.sum_union dis, accounting _ _ _ _ _ hm, accounting _ _ _ _ _ h1,
      Nat.cast_one, one_mul]
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Or.inl ⟨hm v hv, of_mem hv⟩
    · exact Or.inr ⟨h1 v hv, of_mem hv⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Seed.lean -/
section

/- # Seeding the high sensors

Use prime excess to add the first-stage batches together, as a single block. One
center for each logarithmic midpoint of an interval of `H`, shifted back by `log X`.
This is the only stage that needs an explicit bound on the budget of the prior history. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

private def hi : ℝ := s.b / s.X
private def lo : ℝ := (1 / s.b) / s.X

private lemma b_pos : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
private lemma m_ge : 2 ≤ (s.m : ℝ) := by exact_mod_cast s.m_ge
private lemma m_pos : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
private lemma b_ge : 2 ≤ (s.b : ℝ) := by exact_mod_cast s.b_ge

set_option maxRecDepth 10000 in
private lemma hi_pos : 0 < hi s := div_pos (b_pos s) s.X_pos
set_option maxRecDepth 10000 in
private lemma lo_pos : 0 < lo s := div_pos (one_div_pos.mpr (b_pos s)) s.X_pos

set_option maxRecDepth 10000 in
private lemma ratio : hi s / lo s = (s.b : ℝ) ^ 2 := by
  rw [hi, lo, div_div_div_cancel_right₀ s.X_pos.ne']
  field_simp

set_option maxRecDepth 10000 in
private lemma small : hi s * s.m < 1 / s.b := by
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (m_ge s)
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_lt_div_iff₀ s.X_pos (b_pos s), one_mul]
  calc
    _ = (s.m : ℝ) * (s.b : ℝ) ^ 2 := by ring
    _ < (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 100 :=
      mul_lt_mul_of_pos_of_nonneg' (lt_self_pow₀ hm (by decide))
        (pow_le_pow_right₀ hb (by decide)) (pow_pos (b_pos s) _) (sq_nonneg _)
    _ = _ := s.X_eq.symm

set_option maxRecDepth 10000 in
private lemma old_cost : hi s * budget s ≤ 1 / 2 := by
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_le_div_iff₀ s.X_pos (by norm_num), one_mul, s.X_eq, budget]
  calc
    _ ≤ (s.b : ℝ) * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60) * s.b :=
      mul_le_mul_of_nonneg_left (b_ge s) (by positivity)
    _ = (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 62 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (sq_nonneg _)

private lemma radius_gap : (radius P).outer ≤ P.c / 4 := min_le_right ..

private lemma core_gap : (radius P).inner ≤ (radius P).outer := by
  unfold Radius.inner
  linarith [(radius P).outer_pos]

private def mid (i : ℝ × ℝ) :=
  (log i.1 + log i.2) / 2 - log s.X

private lemma mid_apart {i j : ℝ × ℝ} (hi : i ∈ s.H.intervals) (hj : j ∈ s.H.intervals)
    (hne : i ≠ j) : 2 * (radius P).inner ≤ |mid s i - mid s j| := by
  have h : (radius P).inner ≤ P.c / 4 := core_gap.trans radius_gap
  have h₁ := s.regH.length i hi
  have h₂ := s.regH.length j hj
  unfold mid
  rcases s.H.separated i hi j hj hne with hij | hji
  · exact le_abs.mpr (Or.inr (by
      linarith [P.c_pos, log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) hij]))
  · exact le_abs.mpr (Or.inl (by
      linarith [P.c_pos, log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) hji]))

private def centers := s.H.intervals.image (mid s)

private lemma count : (centers s).card = s.H.card := by
  refine Finset.card_image_iff.mpr ?_
  intro i hi j hj he
  by_contra hne
  have h := mid_apart s hi hj hne
  rw [he, sub_self, abs_zero] at h
  linarith [(radius P).inner_pos]

set_option maxRecDepth 10000 in
private lemma covered {z x : ℝ} (hz : z ∈ centers s)
    (hx : 0 < x) (h : |log x - z| ≤ (radius P).outer) :
    x * s.X ∈ s.H.carrier := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hmid := abs_le.mp (h.trans radius_gap)
  unfold mid at hmid
  apply s.H.interval_subset hi
  have hlen := s.regH.length i hi
  have hi₁ := s.H.pos i hi
  have hi₂ := hi₁.trans (s.H.lt i hi)
  have hx' := mul_pos hx s.X_pos
  rw [Set.mem_Icc, ← log_le_log_iff hi₁ hx', ← log_le_log_iff hx' hi₂, log_mul hx.ne' s.X_pos.ne']
  constructor <;> linarith [P.c_pos]

set_option maxRecDepth 10000 in
private lemma bounds {x : ℝ} (h : x * s.X ∈ s.H.carrier) :
    x ∈ Set.Icc (lo s) (hi s) :=
  ⟨(div_le_iff₀ s.X_pos).mpr (s.regH.subset h).1,
    (le_div_iff₀ s.X_pos).mpr (s.regH.subset h).2⟩

private def seedBlock : Block :=
  (centers s).toList.map (Batch.mk .first)

private lemma mem_centers {b : Batch} (hb : b ∈ seedBlock s) : b.center ∈ centers s := by
  obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hb
  exact Finset.mem_toList.mp hz

private lemma window_covered {b : Batch} (hb : b ∈ seedBlock s)
    {x : ℝ} (hx : x ∈ b.window (radius P)) : x * s.X ∈ s.H.carrier :=
  covered s (mem_centers s hb) (Batch.mem_window.mp hx).1 (Batch.mem_window.mp hx).2

set_option maxRecDepth 10000 in
private lemma seed_pool :
    Pool (radius P) (log (hi s)) .first [seedBlock s] (centers s) where
  apart := by
    intro z hz y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact mid_apart s hi hj (fun h => hne (congrArg _ h))
  bound z hz := by
    rw [le_log_iff_exp_le (hi_pos s)]
    refine (bounds s (covered s hz (exp_pos _) ?_)).2
    rw [log_exp, add_sub_cancel_left, abs_of_pos (radius P).inner_pos]
    exact core_gap
  used z hz := by
    rw [List.flatten_singleton]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hz)

private def empty : Band := ⟨∅, by simp, by simp, by simp⟩

private lemma carrier_empty : empty.carrier = ∅ := by simp [Band.carrier, empty]

private lemma primes_empty (x : ℝ) : empty.primes x = ∅ := by
  ext
  simp [Band.mem_primes, carrier_empty]

variable {wa wb : Nat.Primes → ℝ} {d : ℕ} {C gain : ℝ}

set_option maxRecDepth 10000 in
private lemma seed_surplus (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b) :
    Surplus s wa wb (height s d C) [] (seedBlock s) empty gain (lo s) (hi s) where
  gain_ge := hg
  lo_pos := lo_pos s
  hi_pos := hi_pos s
  bounds b hb :=
    bounds s (window_covered s hb ⟨(b.left_lt_scale _).le, (b.scale_lt_right _).le⟩)
  disjoint := by simp [carrier_empty]
  backing := by simp [carrier_empty]
  cutoff b hb x hx p hp := by
    simp only [primes_empty, Finset.notMem_empty, or_false, Band.mem_primes] at hp
    have hxpos := (Batch.mem_window.mp hx).1
    have hxhi := (bounds s (window_covered s hb hx)).2
    have : x * s.m < x * p.val :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxhi (m_pos s).le)
        ((small s).trans_le (s.regL.subset (s.regL.core_subset hp)).1)
    exact_mod_cast (mul_lt_mul_iff_right₀ hxpos).mp this
  enough b hb x hx := by
    have he : log q / d + (s.b : ℝ) / s.m ≤ s.core.weight (x * s.X / s.X) wa :=
      hex _ (window_covered s hb hx)
    rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at he
    rw [height, add_assoc, show empty.weight x wb = 0 by simp [Band.weight, primes_empty], add_zero]
    calc
      _ ≤ (s.m : ℝ) * (log q / d) + s.b := add_le_add_right hh _
      _ = s.m * (log q / d + (s.b : ℝ) / s.m) := by rw [mul_add, mul_div_cancel₀ _ (m_pos s).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (m_pos s).le

/- Add the first block and produce a large pool of centers. -/
set_option maxRecDepth 10000 in
lemma seed {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b)
    (hnew : 8 * exp (-gain / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2) :
    ∃ cap hist centers, exp cap < 1 / s.b ∧
      Pool (radius P) cap .first hist centers ∧
      P.c * log s.m ≤ centers.card ∧ cost hist ≤ cost [] + 1 := by
  refine ⟨_, _, _, ?_, seed_pool s, by rw [count]; exact s.regH.le_card, ?_⟩
  · rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  obtain ⟨U, hU, hcost⟩ := hstep []
  refine (hcost (seed_surplus s hex hg hh)).trans ?_
  have hold :=
    (mul_le_mul_of_nonneg_left (hU rfl) (hi_pos s).le).trans (old_cost s)
  rw [ratio, show (seedBlock s).length = s.H.card by simp [seedBlock, count], add_assoc]
  exact add_le_add_right ((add_le_add hold hnew).trans (by norm_num)) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Propagate.lean -/
section

/- # Propagation using an installed pool

Given a pool of installed batches at the previous stage, we can use the union of
their half-cores as a boost band. The two density bounds then guarantee a surplus
for adding an individual batch, whenever sufficiently far out (center sufficiently
negative). Importantly, this works given any intervening history containing the
installed pool. This step requires no uniformity in the band's density bound and
no uniform bound on the budget as the history grows. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {r : Radius} {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}

private def halfPair (r : Radius) (z : ℝ) : ℝ × ℝ :=
  (exp (z - r.inner / 2), exp (z + r.inner / 2))

private lemma halfPair_injective (r : Radius) : Function.Injective (halfPair r) := by
  intro x y he
  exact sub_left_inj.mp (exp_injective (congrArg Prod.fst he))

private def boostBand (hp : Pool r cap stage hist centers) : Band where
  intervals := centers.image (halfPair r)
  pos i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_pos _
  lt i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_lt_exp.mpr (by linarith [r.inner_pos])
  separated i hi j hj hne := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hap := hp.apart hz hy (fun e => hne (congrArg _ e))
    rcases le_abs.mp hap with h | h
    · exact Or.inr (exp_le_exp.mpr (by linarith [r.inner_pos]))
    · exact Or.inl (exp_le_exp.mpr (by linarith [r.inner_pos]))

private lemma Pool.boost (hp : Pool r cap stage hist centers) (hnext : stage.CanBack stage') :
    ∃ B : Band, B.logLength = r.inner * centers.card ∧
      ∀ t ∈ B.carrier, t ≤ exp cap ∧ backed r hist stage' t := by
  refine ⟨boostBand hp, ?_, ?_⟩
  · simp only [Band.logLength, boostBand, Finset.sum_image (halfPair_injective r).injOn]
    simp only [halfPair, log_exp, show ∀ z : ℝ, z + r.inner / 2 - (z - r.inner / 2) = r.inner
      by intros; ring]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro t ht
    obtain ⟨i, hi, ht⟩ := (boostBand hp).mem_carrier.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨ht.2.trans ?_, _, hp.used z hz, hnext, ht⟩
    exact exp_le_exp.mpr (by linarith [hp.bound z hz, r.inner_pos])

private lemma cutoff_small (B : Band) (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ p ∈ B.primes x, m < p.val := by
  rcases Set.eq_empty_or_nonempty B.carrier with he | hne
  · simp [Band.mem_primes, he]
  obtain ⟨a, ha, hmin⟩ := B.isCompact.exists_isLeast hne
  have ev : ∀ᶠ x : ℝ in 𝓝 0, x * m < a :=
    (continuous_id'.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using B.pos_of_mem ha))
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with x hx hx' p hp
  exact_mod_cast (mul_lt_mul_iff_right₀ (show 0 < x from hx)).mp
    (hx'.trans_le (hmin (B.mem_primes.mp hp)))

private lemma eventually_window {M : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, M x)
    (r : Radius) (stage : Stage) :
    ∀ᶠ z in atBot, ∀ x ∈ (Batch.mk stage z).window r, M x := by
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_lt_atBot (log a - r.outer)] with z hz x hx
  refine hsub ⟨(Batch.mem_window.mp hx).1, hx.2.trans_lt ?_⟩
  exact (lt_log_iff_exp_lt ha).mp (lt_sub_iff_add_lt.mp hz)

variable {d : ℕ} {C gain : ℝ} {wa wb : Nat.Primes → ℝ}

private lemma enough_small (s : Scale q P) (B : Band)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    (hh : C * √(log s.m) + gain + 2 ≤ B.logLength / d) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), height s d C + gain ≤
      s.m * s.core.weight x wa + B.weight x wb := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hd0 := one_pos.trans_le hd'
  have hm0 := one_pos.trans hm
  have hcore : log q / d - 1 / s.m < s.core.logLength / d := calc
    _ < (log q - 1 / (s.m : ℝ) ^ 3) / d := by
      rw [sub_div, sub_lt_sub_iff_left, div_div]
      exact one_div_lt_one_div_of_lt hm0 ((lt_self_pow₀ hm (by decide)).trans_le
        (le_mul_of_one_le_right (by positivity) hd'))
    _ ≤ _ := div_le_div_of_nonneg_right s.regL.core_length hd0.le
  filter_upwards [ha _ _ hcore, hb B (B.logLength / d - 1) (by linarith)] with x hxa hxb
  have hxa' := mul_le_mul_of_nonneg_left hxa hm0.le
  rw [mul_sub, mul_one_div_cancel hm0.ne'] at hxa'
  unfold height
  linarith

/- A batch of the next stage can be added cheaply given enough half-cores.
Thus the one-by-one `Grow` lemmas apply with cost increment `9 * exp(-gain/2)`. -/
lemma Pool.propagate (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C * √(log s.m) + gain + 2 ≤ (radius P).inner * centers.card / d) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  intro hist' hsub
  obtain ⟨U, _, hcost⟩ := hstep hist'
  -- The boost band and the two weight lower bounds are fixed before sending
  -- the center of the new batch toward minus infinity.
  have hp' : Pool (radius P) cap stage hist' centers :=
    ⟨hp.apart, hp.bound, fun z hz => hsub (hp.used z hz)⟩
  obtain ⟨B, hlen, hB⟩ := hp'.boost hnext
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun t ht ht' =>
      ((hB t ht').1.trans_lt hcap).not_ge (s.regL.subset (s.regL.core_subset ht)).1
  have good := (enough_small s B hd ha hb (by rw [hlen]; exact hh)).and
    ((cutoff_small s.core s.m).and (cutoff_small B s.m))
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  filter_upwards [eventually_window good (radius P) stage', cheap] with z hz hcheap
  have hsur : Surplus s wa wb (height s d C) hist' [⟨stage', z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, dis, ?_, ?_, ?_⟩ <;>
      simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · exact fun t ht => (hB t ht).2
    · intro x hx p hp
      exact hp.elim ((hz x hx).2.1 p) ((hz x hx).2.2 p)
    · exact fun x hx => (hz x hx).1
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/ScheduleProof.lean -/
section

/- # Scheduling the three stages

We use surplus `8 * log m` in both the first and the third stages. In the second
stage we only have `ε * log m` for a fixed (possibly tiny) `ε>0` (from a pool of `≥ c * log m`
centers), but that still lets us add `⌈A * log m⌉` new centers for `A` arbitrarily
large and fixed. In the last stage we use `m³` centers.

See `Seed` for the first stage and `Propagate` for each subsequent step. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

private lemma eventually_log (D : ℝ) :
    ∀ᶠ s in Scale.large q P, D * log s.m ≤ s.b := by
  have ev := (isLittleO_log_id_atTop.const_mul_left (D * P.J)).bound one_pos
  filter_upwards [Scale.tendsto_b_real.eventually ev] with s hs
  rw [s.m_eq, Nat.cast_pow, log_pow, ← mul_assoc]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hs

private lemma eventually_height_error (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, C * √z + 2 ≤ ε * z := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_sqrt_atTop.const_mul_atTop hε).eventually
    (eventually_ge_atTop (C + 2))] with z hz he
  calc
    _ ≤ (C + 2) * √z := by linarith [one_le_sqrt.mpr hz]
    _ ≤ ε * √z * √z := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (zero_le_one.trans hz)]

private lemma decay {m : ℝ} (hm : 16 ≤ m) :
    m ^ 3 * exp (-(8 * log m) / 2) ≤ 1 / 16 := by
  have hp : 0 < m := by linarith
  rw [show -(8 * log m) / 2 = -(↑(4 : ℕ) * log m) by push_cast; ring]
  rw [exp_neg, exp_nat_mul, exp_log hp]
  field_simp
  exact hm

private lemma eventually_middle_cost {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, (⌈A * z⌉₊ : ℝ) * (9 * exp (-(ε * z) / 2)) ≤ 1 := by
  have ev : Tendsto (fun x => 18 * (A + 1) / ε * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (18 * (A + 1) / ε)
  have tg : Tendsto (fun z => ε * z / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hε).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, (ev.comp tg).eventually (ge_mem_nhds one_pos)] with z hz h
  have hzpos := one_pos.trans_le hz
  calc
    _ ≤ ((A + 1) * z) * (9 * exp (-(ε * z) / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.ceil_lt_add_one (mul_pos hA hzpos).le]
    _ = 18 * (A + 1) / ε * ((ε * z / 2) * exp (-(ε * z / 2))) := by rw [neg_div]; field_simp; ring
    _ ≤ _ := h

private lemma tendsto_log : Tendsto (fun s => log s.m) (Scale.large q P) atTop :=
  tendsto_log_atTop.comp Scale.tendsto_m_real

private lemma eventually_first (C : ℝ) :
    ∀ᶠ s in Scale.large q P,
      2 ≤ 8 * log s.m ∧
      C * √(log s.m) + 8 * log s.m ≤ s.b ∧
      8 * exp (-(8 * log s.m) / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2 := by
  filter_upwards [tendsto_log.eventually (eventually_ge_atTop 1),
    tendsto_log.eventually (eventually_height_error C one_pos), eventually_log 9,
    eventually_log (P.c⁻¹), Scale.tendsto_m_real.eventually (eventually_ge_atTop 16)]
    with s hl he h9 hc hm
  refine ⟨by linarith, by linarith, ?_⟩
  have hb : (s.b : ℝ) ≤ s.m := by exact_mod_cast s.b_le_m
  have hcard := s.regH.card_le.trans (hc.trans hb)
  calc
    _ ≤ 8 * exp (-(8 * log s.m) / 2) * s.m * (s.m : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by linarith only [decay hm]

private lemma eventually_middle (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, ∃ (gain : ℝ) (n : ℕ),
      2 ≤ gain ∧
      C * √(log s.m) + gain + 2 ≤ (radius P).inner * (P.c * log s.m) / d ∧
      (n : ℝ) * (9 * exp (-gain / 2)) ≤ 1 ∧
      C * √(log s.m) + 8 * log s.m + 2 ≤ (radius P).inner * n / d := by
  let ε := (radius P).inner * P.c / d / 2
  let A := 9 * d / (radius P).inner
  have hr := (radius P).inner_pos
  have hc := P.c_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := by unfold ε; positivity
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [tendsto_log.eventually (eventually_height_error C hε),
    tendsto_log.eventually (eventually_height_error C one_pos),
    (tendsto_log.const_mul_atTop hε).eventually (eventually_ge_atTop 2),
    tendsto_log.eventually (eventually_middle_cost hA hε)] with s he he' hg hm
  refine ⟨_, _, hg, ?_, hm, ?_⟩
  · calc
      _ ≤ 2 * (ε * log s.m) := by linarith only [he]
      _ = _ := by unfold ε; ring
  · calc
      _ ≤ 9 * log s.m := by linarith only [he']
      _ = (radius P).inner * (A * log s.m) / d := by unfold A; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _

private lemma eventually_last :
    ∀ᶠ s in Scale.large q P,
      (s.m : ℝ) ^ 3 * (9 * exp (-(8 * log s.m) / 2)) ≤ 1 ∧
      2 * (s.m : ℝ) ^ 2 / (s.m : ℝ) ^ 3 ≤ (radius P).inner := by
  filter_upwards [Scale.tendsto_m_real.eventually (eventually_ge_atTop 16),
    (Scale.tendsto_m_real.const_mul_atTop (radius P).inner_pos).eventually
      (eventually_ge_atTop 2)] with s hm hr
  constructor
  · linarith only [decay hm]
  · have hm' : 0 < (s.m : ℝ) := by linarith
    field_simp
    linarith only [hr]

/- For every sufficiently large scale: the prime excess and two density
lower bounds suffice to schedule the high sensor batches. For any cost
satisfying the step hypothesis, obtain coverage at cost increment at most 3. -/
theorem eventually_schedules (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, Schedules s d C := by
  filter_upwards [eventually_first C, eventually_middle C hd, eventually_last]
    with s h1 h2 h3
  intro wa wb ha hb hex cost hstep ell hell hlog
  -- Stage 1, with surplus 8 log m.
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    seed s hstep hex h1.1 h1.2.1 h1.2.2
  -- Stage 2, with possibly smaller logarithmic surplus. Choose enough centers
  -- to bootstrap again to a surplus of 8 log m in Stage 3.
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h2
  have hr := (radius P).inner_pos
  have expand2 := hp1.propagate s hcap hd ha hb hstep Stage.first_canBack hg
    (he1.trans (by gcongr))
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have hc2' := hc2.trans (add_le_add hc1 cheap)
  -- Stage 3. Centers can drift arbitrarily far to the left;
  -- they target the points of a grid modulo log ell.
  have expand3 := hp2.propagate s hcap hd ha hb hstep Stage.second_canBack h1.1
    (by rwa [hn2])
  have mesh : log ell / ↑(s.m ^ 3) ≤ (radius P).inner := by
    rw [Nat.cast_pow]
    exact le_trans (by gcongr) h3.2
  obtain ⟨hist3, cov, hc3⟩ :=
    expand3.covers (radius P) hell (pow_pos s.m_pos 3) mesh
  rw [Nat.cast_pow] at hc3
  refine ⟨hist3, cov, hc3.trans ?_⟩
  exact (add_le_add hc2' h3.1).trans (by linarith only)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Box.lean -/
section

/- # Arithmetic data for the catalyst

Chapter 11 (extraction in characteristic zero). Tables of boxes, budgets
and shared scalars, keeping exactly the properties needed for interpolation.
We use boxes cut out by log width (`WidthLE`) rather than basis coordinates.
For small relative enlargement, pigeonhole among many successive boxes;
a crude log-cardinality estimate suffices. -/

open Filter Real

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'

section
namespace Box

variable {R : Type*} [CommRing R] (b : Box R)

theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)

instance : Nonempty b.C := b.nonempty_C.to_subtype
instance : Nonempty b.W := b.nonempty_W.to_subtype
instance : Nonempty b.Z := b.nonempty_Z.to_subtype

/- A catalyst plus the output times the shared scalar, in the enlarged alphabet. -/
def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
instance : Nonempty b.Z' := by
  obtain ⟨z⟩ := (inferInstance : Nonempty b.Z)
  obtain ⟨c⟩ := (inferInstance : Nonempty b.C)
  obtain ⟨w⟩ := (inferInstance : Nonempty b.W)
  exact ⟨b.line z c w⟩

end Box

end

private lemma small_growth {n : ℕ} (f : ℕ → ℝ) (hn : 0 < n)
    {ε : ℝ} (h : f n ≤ f 0 + n * ε) : ∃ i < n, f (i + 1) ≤ f i + ε := by
  by_contra! h'
  have ht : ∑ _i ∈ Finset.range n, ε < ∑ i ∈ Finset.range n, (f (i + 1) - f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (by intro i hi; specialize h' i (Finset.mem_range.mp hi); linarith)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith

variable {R : Type*} [CommRing R] [CharZero R]

/- Small-loss catalyst boxes for a width window of size `O(m)`.

Only a crude log-cardinality bound is used. All resulting catalyst values in `Z`
have log width `O(m)` as well; this lets us separate them by reduction. -/
private theorem exists_box_aux
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 ≤ h → ∃ S : Finset R,
      (∀ x, x ∈ S ↔ WidthLE x h) ∧ log S.card ≤ D * (h + 2))
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∃ b : Box R,
      (∀ x : R, WidthLE x (H * m) → x ∈ b.W) ∧ (∀ z ∈ b.Z, WidthLE z (K * m)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  classical
  obtain ⟨D, hD, hD'⟩ := hgrowth
  -- Constant A for the scalar range, K for all catalyst widths.
  let A := D * (H + 2) + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := H + A + 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have big (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ≤ m * ε := by
    filter_upwards
      [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x / ε))]
      with m hm using (div_le_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop 1, big A, big (D * (K + 2))] with m hm ha hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let B := m ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (x : ℝ) (hx : x ≤ m * ε) : x * m ≤ B * ε := by
    dsimp [B]
    push_cast
    nlinarith
  have grows_small : log (B + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    dsimp [B]
    push_cast
    nlinarith [add_one_le_exp (m : ℝ)]

  -- Output box and scalar range.
  obtain ⟨W, hW, hg⟩ := hD' (H * m) (by positivity)
  have hn : W.Nonempty := ⟨0, (hW 0).mpr WidthLE.zero⟩
  let C : Finset R := (Finset.Ioc 0 ((B + 1) * W.card)).image Nat.cast
  have hC : C.card = (B + 1) * W.card := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have hC0 : 0 ∉ C := by simp [C]
  have hCpos : 0 < (C.card : ℝ) := by have := hn.card_pos; rw [hC]; positivity
  have hCwidth : log C.card ≤ A * m := by
    have := hn.card_pos
    rw [hC, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (add_le_add grows_small hg).trans ?_
    dsimp [A]
    nlinarith

  -- A chain of boxes absorbing successively more translates.
  let s (i : ℕ) := H * m + A * m + log (i + 1)
  choose Z hZ hgZ using fun i => hD' (s i) (by
    dsimp [s]
    exact add_nonneg (by positivity) (log_nonneg (by simp)))
  have hnZ (i : ℕ) : (Z i).Nonempty := ⟨0, (hZ _ 0).mpr WidthLE.zero⟩
  have swidth (i : ℕ) (hi : i ≤ B) : s i ≤ K * m := by
    have := log_le_log (x := i + 1) (y := B + 1) (by positivity) (by gcongr)
    dsimp [s, K]
    linarith
  obtain ⟨i, hi, hz⟩ := small_growth (fun i => log (Z i).card) hB (ε := ε) (by
    have : 0 ≤ log (Z 0).card := log_nonneg (by exact_mod_cast (hnZ 0).card_pos)
    refine le_add_of_nonneg_of_le this ((hgZ B).trans (le_trans ?_ (small _ hk)))
    rw [mul_assoc]
    gcongr
    linarith [swidth B le_rfl])
  refine ⟨⟨B, W, C, Z i, Z (i + 1), hB, hn, hnZ i, hC0, ?_, ?_⟩, (fun x => (hW x).mpr),
    ?_, hCwidth.trans (small _ ha), hz⟩
  · rw [hC, add_mul]
    simpa using hn.card_pos
  · intro z c w
    apply (hZ _ _).mpr
    have hc : WidthLE (c : R) (A * m) := by
      obtain ⟨n, hn', hn⟩ := Finset.mem_image.mp c.2
      rw [← hn]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp hCpos).mp hCwidth)
      rw [hC]
      exact_mod_cast (Finset.mem_Ioc.mp hn').2
    apply ((hZ i z).mp z.2).add_of_le (hc.mul ((hW w).mp w.2))
    simp only [s, exp_add]
    rw [exp_log (by positivity), exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · intro z hz
    exact ((hZ i z).mp hz).mono (swidth i hi.le)

open NumberField

/- For all large `m` there are boxes

* serving the **whole** output width window,
* with catalyst injective after reduction to the auxiliary prime field,
* with log cost of the shared interpolation index at most `ε` per copy,
* with the needed enlargement costing at most `ε` in log volume.

In particular there is no dependence of the threshold on labels,
number of lanes, prime or sensors. -/
theorem exists_box (K : Type*) [Field K] [NumberField K]
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Box (𝓞 K),
      (∀ x : 𝓞 K, WidthLE x (H * m) → x ∈ b.W) ∧
      (∀ (p : ℕ), 0 < p → (m : ℝ) ^ 2 ≤ log p →
        ∀ φ : 𝓞 K →+* ZMod p, Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  obtain ⟨C, _, hC⟩ := exists_box_aux (R := 𝓞 K) (by
    refine ⟨Module.finrank ℚ K, by positivity, ?_⟩
    intro h hh
    have hf : Set.Finite {x : 𝓞 K | WidthLE x h} := by
      exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
    refine ⟨hf.toFinset, by simp, ?_⟩
    let := hf.fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    refine (log_card_widthBox_le K hh).trans ?_
    gcongr
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]) H hH ε hε
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Module.finrank ℚ K * (C + 1))), eventually_ge_atTop 1]
    with m hb hm h1
  obtain ⟨b, hW, hZ, h⟩ := hb
  refine ⟨b, hW, ?_, h⟩
  intro p hp hpm φ x y hxy
  refine Subtype.ext ((hZ x x.2).eq_of_map_eq (hZ y y.2) hp (lt_of_lt_of_le ?_ hpm) φ hxy)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hlog : log 2 ≤ (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Tent.lean -/
section

/- # Reading a capped tent on an independent label

Given a small sensor on `w`, the shared index `c` available over its
sites by convexity of taps, and a copy of `z + c*w` at the cap site,
we obtain a read of `z` with the capped profile. We multiply by `c`
facetwise, **not** invoking any multiplicative closure assumption
on reads. -/

open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R] {T : Bose R L X}

private lemma axis_taps {w : Signal R L X} {C a : ℝ}
    (hn : T.Taps w ⟨-C • axis, 0⟩) (hp : T.Taps w ⟨C • axis, 0⟩)
    (ha : |a| ≤ C) : T.Taps w ⟨a • axis, 0⟩ := by
  have : Convex ℝ {x : ℝ | T.Taps w ⟨x • axis, 0⟩} := by
    intro x hx y hy u v hu hv h
    change T.Taps w _
    convert Bose.Taps.convex hx hy hu hv h using 1
    apply Pair.ext <;> simp [add_smul, mul_smul]
  exact this.ordConnected.out hn hp (abs_le.mp ha)

private lemma mask_mul {M : Mask} {j : M.Y → X} {w c : Signal R L X}
    (h : M.Applied T j w)
    (hhead : ∀ i, T.Taps c ⟨(M.head i).site, 0⟩)
    (hside : ∀ y i, T.Taps c ⟨(M.sideFacet y i).site, 0⟩) :
    T.Read (c * w) M.profile := by
  have aux {x : Signal R L X} {a : Pair}
      (hx : T.Taps x a) (hc : T.Taps c ⟨a.site, 0⟩) :
      T.Read (c * x) a.pl := by
    exact .tap (by simpa using hc.mul (b := a.b) hx)
  have mul_share (k : Option M.Y) : T.Read (c * M.share j w k) (M.clause k) := by
    cases k with
    | none => exact .finSup fun i => aux (h.head i) (hhead i)
    | some y => exact .finSup fun i => aux (h.sideFacet y i) (hside y i)
  rw [← M.sum_share j w, Finset.mul_sum]
  exact .sum fun k _ => (mul_share k).mono (finInf_le M.clause k)

namespace Activation.Tent

/- The catalyst mask: cap the tent with one affine clause. -/
def catalyst (u : Tent) (s : Plane) : Mask :=
  u.mask.cap ⟨s, 0⟩ u.mask_neg

lemma catalyst_neg (u : Tent) (s : Plane) :
    (u.catalyst s).profile 0 < 0 := by
  rw [catalyst, Mask.profile_cap]
  exact lt_of_le_of_lt (inf_le_left (α := ℝ)) u.mask_neg

lemma Small.read_catalyst {u : Tent} {C : ℝ} (hu : u.Small C)
    {s : Plane} {j : u.mask.Y → X} {w : L → R}
    (h : u.mask.Applied T j (Signal.C w))
    (c : L → R) {z : L → R}
    (hn : T.label.Has (-C • axis) c)
    (hp : T.label.Has (C • axis) c)
    (hs : T.label.Has s (z + c * w)) :
    T.Read (Signal.C z) (u.catalyst s).profile := by
  have tap {a : ℝ} (ha : |a| ≤ C) : T.Taps (Signal.C c) ⟨a • axis, 0⟩ :=
    axis_taps (.has hn.center) (.has hp.center) ha
  have hm : T.Read (Signal.C (c * w)) u.mask.profile := by
    rw [map_mul]
    refine mask_mul h (fun i => tap (hu.2.1 i)) ?_
    rintro y (_ | i)
    · exact tap hu.1
    · exact tap (hu.2.2 i)
  have hh := (Bose.Read.tap (.has hs.center)).sub hm
  rw [← map_sub, add_sub_cancel_right] at hh
  rwa [catalyst, Mask.profile_cap, inf_comm]

end Activation.Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Product.lean -/
section

/- # Additivity of mask price

We take products of independent labels and independent masks. The cost
is additive from Bose product additivity. The main step is identifying
the systems via their universal property. -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L L' α β : Type} [CommRing R] [Field K] [Finite α] [Finite β]

private lemma embeds {X : Type} {V : View Plane L} {M : α → Mask} {x : α → L → R}
    {T : Bose R L X} {f : Empty ⊕ (Σ i, (M i).Y) → X} (hf : Function.Injective f) :
    (V.maskBose M x).Embeds T f ↔
      V ≤ T.label.center ∧
      ∀ i, (M i).Applied T (fun y => f (.inr ⟨i, y⟩)) (Signal.C (x i)) := by
  rw [View.maskBose, Bose.masks_embeds_iff hf]
  simp only [Signal.rename_C]
  refine and_congr_left' ⟨fun h => V.le_center.trans h.label, ?_⟩
  intro h
  exact ⟨hf.comp Sum.inl_injective, sup_le h T.label.atom_le_center,
    fun i => Empty.elim i, fun i => Empty.elim i⟩

namespace Pricing

variable [Finite L] [Finite L'] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) (W : View Plane L')

include ht

private lemma press_prod [Bose.Law]
    (M : α → Mask) (x : α → L → R) (N : β → Mask) (y : β → L' → R) :
    ((V.prod W).maskBose (Sum.elim M N)
      (Sum.elim (fun i => x i ∘ Prod.fst) (fun j => y j ∘ Prod.snd))).press P t =
      (V.maskBose M x).press P t + (W.maskBose N y).press P t := by
  have l := Bose.Law.at_scale P ht
  rw [← l.press_prod, BoseWeight.prod_one_one]
  let e : Empty ⊕ (Σ i, (Sum.elim M N i).Y) ≃
      (Empty ⊕ (Σ i, (M i).Y)) ⊕ (Empty ⊕ (Σ j, (N j).Y)) :=
    (Equiv.emptySum _ _).trans ((Equiv.sumSigmaDistrib _).trans
      (Equiv.sumCongr (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm))
  apply l.press_yoneda e (map_one _)
  intro Z _ T f hf
  rw [embeds (hf.comp e.injective), Bose.prod_embeds_iff hf,
    View.comap_maskBose, View.comap_maskBose,
    embeds (hf.comp Sum.inl_injective), embeds (hf.comp Sum.inr_injective),
    View.prod, sup_le_iff, Sum.forall]
  exact and_and_and_comm

/- Reindex the mask family. -/
lemma maskPrice_equiv [Bose.Law]
    (e : α ≃ β)
    {M : α → Mask} {x : α → L → R} {N : β → Mask} {y : β → L → R}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    P.maskPrice t V M x = P.maskPrice t V N y :=
  congrArg EReal.toReal
    (Bose.normPress_equiv _ _ ht _ e hM (fun i => congrArg Signal.C (hx i)))

variable [Mask.Law] [Nonempty L] [Nonempty L']
    {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)

include hM

/- Additivity on independent products. -/
lemma maskPrice_prod {N : β → Mask} (hN : ∀ j, (N j).profile 0 < 0)
    (y : β → L' → R) :
    P.maskPrice t (V.prod W) (Sum.elim M N)
      (Sum.elim (fun i => x i ∘ Prod.fst) (fun j => y j ∘ Prod.snd)) =
      P.maskPrice t V M x + P.maskPrice t W N y := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have h := press_prod P ht V W M x N y
  have hm : ∀ i, (Sum.elim M N i).profile 0 < 0 := Sum.rec hM hN
  rw [P.press_maskBose ht V hM, P.press_maskBose ht W hN, P.press_maskBose ht _ hm,
    ← EReal.coe_add, EReal.coe_eq_coe_iff,
    Fintype.sum_sum_type, add_add_add_comm] at h
  exact add_right_cancel h

/- Adding independent labels. -/
lemma maskPrice_prod_labels :
    P.maskPrice t (V.prod W) M (fun i => x i ∘ Prod.fst) =
      P.maskPrice t V M x + P.price.center W := by
  let N : Empty → Mask := Empty.elim
  let y : Empty → L' → R := Empty.elim
  rw [← P.maskPrice_empty ht W N y,
    ← P.maskPrice_prod ht V W hM x (N := N) (fun i => Empty.elim i) y]
  exact P.maskPrice_equiv ht _ (Equiv.sumEmpty α Empty).symm
    (fun _ => rfl) (fun _ => rfl)

/- Adding independent, center-only labels. -/
lemma maskPrice_fst :
    P.maskPrice t (V.comap (Prod.fst : L × L' → L)) M (fun i => x i ∘ Prod.fst) =
      P.maskPrice t V M x := by
  simpa [View.prod] using P.maskPrice_prod_labels ht V (⊥ : View Plane L') hM x

/- Price scales on powers. -/
lemma maskPrice_pow (n : ℕ) :
    P.maskPrice t (V.pow n) (fun i : Fin n × α => M i.2) (fun i l => x i.2 (l i.1)) =
      n * P.maskPrice t V M x := by
  induction n with
  | zero =>
    rw [P.maskPrice_empty ht, Price.center_pow]
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => L)
    have h : (V.pow (n + 1)).comap e = V.prod (V.pow n) := by
      refine View.ext fun _ _ _ => ?_; simp [Fin.forall_fin_succ, e]
    rw [← P.maskPrice_comap ht _ _ _ e, h, Nat.cast_succ, add_mul, one_mul, add_comm (G := ℝ),
      ← ih,
      ← P.maskPrice_prod ht V _ hM x (N := fun i : Fin n × α => M i.2) (fun i => hM i.2)]
    symm
    apply P.maskPrice_equiv ht _
      (optionProdEquiv.symm.trans (Equiv.prodCongr (finSuccEquiv n).symm (.refl _)))
    · rintro (_ | ⟨_, _⟩) <;> rfl
    · rintro (_ | ⟨_, _⟩) <;> ext <;> simp [e]

end Pricing
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Kernels.lean -/
section

/- # Copying and decoding in the presence of masks

The pressure kernel calculation handles a label contraction which
gets rid of a hub label and produces a new copy, without changing
any other Bose data. -/

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L C J : Type} [CommRing R] [Field K] [Finite L] [Fintype C]
    (P : Pricing R K) (hp : ∀ x, P.v x ≤ 1)

include hp

private lemma press_decode [Graded.Law] {X : Type} [Finite X]
    (T : Bose R L X) (t : ℝ)
    (V : View Plane L) (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (hV : T.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    T.press P t ≤ ((T.comap Prod.fst).setLabel W).press P t := by
  refine Graded.pressure_decode P.price hp _ _ rfl rfl rfl ?_ V s g hW hV A D hD hdecode
  intro l c
  have h := (T.map P.map).powers_comap (Prod.fst : L × C → L)
  ext d
  dsimp [Bose.graded]
  congr 3
  exact congrFun (h d.2) (l, c)

variable [Mask.Law] [Nonempty L] {t : ℝ} (ht : 0 < t) (V : View Plane L)
    {α : Type} [Finite α] {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)

include ht hM

lemma Pricing.maskPrice_decode [Nonempty C]
    (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    P.maskPrice t (V ⊔ View.copy s g) M x ≤
      P.maskPrice t W M (fun i => x i ∘ Prod.fst) := by
  let := Fintype.ofFinite α
  let U := V ⊔ View.copy s g
  have h := press_decode P hp (U.maskBose M x) t V W s g hW le_rfl A D hD hdecode
  rw [View.comap_maskBose] at h
  change _ ≤ (W.maskBose M (fun i => x i ∘ Prod.fst)).press P t at h
  rwa [P.press_maskBose ht U hM, P.press_maskBose ht W hM, EReal.coe_le_coe_iff, add_le_add_iff_right] at h

omit hp ht hM [Mask.Law] in
lemma Price.center_atom {v : AbsoluteValue K ℝ}
    (p : PlanePrice v) (s : Plane) (J : Type) [Finite J] :
    p.center (View.atom s J) = ‖s‖ * Real.log (Nat.card J) := by
  rw [View.atom, ← View.copies_singleton, p.center_copies,
    Flat.Cap.width_pair, dist_zero_left]

/- Adding a copy at worst adds a wire, independently of masks. -/
lemma Pricing.maskPrice_copy [Finite J] (s : Plane) (g : L → J) :
    P.maskPrice t (V ⊔ View.copy s g) M x ≤
      P.maskPrice t V M x + ‖s‖ * Real.log (Nat.card J) := by
  let := Fintype.ofFinite J
  have : Nonempty J := Nonempty.map g inferInstance
  rw [← P.price.center_atom, ← P.maskPrice_prod_labels ht V _ hM x]
  refine P.maskPrice_decode hp ht V hM x _ s g le_sup_left
    (fun (l, c) => if g l = c then 1 else 0)
    (fun (_, c) j => if c = j then 1 else 0) ?_ ?_
  · intro _ _ h
    exact congrArg (fun c : J => fun j => if c = j then (1 : K) else 0) (h.2 rfl)
  · intro l j
    simp

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Interpolate.lean -/
section

/- # Interpolation with one common index

The algebraic part of the catalyst interpolation step in Chapter 11
of the ERH manuscript. The site receiving the values `zᵢ+c wᵢ` and
the shared index `c` emits (after summing over `c`) the tuple of labels
encoding `wᵢ`, via a local linear map with the matrix entries below.

Equivalently to interpolating the top coefficient, we extrapolate at
0 from the nodes `c⁻¹` (after combining the two Vandermonde maps). -/

open Finset Polynomial

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/- Recover any tuple of labels encoded injectively in the field via `f`.
Sufficiently many nonzero choices for the *shared* scalar suffice,
uniformly in all translates `z`.

The local matrix using this kernel has input basis labels for `c` and the
tuple of values `zᵢ+c f(aᵢ)` (ranging over a suitable finite set in applications).
It has output basis labels `b`. -/
theorem exists_decoder {F I A D : Type*} [Field F] [Finite I] [Finite A]
    [Fintype D] [DecidableEq (I → A)] {f : A → F} (hf : Function.Injective f)
    {s : D → F} (hs : Function.Injective s) (hs0 : ∀ d, s d ≠ 0)
    (hcard : Nat.card I * Nat.card A < Fintype.card D) :
    ∃ K : D → (I → F) → (I → A) → F, ∀ (a : I → A) (z : I → F) (b : I → A),
      (∑ d, K d (fun i => z i + s d * f (a i)) b) = if a = b then 1 else 0 := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype A
  let L := Lagrange.basis univ f
  let t (d : D) := (s d)⁻¹
  let weight (d : D) := (Lagrange.basis univ t d).eval 0
  refine ⟨fun d y b => (∏ i, (L (b i)).eval (t d * y i)) * weight d, ?_⟩
  intro a z b
  let p := ∏ i, (L (b i)).comp (X * C (z i) + C (f (a i)))
  have hp : p.natDegree ≤ Fintype.card I * Fintype.card A := by
    dsimp [p]
    refine (natDegree_prod_le _ _).trans ?_
    convert Finset.sum_le_sum (g := fun _ => Fintype.card A) ?_ using 1
    · simp
    intro i _
    refine natDegree_comp_le.trans ?_
    conv_rhs => rw [← mul_one (Fintype.card A)]
    apply Nat.mul_le_mul
    · unfold L
      rw [Lagrange.natDegree_basis hf.injOn (mem_univ _)]
      exact Nat.sub_le _ _
    · compute_degree!
  have hd : p.degree < (#(univ : Finset D) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast hp.trans_lt (by simpa [Nat.card_eq_fintype_card] using hcard)
  calc
    _ = ∑ d, p.eval (t d) * weight d := by
      simp only [p, eval_prod, eval_comp, eval_add, eval_mul, eval_X, eval_C, mul_add, t,
        inv_mul_cancel_left₀ (hs0 _)]
    _ = p.eval 0 := by
      have ht : Function.Injective t := inv_injective.comp hs
      conv_rhs => rw [Lagrange.eq_interpolate ht.injOn hd]
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp [weight]
    _ = _ := by
      have h (x y : A) : (L y).eval (f x) = if x = y then 1 else 0 := by
        split_ifs with h
        · subst y
          exact Lagrange.eval_basis_self hf.injOn (mem_univ _)
        · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)
      simp [p, eval_prod, eval_comp, h, prod_ite_zero, ← funext_iff]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end
