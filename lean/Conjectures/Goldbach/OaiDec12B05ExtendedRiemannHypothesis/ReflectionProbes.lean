import Mathlib.Analysis.Normed.Module.Normalize
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMask2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionMirror2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ActivationTransfer2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/FrobRead/MaskPrice.lean -/
section

/- # Frobenius read extraction for masks -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable [Mask.Law] {q : ℕ} [Fact q.Prime]
    {K L α : Type} [Field K] [Finite L] [Nonempty L] [Finite α]

/- Frobenius read extraction (`r:frobread`) in mask price form:
an exact copy of a signal with a covering read costs at most
a constant divided by the scale. -/
theorem Pricing.maskPrice_frob (P : Pricing (ZMod q) K)
    {t : ℝ} (ht : 0 < t)
    {V : View Plane L} {M : α → Mask} {x : α → L → ZMod q}
    (hM : ∀ i, (M i).profile 0 < 0)
    {z : L → ZMod q} {f : PL} (hz : (V.maskBose M x).Read (Signal.C z) f)
    {A : ℝ} (hA : 0 < A) {v : Plane} (h : FrobCover q f v A) :
    P.maskPrice t (V ⊔ View.copy v z) M x ≤ P.maskPrice t V M x + A * q / t := by
  let := Fintype.ofFinite α
  have hf : ((V ⊔ View.copy v z).maskBose M x).press P t ≤
      (V.maskBose M x).press P t + (A * q / t : ℝ) :=
    Bose.press_frob _ P ht 1 hz hA h
  rwa [P.press_maskBose ht _ hM, P.press_maskBose ht _ hM, ← EReal.coe_add, EReal.coe_le_coe_iff, add_right_comm _ _ (A * q / t), add_le_add_iff_right] at hf

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Wall.lean -/
section

/- # Walls for binary splits

As in the manuscript we use pointed triangles, with long axial and
shorter transverse directions. For normal `n` of a halfspace, we want
support *outside* the halfspace (also on boundary), so place two tips
in the `-n` direction with opposite transverse shifts.

The width-defect estimate at the heart of the fan split is proved
using a second difference of norm. This avoids explicit arc estimates. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Cell

private def triangle (a b : Plane) : Cell :=
  seg (a + b) ⊔ seg (a - b)

private def perp (v : Plane) : Plane :=
  !₂[v 1, -v 0]

private def axial (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 210 • -NormedSpace.normalize v

private def transverse (Q : ℝ) (v : Plane) : Plane :=
  (3 * Q ^ 10) • perp (NormedSpace.normalize v)

/- Wall for the halfspace with (inner) normal `v`. -/
def wall (Q : ℝ) (v : Plane) : Cell :=
  triangle (axial Q v) (transverse Q v)

private lemma perp_neg (v : Plane) : perp (-v) = -perp v := by
  ext i; fin_cases i <;> simp [perp]

private lemma perp_norm (v : Plane) : ‖perp v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  simp [perp, add_comm]

private lemma wall_neg (Q : ℝ) (v : Plane) :
    wall Q (-v) = triangle (-axial Q v) (-transverse Q v) := by
  simp [wall, axial, transverse, perp_neg]

/- Specific wall tips for the gap split. -/
lemma gap_tips (Q : ℝ) :
    ∃ v : Plane, v ≠ 0 ∧
      seg !₂[3 * Q ^ 10, -(Q ^ 210)] ≤ wall Q v ∧
      seg !₂[3 * Q ^ 10,   Q ^ 210] ≤ wall Q (-v) := by
  let v : Plane := !₂[0, 1]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, plane_norm_sq]
    simp [v]
  have hn := NormedSpace.normalize_eq_self_of_norm_eq_one hv
  refine ⟨v, norm_pos_iff.mp (hv ▸ zero_lt_one), ?_, ?_⟩
  · have : axial Q v + transverse Q v = !₂[3 * Q ^ 10, -(Q ^ 210)] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall, triangle]
    exact le_sup_left
  · have : -axial Q v - -transverse Q v = !₂[3 * Q ^ 10, Q ^ 210] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall_neg, triangle]
    exact le_sup_right

/- ## Support -/

private lemma norm_le_components (P : Plane) {n : Plane} (hn : ‖n‖ = 1) :
    ‖P‖ ≤ |⟪n, P⟫| + |⟪perp n, P⟫| := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖P‖ ^ 2 = ‖n‖ ^ 2 * ‖P‖ ^ 2 := by rw [hn, one_pow, one_mul]
    _ = ⟪n, P⟫ ^ 2 + ⟪perp n, P⟫ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq, plane_inner, plane_inner]
      simp [perp]; ring
    _ ≤ _ := by
      rw [add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)

private lemma triangle_support (a b P : Plane) :
    ⟪a, P⟫ + |⟪b, P⟫| ≤ (triangle a b).support P := by
  simp only [triangle, support_sup, PL.sup_apply, support_seg, inner_add_left, inner_sub_left]
  rw [abs_eq_max_neg, add_max]
  exact max_le_max (le_max_left ..) (le_max_left ..)

variable {Q : ℝ} {v : Plane}

/- The wall has large support on failure of the strict halfspace test. -/
lemma wall_support (hQ : 1 ≤ Q) (hv : v ≠ 0)
    {P : Plane} (hp : ⟪v, P⟫ ≤ 0) :
    Q * ‖P‖ ≤ (wall Q v).support P := by
  have q := zero_le_one.trans hQ
  have hn : ⟪NormedSpace.normalize v, P⟫ ≤ 0 := by
    rw [NormedSpace.normalize, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  apply (mul_le_mul_of_nonneg_left
    (norm_le_components P (NormedSpace.norm_normalize hv)) q).trans
  unfold wall
  apply le_trans _ (triangle_support ..)
  rw [mul_add, axial, transverse, real_inner_smul_left, inner_neg_left,
    ← abs_of_nonpos hn, real_inner_smul_left, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 3 * Q ^ 10)]
  gcongr
  · exact le_self_pow₀ hQ (by decide)
  · exact (le_self_pow₀ (n := 10) hQ (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

/- ## Width defect -/

/- At fixed momentum, let `x,y` be the evaluations of the two tips, `a` of
their midpoint. The two triangle supports and consequently the change in width
modularity are controlled using only these three numbers: the defect is at
most the second-difference expression `x₊ + y₊ - 2a₊`. -/
private lemma overlap_bound (u x y a : ℝ) (hu : 0 ≤ u) (e : x + y = a + a) :
    let h := max u (max (max x 0) (max y 0))
    let k := max u (max (max (-x) 0) (max (-y) 0))
    h + k + (max a 0 + max a 0) ≤ u + max h k + (max x 0 + max y 0) := by
  intro h k
  have aux (x y : ℝ) :
      max u (max (max x 0) (max y 0)) ≤ u + (max x 0 + max y 0) := by
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have : h ≤ u + (max x 0 + max y 0) := aux x y
    linarith [le_max_right h k]
  · rw [max_eq_left ha]
    have rel (z : ℝ) : max (-z) 0 = max z 0 - z := by
      rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
    have : k ≤ u + (max (-x) 0 + max (-y) 0) := aux (-x) (-y)
    rw [rel, rel] at this
    linarith [le_max_left h k]

private lemma defect_set (U : Cell) (a b : Plane) :
    let A := U ⊔ triangle a b
    let B := U ⊔ triangle (-a) (-b)
    A + B + (seg a + seg a) ≤
      U + (A ⊔ B) + (seg (a + b) + seg (a - b)) := by
  dsimp only
  rw [← support_le_support]
  intro P
  simp only [triangle, ← neg_add, ← neg_sub', support_add, support_sup,
    PL.add_apply, PL.sup_apply, support_seg, inner_neg_left]
  apply overlap_bound _ _ _ _ (U.support_nonneg_apply P)
  rw [inner_add_left, inner_sub_left]
  ring

/- The norm second difference at `a` with step `b`, bounded by a quadratic
using the parallelogram law. -/
private lemma defect_norm (a b : Plane) :
    (‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖)) * ‖a‖ ≤ ‖b‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a b,
    sq_nonneg (‖a + b‖ - ‖a‖), sq_nonneg (‖a - b‖ - ‖a‖)]

private lemma axial_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖axial Q v‖ = Q ^ 210 := by
  rw [axial, norm_smul, norm_neg, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]

private lemma transverse_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖transverse Q v‖ = 3 * Q ^ 10 := by
  rw [transverse, norm_smul, perp_norm, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]

/- Width defect bound for the two children at the cut. -/
lemma wall_defect (hQ : 0 < Q) (hv : v ≠ 0) (U : Cell) :
    let A := U ⊔ wall Q v
    let B := U ⊔ wall Q (-v)
    A.width + B.width - U.width - (A ⊔ B).width ≤ 9 / Q ^ 190 := by
  let a := axial Q v
  let b := transverse Q v
  rw [wall_neg]
  have h := width_mono (defect_set U a b)
  simp only [width_add, width_seg] at h
  calc
    _ ≤ ‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖) := by
      unfold wall
      linarith only [h]
    _ ≤ ‖b‖ ^ 2 / ‖a‖ :=
      (le_div_iff₀ (by rw [show ‖a‖ = _ from axial_norm Q hv]; positivity)).mpr
        (defect_norm ..)
    _ = _ := by
      rw [transverse_norm Q hv, axial_norm Q hv]
      field_simp
      ring

/- Cost scale of a single additional wall. -/
lemma wall_width (hQ : 1 ≤ Q) (hv : v ≠ 0) (U : Cell) :
    (U ⊔ wall Q v).width - U.width ≤ 8 * Q ^ 210 := by
  let a := axial Q v
  let b := transverse Q v
  apply (sub_le_iff_le_add'.mpr (U.width_sup_le _)).trans
  apply ((seg (a + b)).width_sup_le (seg (a - b))).trans
  rw [width_seg, width_seg]
  have h10 : Q ^ 10 ≤ Q ^ 210 := pow_le_pow_right₀ hQ (by decide)
  linarith [norm_add_le a b, norm_sub_le a b, axial_norm Q hv, transverse_norm Q hv]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Compose.lean -/
section

/- # Composition of binary splits along the fan

This is the recursive step of “A partition into angular sectors” in the
paper. Each leaf can pick a bin and the current value is already held on
all of that bin's required walls. Different leaves are even free to pick
the same bin; we add their values. -/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

private def loss (Q : ℝ) (d : ℕ) : ℝ := (2 ^ d - 1) / Q ^ 160
private def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1001 * log Q)

variable {n : ℕ} {Q : ℝ}

/- Choose logarithmic search depth and bound total loss and width increment. -/
private lemma depth (f : Fan n) (q : 10000 ≤ Q) (hn : n ≤ Q) :
    ∃ d, f.Search ∅ d ∧ loss Q d ≤ 1 / Q ∧
      growth Q d ≤ 10000 * log Q ^ 2 ∧ Q + growth Q d ≤ Q ^ 4 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ n + 2 by omega)
    (show (1 : ℕ) < 2 by decide)
  let d := k + 1 + 1
  refine ⟨d, f.search _ hi.le, ?_⟩
  have pow_bd : (2 : ℝ) ^ d ≤ Q ^ 2 := by
    have : (2 : ℝ) ^ k ≤ n + 2 := by exact_mod_cast lo
    rw [pow_succ, pow_succ]
    nlinarith
  constructor
  · unfold loss
    rw [div_le_div_iff₀ (by positivity) q0, one_mul]
    calc
      _ ≤ Q ^ 2 * Q := by gcongr; linarith
      _ = Q ^ 3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ q1 (by decide)
  have depth_bd : d ≤ 4 * log Q := by
    have l := log_le_log (by positivity) pow_bd
    rw [log_pow, log_pow] at l
    have : (d : ℝ) * (1 - (2 : ℝ)⁻¹) ≤ _ :=
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num))
        (by positivity)
    push_cast at l
    linarith
  have lp := log_nonneg q1
  have growth_bd : growth Q d ≤ 10000 * log Q ^ 2 := by
    calc
      _ ≤ 4 * log Q * (1001 * log Q) := by unfold growth; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨growth_bd, ?_⟩
  calc
    _ ≤ Q + 10000 * log Q ^ 2 := by gcongr
    _ ≤ Q ^ 3 + Q * Q ^ 2 := by
      have q3 : Q ≤ Q ^ 3 := le_self_pow₀ q1 (by decide)
      have := log_le_self q0.le
      gcongr
    _ = 2 * Q ^ 3 := by ring
    _ ≤ Q ^ 4 := by rw [pow_succ' Q 3]; gcongr; linarith

/- ## The recursive step -/

private def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)

private lemma place_insert (Q : ℝ) (U : Cell) (path : Finset Plane) (v : Plane) :
    place Q U (insert v path) = place Q U path ⊔ wall Q v := by
  rw [place, place, Finset.sup_insert, sup_assoc, sup_comm (wall Q v)]

variable {K : Type} [Field K]

private lemma recursive (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v)))
    (U : Cell) (f : Fan n) {path : Finset Plane} {d : ℕ} (tree : f.Search path d)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h)
    (cap : h + growth Q d ≤ Q ^ 4)
    (wx : ∀ e, WidthLE (x e) h)
    (hx : S.center.HoldsOn (place Q U path) x) :
    Can S (loss Q d) fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn (place Q U (f.sides i)) (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + growth Q d) := by
  have q0 : 0 < Q := by linarith
  have lp : 0 ≤ log Q := log_nonneg (by linarith)
  have gp (d : ℕ) : 0 ≤ growth Q d := by unfold growth; positivity
  induction tree generalizing S h with
  | @leaf path d i hi =>
    refine Can.pure (fun e j => if j = i then x e else 0) ?_ ?_
    · unfold loss
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    intro T g
    dsimp only [Function.comp_def]
    refine ⟨by simp, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simp only [↓reduceIte]
        exact (hx.pull g.map).subset
          (show place Q U (f.sides i) ≤ place Q U path from
            sup_le_sup le_rfl (Finset.sup_mono hi))
      · simp only [ite_eq_right eq]
        exact fun _ _ => View.holds_const ..
    · intro e j
      split
      · exact (wx _).mono (le_add_of_nonneg_right (gp _))
      · exact WidthLE.zero
  | @branch path d v hv _ _ plus minus =>
    -- Binary gate.
    have cur : h ≤ Q ^ 4 := (le_add_of_nonneg_right (gp _)).trans cap
    refine Can.bind (split v hv S _ x h0 cur wx hx) (loss Q d + loss Q d) ?_ ?_
    · exact le_of_eq (by unfold loss; rw [pow_succ]; ring)
    intro T a y hy
    have next0 : 0 ≤ h + 1000 * log Q := by positivity
    have step : h + 1000 * log Q + growth Q d + log 2 ≤ h + growth Q (d + 1) := by
      unfold growth
      push_cast
      linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ Q by linarith)]
    have nextcap : h + 1000 * log Q + growth Q d ≤ Q ^ 4 :=
      (le_add_of_nonneg_right (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (step.trans cap)
    -- Recurse on each child.
    obtain ⟨-, hh, hh', hw, hw'⟩ := hy T (.id T)
    have pair := (plus T (fun e => (y e).1) next0 nextcap hw (by
      rw [place_insert]; exact hh)).prod
      (minus T (fun e => (y e).2) next0 nextcap hw' (by
        rw [place_insert]; exact hh'))
    -- Add packets at no cost other than log width.
    refine pair.map (fun _ z i => z.1 i + z.2 i) ?_
    rintro N g z ⟨⟨sp, hp, wp⟩, ⟨sm, hm, wm⟩⟩
    refine ⟨?_, fun i => (hp i).map₂ (hm i) (· + ·), ?_⟩
    · intro e
      rw [Finset.sum_add_distrib, sp e, sm e]
      exact (hy N g).1 e
    · exact fun e i => ((wp e i).add_same (wm e i)).mono step

/- Composition and final estimates reduce to availability of the binary
splits. -/
theorem splitting_of_binary [NumberField K] (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v))) :
    Splitting K Q where
  split f hn := by
    refine ⟨fun i => (f.sides i).sup (wall Q), ?_, ?_⟩
    · intro i P h
      rw [mem_inside_iff] at h
      push Not at h
      obtain ⟨v, hv, hp⟩ := h
      exact (wall_support (by linarith : 1 ≤ Q) (f.side_ne_zero hv) hp).trans
        (Cell.support_mono (Finset.le_sup (f := wall Q) hv) P)
    · intro S U x h h0 hn' wx hx
      obtain ⟨d, tree, loss_bd, growth_bd, cap⟩ := depth f q hn
      refine ((recursive q split U f tree S x h0 (by linarith) wx (by
          simpa only [place, Finset.sup_empty, sup_bot_eq] using hx)).mono loss_bd).weaken ?_
      rintro T a y ⟨s, h, w⟩
      exact ⟨s, h, fun e i => (w e i).mono (by linarith)⟩
  gap := by
    intro S U x h h0 hn wx hx
    obtain ⟨v, hv, lo, hi⟩ := gap_tips Q
    refine (split v hv S U x h0 hn wx hx).weaken ?_
    rintro T g y ⟨s, ha, hb, w⟩
    exact ⟨s, ha.subset (sup_le_sup le_rfl lo), hb.subset (sup_le_sup le_rfl hi), w⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Binary.lean -/
section

/- # The binary split

As in the exact split lemma. Fix a lattice pad with efficient alphabets.
Against any context, copy the two pieces out to `A` and `B` (the old holding
cell augmented with a wall on each side).

* Lower bound via the two-share read in the pad group. One direction of the
  binary baseline formula suffices, from the diagonal.
* Upper bound by starting with a diagonal on `A` and revealing the second
  piece, which is already available on the old cell.

This gives a birth by the fresh criterion. All estimates are uniform in
the old cell and in the context. -/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)

/- ## The gadget -/

/- First piece: copy the fresh label itself.
Second piece: use the efficient alphabet. -/
private def gadget : View Plane (E × P.G) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => P.tag (x z.1 - P.rep z.2))

private lemma gadget_has (wx : ∀ e, WidthLE (x e) h)
    {b : Plane} (hb : b ∈ B.vertices) :
    (gadget P x A B).Has b (fun z => x z.1 - P.rep z.2) :=
  fun _ _ he => P.tag_inj (wx _) (wx _) (he.2 hb)

/- ## The lower bound -/

/- To see that gadget price dominates read price, map each read label to
a gadget label. The reduced second piece is forced by the first share. -/
private lemma read_le_gadget (V : View Plane E) (wx : ∀ e, WidthLE (x e) h) :
    V.read (fun e => P.red (x e)) ![A.vertices, B.vertices] ≤
      ((V.comap Prod.fst ⊔ gadget P x A B).comap (fun z => (z.base, z.part 0))).center := by
  have second (z : Shares (Fin 2) (fun e => P.red (x e))) :
      z.part 1 = P.red (x z.base - P.rep (z.part 0)) := by
    rw [map_sub, P.red_rep, eq_sub_iff_add_eq, add_comm]
    simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using z.sum_part
  intro a z z' he
  refine ⟨he.1.1, fun h => congrArg Shares.part (he.2 h), ?_⟩
  intro i ha
  fin_cases i
  · exact he.1.2.1 ha
  · change z.part 1 = z'.part 1
    rw [second, second]
    exact congrArg P.red (gadget_has P x A B wx ha he.1.2)

/- Diagonal labels inside the read giving the baseline. -/
private def zeroShares {G : Type} [AddCommGroup G] (g : G) :
    Shares (Fin 2) (fun _ : Unit => (0 : G)) where
  base := ()
  part := ![g, -g]
  sum_part := by simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two]

private lemma diagonal_le_read (G : Type) [AddCommGroup G] :
    View.copies (A ⊔ B).vertices (id : G → G) ≤
      ((⊥ : View Plane Unit).read (fun _ => (0 : G))
        ![A.vertices, B.vertices]).comap zeroShares := by
  classical
  intro a g g' he ha
  rcases Finset.mem_union.mp (A.vertices_sup_subset B ha) with h | h
  · exact he.2.2 0 h
  · exact neg_injective (show -g = -g' from he.2.2 1 h)

/- ## Numerics -/

/- Total width error times log alphabets, charging log alphabet slack
only on the width difference from the old cell. -/
set_option maxRecDepth 10000 in
private lemma combine (q : 10000 ≤ Q)
    (u a b j : ℝ) (hub : u ≤ b)
    (cost : b - u ≤ 8 * Q ^ 210)
    (defect : a + b - u - j ≤ 9 / Q ^ 190) :
    a * log (Nat.card P.G) + (b - u) * log (Nat.card P.H) ≤
      j * log (Nat.card P.G) + 1 / Q ^ 160 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  let g := log (Nat.card P.G)
  have g0 : 0 ≤ g := log_nonneg (by exact_mod_cast (Nat.card_pos (α := P.G)))
  rw [← sub_le_iff_le_add']
  calc
    _ = (a + b - u - j) * g + (b - u) * (log (Nat.card P.H) - g) := by dsimp [g]; ring
    _ ≤ (9 / Q ^ 190) * Q ^ 6 + (8 * Q ^ 210) * (1 / Q ^ 496) := by
      apply add_le_add (mul_le_mul defect P.log_G g0 (by positivity))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr P.log_H)
        (sub_nonneg.mpr hub)).trans
          (mul_le_mul_of_nonneg_right cost (by positivity))
    _ = 9 / Q ^ 184 + 8 / Q ^ 286 := by field_simp
    _ ≤ 9 / Q ^ 161 + 8 / Q ^ 161 := by gcongr <;> decide
    _ ≤ 1 / Q ^ 160 := by
      rw [← add_div]
      field_simp
      linarith

/- ## Price estimates -/

section Price

variable {F : Type} [Field F] [Finite E] [Nonempty E]
  (p : ColdPrice F) (V : View Plane E)

/- Lower bound by nominal price, via the read cost inequality. -/
private lemma lower (wx : ∀ e, WidthLE (x e) h) :
    (A ⊔ B).width * log (Nat.card P.G) ≤
      p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V := by
  let s := ![A.vertices, B.vertices]
  let r (e : E) := P.red (x e)
  calc
    _ = p.center (View.copies (A ⊔ B).vertices (id : P.G → P.G)) := by
      rw [p.center_copies_width, Cell.hull_vertices]
    _ ≤ p.baseline P.G s :=
      (p.center_mono (diagonal_le_read A B P.G)).trans (p.center_comap_le ..)
    _ ≤ p.center (V.read r s) - p.center V :=
      sub_nonneg.mp (p.maskCost_nonneg V r s)
    _ ≤ _ := by
      gcongr
      refine (p.center_mono (read_le_gadget P x A B V wx)).trans ?_
      rw [p.center_center]
      exact p.center_comap_le ..

/- The diagonal and reveal upper bound. -/
private lemma upper (U : Cell) (ha : U ≤ A) (hb : U ≤ B)
    (hx : V.center.HoldsOn U x) :
    p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V ≤
      A.width * log (Nat.card P.G) + (B.width - U.width) * log (Nat.card P.H) := by
  let W := V.prod (View.copies A.vertices (id : P.G → P.G))
  have hw : p.center W = p.center V + A.width * log (Nat.card P.G) := by
    rw [p.center_prod, p.center_copies_width, Cell.hull_vertices]
  have hg : W.center.HoldsOn A Prod.snd :=
    View.holdsOn_vertices_iff.mp (fun a ha =>
      View.Holds.actual fun _ _ hz => hz.1.2 ha)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × P.G) := P.tag (x z.1 - P.rep z.2)
  have hy : W.center.HoldsOn U y :=
    hx'.map₂ (hg.subset ha) (fun a g => P.tag (a - P.rep g))
  have reveal := p.center_reveal_width W y U B.vertices hy
  rw [Cell.hull_vertices, sup_eq_right.mpr hb, hw] at reveal
  rw [gadget, ← sup_assoc, sub_le_iff_le_add', ← add_assoc]
  exact reveal

end Price

/- ## Birth -/

/- Uniform availability of binary splits beyond a constant depending on
the number field. -/
theorem binary (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ v : Plane, v ≠ 0 →
      Binary K Q (wall Q v) (wall Q (-v)) := by
  obtain ⟨C, pads⟩ := pads_exist K
  refine ⟨max 10000 C, ?_⟩
  intro Q hQ v hv S U x h h0 h4 wx hx
  obtain ⟨q, hc⟩ := max_le_iff.mp hQ
  obtain ⟨P⟩ := pads Q hc h0 h4
  let A := U ⊔ wall Q v
  let B := U ⊔ wall Q (-v)
  let G := gadget P x A B
  have nominal : Nominal (.fresh S G) ((A ⊔ B).width * log (Nat.card P.G))
      (1 / Q ^ 160) := by
    apply Nominal.fresh
    intro T f F _ p
    -- Same gadget, now on top of the context T.
    constructor
    · exact lower P (x ∘ f) A B p T.view (fun _ => wx _)
    · apply (upper P (x ∘ f) A B p T.view U le_sup_left le_sup_left
        (hx.pull f.map)).trans
      have q1 : 1 ≤ Q := by linarith
      exact combine P q _ _ _ _ (Cell.width_mono le_sup_left)
        (wall_width q1 (neg_ne_zero.mpr hv) U)
        (wall_defect (zero_lt_one.trans_le q1) hv U)
  let a (z : S.E × P.G) := P.rep z.2
  let b (z : S.E × P.G) := x z.1 - P.rep z.2
  have ha : (S.fresh G).center.HoldsOn A a :=
    View.holdsOn_vertices_iff.mp fun _ ha =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 ha)
  have hb : (S.fresh G).center.HoldsOn B b :=
    View.holdsOn_vertices_iff.mp fun _ hb =>
      View.Holds.actual fun _ _ hz => gadget_has P x A B wx hb hz.1.2
  refine ⟨S.fresh G, .fresh S G, ⟨Hom.surjective_fresh S G, _, nominal⟩,
    (fun z => (a z, b z)), ?_⟩
  intro T f
  exact ⟨fun _ => add_sub_cancel _ _, ha.pull f.map, hb.pull f.map,
    fun _ => P.rep_width _, fun _ => P.sub_width (wx _) _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Theorem.lean -/
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

/- Integer splitting theorem. -/
theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Gain.lean -/
section

/- # Gain from the mixed increment

We obtain the truncated-cone integral bound of the manuscript (`t:mirrorgain`).
To compare this with the integral over the full cone, we bypass the exact integral
evaluation: bound the relevant tail by the angular measure in a vertical strip. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Flat.Cap MeasureTheory
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

variable {T : ℝ} {K₀ K₁ S : Finset Plane}

def cone := {P : Plane | 0 < P 0 ∧ P 0 < P 1}

def cut (T : ℝ) := cone ∩ {P | P 1 ≤ T * P 0}

def gain (P : Plane) := P 1 - P 0

lemma meas_cone : MeasurableSet cone := by
  rw [cone, Set.ofPred_and]
  exact MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
    (measurableSet_lt (by fun_prop) (by fun_prop))

lemma meas_cut (T : ℝ) : MeasurableSet (cut T) :=
  meas_cone.inter (measurableSet_le (by fun_prop) (by fun_prop))

lemma int_gain : Integrable gain angular :=
  Continuous.integrable_angular (by unfold gain; fun_prop)

/- Support difference at `reflY P` from adding `axisSite T`. -/
def inc (T : ℝ) (K : Finset Plane) (P : Plane) :=
  support (insert (axisSite T) K) (reflY P) - support K (reflY P)

/- The pointwise inequality. Here `s=P₀`, `r=P₁`, and `a` and `b` are the supports of
`K₀` and `K₁` at `reflY P`. On the retained arc (`0 < s < r ≤ T*s`), both
supports are at most zero; above the arc, the reflected reveal site already dominates
the added axis site, hence vanishing second increment. -/
lemma pointwise {s r a b : ℝ} (ha : 0 ≤ a)
    (hs : 0 < s → r ≤ T * s → b ≤ a)
    (hz : 0 < s → s < r → a ≤ 0) (hT : 1 ≤ T) :
    (if (0 < s ∧ s < r) ∧ r ≤ T * s then r - s else 0) ≤
      max ((T - 1) * s) b - b -
      (max ((T - 1) * s) (max (r - s) a) - max (r - s) a) := by
  rcases le_or_gt s 0 with hs' | hs'
  · have : (T - 1) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) hs'
    grind
  grind

lemma integrand (h : MirrorData T K₀ K₁ S) (P : Plane) :
    (cut T).indicator gain P ≤ inc T K₁ P - inc T (insert reflected K₀) P := by
  have ne₀ : K₀.Nonempty := ⟨0, h.origin⟩
  have ne₁ := ne₀.mono h.subset
  have hax : ⟪axisSite T, reflY P⟫ = (T - 1) * P 0 := by
    simp [axisSite, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have href : ⟪reflected, reflY P⟫ = gain P := by
    simp [reflected, PiLp.inner_apply, Fin.sum_univ_two, gain]; ring
  rw [inc, inc, ins ne₁, ins (Finset.insert_nonempty ..), ins ne₀, hax, href]
  simp only [Set.indicator, cut, Set.mem_inter_iff, cone, Set.mem_ofPred_eq, gain]
  apply pointwise _ _ _ h.one_le
  · simpa using le_support h.origin (reflY P)
  · intro hs hr
    rw [support, dite_eq_left ne₁]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h.same_support (reflY P) hs (by simpa [neg_mul]) x hx
    rw [real_inner_comm x, real_inner_comm y] at hxy
    exact hxy.trans (le_support hy _)
  · intro hs hr
    rw [support, dite_eq_left ne₀]
    apply Finset.sup'_le
    intro x hx
    rw [real_inner_comm]
    exact h.zero_cone (reflY P) hs (by simpa using hr.le) x hx

lemma increment (T : ℝ) {K : Finset Plane} (hne : K.Nonempty) :
    Flat.width (insert (axisSite T) K) - Flat.width K = (∫ P, inc T K P ∂angular) ∧
    Integrable (inc T K) angular := by
  have hw {A : Finset Plane} (h : A.Nonempty) :
      Flat.width A = ∫ P, support A (reflY P) ∂angular := by
    rw [width_eq_angular h,
      (measurePreserving_angular reflY).integral_comp
        reflY.toHomeomorph.measurableEmbedding (support A)]
    simp [support, h]
  have hi {A : Finset Plane} (h : A.Nonempty) :
      Integrable (fun P => support A (reflY P)) angular := by
    apply Continuous.integrable_angular
    simp only [support, dite_eq_left h]
    exact Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  rw [hw (Finset.insert_nonempty ..), hw hne]
  exact ⟨(integral_sub (hi (Finset.insert_nonempty ..)) (hi hne)).symm,
    (hi (Finset.insert_nonempty ..)).sub (hi hne)⟩

/- The truncated integral is bounded by the mixed increment. -/
theorem truncated_le_mixed (h : MirrorData T K₀ K₁ S) :
    (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
      ≤ mixed T K₀ K₁ := by
  change (∫ P in cut T, gain P ∂angular) ≤ _
  obtain ⟨w, i⟩ := increment T ⟨0, h.subset h.origin⟩
  obtain ⟨w', i'⟩ := increment T (Finset.insert_nonempty reflected K₀)
  rw [mixed, w, w', ← integral_sub i i', ← integral_indicator (meas_cut T)]
  exact integral_mono (int_gain.indicator (meas_cut _)) (i.sub i') (integrand h)

/- Compare the full and truncated integrals, via a vertical strip bound. -/
theorem full_le_truncated (hT : 0 < T) :
    (∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 4 / T ≤
      ∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular := by
  let e : Plane := !₂[1, 0]
  let strip := {P | |⟪e, P⟫| ≤ 1 / T}
  have me : MeasurableSet strip :=
    measurableSet_le (by fun_prop) measurable_const
  have mw : MeasurableSet (cone \ cut T) :=
    meas_cone.diff (meas_cut T)
  have hi := int_gain

  change (∫ P in cone, gain P ∂angular) - 4 / T ≤ ∫ P in cut T, gain P ∂angular
  rw [sub_le_comm, ← setIntegral_sdiff (meas_cut _) hi.integrableOn Set.inter_subset_left]
  calc
    _ ≤ ∫ _ in strip, (1 : ℝ) ∂angular := by
      rw [← integral_indicator mw, ← integral_indicator me]
      apply integral_mono_ae (hi.indicator mw) ((integrable_const _).indicator me)
      filter_upwards [ae_norm_angular] with P hnorm
      by_cases hm : P ∈ cone \ cut T
      · have hs : 0 < P 0 := hm.1.1
        have hex : T * P 0 < P 1 := lt_of_not_ge fun h => hm.2 ⟨hm.1, h⟩
        have hy : P 1 ≤ 1 := (le_abs_self _).trans (by
          simpa [hnorm] using PiLp.norm_apply_le P 1)
        have hm' : P ∈ strip := by
          have xe : ⟪e, P⟫ = P 0 := by simp [e, PiLp.inner_apply, Fin.sum_univ_two]
          change |⟪e, P⟫| ≤ 1 / T
          rw [xe, abs_of_pos hs, le_div_iff₀' hT]
          exact hex.le.trans hy
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        exact (sub_le_self _ hs.le).trans hy
      · rw [Set.indicator_of_notMem hm]
        simp only [Set.indicator]
        split <;> norm_num
    _ ≤ 4 / T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, div_eq_mul_one_div]
      exact angular_real_strip_le
        (by simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]) (by positivity)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Bound.lean -/
section

/- # The mirror bound, from unfolding and the twist theorem

The lower bound is obtained as in `t:mirrorgain` (without explicit evaluation).
For downstream use we prove `MirrorBound`. -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

variable [WidthLaw] [PriceHull] (hu : UnfoldPages)

section Double

variable {K : Type} [Field K] [Finite K] {T : ℝ} {K₀ K₁ S : Finset Plane}

def sites (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val revealSite S

omit [WidthLaw] [PriceHull] in
lemma not_number_field : ¬ NumberField K := fun _ => not_finite K

include hu in
/- The unfolding lower bound on the doubled diagonal (in bits). -/
lemma lower (h : MirrorData T K₀ K₁ S) (p : TensorPrice.Price K Plane) (hd : p.d = dist)
    {t : Obj K (Pages S) → ℝ} (ht : Twist.Laws p t) :
    (mixed T K₀ K₁ + Flat.width K₁) * bits K ≤ t (Raw.label K (sites K₁ S) K).obj := by
  classical
  obtain ⟨r, h₁, h₂, htip, hprice⟩ := hu not_number_field h.controls p hd ht _
    (Raw.label_ne K (sites K₁ S) K)
  apply le_trans _ hprice
  have hr : Set.range (sites K₁ S) =
      (insert (page2 S revealSite) (K₁.image (page1 S)) : Finset (Pages S)) := by
    ext
    simp [Set.mem_range, sites, Twist.double, Option.exists, eq_comm]
  rw [r.label, ← WidthLaw.eq_width r _ _ hr]
  exact mul_le_mul_of_nonneg_right (mixed_le h p hd r h₁ h₂ htip) (bits_nonneg _)

end Double

omit [WidthLaw] [PriceHull] in
lemma pos_log_q {q : ℕ} [Fact q.Prime] : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (Fact.out : q.Prime).one_lt)

variable (htwist : Twist.Statement)
include hu htwist

/- The limit exists and is bounded below by the truncated angular integral,
for the normalized mirror cost `Cₙ / (n log q)`. -/
lemma mirror_limit {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane} (h : MirrorData T K₀ K₁ S) :
    ∃ z,
      (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
        ≤ z ∧
      Tendsto (fun n =>
        (J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) -
         J.center (baseView q n S K₁)) / (n * Real.log q)) atTop (𝓝 z) := by
  have hk := h.subset h.origin
  have : Nonempty (↥K₁) := ⟨⟨0, hk⟩⟩
  have hb : revealSite ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [revealSite] at this
  let p := J.toTensorPrice not_number_field
  have hd : p.d = dist := J.toTensorPrice_d _
  obtain ⟨t, ht, lim⟩ := htwist h.controls p hd
  have bq : bits (ZMod q) = Real.log q / Real.log 2 := by
    rw [bits, Real.logb, Nat.card_zmod]
  have lq := pos_log_q (q := q)
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)

  refine ⟨t (Raw.label (ZMod q) (sites K₁ S) (ZMod q)).obj / bits (ZMod q) - Flat.width K₁,
    (truncated_le_mixed h).trans (le_sub_iff_add_le.mpr ?_), ?_⟩
  · exact (le_div_iff₀ (by rw [bq]; positivity)).mpr (lower hu h p hd ht)

  -- The limit formula for the twist gives exactly convergence of the revealed cost,
  -- after converting bits to nats and subtracting both independent diagonal prices.
  apply (((lim (Subtype.val : K₁ → Plane) _ hb (ZMod q)).div_const
    (bits (ZMod q))).sub_const (Flat.width K₁)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let y := rawAfter q n S K₁ revealSite
  have pr : p y.obj = J.real y.lay y.val / Real.log 2 :=
    J.toTensorPrice_apply _ y.lay y.val
  change ((p y.obj - _) / _) / _ - _ = _
  rw [pr, center_after J h.shared hk, center_base J h.shared hk,
    WidthLaw.plane p hd, bq, bits, Real.logb]
  field_simp
  ring

/- Mirror bound from unfolding and twist. -/
theorem mirrorBound_of : MirrorBound := by
  intro q _ J T K₀ K₁ S h
  obtain ⟨z, hz, ht⟩ := mirror_limit hu htwist J h
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one h.one_le
  have slack :=
    lt_of_lt_of_le (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5) hT) _)
      ((full_le_truncated hT).trans hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (le_mem_nhds slack)] with n hn hle
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos (by positivity) pos_log_q)).mp hle

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistMain.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

theorem statement [PriceCorrespondence] (copy : CopyLaw) (cap : Capacity.ControlledVectors) :
    Statement := by
  intro K _ _ S hS p hp
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  refine ⟨twistPrice p, ⟨twistPrice_laws p copy, ?_⟩, ?_⟩
  · exact wire_price copy cap hS p hp
  · intro A _ _ a b hb D _ _
    exact mirror_limit p copy a b hb D

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacityMain.lean -/
section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable [WidthLaw] [PriceHull]

lemma bound {K : Type} [Field K] {S : Finset Plane} (hS : Controls S)
    {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane} (hd : p.d = dist)
    (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K (Option Plane)) (hq : q.pull some = p)
    (hw : wid q (insert none (S.image some)) ≤ wid p S) :
    1 ≤ q.d none (some tip) := by
  classical
  obtain ⟨X, _, _, _, r, g, hrd, hg⟩ := PriceHull.hull q
  have isom : Isometry (g ∘ some) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    dsimp only [Function.comp_apply]
    rw [← hrd, ← OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hg, ← OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hq, hd]
  rw [← hg, OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hrd]
  apply separation hrd hS isom
  rw [← Finset.image_image, ← Finset.image_insert, WidthLaw.image, WidthLaw.image, hg]
  exact hw.trans (by rw [WidthLaw.image, hq])

/- Lower bound of ERH `t:capacity`. -/
theorem controlledVectors (add : AddPoint) : ControlledVectors := by
  intro K _ hn S hS p hd ε hε N
  by_contra contra
  obtain ⟨q, hq, hw, ht⟩ := add hn hS p hd (1 - ε)
    (fun x y hx _ a b res => not_lt.mp fun gap => contra (of_inconsistent hx res gap N))
  exact (sub_lt_self (1 : ℝ) hε).not_ge ((bound hS hd q hq hw).trans ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/FitUnfoldProof.lean -/
section

/- # Fitting for the two pages

Apply the fitting argument to unfold the two pages. See `UnfoldPages` for the statement.

We use twist price as the basis for both systems of bounds. Lower bounds will be generated
by the two page price prescriptions and the distance-2 value of the cross-page wire. -/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open Fit Bounds

/- The fitting step unfolding the two pages. -/
theorem unfold_pages : UnfoldPages := by
  intro K _ nf S hc p pd t ht u hu
  let W := (Raw.edge K (page1 S tip) (page2 S tip) (Fin 2)).obj
  have Wne : W ≠ 0 := Raw.edge_ne _ _ _ _
  let L := ((single Wne 2).join (priced p (page1 S))).join (priced p (page2 S))
  let U : Bounds K (Pages S) :=
    { rel := fun x r => x ≠ 0 ∧ t x ≤ r
      ne := fun h => h.1
      one := ⟨one_ne_zero, ht.one.le⟩
      mul := fun hx hy => ⟨mul_ne_zero hx.1 hy.1, (ht.mul_le ..).trans (add_le_add hx.2 hy.2)⟩ }
  have tightL {z r} : L z r → t z = r := by
    rintro ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨a, rfl, rfl⟩, ⟨x, hx, rfl, rfl⟩, rfl, rfl⟩,
      ⟨y, hy, rfl, rfl⟩, rfl, rfl⟩
    have na := pow_ne_zero a Wne
    rw [ht.mul_page2 (mul_ne_zero na (by simpa using hx)) hy, ht.mul_page1 na hx]
    unfold W
    rw [Raw.edge_pow, ht.wire]
    simp [bits_fun, bits_two, mul_comm (2 : ℝ)]
  have up {z r} (hz : L z r) : U z r := ⟨L.ne hz, (tightL hz).le⟩
  have consistent : Consistent L U :=
    fun _ _ _ _ hx hy h => ((tightL hx).symm.le.trans (ht.res h)).trans hy.2
  have page₁ {x} (hx : x ≠ 0) : L (Obj.map (page1 S) x) (p x) := left (right (has_priced hx))
  have page₂ {x} (hx : x ≠ 0) : L (Obj.map (page2 S) x) (p x) := right (has_priced hx)
  -- Shared control wire as an anchor
  obtain ⟨a, ha, b, hb, hab⟩ := hc.nontrivial
  let C := (Raw.edge K a b (Fin 2)).obj
  let A := Obj.map (page1 S) C
  have anchor : L A (p C) := page₁ (Raw.edge_ne _ _ _ _)
  have pos : 0 < p C := by
    change 0 < p.d _ _
    rw [pd]
    exact dist_pos.mpr hab
  let P : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page1 S, page₁, (fun hx => up (page₁ hx)), C, rfl, rfl⟩
  have eq : Obj.map (page2 S) C = A := by
    unfold A C
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, page_eq ha, page_eq hb]
  let P' : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page2 S, page₂, (fun hx => up (page₂ hx)), C, eq, rfl⟩
  have target : U u (t u) := ⟨hu, le_rfl⟩
  have shared := page_eq hc.origin
  obtain ⟨q, _, qu, pages, tight⟩ := fit_prices nf L U consistent anchor pos target
    (page1 S 0) (by
      rintro (x | ⟨x, hx⟩)
      · exact Or.inr ⟨P, ⟨x, rfl⟩, 0, rfl⟩
      · exact Or.inr ⟨P', ⟨x, page2_of_notMem hx⟩, 0, shared.symm⟩)
  have q₁ : q.pull (page1 S) = p := pages P
  have q₂ : q.pull (page2 S) = p := pages P'
  refine ⟨q, q₁, q₂, ?_, qu⟩
  -- Sharpness for routing the cross-page wire through the origin
  let E := (Raw.edge K tip 0 (Fin 2)).obj
  let F := (Raw.edge K 0 tip (Fin 2)).obj
  have sum : p E + p F = 2 := by
    change p.d _ _ + p.d _ _ = _
    rw [pd]
    norm_num
  have e : L (Obj.map (page1 S) E) (p E) := page₁ (Raw.edge_ne _ _ _ _)
  have f : L (Obj.map (page2 S) F) (p F) := page₂ (Raw.edge_ne _ _ _ _)
  have route := up (L.mul e f)
  rw [sum] at route
  have lo : L W 2 := left (left has_single)
  have res : ((Obj.map (page1 S) E) * Obj.map (page2 S) F).Res W := by
    unfold E F
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, shared]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join ..
  change q W = 2
  rw [← tight lo route res, q.mul (L.ne e) (L.ne f), ← Price.pull_apply, ← Price.pull_apply,
    q₁, q₂, sum]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/FitAddProof.lean -/
section

/- # Adding a point: fitting

Apply the fitting argument to add a new point. See `AddPoint` for the statement. -/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open Fit Bounds

/- The fitting step to add a new point. -/
theorem add_point : AddPoint := by
  intro K _ nf S _ p pd M h
  let plus := Option.map (Subtype.val : S → Plane)
  let D := (Raw.label K plus (Fin 2)).obj
  have Dne : D ≠ 0 := Raw.label_ne _ _ _
  let T := (Raw.edge K none (some tip) (Fin 2)).obj
  have Tne : T ≠ 0 := Raw.edge_ne _ _ _ _
  let L := priced p some
  let U := (L.join (single Dne (wid p S))).join (single Tne M)
  have hc : Consistent L U := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨y, hy, rfl, rfl⟩, ⟨a, rfl, rfl⟩, rfl, rfl⟩,
      ⟨b, rfl, rfl⟩, rfl, rfl⟩
    exact h x y hx hy a b
  -- Anchor positive; one page with exact bounds. Target pays for
  -- the one edge of the star not on the page.
  let A := (Raw.edge K 0 tip (Fin 2)).obj
  have a : L (Obj.map some A) (p A) := has_priced (Raw.edge_ne _ _ _ _)
  have pos : 0 < p A := by
    change 0 < p.d _ _
    rw [pd]
    simp
  let page : Page L U (Obj.map some A) (p A) :=
    { space := Plane
      nonempty := inferInstance
      price := p
      site := some
      lower := has_priced
      upper := fun hx => left (left (has_priced hx))
      anchored := ⟨A, rfl, rfl⟩ }
  have tu : U T M := right has_single
  obtain ⟨q, _, ht, pull, tight⟩ := fit_prices nf L U hc a pos tu (some tip) (by
    rintro (_ | x)
    · exact Or.inl rfl
    · exact Or.inr ⟨page, ⟨x, rfl⟩, tip, rfl⟩)
  have eq : q.pull some = p := pull page
  refine ⟨q, eq, ?_, ht⟩
  -- We also get matching widths by sharpness.
  let old := (Raw.label K (Subtype.val : S → Plane) (Fin 2)).obj
  have lo : L (Obj.map some old) (wid p S) := has_priced (Raw.label_ne _ _ _)
  have up : U D (wid p S) := left (right has_single)
  have res : D.Res (Obj.map some old) := by
    unfold old
    rw [← Raw.map_obj, Raw.map_label]
    exact Raw.label_drop _ (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)
  calc
    _ ≤ q.width plus := q.width_mono (by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ⟨none, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
        exact ⟨some ⟨y, hy⟩, rfl⟩)
    _ = (q.pull some) old := tight lo up res
    _ = _ := by rw [eq]; rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/MeanWidth.lean -/
section

-- For widths of finite sets and their submodularity (`Rates.wid`):

/- # Widths: discharging `WidthLaw` via TensorRate

Uses the same pair and triple calculation as `TensorRate.Rates.wid_laws`
(`TensorRate.FlatLaw`), here globally. -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

private def rates [PriceCorrespondence] {K X : Type} [Field K] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) : Rates K X :=
  ⟨_, PriceCorrespondence.rates p⟩

private lemma eq_width [PriceCorrespondence] {K X I : Type} [Field K] [Finite I] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X)
    (A : Finset X) (f : I → X) (hf : Set.range f = A) :
    wid p A = p.width f :=
  (rates p).wid_eq id f hf

/- Our width API follows from TensorRate. -/
theorem widLaw_of_rates [PriceCorrespondence] [Placements] [LabelCopyBound]
    (tri : TriangleWidthLaw) (fl : FlatLaw) : WidthLaw where
  eq_width := eq_width
  mono p := (rates p).wid_mono id
  submod := by
    intro K X _ dec
    cases Subsingleton.elim (show DecidableEq X from fun _ _ => Classical.propDecidable _) dec
    intro p A B h
    exact (rates p).wid_submodular id h
  pair p x y := by
    rw [eq_width p _ (cond · x y) (by ext; simp [or_comm, eq_comm])]
    exact (Placements.rules (rates p)).width_pair _ _
  triple p x y z := by
    rw [eq_width p _ ![x,y,z] (by ext; simp [eq_comm]; tauto),
      le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact tri (rates p) ![x,y,z]
  flat p C hC f hf A hA := by
    let g (x : A) : C := ⟨x, hA x.property⟩
    have hw := fl (rates p) C hC (fun x => f x) (fun x y => hf x x.property y y.property) g
    have : Finset.univ.image (fun x => (g x).val) = A := by simp [g]
    rw [this] at hw
    rw [eq_width p _ (f ∘ (Subtype.val : A → Plane)) (by simp [Set.range_comp])]
    exact hw

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Main.lean -/
section

/- # The mirror bound

Unconditional synthesis. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

theorem mirrorBound : MirrorBound := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice
  have := widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat
  exact @mirrorBound_of _ _ unfold_pages
    (Twist.statement SpectralPrice.copy (Capacity.controlledVectors add_point))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Forced.lean -/
section

/- # Forced bounds

Depth semantics on genuine signals. This is what we'll use for cost.

Before building the full depth algebra, we also show that any finitely
many forced bounds can be split, starting in any sufficiently precise world.
The algebra-valued semantics will use indeterminates for all possible
such splits. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {q : ℕ} {E I J : Type}

/- World based on (the centered) `T` and equipped with reach for
all requests in `X`, to within `ε`. -/
structure Based (T : View Plane E) (X : Batch q E)
    (W : Bose (ZMod q) E I) (ε : ℝ) : Prop where
  label : T.center ≤ W.label.center
  reach : ∀ z ∈ X, Reach W (Signal.C z.1) z.2 ε

/- The bound `f` is forced on the signal `x`: whenever all the probes
are realized to a sufficiently good precision, we can pass to a future
extension reaching `f` to a given precision. -/
def Forced (T : View Plane E) (X : Batch q E) (x : E → ZMod q) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0,
    ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ Reach V (Signal.C x) f δ

variable {T : View Plane E} {X : Batch q E} {ε δ : ℝ}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {x : E → ZMod q}

theorem Based.relax (h : Based T X W ε) (hle : ε ≤ δ) : Based T X W δ :=
  ⟨h.label, fun z hz ↦ (h.reach z hz).relax hle⟩

theorem Based.future (h : Based T X W ε) {e : I → J} (he : Future W V e) :
    Based T X V ε := by
  refine ⟨h.label.trans he.embeds.label, fun z hz ↦ ?_⟩
  simpa only [Signal.rename_C] using (h.reach z hz).rename he.embeds

theorem Forced.mono {f : Plane → ℝ} (h : Forced T X x f)
    {Y} (hXY : X ⊆ Y) : Forced T Y x f := by
  intro δ hδ
  obtain ⟨ε, hε, hf⟩ := h δ hδ
  exact ⟨ε, hε, fun W hW ↦ hf W ⟨hW.label, fun z hz ↦ hW.reach z (hXY hz)⟩⟩

theorem Forced.request {f : PL} (h : (x, f) ∈ X) : Forced T X x f :=
  fun δ hδ ↦ ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, hW.reach _ h⟩⟩

theorem Forced.holds [Finite E] {s : Plane} (h : T.center.Holds s x) :
    Forced T X x (fun P ↦ ⟪s, P⟫) := by
  intro δ hδ
  refine ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, ?_⟩⟩
  refine .genuine (.tap (.holds (h.mono hW.label))) hδ.le ?_
  simpa using hδ.le

theorem Forced.bottom [Finite E] (T : View Plane E) (X : Batch q E) (x : E → ZMod q) :
    Forced T X x 0 := by
  change Forced T X x (fun _ ↦ 0)
  simpa using (holds (X := X) (T.holds_zero x))

/- A task of splitting a genuine signal on the strength of a
forced bound, with additional penalties `left`, `right`. -/
structure Slot (T : View Plane E) (X : Batch q E) where
  x : E → ZMod q
  f : Plane → ℝ
  forced : Forced T X x f
  left : PL
  right : PL
  disj : ∀ P, min (left P) (right P) ≤ 0

/- A slot filled: `y` is a valid left half of a split of `s.x`. -/
def Slot.Filled (s : Slot T X) (W : Bose (ZMod q) E I)
    (y : Signal (ZMod q) E I) (ε : ℝ) : Prop :=
  Reach W y (fun P ↦ s.f P + s.left P) ε ∧
    Reach W (Signal.C s.x - y) (fun P ↦ s.f P + s.right P) ε

variable {s : Slot T X} {y : Signal (ZMod q) E I}

theorem Slot.Filled.relax (h : s.Filled W y ε) (hle : ε ≤ δ) : s.Filled W y δ :=
  ⟨h.1.relax hle, h.2.relax hle⟩

theorem Slot.Filled.rename (h : s.Filled W y ε) {e : I → J} (he : Future W V e) :
    s.Filled V (Signal.rename e y) ε := by
  refine ⟨h.1.rename he.embeds, ?_⟩
  simpa only [map_sub, Signal.rename_C] using h.2.rename he.embeds

/- Realize any finite set of requested splits. -/
theorem fill_many (σ : Finset (Slot T X)) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ ∀ s ∈ σ, ∃ y, s.Filled V y δ := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    exact ⟨δ, hδ, fun W _ ↦ ⟨_, W, _, .refl _, by simp⟩⟩
  | @insert s σ _ ih =>
    obtain ⟨ε, hε, hf⟩ := s.forced (δ / 2) (half_pos hδ)
    obtain ⟨η, hη, hall⟩ := ih
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    -- Realize the forced bound first, then split.
    obtain ⟨J, V, e, he, hr⟩ := hf W (hW.relax (min_le_left ..))
    obtain ⟨K, U, d, hd, y, h₁, h₂⟩ := hr.split (half_lt_self hδ) s.left s.right s.disj
    rw [Signal.rename_C] at h₂
    have hy : s.Filled U y δ := ⟨h₁, h₂⟩
    -- Continue from this world to realize the rest.
    obtain ⟨L, Z, g, hg, hσ⟩ := hall U ((hW.future (he.trans hd)).relax (min_le_right ..))
    refine ⟨_, Z, _, (he.trans hd).trans hg, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨⟨_, hy.rename hg⟩, hσ⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Model.lean -/
section

/- # A model for probe depth

The main lemma `exists_depth` constructs a depth algebra for forced
bounds, i.e., whose depth claims on genuine signals are exactly
`Forced`.

We need an algebra containing all necessary splits. To do this we
take all split requests `Slot` as indeterminates at once. We force as
before but now with annotated worlds providing a substitution for
these indeterminates. To force a depth claim, for each desired output
precision we can select some finite set of splits and assume that the
substitution correctly implements these splits to some input precision.
This is conservative by the filling lemma. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {E I J : Type} {T : View Plane E} {X : Batch q E}

namespace Model

abbrev Poly (T : View Plane E) (X : Batch q E) :=
  MvPolynomial (Slot T X) (E → ZMod q)

abbrev Eval (T : View Plane E) (X : Batch q E) (I : Type) :=
  Poly T X →ₐ[ZMod q] Signal (ZMod q) E I

/- ## Worlds with evaluation -/

/- World and evaluation are valid with respect to some finite
constraints, up to ε. -/
structure Valid (W : Bose (ZMod q) E I) (φ : Eval T X I)
    (σ : Finset (Slot T X)) (ε : ℝ) : Prop where
  based : Based T X W ε
  constant (x) : φ (MvPolynomial.C x) = Signal.C x
  fill (s) : s ∈ σ → s.Filled W (φ (MvPolynomial.X s)) ε

variable {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {φ : Eval T X I} {σ τ : Finset (Slot T X)} {ε δ : ℝ}

theorem Valid.relax (h : Valid W φ σ ε) (hσ : τ ⊆ σ) (hle : ε ≤ δ) :
    Valid W φ τ δ :=
  ⟨h.based.relax hle, h.constant, fun s hs ↦ (h.fill s (hσ hs)).relax hle⟩

theorem Valid.future (h : Valid W φ σ ε) {e : I → J} (he : Future W V e) :
    Valid V ((Signal.rename e).comp φ) σ ε := by
  refine ⟨h.based.future he, fun x ↦ ?_, fun s hs ↦ (h.fill s hs).rename he⟩
  rw [AlgHom.comp_apply, h.constant, Signal.rename_C]

theorem valid_of_filled (h : Based T X W ε) (hσ : ∀ s ∈ σ, ∃ y, s.Filled W y ε) :
    ∃ φ, Valid W φ σ ε := by
  choose! z hz using hσ
  refine ⟨MvPolynomial.aevalTower Signal.C z, h, MvPolynomial.aevalTower_C _ _,
    fun s hs ↦ ?_⟩
  rw [MvPolynomial.aevalTower_X]
  exact hz s hs

/- ## Forcing -/

abbrev Claim (T : View Plane E) (X : Batch q E) :=
  {I : Type} → Bose (ZMod q) E I → Eval T X I → Prop

/- A claim can always be realized in some future provided enough
constraints and accuracy. -/
def Can (P : Claim T X) : Prop :=
  ∃ σ, ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I) (φ : Eval T X I),
    Valid W φ σ ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ P V ((Signal.rename e).comp φ)

variable {P Q : Claim T X}

theorem comp_comp {K : Type} (φ : Eval T X I) (e : I → J) (d : J → K) :
    (Signal.rename (d ∘ e)).comp φ = (Signal.rename d).comp ((Signal.rename e).comp φ) :=
  AlgHom.ext fun _ ↦ (Signal.rename_rename ..).symm

theorem Can.now (σ : Finset (Slot T X)) (hε : 0 < ε)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), Valid W φ σ ε → P W φ) :
    Can P :=
  ⟨σ, ε, hε, fun W _ hv ↦ ⟨_, W, id, .refl W, h W _ (hv.future (.refl W))⟩⟩

theorem Can.imp (hp : Can P)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), P W φ → Q W φ) :
    Can Q := by
  obtain ⟨σ, ε, hε, hp⟩ := hp
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, hP⟩ := hp W φ hv
  exact ⟨J, V, e, he, h V _ hP⟩

variable {p r : Poly T X} {f g k : Plane → ℝ}

/- Starred forcing on the full polynomial algebra. -/
def Deep (p : Poly T X) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, Can (fun W φ ↦ Reach W (φ p) f δ)

/- Realize two depth claims simultaneously. We can first realize one,
then realize the other starting from the world we found for the first:
the validity and reach conditions persist. -/
theorem Deep.both (hp : Deep p f) (hr : Deep r g) (hδ : 0 < δ) :
    Can (fun W φ ↦ Reach W (φ p) f δ ∧ Reach W (φ r) g δ) := by
  classical
  obtain ⟨σ, ε, hε, hp⟩ := hp δ hδ
  obtain ⟨τ, η, hη, hr⟩ := hr δ hδ
  refine ⟨σ ∪ τ, min ε η, lt_min hε hη, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁⟩ := hp W φ
    (hv.relax Finset.subset_union_left (min_le_left ..))
  obtain ⟨K, U, d, hd, h₂⟩ := hr V _
    ((hv.future he).relax Finset.subset_union_right (min_le_right ..))
  refine ⟨K, U, _, he.trans hd, ?_⟩
  rw [comp_comp]
  exact ⟨h₁.rename hd.embeds, h₂⟩

/- Conservativity. For a genuine signal, starred forcing is exactly
ordinary forcing, because we can realize any required finite set
of slot constraints in advance. -/
theorem deep_C_iff {x : E → ZMod q} :
    Deep (T := T) (X := X) (MvPolynomial.C x) f ↔ Forced T X x f := by
  constructor
  · intro h δ hδ
    obtain ⟨σ, ε, hε, hc⟩ := h δ hδ
    obtain ⟨η, hη, hfill⟩ := fill_many σ hε
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    obtain ⟨J, V, e, he, hσ⟩ := hfill W (hW.relax (min_le_right ..))
    obtain ⟨φ, hv⟩ := valid_of_filled ((hW.future he).relax (min_le_left ..)) hσ
    obtain ⟨K, U, d, hd, hr⟩ := hc V φ hv
    rw [(hv.future hd).constant] at hr
    exact ⟨K, U, _, he.trans hd, hr⟩
  · intro h δ hδ
    obtain ⟨ε, hε, hx⟩ := h δ hδ
    refine ⟨∅, ε, hε, ?_⟩
    intro I W φ hv
    obtain ⟨J, V, e, he, hr⟩ := hx W hv.based
    refine ⟨J, V, e, he, ?_⟩
    dsimp only
    rwa [(hv.future he).constant]

/- ## Depth rules -/

theorem Deep.zero : Deep (0 : Poly T X) f := by
  intro δ hδ
  refine Can.now ∅ hδ fun W φ _ ↦ ?_
  rw [map_zero]
  exact Reach.zero

theorem Deep.lower (hp : Deep p f) (h : ∀ P, g P ≤ max (f P) 0) : Deep p g :=
  fun δ hδ ↦ (hp δ hδ).imp fun _ _ h₁ ↦ h₁.lower h

theorem Deep.mono (hp : Deep p f) (h : ∀ P, g P ≤ f P) : Deep p g :=
  hp.lower fun P ↦ le_max_of_le_left (h P)

theorem Deep.sup (hf : Deep p f) (hg : Deep p g) : Deep p (f ⊔ g) :=
  fun _ hδ ↦ (hf.both hg hδ).imp fun _ _ h ↦ h.1.sup h.2

theorem Deep.smul (hp : Deep p f) (c : ZMod q) : Deep (c • p) f := by
  intro δ hδ
  refine (hp δ hδ).imp fun W φ h ↦ ?_
  rw [map_smul]
  exact h.smul c

theorem Deep.add_same (hp : Deep p f) (hr : Deep r f) : Deep (p + r) f := by
  intro δ hδ
  refine (hp.both hr hδ).imp fun W φ h ↦ ?_
  rw [map_add]
  exact h.1.add_same h.2

theorem Deep.add (hp : Deep p f) (hr : Deep r g) : Deep (p + r) (f ⊓ g) :=
  (hp.mono (fun _ ↦ inf_le_left)).add_same (hr.mono (fun _ ↦ inf_le_right))

theorem Deep.frob [Fact q.Prime] (hp : Deep p f) (j : ℕ) :
    Deep (p ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 < (q : ℝ) ^ j := by positivity
  intro δ hδ
  refine (hp _ (div_pos hδ h)).imp fun W φ hr ↦ ?_
  rw [map_pow]
  simpa only [mul_div_cancel₀ _ h.ne'] using hr.frob q j

theorem Deep.mul (hp : Deep p f) (hr : Deep r g)
    (h : ∀ P Q, k (P + Q) ≤ f P + g Q) : Deep (p * r) k := by
  intro δ hδ
  obtain ⟨η, hη, hηδ⟩ := exists_between (half_pos hδ)
  obtain ⟨σ, ε, hε, hc⟩ := hp.both hr hη
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁, h₂⟩ := hc W φ hv
  obtain ⟨K, U, d, hd, h₃⟩ := h₁.mul h₂ hηδ h
  refine ⟨K, U, _, he.trans hd, ?_⟩
  dsimp only
  rw [comp_comp, AlgHom.comp_apply, map_mul ((Signal.rename e).comp φ)]
  exact h₃

/- Each indeterminate and complementary split half have the desired
bounds: require this slot for forcing. -/
theorem deep_X (s : Slot T X) :
    Deep (MvPolynomial.X s) (fun P ↦ s.f P + s.left P) ∧
    Deep (MvPolynomial.C s.x - MvPolynomial.X s) (fun P ↦ s.f P + s.right P) := by
  constructor
  · exact fun _ hδ ↦ Can.now {s} hδ fun _ _ hv ↦ (hv.fill _ (by simp)).1
  · intro δ hδ
    refine Can.now {s} hδ fun W φ hv ↦ ?_
    rw [map_sub, hv.constant]
    exact (hv.fill _ (by simp)).2

theorem Deep.split {x : E → ZMod q} (h : Deep (T := T) (X := X) (MvPolynomial.C x) f)
    (l r : PL) (hd : ∀ P, min (l P) (r P) ≤ 0) :
    ∃ y : Poly T X, Deep y (fun P ↦ f P + l P) ∧
      Deep (MvPolynomial.C x - y) (fun P ↦ f P + r P) :=
  ⟨_, deep_X ⟨x, f, deep_C_iff.mp h, l, r, hd⟩⟩

theorem Deep.bottom [Finite E] (p : Poly T X) : Deep p 0 := by
  induction p using MvPolynomial.induction_on with
  | C x => exact deep_C_iff.mpr (Forced.bottom T X x)
  | add _ _ hp hr => exact hp.add_same hr
  | mul_X p s hp =>
    have hs : Deep (MvPolynomial.X s) 0 :=
      (deep_X s).1.lower fun _ ↦ le_max_right ..
    exact hp.mul hs (by simp)

end Model

open Model

/- A depth algebra realizing exactly forced bounds on genuine signals. -/
theorem exists_depth [Fact q.Prime] [Finite E] [Nonempty E]
    (T : View Plane E) (X : Batch q E) :
    ∃ D : Depth q E, ∀ x f, D.Has (D.ι x) f ↔ Forced T X x f :=
  ⟨{ A := Poly T X
     ι := IsScalarTower.toAlgHom _ _ _
     Has := Deep
     zero _ := Deep.zero
     bottom := Deep.bottom
     mono := Deep.mono
     sup := Deep.sup
     add := Deep.add
     smul := Deep.smul
     mul := Deep.mul
     pow := Deep.frob
     split := Deep.split }, fun _ _ ↦ deep_C_iff⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Increment.lean -/
section

/- # Cost increment for one probe

Consider any implementation `M` after adding a probe. On a world
realizing the old probes to sufficient precision, we can pass to a
future already reaching (some forced bound on) the signal of the new
probe. So adding `M` there costs at most the integral of the deficit
between that bound and the probe. The margin of `M` takes care of all
precision errors.

Hence the rate for `M` is bounded by that integral plus the rate for
some implementation of (just) the old probes. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

variable {q : ℕ} {E : Type}

/- Any finite batch has arbitrarily good implementations. -/
private theorem exists_based {X : Batch q E} (hX : X.Finite)
    (T : View Plane E) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ y : α → E → ZMod q,
      Implements X m y ∧ Based T X (T.maskBose m y) ε := by
  have : Finite X := hX
  choose m lo hi using fun i : X ↦ exists_mask i.1.2 hε
  let y := fun i : X ↦ i.1.1
  refine ⟨_, inferInstance, m, y, fun i ↦ ⟨_, i.2, hi i⟩, le_rfl, fun z hz ↦
    Reach.genuine (T.read_maskBose m y ⟨z, hz⟩) hε.le ?_⟩
  exact fun P ↦ sub_le_iff_le_add.mp (lo ⟨z, hz⟩ P)

variable [Fact q.Prime] [Finite E] [Mask.Law]
variable {T : View Plane E} {X : Batch q E} {x : E → ZMod q} {f : PL} {g : Plane → ℝ}

/- Estimate within a world reaching the old probes, as well as depth
`g` for the signal of the new probe, to within less than the margin
`δ` of this mask implementation. -/
private theorem normPress_bound (J : ColdPrice (ZMod q)) {t : ℝ} (ht : 0 < t)
    {I α : Type} [Finite I] [Finite α]
    {V : Bose (ZMod q) E I} {m : α → Mask} {y : α → E → ZMod q}
    {δ ε : ℝ} (h : ε < δ)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hV : Based T X V ε)
    (hx : Reach V (Signal.C x) g ε)
    (hm : ∀ i, ∃ v : PL, (y i, v) ∈ insert (x, f) X ∧ ∀ P, (m i).profile P ≤ v P - δ) :
    V.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤
      V.press J.pricing t + (↑(∫ P, max (f P - g P) 0 ∂radial) : EReal) := by
  let b (P : Plane) := max (f P - g P) 0
  have hb : Integrable b radial := hf.integrable_deficit hg hg0
  have hb0 (P) : 0 ≤ b P := le_max_right ..
  have hb' : Integrable b (bose t) := hb.mono_measure (bose_le_radial t)
  have hi : ∑ _ : Unit, ∫ P, b P ∂bose t ≤ ∫ P, b P ∂radial := by
    simpa using integral_mono_measure (bose_le_radial t) (.of_forall hb0) hb
  apply le_trans _ (add_le_add_right (EReal.coe_le_coe hi) _)
  -- Charge all masks for free or against the same signal `x` and
  -- same budget `b`, to avoid paying separately for repeated probes.
  refine V.normPress_le_base_budget J.pricing ht _ m _ (fun _ : Unit ↦ Signal.C x)
    (fun _ ↦ hb') (fun _ ↦ hb0) ?_
  intro i
  obtain ⟨v, hv, hlow⟩ := hm i
  rcases Set.mem_insert_iff.mp hv with heq | hvX
  · obtain ⟨hy, hvf⟩ := Prod.mk.inj heq
    subst f
    obtain ⟨u, hr, hu⟩ := hx.read v
    have hpay (P) : (m i).profile P < u P + b P := by
      have hbP : v P - b P ≤ min (g P) (v P) :=
        le_min (sub_le_comm.mpr (le_max_left ..)) (sub_le_self _ (hb0 P))
      linarith only [hbP, hlow P, hu P, h]
    rw [hy]
    refine ⟨u, hr, ?_, Or.inr ⟨(), rfl, fun P ↦ (hpay P).le⟩⟩
    simpa [b, hf.zero, hg0] using hpay 0
  · obtain ⟨u, hr, hu⟩ := (hV.reach _ hvX).read v
    change ∀ P, min (v P) (v P) ≤ _ at hu
    simp only [min_self] at hu
    have hfree (P) : (m i).profile P < u P := by linarith only [hu P, hlow P, h]
    exact ⟨u, hr, hfree 0, .inl fun P ↦ (hfree P).le⟩

/- Upper bounds on rates propagate upon inserting a probe. -/
theorem insert_bound [Nonempty E] {J : ColdPrice (ZMod q)} (hX : Good X)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hx : Forced T X x g)
    {c : ℝ} (hc : c ∈ upperBounds (rates J T X)) :
    c + ∫ P, max (f P - g P) 0 ∂radial ∈ upperBounds (rates J T (insert (x, f) X)) := by
  let d := ∫ P, max (f P - g P) 0 ∂radial
  rintro _ ⟨t, ht, α, _, m, y, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  obtain ⟨ε, hε, hforce⟩ := hx _ (half_pos hδ)
  -- Realize old probes at sufficient precision.
  obtain ⟨β, _, n, z, hn, hW⟩ := exists_based hX.finite T (lt_min hε (half_pos hδ))
  let W := T.maskBose n z
  obtain ⟨I, V, e, he, hr⟩ := hforce W (hW.relax (min_le_left ..))
  have hV := (hW.future he).relax (min_le_right ..)
  have : Finite I := he.finite
  -- Estimate in V, hence in W (free extension).
  have hw : W.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤ W.press J.pricing t + ↑d := by
    rw [← zero_add (d : EReal), ← EReal.coe_zero]
    apply he.normPress_le ht
    simp only [Signal.rename_C]
    exact normPress_bound J ht (half_lt_self hδ) hf hg hg0 hV hr hmargin
  -- Canceling dummy terms gives the price bound.
  have hp : J.pricing.maskPrice t T m y ≤ J.pricing.maskPrice t T n z + d := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,
      Pricing.coe_maskPrice _ ht T (hm.neg (hX.insert _ hf)),
      Pricing.coe_maskPrice _ ht T (hn.neg hX)]
    apply Bose.normPress_compare _ _ ht
    simpa only [Signal.rename_C, map_one] using hw
  change _ ≤ c + d
  linarith only [hp, hc (rate_mem J T ht hn)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Convex.lean -/
section

/- # Convexity of rate suprema

To bound a cost we must bound each implementation. Each request
at an intermediate scale has antecedents at the two endpoints.
Scale each mask according to its request. When a request has multiple
sources, we can arbitrarily take one.

We give the convexity inequality directly relating costs of three
batches. In particular this handles many profile scales at once. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
variable {J : ColdPrice (ZMod q)} {T : View Plane E}

/- Joint convexity inequality: suppose each request in `Z` has
scaled versions in `X`, `Y`, such that the convex combination of
these scales is 1. -/
theorem cost_le_convex {Z X Y : Batch q E} {cZ cX cY u v : ℝ}
    (hz : Good Z)
    (hZ : IsLUB (rates J T Z) cZ)
    (hX : IsLUB (rates J T X) cX)
    (hY : IsLUB (rates J T Y) cY)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (h : ∀ z ∈ Z, ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ u * b + v * c = 1 ∧
      (z.1, b • z.2) ∈ X ∧ (z.1, c • z.2) ∈ Y) :
    cZ ≤ u * cX + v * cY := by
  apply hZ.2
  rintro _ ⟨t, ht, α, _, m, x, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  choose f hf hmf using hmargin
  choose b c hb hc he hbX hcY using fun i ↦ h _ (hf i)
  have mem {S : Batch q E} {r : α → ℝ} (hr : ∀ i, 0 < r i)
      (hS : ∀ i, (x i, r i • f i) ∈ S) :
      J.pricing.maskPrice t T (fun i ↦ (m i).scale (r i) (hr i)) x - J.center T ∈ rates J T S := by
    refine rate_mem J T ht fun i ↦ ⟨_, hS i, _, mul_pos (hr i) hδ, fun P ↦ ?_⟩
    rw [Mask.scale_profile_apply, PL.smul_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hmf i P) (hr i).le
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (hX.1 (mem hb hbX)) hu)
    (mul_le_mul_of_nonneg_left (hY.1 (mem hc hcY)) hv))
  rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, hs, one_mul]
  exact sub_le_sub_right (Pricing.maskPrice_le_scale J.pricing ht T (hm.neg hz) x
    hu hv hs hb hc he) _

/- Scale convexity for one band. -/
theorem cost_convex_band {cost : Batch q E → ℝ}
    (hc : ∀ X, Good X → IsLUB (rates J T X) (cost X))
    {X} (hX : Good X) {f : PL} (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f))) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro b hb c hc' u v hu hv hs
  let a := u * b + v * c
  have ha : 0 < a := convex_Ioi _ hb hc' hu hv hs
  have good {t : ℝ} (ht : 0 < t) := hX.union (Good.singleBand x (hf.smul ht.le))
  refine cost_le_convex (good ha) (hc _ (good ha)) (hc _ (good hb)) (hc _ (good hc'))
    hu hv hs ?_
  rintro z (hz | ⟨j, rfl⟩)
  · refine ⟨1, 1, one_pos, one_pos, by simpa, ?_, ?_⟩
    all_goals rw [one_smul]; exact Or.inl hz
  · refine ⟨b / a, c / a, div_pos hb ha, div_pos hc' ha, ?_, Or.inr ?_, Or.inr ?_⟩
    · rw [← mul_div_assoc, ← mul_div_assoc v, ← add_div, div_self ha.ne']
    all_goals
      simp only [smul_smul, div_mul_cancel₀ _ ha.ne']
      exact singleBand_mem _ _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Cost.lean -/
section

/- # The radial probe tariff

Existence of the tariff, with costs characterized as suprema of rates.
This provides depth models, increment rule, and convexity. The remaining
rules comparing to finite prices are proved separately. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
  {J : ColdPrice (ZMod q)} {T : View Plane E} {X : Batch q E}

private theorem rates_empty : rates J T ∅ = {0} := by
  ext
  constructor
  · rintro ⟨t, ht, α, _, m, x, h, rfl⟩
    have : IsEmpty α := ⟨fun i ↦ (h i).elim fun _ hx ↦ hx.1⟩
    rw [Pricing.maskPrice_empty _ ht]
    exact Set.mem_singleton_iff.mpr (sub_self _)
  · rintro rfl
    refine ⟨1, one_pos, Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, ?_⟩
    rw [Pricing.maskPrice_empty _ one_pos]
    exact (sub_self _).symm

private theorem rates_bdd (hX : Good X) : BddAbove (rates J T X) := by
  classical
  induction X, hX.finite using Set.Finite.induction_on with
  | empty =>
    rw [rates_empty]
    exact bddAbove_singleton
  | @insert p X _ _ ih =>
    obtain ⟨x, f⟩ := p
    have h := hX.subset (Set.subset_insert _ _)
    have hf : IsProbe f := hX.probes _ (Set.mem_insert _ _)
    obtain ⟨c, hc⟩ := ih h
    exact ⟨_, insert_bound h hf measurable_const (fun _ ↦ le_rfl) (Forced.bottom T X x) hc⟩

/- Radial probes: depth models and cost satisfying increment rule
and convexity, with the supremum formula. -/
theorem exists_tariff (J : ColdPrice (ZMod q)) (T : View Plane E) :
    ∃ D : Tariff q T, D.Realizes J := by
  choose A hA using exists_depth (q := q) T
  let c (X) := sSup (rates J T X)
  have hc (X) (hX : Good X) : IsLUB (rates J T X) (c X) :=
    isLUB_csSup ⟨0, rates_mono (Set.empty_subset X) (by rw [rates_empty]; rfl)⟩ (rates_bdd hX)
  exact ⟨{
    depth := A
    request h := (hA ..).mpr (Forced.request h)
    holds _ _ _ h := (hA ..).mpr (Forced.holds h)
    persist h hx := (hA ..).mpr (((hA ..).mp hx).mono h)
    cost := c
    empty := by simp [c, rates_empty]
    mono hY h := (hc _ (hY.subset h)).mono (hc _ hY) (rates_mono h)
    inc hX hf hg hg0 hx := (hc _ (hX.insert _ hf)).2
      (insert_bound hX hf hg hg0 ((hA ..).mp hx) (hc _ hX).1)
    convex hX hf _ _ x := cost_convex_band hc hX hf x
  }, hc⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/ComparisonMain.lean -/
section

/- # Finite comparisons for probes

Prove both comparison rules for a tariff realizing the supremum
of implementation rates. This is the vector version needed here of
`t:prules`, parts (3) and (4). -/

/- ## Comparing to finite read prices -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Bose

variable {R E κ ι : Type} [CommRing R]

/- Span of a finite set carrying the value, plus implicit center. -/
private lemma read_span {X} (T : Bose R E X) {s : Finset Plane} {z : E → R}
    (h : ∀ v ∈ s, T.label.center.Has v z) :
    T.Read (Signal.C z) (Profile.span s).toPL := by
  classical
  let u := insert (0 : Plane) s
  let f (v : Plane) := Pair.pl ⟨v, 0⟩
  refine (Read.sup' (s := u) (Finset.insert_nonempty ..) (f := f) ?_).mono ?_
  · refine fun v hv => .tap (.has ?_)
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun _ _ e => congrArg z (e.2 rfl)
    · exact h v hv
  · intro P
    rw [PL.sup'_apply]
    have hv (v) (hv : v ∈ u) := Finset.le_sup' (f := fun v => f v P) hv
    refine (Cell.support_hull_le s).mpr ⟨?_, ?_⟩
    · simpa only [f, Pair.pl_apply, Pair.mk_apply, inner_zero_left, add_zero, zero_add]
        using hv _ (Finset.mem_insert_self ..)
    · intro v hv'
      simpa only [f, Pair.pl_apply, Pair.mk_apply, add_zero, zero_add]
        using hv _ (Finset.mem_insert_of_mem hv')

/- After a finite read we have, in particular, a Bose read of
each genuine component on that profile. -/
private lemma read_lane [Finite ι] [Nonempty ι] (V : View Plane E)
    (z : E → κ → R) (s : ι → Finset Plane) (k : κ) :
    (Bose.empty R (V.read z s)).Read
      (Signal.C ((fun e => z e k) ∘ Shares.base)) (Profile.mask s).toPL := by
  let := Fintype.ofFinite ι
  have e : (fun e => z e k) ∘ Shares.base =
      ∑ i, fun l : Shares ι z => l.part i k := by
    funext l
    rw [Function.comp_apply, ← l.sum_part, finsum_eq_sum_of_fintype,
      Finset.sum_apply, Finset.sum_apply]
  rw [e, map_sum]
  refine .sum fun i _ => (read_span _ ?_).mono (Profile.mask_le s i)
  intro v hv _ _ h
  exact congrFun (V.has_read_part z s i v hv h.1) k

end Bose

namespace Probes.Tariff

variable [FiniteRead] [Mask.Law]
    {K E κ : Type} [Field K] [Finite E] [Nonempty E] [Finite κ]
    {T : View Plane E}

/- Joint price bound, arguing as in the sector inequality:
over the read label extension, the price increases by at least
the baseline. -/
private lemma add_baseline_le_maskPrice
    {G α ι : Type} [AddCommGroup G] [Finite G] [Finite α] [Finite ι] [Nonempty ι]
    (J : ColdPrice K) {t : ℝ} (ht : 0 < t)
    {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0)
    (x : α → E → K) (z : E → G) (s : ι → Finset Plane) :
    J.pricing.maskPrice t T M x + J.baseline G s ≤
      J.pricing.maskPrice t (T.read z s) M (fun i => x i ∘ Shares.base) := by
  let := Fintype.ofFinite α
  have h := (T.maskBose M x).press_add_baseline_le z s J t
  rw [View.comap_maskBose] at h
  change _ ≤ ((T.read z s).maskBose M (fun i => x i ∘ Shares.base)).press _ _ at h
  rwa [J.pricing.press_maskBose ht _ hM, J.pricing.press_maskBose ht _ hM,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_right_comm, add_le_add_iff_right] at h

/- A dominating finite read pays for the probe cost (vector version). -/
theorem cost_le_readCost
    {q : ℕ} [Fact q.Prime] {D : Tariff q T} {J : ColdPrice (ZMod q)}
    (h : D.Realizes J)
    (z : E → κ → ZMod q) {f : PL} {F : Profile}
    (hf : IsProbe f) (hF : ∀ P, f P ≤ F P) :
    D.cost (singleBand z f) ≤ J.readCost T z F := by
  obtain ⟨ι, _, _, s, rfl⟩ := F.exists_mask
  rw [J.readCost_mask]
  have hg := Good.singleBand z hf
  apply (h _ hg).2
  rintro _ ⟨t, ht, α, _, M, x, himpl, rfl⟩
  have hM := himpl.neg hg
  rw [Price.maskCost, sub_right_comm, sub_le_sub_iff_right, le_sub_iff_add_le]
  refine (add_baseline_le_maskPrice J ht hM x z s).trans ?_
  -- After the read all masks are free.
  rw [← EReal.coe_le_coe_iff, J.pricing.coe_maskPrice ht _ hM]
  refine (Bose.normPress_le_base_of_read _ _ ht _ _ _ ?_).trans_eq
    ((Bose.Law.at_scale J.pricing ht).press_empty _)
  intro a
  obtain ⟨g, ⟨i, hi⟩, δ, hδ, he⟩ := himpl a
  obtain ⟨hx, rfl⟩ := Prod.mk.inj hi
  rw [← hx]
  exact ⟨_, Bose.read_lane T z s i, (hM a).trans_le ((Profile.mask s).nonneg 0), fun P =>
    (he P).trans ((sub_le_self _ hδ.le).trans (hF P))⟩

end Probes.Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis

/- ## Probe band filling a deficit; completion to exact copies -/

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff

variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E κ : Type}
    [Finite E] [Nonempty E] [Finite κ] {T : View Plane E}
    {J : ColdPrice (ZMod q)} {D : Tariff q T}
    {v : Plane} {f : PL} {δ A : ℝ}

/- Covering with margin. The single probe band itself pays for copying. -/
private theorem le_of_cover (h : D.Realizes J)
    (hf : IsProbe f) (hδ : 0 < δ) (hA : 0 < A)
    (hc : FrobCover q (fun P => f P - δ) v A)
    (x : E → κ → ZMod q) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost (singleBand x f) := by
  let := Fintype.ofFinite κ
  let z (i) (e) := x e i
  obtain ⟨m, hlo, hhi⟩ := exists_mask f hδ
  have hcm := hc.mono hlo
  let M (_ : κ) := m
  have himpl : Implements (singleBand x f) M z := fun i =>
    ⟨f, singleBand_mem _ _ i, hhi⟩
  have hg := Good.singleBand x hf
  have hM := himpl.neg hg
  have htend : Tendsto (fun t : ℝ => Fintype.card κ * (A * q / t)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds.div_atTop (a := A * q) tendsto_id).const_mul (Fintype.card κ : ℝ)
  rw [sub_le_iff_le_add', ← add_zero (J.center T + _)]
  refine ge_of_tendsto (htend.const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  -- Extract all the actual copy legs from the mask reads.
  let g (V) := J.pricing.maskPrice t V M z
  have he : View.copy v x = View.join (fun i => View.copy v (z i)) :=
    View.ext fun _ _ _ => ⟨fun h i e => congrFun (h e) i,
      fun h e => funext fun i => h i e⟩
  calc
    J.center (T ⊔ View.copy v x)
        ≤ g (T ⊔ View.copy v x) := J.pricing.center_le_maskPrice ht _ hM z
    _ ≤ g T + ∑ _i : κ, (A * q / t) := by
      rw [he]
      refine View.price_join_le_add _ _ _ _ fun W _ i => ?_
      exact J.pricing.maskPrice_frob ht hM (W.read_maskBose M z i) hA hcm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine add_le_add_left (sub_le_iff_le_add'.mp ?_) _
      exact (h _ hg).1 (rate_mem J T ht himpl)

/- Completion from a shell, for vector signals with common target and depth. -/
theorem completion (h : D.Realizes J)
    {X} (hX : Good X)
    (x : E → κ → ZMod q) (v : Plane)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (D.depth X).Has ((D.depth X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost X +
      Nat.card κ * ∫ P in ρ ⁻¹' Set.Icc 1 q, max (⟪v, P⟫ - g P) 0 ∂radial := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  simp_rw [max_comm _ (0 : ℝ)]
  refine le_shell_of_le_probe hq hρ hp
    (fun _ hU => radial_lt_top (by rwa [compl_compl])) v hg0 hg ?_
  intro f h0 hz hb δ hδ A hA hc
  simp_rw [max_comm (0 : ℝ)]
  have hf : IsProbe f := ⟨h0, hb, hz⟩
  exact (le_of_cover h hf hδ hA hc x).trans
    ((D.mono (hX.union (Good.singleBand x hf)) Set.subset_union_right).trans
      (D.inc_band hX hf x hg hg0 hd))

/- ## Both comparisons -/

/- A tariff realizing the supremum of implementation rates gives
the required probe rules. -/
theorem extend [FiniteRead] (D : Tariff q T) (h : D.Realizes J) :
    Nonempty (Rules J T) :=
  ⟨{ toTariff := D
     compare := fun x _ hf _ hF => cost_le_readCost h x hf hF
     complete := fun hX _ _ x _ hg hg0 hd v _ hρ hp =>
       completion h hX x v hg hg0 hd hρ hp }⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Main.lean -/
section

/- # Radial probe rules -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

/- Radial probes for finite tensors, given the upstream finite-read and
mask laws. See `Reflection.Probes.API` for the statement. -/
theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end
