import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part059Readout
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.LoopCost
section

/-! # A subadditive estimate on permutation actions

Catalytic identity to assist passing from a translation symmetry of a state to
other controlled changes. -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open Equiv
open scoped Alphabet

variable {J S : Type} [AddCommGroup J]

/-- A subadditive isometry-invariant cost on controlled permutations of
dyadic alphabets. -/
structure LoopCost (X : Type) where
  bill {Y : Type} [Alphabet Y] (f : X → Perm Y) : ℝ
  free {Y} [Alphabet Y] (g : Perm Y) : bill (fun _ => g) ≤ 0
  mul_le {Y} [Alphabet Y] (f g : X → Perm Y) : bill (f * g) ≤ bill f + bill g
  inv_le {Y} [Alphabet Y] (f : X → Perm Y) : bill (f⁻¹) ≤ bill f
  pad {Y Z V : Type} [Alphabet Y] [Alphabet Z] [Alphabet V] (f : X → Perm Y)
    (g : X → Perm V) (e : V ≃ (Y × Z)) (h : ∀ x v,
      e (g x v) = prodCongr (f x) (Equiv.refl Z) (e v)) :
    bill g = bill f

namespace LoopCost

variable [Alphabet J] [Alphabet S] {X : Type} (p : LoopCost X)

private def table (τ : J → Perm S) (j : J) : Perm (J → S) :=
  piCongrRight fun i => τ (j - i)

-- Rotate the table by acting on an extra J-register.
private theorem table_cost (τ : J → Perm S) (j : X → J) :
    p.bill (fun x => table τ (j x)) ≤ 2 * p.bill (fun x => Equiv.addRight (j x)) := by
  let lift : X → Perm (J × (J → S)) := fun x =>
    prodCongr (Equiv.addRight (j x)) (Equiv.refl _)
  let b : X → Perm (J × (J → S)) := fun _ => prodCongrRight (table τ)
  have h : p.bill (lift⁻¹ * b * lift) ≤ 2 * p.bill lift := by
    have : p.bill b ≤ 0 := p.free _
    linarith [p.mul_le (lift⁻¹ * b) lift, p.mul_le lift⁻¹ b, p.inv_le lift]
  have hlift : p.bill lift = p.bill (fun x => Equiv.addRight (j x)) :=
    p.pad _ _ (Equiv.refl (J × (J → S))) (by intros; rfl)
  rw [hlift] at h
  refine Eq.trans_le ?_ h
  symm
  refine p.pad _ _
    ((prodCongrRight fun k => arrowCongr (Equiv.addLeft k).symm (Equiv.refl _)).trans
      (prodComm _ _)) ?_
  rintro x ⟨k,a⟩
  ext i
  all_goals simp [lift, b, table]

-- Its commutator with a fixed action in the front slot isolates that slot.
private theorem comm_cost (τ : J → Perm S) (b : Perm S) (j : X → J) :
    p.bill (fun x => τ (j x) * b * (τ (j x))⁻¹ * b⁻¹) ≤
      4 * p.bill (fun x => Equiv.addRight (j x)) := by
  classical
  let A : X → Perm (J → S) := fun x => table τ (j x)
  let B : X → Perm (J → S) := fun _ => piCongrRight (fun i => if i = 0 then b else 1)
  have h : p.bill (A * B * A⁻¹ * B⁻¹) ≤ _ := p.mul_le _ _
  have ha : p.bill A ≤ _ := p.table_cost τ j
  have hb : p.bill B ≤ 0 := p.free _
  have goal : p.bill (A * B * A⁻¹ * B⁻¹) ≤
      4 * p.bill (fun x => Equiv.addRight (j x)) := by
    linarith [p.mul_le (A * B) A⁻¹, p.mul_le A B, p.inv_le A, p.inv_le B]
  refine Eq.trans_le ?_ goal
  symm
  refine p.pad _ _ (piSplitAt 0 _) ?_
  intro x f
  ext i
  · simp [A, B, table]
  · simp [A, B, table, i.prop]
    rfl

/-- To apply an involution depending on `j` it costs at most four translations. -/
theorem read_inv (σ : J → Perm S) (hs : ∀ i, (σ i)⁻¹ = σ i) (j : X → J) :
    p.bill (fun x => σ (j x)) ≤ 4 * p.bill (fun x => Equiv.addRight (j x)) := by
  let τ : J → Perm (Bool × S) := fun i => prodCongrRight (fun b => if b then σ i else 1)
  let b : Perm (Bool × S) := prodCongr (swap true false) 1
  refine Eq.trans_le ?_ (p.comm_cost τ b j)
  symm
  refine p.pad _ _ (prodComm Bool S) ?_
  rintro x ⟨(_|_),s⟩ <;> simp [τ,b]
  · exact DFunLike.congr_fun (hs _) _
  · rfl

-- Factor a permutation as two involutions by reflecting its orbits.
private theorem factor {T : Type} (g : Perm T) :
    ∃ a b : Perm T, a * b = g ∧ a⁻¹ = a ∧ b⁻¹ = b := by
  have H (x : T) : ∃ o, g.SameCycle x o := ⟨_, .refl _ _⟩
  let o x := Classical.choose (H x)
  have ho x : g.SameCycle x (o x) := Classical.choose_spec (H x)
  have osc {x y} (h : g.SameCycle x y) : o x = o y := by
    have : g.SameCycle x = g.SameCycle y := by
      ext
      exact ⟨h.symm.trans, h.trans⟩
    unfold o
    congr
  choose n hn using show ∀ x, ∃ n : ℤ, (g ^ n) (o x) = x from fun x => (ho x).symm
  let r (a : ℤ) x := (g ^ (a - n x)) (o x)
  have hi a : Function.Involutive (r a) := by
    intro x
    have oe : o (r a x) = o x :=
      (osc ((ho x).trans ⟨a - n x, rfl⟩)).symm
    apply (g ^ (n (r a x) - n x)).injective
    change (g ^ _) ((g ^ (a - n (r a x))) (o (r a x))) = _
    rw [← Perm.mul_apply, ← zpow_add, show _ + (a - n (r a x)) = a - n x by omega, oe]
    conv_rhs => arg 2; rw [← hn x]
    conv_rhs => rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel, ← oe, hn]
  have r1 x : r 1 x = g (r 0 x) := by
    unfold r
    rw [show 1 - n x = 1 + (0 - n x) by omega, zpow_add, zpow_one, Perm.mul_apply]
  refine ⟨(hi 1).toPerm _, (hi 0).toPerm _, ?_, rfl, rfl⟩
  ext x
  change r 1 (r 0 x) = _
  rw [r1, hi 0 x]

theorem read_bill (σ : J → Perm S) (j : X → J) :
    p.bill (fun x => σ (j x)) ≤ 8 * p.bill (fun x => Equiv.addRight (j x)) := by
  choose a b hab ha hb using fun i => factor (σ i)
  rw [show (fun x => σ (j x)) = (fun x => a (j x)) * fun x => b (j x) from
    funext (fun x => (hab _).symm)]
  refine (p.mul_le _ _).trans ?_
  linarith [p.read_inv a ha j, p.read_inv b hb j]

end LoopCost
end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Reading
section

/-!
# Reading entropy laws (§D2)
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
section
variable (A : StateSpace) {X Y Z W : Type} [Alphabet X]

lemma entropy_eq_bus (x : A X) (f : X → Y) :
    entropy x f = (A.readRay f).bus x := rfl

lemma ray_congr {f : X → Y} {g : X → Z} (h : Refines f g) (h' : Refines g f) :
    A.readRay f = A.readRay g := by
  refine Ray.ext fun t => ?_
  have := A.dist_read_of_refines h (t := (t : ℝ)) t.2
  rw [shannon_eq h h', sub_self, mul_zero, sq_eq_zero_iff, dist_eq_zero] at this
  exact this

lemma ray_prod [Alphabet Z] (f : X → Y) (g : Z → W) :
    A.readRay (Prod.map f g) = (A.readRay f).pack (A.readRay g) :=
  Ray.ext fun t => A.read_pair f g t.2

lemma ray_const (c : Y) (t : ℝ≥0) :
    A.readRay (fun _ : X => c) t = A.anchor X 0 := by
  have := (A.readRay (fun _ : X => c)).dist_eq t 0
  simpa using this

lemma ray_left [Alphabet Z] (f : X → Y) :
    A.readRay (fun p : X × Z => f p.1) = (A.readRay f).pack (A.readRay fun _ => ()) := by
  rw [← ray_prod]
  apply ray_congr
  · exact fun _ _ h => Prod.ext h rfl
  · exact fun _ _ h => congrArg Prod.fst h

lemma ray_right [Alphabet Z] (f : X → Y) :
    A.readRay (fun p : Z × X => f p.2) = (A.readRay fun _ => ()).pack (A.readRay f) := by
  rw [← ray_prod]
  apply ray_congr
  · exact fun _ _ h => Prod.ext rfl h
  · exact fun _ _ h => congrArg Prod.snd h

lemma ray_run [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    A.readRay f = (A.readRay (fun p => f (e p))).map (isometry_run e) := by
  refine Ray.ext fun t => ?_
  change A.read f t = run e _
  rw [readRay_apply, A.run_read e _ t.coe_nonneg]
  congr 1
  ext
  simp

lemma flow_const (t : ℝ≥0) (c : Y) (x : A X) :
    (A.readRay (fun _ : X => c)).flow t x = x := by
  symm
  apply dist_eq_zero.mp
  simp

lemma flow_id (t : ℝ≥0) (x : A X) :
    (A.readRay (@id X)).flow t x = A.shift x t := by
  rw [readRay_id, A.shift_def, Line.shift_pos]

lemma flow_fst [Alphabet Y] (t : ℝ≥0) (x : A X) (y : A Y) :
    (A.readRay Prod.fst).flow t ((Wiring.pack x y)) = (Wiring.pack (A.shift x t) y) := by
  rw [ray_left _ (fun x => x), Ray.flow_pack, flow_const, ← flow_id]
  rfl

lemma flow_snd [Alphabet Y] (t : ℝ≥0) (x : A X) (y : A Y) :
    (A.readRay Prod.snd).flow t ((Wiring.pack x y)) = (Wiring.pack x (A.shift y t)) := by
  rw [ray_right _ (fun x => x), Ray.flow_pack, flow_const, ← flow_id]
  rfl

end

lemma ok_entropy_congr {A : StateSpace} {X Y Z : Type} (x : A X) {f : X → Y} {g : X → Z}
    (h : Refines f g) (h' : Refines g f) :
    entropy x f = entropy x g := by
  have := A.alphabet x
  rw [entropy_eq_bus, entropy_eq_bus, ray_congr A h h']

lemma ok_entropy_id {A : StateSpace} {X : Type} (x : A X) :
    entropy x id = - A.length x := by
  have := A.alphabet x
  rw [entropy_eq_bus, readRay_id, length_def, neg_neg]

lemma ok_entropy_const {A : StateSpace} {X Y : Type} (x : A X) (c : Y) :
    entropy x (fun _ => c) = 0 := by
  have := A.alphabet x
  simp [entropy_eq_bus, Ray.bus]

lemma ok_lipschitz_entropy {A : StateSpace} {X Y : Type} [Alphabet X] (f : X → Y) :
    LipschitzWith ⟨√(shannon f), Real.sqrt_nonneg _⟩ (fun x : A X => entropy x f) :=
  (A.readRay f).lipschitz_bus

lemma ok_continuous_entropy {A : StateSpace} {X Y : Type} (f : X → Y) :
    Continuous (fun x : A X => entropy x f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have := A.alphabet x
  exact (ok_lipschitz_entropy f).continuous.continuousAt

lemma ok_entropy_chord {A : StateSpace} {X Y : Type} (x y : A X) (t : I) (f : X → Y) :
    entropy (chord x y t) f ≤ (1 - t : ℝ) * entropy x f + t * entropy y f := by
  have := A.alphabet x
  exact (A.readRay f).bus_chord x y t

lemma ok_entropy_wCenter {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (f : X → Y) :
    entropy (wCenter x) f ≤ ∫ z, entropy (x z) f ∂circleMeasure := by
  have := A.alphabet (wCenter x)
  exact (A.readRay f).bus_wCenter x

lemma ok_entropy_run {A : StateSpace} {X Y Z : Type} (e : X ≃ Y) (x : A X) (f : Y → Z) :
    entropy (run e x) f = entropy x (fun z => f (e z)) := by
  have := A.alphabet x
  have := A.alphabet (run e x)
  rw [entropy_eq_bus, entropy_eq_bus, ray_run A e f, Ray.bus_map]

lemma ok_entropy_pack {A : StateSpace} {X Y Z W : Type} (x : A X) (y : A Y) (f : X → Z) (g : Y → W) :
    entropy ((Wiring.pack x y)) (Prod.map f g) = entropy x f + entropy y g := by
  have := A.alphabet x
  have := A.alphabet y
  rw [entropy_eq_bus, entropy_eq_bus, entropy_eq_bus, ray_prod, Ray.bus_pack]

lemma ok_entropy_pack_left {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : X → Z) :
    entropy (show A (X × Y) from Wiring.pack x y) (fun p => f p.1) = entropy x f := by
  have := A.alphabet x
  have := A.alphabet y
  rw [entropy_eq_bus, ray_left, Ray.bus_pack, ← entropy_eq_bus,
    ← entropy_eq_bus, ok_entropy_const, add_zero]

lemma ok_entropy_pack_right {A : StateSpace} {X Y Z : Type} (x : A X) (y : A Y) (f : Y → Z) :
    entropy ((Wiring.pack x y)) (fun p => f p.2) = entropy y f := by
  have := A.alphabet x
  have := A.alphabet y
  erw [entropy_eq_bus, ray_right, Ray.bus_pack, ← entropy_eq_bus,
    ← entropy_eq_bus, ok_entropy_const, zero_add]

lemma ok_dist_shift_left {A : StateSpace} {X Y : Type}
    (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
    dist z ((Wiring.pack (A.shift x s) y)) ^ 2 ≤ dist z ((Wiring.pack x y)) ^ 2 +
    2 * s * (entropy z Prod.fst + A.length x) + s ^ 2 * width X := by
  have := A.alphabet x
  have := A.alphabet y
  obtain ⟨t,rfl⟩ : ∃ t : ℝ≥0, s = t := ⟨⟨s,hs⟩,rfl⟩
  have h := (A.readRay Prod.fst).evi t ((Wiring.pack x y)) z
  have hp : entropy ((Wiring.pack x y)) Prod.fst = entropy x id :=
    ok_entropy_pack_left x y id
  rw [flow_fst, ← entropy_eq_bus, ← entropy_eq_bus, hp, ok_entropy_id,
    sub_neg_eq_add, readRay_speed, shannon_fst, mul_pow, Real.sq_sqrt (width_nonneg _)] at h
  rw [dist_comm z, dist_comm z]
  exact h

lemma ok_dist_shift_right {A : StateSpace} {X Y : Type}
    (z : A (X × Y)) (x : A X) (y : A Y) {s : ℝ} (hs : 0 ≤ s) :
    dist z ((Wiring.pack x (A.shift y s))) ^ 2 ≤ dist z ((Wiring.pack x y)) ^ 2 +
    2 * s * (entropy z Prod.snd + A.length y) + s ^ 2 * width Y := by
  have := A.alphabet x
  have := A.alphabet y
  obtain ⟨t,rfl⟩ : ∃ t : ℝ≥0, s = t := ⟨⟨s,hs⟩,rfl⟩
  have h := (A.readRay Prod.snd).evi t ((Wiring.pack x y)) z
  have hp : entropy ((Wiring.pack x y)) Prod.snd = entropy y id :=
    ok_entropy_pack_right x y id
  rw [flow_snd, ← entropy_eq_bus, ← entropy_eq_bus, hp, ok_entropy_id,
    sub_neg_eq_add, readRay_speed, shannon_snd, mul_pow, Real.sq_sqrt (width_nonneg _)] at h
  rw [dist_comm z, dist_comm z]
  exact h

/-! ## Scaled distance potentials -/

lemma compare (c : ℝ) {a b : ℝ} (h : ∀ t : ℝ≥0, 2 * t * a ≤ 2 * t * b + c) : a ≤ b := by
  by_contra! hs
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (2*(a-b)))
  have := (div_lt_iff₀ (by linarith : 0 < 2*(a-b))).mp hn
  have ht := h n
  push_cast at ht
  linarith

section

variable {A : StateSpace} {X Y : Type} [Alphabet X]

def zeroSq (x : A X) : ℝ := dist x (A.anchor X 0) ^ 2

def pot (x y : A X) : ℝ := dist x y ^ 2 - zeroSq y - zeroSq x

lemma pot_read_lower (x : A X) (f : X → Y) (t : ℝ≥0) :
    2 * t * entropy x f - zeroSq x ≤ pot x (A.readRay f t) := by
  rw [pot, zeroSq, zeroSq,
    ← show A.readRay f 0 = A.anchor X 0 by simp,
    dist_comm (A.readRay f t) (A.readRay f 0), Ray.dist_zero, entropy_eq_bus]
  linear_combination (A.readRay f).dist_sq_lower x t

lemma pot_read_upper (x : A X) (f : X → Y) (t : ℝ≥0) :
    pot x (A.readRay f t) ≤ 2 * t * entropy x f := by
  rw [pot, zeroSq, zeroSq, ← show A.readRay f 0 = A.anchor X 0 by simp,
    dist_comm (A.readRay f t) (A.readRay f 0), Ray.dist_zero, entropy_eq_bus]
  linear_combination (A.readRay f).dist_sq_upper x t

lemma pot_comm (x y : A X) : pot x y = pot y x := by
  rw [pot, pot, dist_comm]
  ring

lemma pot_shift (x y : A X) (s : ℝ) :
    pot (A.shift x s) y = pot x y - 2 * s * A.length y := by
  simp only [pot, zeroSq, dist_shift_sq, length_anchor]
  ring

end

lemma ok_entropy_shift {A : StateSpace} {X Y : Type} [Alphabet X] (x : A X) (s : ℝ) (f : X → Y) :
    entropy (A.shift x s) f = entropy x f - s * shannon f := by
  apply le_antisymm
  · apply compare (zeroSq (A.shift x s))
    intro t
    have h := pot_read_lower (A.shift x s) f t
    rw [pot_shift, show A.length (A.readRay f t) = _ from A.length_read f t.coe_nonneg] at h
    linear_combination h + pot_read_upper x f t
  · apply compare (zeroSq x)
    intro t
    have h := pot_read_upper (A.shift x s) f t
    rw [pot_shift, show A.length (A.readRay f t) = _ from A.length_read f t.coe_nonneg] at h
    linear_combination h + pot_read_lower x f t

lemma ok_entropy_anchor (A : StateSpace) {X Y : Type} [Alphabet X] (s : ℝ) (f : X → Y) :
    entropy (A.anchor X s) f = -s * shannon f := by
  have h : entropy (A.anchor X 0) f = 0 := by
    simpa [entropy_eq_bus] using (A.readRay f).bus_ray 0
  simpa [h] using ok_entropy_shift (A.anchor X 0) s f

lemma ok_entropy_refines_lip {A : StateSpace} {X Y Z : Type} [Alphabet X]
    {f : X → Y} {g : X → Z} (h : Refines f g) (x y : A X) :
    entropy x f - entropy x g ≤ entropy y f - entropy y g +
    √(shannon f - shannon g) * dist x y := by
  apply compare (zeroSq x + zeroSq y)
  intro t
  have d : dist (A.readRay g t) (A.readRay f t) = t * √(shannon f - shannon g) := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_comm, readRay_apply, readRay_apply, A.dist_read_of_refines h t.coe_nonneg,
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr (shannon_mono h))]
  have hp (z w : A X) :
      2 * cross x y z w = pot x w + pot y z - pot x z - pot y w := by
    unfold pot cross
    ring
  have k := cross_le x y (A.readRay g t) (A.readRay f t)
  rw [d] at k
  linear_combination pot_read_lower x f t + pot_read_lower y g t +
    pot_read_upper x g t + pot_read_upper y f t + 2 * k -
    hp (A.readRay g t) (A.readRay f t)

/-! ## Subadditivity on product coordinates -/

section

variable {A : StateSpace} {X Y : Type} [Alphabet X]

/-- MidpointBound in a triangle with flat variance identity at the origin. -/
structure FlatHalf (a b m : A X) : Prop where
  chord_eq : chord a b halfTime = m
  sq : zeroSq m = zeroSq a / 2 + zeroSq b / 2 - dist a b ^ 2 / 4

lemma FlatHalf.le {a b m : A X} (h : FlatHalf a b m) (x : A X) :
    pot x m ≤ (pot x a + pot x b) / 2 := by
  unfold pot
  have H := cn a b halfTime x
  rw [coe_halfTime, h.chord_eq] at H
  linear_combination H - h.sq

lemma zeroSq_pack [Alphabet Y] (a : A X) (b : A Y) :
    zeroSq ((Wiring.pack a b)) = zeroSq a + zeroSq b := by
  unfold zeroSq
  erw [anchor_prod, sq_pack]

lemma FlatHalf.pack [Alphabet Y] {a b m : A X} {c d n : A Y}
    (h : FlatHalf a b m) (k : FlatHalf c d n) :
    FlatHalf ((Wiring.pack a c)) ((Wiring.pack b d)) ((Wiring.pack m n)) where
  chord_eq := by rw [chord_pack, h.chord_eq, k.chord_eq]
  sq := by
    rw [zeroSq_pack, zeroSq_pack, zeroSq_pack, sq_pack, h.sq, k.sq]
    ring

lemma FlatHalf.refl (x : A X) : FlatHalf x x x where
  chord_eq := by simp
  sq := by rw [dist_self]; ring

lemma FlatHalf.symm {a b m : A X} (h : FlatHalf a b m) : FlatHalf b a m where
  chord_eq := by rw [chord_halfTime_symm, h.chord_eq]
  sq := by rw [h.sq, dist_comm]; ring

lemma flat_anchor (A : StateSpace) (X : Type) [Alphabet X] (t : ℝ≥0) :
    FlatHalf (A.anchor X (t + t)) (A.anchor X 0) (A.anchor X t) where
  chord_eq := by
    symm
    apply eq_chord <;>
      simp [dist_anchor, abs_of_nonneg (add_nonneg t.coe_nonneg t.coe_nonneg)] <;> linarith
  sq := by
    simp only [zeroSq, dist_anchor_sq]
    ring

variable [Alphabet Y]

lemma ray_fst (A : StateSpace) (t : ℝ≥0) :
    A.readRay Prod.fst t = (Wiring.pack (A.anchor X t) (A.anchor Y 0)) := by
  change A.readRay (fun p : X × Y => id p.1) t = _
  rw [ray_left A id, Ray.pack_apply, readRay_id, ray_const]
  rfl

lemma ray_snd (A : StateSpace) (t : ℝ≥0) :
    A.readRay Prod.snd t = (Wiring.pack (A.anchor X 0) (A.anchor Y t)) := by
  change A.readRay (fun p : X × Y => id p.2) t = _
  rw [ray_right A id, Ray.pack_apply, readRay_id, ray_const]
  rfl

lemma flat_axes (A : StateSpace) (t : ℝ≥0) :
    FlatHalf (A.readRay Prod.fst (t+t)) (A.readRay Prod.snd (t+t)) (A.anchor (X × Y) t) := by
  rw [ray_fst, ray_snd, anchor_prod, NNReal.coe_add]
  exact (flat_anchor A X t).pack (flat_anchor A Y t).symm

variable {Z : Type} [Alphabet Z]

lemma on_pair (x : A ((X × Y) × Z)) :
    entropy x Prod.fst ≤ entropy x (fun p => p.1.1) + entropy x (fun p => p.1.2) := by
  apply compare (zeroSq x)
  intro t
  have flat : FlatHalf
      (A.readRay (fun p : (X × Y) × Z => p.1.1) (t+t))
      (A.readRay (fun p => p.1.2) (t+t))
      (A.readRay Prod.fst t) := by
    rw [ray_left _ Prod.fst, ray_left _ Prod.snd, Ray.pack_apply, Ray.pack_apply,
      ray_const, ray_fst _ t]
    exact (flat_axes A t).pack (.refl _)
  have h₁ := pot_read_upper x (fun p => p.1.1) (t+t)
  have h₂ := pot_read_upper x (fun p => p.1.2) (t+t)
  rw [NNReal.coe_add] at h₁ h₂
  linear_combination pot_read_lower x Prod.fst t + flat.le x + h₁ / 2 + h₂ / 2

lemma with_total (x : A ((X × Y) × Z)) :
    entropy x Prod.snd - A.length x ≤
    entropy x (Prod.map Prod.fst id) + entropy x (Prod.map Prod.snd id) := by
  apply compare (zeroSq x)
  intro t
  have flat : FlatHalf
      (A.readRay (Prod.map Prod.fst id) (t+t))
      (A.readRay (Prod.map Prod.snd id) (t+t))
      (A.shift (A.readRay (Prod.snd : (X × Y) × Z → Z) t) t) := by
    rw [ray_prod, ray_prod, readRay_id, Ray.pack_apply, Ray.pack_apply,
      Line.pos_apply, anchorLine_apply, NNReal.coe_add,
      ray_snd _ t, shift_pack, shift_anchor, shift_anchor, zero_add]
    exact (flat_axes A t).pack (.refl _)
  have h := flat.le x
  rw [pot_comm x (A.shift _ _), pot_shift, pot_comm _ x] at h
  have h₁ := pot_read_upper x (Prod.map Prod.fst id) (t+t)
  have h₂ := pot_read_upper x (Prod.map Prod.snd id) (t+t)
  rw [NNReal.coe_add] at h₁ h₂
  linear_combination pot_read_lower x Prod.snd t + h + h₁ / 2 + h₂ / 2

end

lemma ok_entropy_pair_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
    entropy x (fun p => (e p).1) ≤
    entropy x (fun p => (e p).1.1) + entropy x (fun p => (e p).1.2) := by
  obtain ⟨_,_⟩ := alphabets (run e x)
  obtain ⟨_,_⟩ := alphabets (A.anchor (Y × Z) 0)
  have h := on_pair (run e x)
  rw [ok_entropy_run, ok_entropy_run, ok_entropy_run] at h
  exact h

lemma ok_entropy_total_le {A : StateSpace} {X Y Z W : Type} (x : A X) (e : X ≃ (Y × Z) × W) :
    entropy x (fun p => (e p).2) - A.length x ≤
    entropy x (fun p => ((e p).1.1, (e p).2)) +
      entropy x (fun p => ((e p).1.2, (e p).2)) := by
  obtain ⟨_,_⟩ := alphabets (run e x)
  obtain ⟨_,_⟩ := alphabets (A.anchor (Y × Z) 0)
  have h := with_total (run e x)
  rw [ok_entropy_run, length_run, ok_entropy_run, ok_entropy_run] at h
  exact h

lemma total_entropy {A : StateSpace} {X Y : Type} (x : A X) (e : X ≃ Y) :
    entropy x e = - A.length x := by
  rw [← ok_entropy_id]
  exact ok_entropy_congr x (Refines.of_injective e.injective) .id

lemma ok_entropy_axes {A : StateSpace} {X Q K : Type} (x : A X) (e : X ≃ Q × K) :
    - A.length x ≤ entropy x (fun p => (e p).1) + entropy x (fun p => (e p).2) := by
  rw [← total_entropy x e]
  exact ok_entropy_pair_le x (e.trans (allQ _))

theorem proveReading : Reading where
  entropy_congr := @ok_entropy_congr
  entropy_id := @ok_entropy_id
  entropy_const := @ok_entropy_const
  entropy_anchor := @ok_entropy_anchor
  lipschitz_entropy := @ok_lipschitz_entropy
  continuous_entropy := @ok_continuous_entropy
  entropy_shift := @ok_entropy_shift
  entropy_chord := @ok_entropy_chord
  entropy_wCenter := @ok_entropy_wCenter
  entropy_pack := @ok_entropy_pack
  entropy_pack_left := @ok_entropy_pack_left
  entropy_pack_right := @ok_entropy_pack_right
  entropy_run := @ok_entropy_run
  entropy_refines_lip := @ok_entropy_refines_lip
  entropy_pair_le := @ok_entropy_pair_le
  entropy_total_le := @ok_entropy_total_le
  entropy_axes := @ok_entropy_axes
  dist_shift_left := @ok_dist_shift_left
  dist_shift_right := @ok_dist_shift_right

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Defect
section

/-!
# Shear defects and entropy (§D3)
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
local instance {V W : Type} [AddCommGroup V] [AddCommGroup W] :
    AddCommGroup (GateSystem.pair V W) := inferInstanceAs (AddCommGroup (V × W))

local instance fieldsch19506p0 : OAI.schProjectionType (@proveReading) := @proveReading

section

variable {X Y Z W : Type}

variable {A : StateSpace} {x : A X} {y : A Y}

lemma lineup_map {f : X → Z} {g : Y → W} (d : Z ≃ W)
    {e : X ≃ Y} (h : run e x = y) (k : ∀ p, g (e p) = d (f p)) :
    entropy x f = entropy y g := by
  rw [← h, entropy_run]
  apply entropy_congr
  · intro p q h
    dsimp only
    rw [k, k, h]
  · intro p q h
    dsimp only at h
    rw [k, k] at h
    exact d.injective h

lemma lineup {f : X → Z} {g : Y → Z} {e : X ≃ Y}
    (h : run e x = y) (k : ∀ p, g (e p) = f p) :
    entropy x f = entropy y g :=
  lineup_map (Equiv.refl Z) h k

lemma total_left (x : A X) (y : A Y) :
    entropy ((Wiring.pack x y)) Prod.fst = - A.length x :=
  (entropy_pack_left x y id).trans (entropy_id _)

lemma total_right (x : A X) (y : A Y) :
    entropy ((Wiring.pack x y)) Prod.snd = - A.length y :=
  (entropy_pack_right x y id).trans (entropy_id _)

lemma defect_run_expr [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y = entropy (run (shear f) ((Wiring.pack x y))) Prod.snd + A.length y := by
  rw [entropy_run]
  rfl

end

lemma ok_D_sub {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    D x y - D y x = A.length x - A.length y := by
  have h : entropy ((Wiring.pack y x)) (fun p => p.2 - p.1) = entropy ((Wiring.pack x y)) (fun p => p.2 - p.1) := by
    apply lineup_map (Equiv.neg X)
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) (run_id _)) rfl (run_swap _ _)
    · simp [swapG, idG, GateSystem.par, instGateSystemType]; intro; rfl
  simp [D, defect, h]

lemma ok_defect_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ defect f x y := by
  have h := entropy_axes (show A (X × Y) from Wiring.pack x y) (shear f)
  simp only [shear_apply] at h
  erw [length_pack, total_left] at h
  unfold defect
  linarith!

lemma ok_defect_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (x : A X) (y : A Y) :
    defect (fun _ => 0) x y = 0 := by
  simp only [defect, sub_zero]
  erw [total_right, neg_add_cancel]

lemma ok_defect_eq_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y)
    (h : run (shear f) ((Wiring.pack x y)) = (Wiring.pack x y)) :
    defect f x y = 0 := by
  rw [defect_run_expr, h, total_right, neg_add_cancel]

lemma ok_defect_shift {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) (s : ℝ) :
    defect f (A.shift x s) (A.shift y s) = defect f x y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [defect_run_expr, defect_run_expr, ← shift_pack, run_shift, entropy_shift,
    length_shift, shannon_snd]
  ring

lemma ok_continuous_defect {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) :
    Continuous (fun p : A X × A Y => defect f p.1 p.2) :=
  ((continuous_entropy _).comp continuous_pack).add (A.continuous_length.comp continuous_snd)

lemma ok_defect_chord {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x x' : A X) (y y' : A Y) (t : I) :
    defect f (chord x x' t) (chord y y' t) ≤
    (1 - t : ℝ) * defect f x y + t * defect f x' y' := by
  rw [defect, ← chord_pack, length_chord]
  unfold defect
  linear_combination entropy_chord ((Wiring.pack x y)) ((Wiring.pack x' y')) t (fun p => p.2 - f p.1)

open MeasureTheory in
lemma ok_defect_wCenter {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x : C(Circle,A X)) (y : C(Circle,A Y)) :
    defect f (wCenter x) (wCenter y) ≤ ∫ z, defect f (x z) (y z) ∂circleMeasure := by
  have := A.alphabet (wCenter y)
  let z : C(Circle,A (X × Y)) :=
    ⟨fun p => (Wiring.pack (x p) (y p)), continuous_pack.comp (x.continuous.prodMk y.continuous)⟩
  have hp := PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)
  unfold defect
  rw [hp, integral_add]
  · apply add_le_add (entropy_wCenter z _)
    simp_rw [length_neg]
    exact (A.anchorLine Y).neg.bus_wCenter y
  · exact loop_integrable ((continuous_entropy _).comp z.continuous)
  · exact loop_integrable (A.continuous_length.comp y.continuous)

lemma ok_defect_run {A : StateSpace} {X Y Z : Type} [AddCommGroup Y]
    (e : X ≃ Z) (x : A X) (y : A Y) (f : Z → Y) :
    defect f (run e x) y = defect (fun p => f (e p)) x y := by
  unfold defect
  apply congrArg (· + _)
  symm
  apply lineup
  · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par rfl (run_id _)) rfl (run_id _)
  · intro; rfl

lemma ok_defect_run_target {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (e : Y ≃+ Z) (x : A X) (y : A Y) (f : X → Z) :
    defect f x (run e.toEquiv y) = defect (fun p => e.symm (f p)) x y := by
  rw [defect, defect, length_run]
  apply congrArg (· + _)
  symm
  apply lineup_map e.toEquiv
  · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) rfl) rfl (run_id _)
  · simp [GateSystem.par, idG, instGateSystemType]; intro; rfl

lemma ok_defect_pack {A : StateSpace} {X Y Z W : Type} [AddCommGroup Z] [AddCommGroup W]
    (f : X → Z) (g : Y → W) (x : A X) (y : A Y) (z : A Z) (w : A W) :
    defect (Prod.map f g) ((Wiring.pack x y)) ((Wiring.pack z w)) = defect f x z + defect g y w := by
  rw [defect, defect, defect, length_pack, add_add_add_comm _ (A.length z),
    ← entropy_pack]
  apply congrArg (· + _)
  apply lineup
  · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (Checks.ev_par (run_id _)
      (run_id _)) (Checks.ev_par (run_id _) (run_id _)))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
      (Checks.ev_par (run_id _) (run_id _))) (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_seq (run_assoc
      _ _ _) (Checks.ev_par (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq
      (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))) (Checks.ev_inv (run_assoc _ _ _)))
  · intro; rfl

lemma ok_defect_pack_src {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1) ((Wiring.pack x y)) z = defect f x z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_left ((Wiring.pack x z)) y]
  apply lineup
  · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id
      _)) rfl (Checks.ev_seq (Checks.ev_seq (run_assoc _ _ _) (Checks.ev_par (run_id _) (run_swap _ _)))
      (Checks.ev_inv (run_assoc _ _ _)))
  · intro; rfl

lemma defect_pack_src_right {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.2) ((Wiring.pack x y)) z = defect f y z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_right x ((Wiring.pack y z))]
  apply lineup
  · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) (Checks.ev_par (run_id _) (run_id
      _))) rfl (run_assoc _ _ _)
  · intro; rfl

lemma ok_defect_pack_tgt {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p, 0)) x ((Wiring.pack y z)) = defect f x y := by
  have h : entropy ((Wiring.pack x (Wiring.pack y z))) (fun p => p.2 - (f p.1, 0)) =
      entropy ((Wiring.pack x y)) (fun p => p.2 - f p.1) + entropy z id := by
    rw [← entropy_pack]
    apply lineup
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
        (run_id _)) rfl (Checks.ev_inv (run_assoc _ _ _))
    · intro p
      exact Prod.ext rfl (sub_zero _).symm
  rw [defect, length_pack, defect]
  have H := h
  rw [entropy_id] at H
  apply Eq.trans (congrArg (· + (A.length y + A.length z)) H)
  ring

open Equiv

lemma ok_entropy_key {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (x : A X) (y : A Y) (e : X ≃ Q × K) (f : X → Y) (g : Y → Equiv.Perm Q) :
    entropy x (fun p => (e p).1) ≤
    entropy ((Wiring.pack x y)) (fun p => g (p.2 - f p.1) (e p.1).1) + defect f x y := by
  let q (a : X) := (e a).1
  let d := e.trans (Equiv.prodComm ..)
  let v (p : X × Y) := p.2 - f p.1
  let u p := g (v p) (q p.1)
  have h₁ :
      entropy ((Wiring.pack x y)) (fun p => q p.1) - A.length ((Wiring.pack x y)) ≤
        entropy ((Wiring.pack x y)) (fun p => (v p, q p.1)) +
        entropy ((Wiring.pack x y)) (fun p => d p.1) :=
    entropy_total_le ((Wiring.pack x y))
      ((Equiv.trans (shear f) (Equiv.trans (prodComm ..) (Equiv.trans (prodCongr (Equiv.refl _) d) ((prodAssoc ..).symm)))))
  have h₂ :
      entropy ((Wiring.pack x y)) (fun p => (v p, u p)) ≤
      entropy ((Wiring.pack x y)) v + entropy ((Wiring.pack x y)) u :=
    entropy_pair_le ((Wiring.pack x y))
      ((Equiv.trans (shear f) (Equiv.trans (prodComm ..) (Equiv.trans (prodCongr (Equiv.refl _) e) (Equiv.trans ((prodAssoc ..).symm)
        (prodCongr (byKey g) (Equiv.refl _)))))))
  have eq :
      entropy ((Wiring.pack x y)) (fun p => (v p, q p.1)) =
        entropy ((Wiring.pack x y)) (fun p => (v p, u p)) :=
    lineup_map (byKey g) (run_id _) (fun _ => rfl)
  rw [entropy_pack_left, entropy_pack_left, length_pack, eq, total_entropy] at h₁
  change entropy x q ≤ entropy ((Wiring.pack x y)) u + (entropy ((Wiring.pack x y)) v + A.length y)
  linarith

lemma ok_defect_triangle {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y → Z) (h : X → Z)
    (x : A X) (y : A Y) (z : A Z) :
    defect h x z ≤ defect f x y +
    defect (fun p => h p.1 + g (p.2 - f p.1)) ((Wiring.pack x y)) z := by
  have ht :
      entropy ((Wiring.pack x z)) (fun p => p.2 - h p.1) ≤
        entropy ((Wiring.pack (((Wiring.pack x z))) y)) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) +
        defect (fun p => f p.1) ((Wiring.pack x z)) y :=
    ok_entropy_key ((Wiring.pack x z)) y ((Equiv.trans (shear h) (prodComm ..))) (fun p => f p.1)
      (fun v => Equiv.subRight (g v))
  have hr : entropy ((Wiring.pack (((Wiring.pack x z))) y)) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) =
      entropy ((Wiring.pack (((Wiring.pack x y))) z)) (fun p => p.2 - (h p.1.1 + g (p.1.2 - f p.1.1))) := by
    apply lineup
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
        (run_id _)) rfl (Checks.ev_seq (Checks.ev_seq (run_assoc _ _ _) (Checks.ev_par (run_id _) (run_swap _
        _))) (Checks.ev_inv (run_assoc _ _ _)))
    · intro p
      exact (sub_sub p.1.2 _ _).symm
  rw [hr, ok_defect_pack_src] at ht
  unfold defect at ht ⊢
  linarith

lemma ok_defect_comp {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y →+ Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => g (f p)) x z ≤ defect f x y + defect g y z := by
  have h := ok_defect_triangle f g (fun p => g (f p)) x y z
  simpa [defect_pack_src_right] using h

lemma ok_defect_col {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p,g p)) x ((Wiring.pack y z)) ≤ defect f x y + defect g x z := by
  have h :
      entropy ((Wiring.pack x (Wiring.pack y z))) (fun p => p.2 - (f p.1,g p.1)) ≤
      entropy ((Wiring.pack x (Wiring.pack y z))) (fun p => p.2.1 - f p.1) +
        entropy ((Wiring.pack x (Wiring.pack y z))) (fun p => p.2.2 - g p.1) :=
    entropy_pair_le ((Wiring.pack x (Wiring.pack y z))) ((Equiv.trans (shear (fun p => (f p,g p))) (prodComm ..)))
  have hl : entropy ((Wiring.pack x (Wiring.pack y z))) (fun p => p.2.1 - f p.1) =
      entropy ((Wiring.pack x y)) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack_left ((Wiring.pack x y)) z]
    apply lineup
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
        (run_id _)) rfl (Checks.ev_inv (run_assoc _ _ _))
    · intro; rfl
  have hr : entropy ((Wiring.pack x (Wiring.pack y z))) (fun p => p.2.2 - g p.1) =
      entropy ((Wiring.pack x z)) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack_left ((Wiring.pack x z)) y]
    apply lineup
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
        (run_id _)) rfl (Checks.ev_seq (Checks.ev_par (run_id _) (run_swap _ _)) (Checks.ev_inv (run_assoc _ _
        _)))
    · intro; rfl
  rw [hl, hr] at h
  unfold defect
  rw [length_pack]
  linarith!

lemma ok_defect_row {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (g : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1 + g p.2) ((Wiring.pack x y)) z ≤ defect f x z + defect g y z := by
  let s := (Wiring.pack (((Wiring.pack x y))) z)
  let u (p : (X × Y) × Z) := p.2 - (f p.1.1 + g p.1.2)
  have h : entropy s u - A.length s ≤
      entropy s (fun p => (p.1.1, u p)) + entropy s (fun p => (p.1.2, u p)) :=
    entropy_total_le s (shear (fun p => f p.1 + g p.2))
  have hl : entropy s (fun p => (p.1.1, u p)) =
      entropy x id + entropy ((Wiring.pack y z)) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear f)
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
        (run_id _)) rfl (Checks.ev_inv (run_assoc _ _ _))
    · intro p
      simp [GateSystem.invG, GateSystem.seq, GateSystem.par, swapG, assocG, idG, instGateSystemType, u, sub_sub, add_comm]
      exact ⟨rfl, rfl⟩
  have hr : entropy s (fun p => (p.1.2, u p)) =
      entropy y id + entropy ((Wiring.pack x z)) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear g)
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
        (run_id _)) rfl (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id
        _)))
    · intro p
      simp [GateSystem.invG, GateSystem.seq, GateSystem.par, swapG, assocG, idG, instGateSystemType, u, sub_sub]
      exact ⟨rfl, rfl⟩
  rw [hl, hr, entropy_id, entropy_id] at h
  unfold s u at h
  rw [length_pack, length_pack] at h
  unfold defect
  linarith!

lemma ok_defect_add {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f g : X → Y) (x : A X) (y z : A Y) :
    defect (fun p => f p + g p) x y ≤ defect f x y + defect g x z + D y z := by
  have h := ok_defect_triangle g id (fun p => f p + g p) x z y
  simp only [id, add_assoc, add_sub_cancel] at h
  have k := ok_defect_row f id x z y
  simpa only [D, add_assoc, add_left_comm] using h.trans (add_le_add_right k _)

theorem proveDefectLaw : DefectLaw where
  defect_nonneg := @ok_defect_nonneg
  defect_zero := @ok_defect_zero
  defect_eq_zero := @ok_defect_eq_zero
  defect_shift := @ok_defect_shift
  D_sub := @ok_D_sub
  continuous_defect := @ok_continuous_defect
  defect_chord := @ok_defect_chord
  defect_wCenter := @ok_defect_wCenter
  defect_run := @ok_defect_run
  defect_run_target := @ok_defect_run_target
  defect_pack := @ok_defect_pack
  defect_pack_src := @ok_defect_pack_src
  defect_pack_tgt := @ok_defect_pack_tgt
  defect_row := @ok_defect_row
  defect_col := @ok_defect_col
  entropy_key := @ok_entropy_key
  defect_triangle := @ok_defect_triangle
  defect_comp := @ok_defect_comp
  defect_add := @ok_defect_add

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Bounds
section

/-!
# Control tests for lower and upper caps (§D4)
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
local instance {V W : Type} [AddCommGroup V] [AddCommGroup W] :
    AddCommGroup (GateSystem.pair V W) := inferInstanceAs (AddCommGroup (V × W))

local instance fieldsch19561p0 : OAI.schProjectionType (@proveReading) := @proveReading
local instance fieldsch19561p1 : OAI.schProjectionType (@proveDefectLaw) := @proveDefectLaw

section
variable {A : StateSpace} {X Y Z W : Type}

/-! ## Helpers: displacement and stability of gates -/

def toll (x : A X) (g : Perm X) : ℝ := dist (run g x) x

def Free (x : A X) (g : Perm X) : Prop := run g x = x

lemma run_trans (e : X ≃ Y) (d : Y ≃ Z) (x : A X) :
    run (e.trans d) x = run d (run e x) := run_seq e d x

lemma undo (e : X ≃ Y) (x : A X) :
    run e.symm (run e x) = x := run_inv e x

lemma undo' (e : X ≃ Y) (y : A Y) :
    run e (run e.symm y) = y := run_inv' e y

lemma free {x : A X} {g : Perm X} (h : run g x = x) : Free x g := h

lemma Free.eq {x : A X} {g : Perm X} (h : Free x g) : run g x = x := h

lemma free_toll (x : A X) (g : Perm X) : Free x g ↔ toll x g = 0 :=
  dist_eq_zero.symm

lemma free_of_le {x : A X} {g : Perm X} (h : toll x g ≤ 0) : Free x g :=
  (free_toll _ _).mpr (le_antisymm h dist_nonneg)

lemma toll_symm (x : A X) (g : Perm X) : toll x g.symm = toll x g := by
  unfold toll
  rw [← dist_run g (run _ _) x, undo', dist_comm]

lemma toll_trans (x : A X) (g h : Perm X) :
    toll x (g.trans h) ≤ toll x g + toll x h := by
  unfold toll
  rw [run_trans, ← dist_run h (run g _) x]
  exact dist_triangle ..

lemma run_target {x : A X} {y : A Y} {e : X ≃ Y} (he : run e x = y)
    (g : X ≃ Z) (h : Y ≃ Z) (k : ∀ p, g p = h (e p)) : run g x = run h y := by
  have : g = e.trans h := Equiv.ext k
  rw [this, run_trans, he]

lemma run_conjugate {x : A X} {y : A Y} {e : X ≃ Y} {g : X ≃ Z} {h : Y ≃ W}
    {d : Z ≃ W} (he : run e x = y) (k : ∀ p, d (g p) = h (e p)) :
    run d (run g x) = run h y := by
  rw [← run_trans]
  exact run_target he (g.trans d) h k

lemma toll_via {x : A X} {y : A Y} {g : Perm X} {h : Perm Y} {e : X ≃ Y}
    (he : run e x = y) (k : ∀ p, e (g p) = h (e p)) : toll x g = toll y h := by
  unfold toll
  rw [← dist_run e (run g _) x, run_conjugate he k, he]

lemma toll_pad (x : A X) (g : Perm X) (y : A Y) :
    toll ((Wiring.pack x y)) (prodCongr g (Equiv.refl Y)) = toll x g := by
  have : run (prodCongr g (Equiv.refl Y)) ((Wiring.pack x y)) = (Wiring.pack (run g x) y) := by
    refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par rfl (run_id _)) ?_ (run_id _)
    exact Equiv.ext fun _ => rfl
  unfold toll
  rw [this, dist_pack_right]

lemma run_prod (e : X ≃ Z) (d : Y ≃ W) (x : A X) (y : A Y) :
    run (prodCongr e d) ((Wiring.pack x y)) = (Wiring.pack (run e x) (run d y)) := by
  refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par rfl rfl) ?_ (run_id _)
  exact Equiv.ext fun _ => rfl

namespace Free

variable {x : A X} {g : Perm X}

lemma inv (h : Free x g) : Free x g.symm := by
  rw [free_toll, toll_symm, ← free_toll]
  exact h

lemma trans (h : Free x g) {f : Perm X} (hf : Free x f) : Free x (g.trans f) := by
  rw [Free, run_trans, h.eq, hf.eq]

lemma via {y : A Y} {d : Perm Y} (hy : Free y d)
    {e : X ≃ Y} (he : run e x = y) (k : ∀ p, e (g p) = d (e p)) : Free x g := by
  rw [free_toll, toll_via he k, ← free_toll]
  exact hy

lemma same {f : Perm X} (hf : Free x f) (k : ∀ p, g p = f p) : Free x g := by
  rw [Equiv.ext k]
  exact hf

lemma pad (h : Free x g) (y : A Y) : Free ((Wiring.pack x y)) (prodCongr g (Equiv.refl Y)) := by
  rw [free_toll, toll_pad, ← free_toll]
  exact h

lemma unpad (y : A Y) (h : Free ((Wiring.pack x y)) (prodCongr g (Equiv.refl Y))) : Free x g := by
  rw [free_toll, toll_pad, ← free_toll] at h
  exact h

lemma pack (h : Free x g) {y : A Y} {d : Perm Y} (hy : Free y d) :
    Free ((Wiring.pack x y)) (prodCongr g d) :=
  (run_prod g d x y).trans (by rw [h.eq, hy.eq])

end Free

/-! ## The commutator trick -/

/-- The auxiliary label $Y$ (on state $y$) allows an echo:
if the original state $x$ can translate $Y$ by a function $f$ of its label,
and $Y$ controls an action $b$ preserving $f$, then we can apply the action
with parameter $f$. -/
lemma echo [AddCommGroup Y] {x : A X} (y : A Y) (f : X → Y) (b : Y → Perm X)
    (hf : Free ((Wiring.pack x y)) (shear f)) (hb : Free ((Wiring.pack y x)) (byKey b))
    (add : ∀ u v p, b (u+v) p = b u (b v p))
    (stable : ∀ u p, f (b u p) = f p)
    {g : Perm X} (k : ∀ p, g p = b (f p) p) :
    Free x g := by
  let d := prodComm X Y
  have h : Free ((Wiring.pack x y)) (d.trans ((byKey b).trans d.symm)) := by
    apply hb.via
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) (run_id _)) rfl (run_swap _ _)
    · intro; rfl
  apply Free.unpad y
  apply (hf.inv.trans (h.trans (hf.trans h.inv))).same
  rintro ⟨p,q⟩
  change (g p, q) =
    ((b (q + f p - f (b (q + f p) p))).symm (b (q + f p) p), q + f p - f (b (q + f p) p))
  simp [stable, k, add]

lemma relay [AddCommGroup Y] {x : A X} {y : A Y} (z : A Y) (f : X → Y)
    (send : Free ((Wiring.pack x z)) (shear f))
    (receive : Free ((Wiring.pack z y)) (shear id)) :
    Free ((Wiring.pack x y)) (shear f) := by
  apply echo z (fun p => f p.1) (fun u => prodCongr (Equiv.refl _) (Equiv.subRight u))
  · apply (send.pad y).via
    · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (Checks.ev_par (run_id _)
        (run_id _)) (run_id _))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id _))
        (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_seq (run_assoc _ _ _) (Checks.ev_par (run_id _)
        (run_swap _ _))) (Checks.ev_inv (run_assoc _ _ _)))
    · intro; rfl
  · apply (receive.pad x).via
    · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _) (Checks.ev_par
        (run_id _) (run_id _)))) (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id _))
        (self_seq_inv_cancel _ _) (Checks.ev_seq (Checks.ev_par (run_id _) (run_swap _ _)) (Checks.ev_inv
        (run_assoc _ _ _)))
    · intro; rfl
  · simp [sub_sub, add_comm]
  · intros; rfl
  · intro; rfl

lemma from_lower [AddCommGroup Y] [Alphabet Y] {l : ℝ} {x : A X} (h : Lower l x)
    (f : X → Y) : Free ((Wiring.pack x (A.anchor Y l))) (shear f) := h _

end

lemma ok_fix_shear {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    run (shear f) ((Wiring.pack x y)) = (Wiring.pack x y) := by
  have := A.alphabet y
  exact relay (A.anchor Y l) f (from_lower hx f) (hy id)

/-! ## One-gate tests -/

lemma ok_lower_anchor (A : StateSpace) {X : Type} [Alphabet X] (t : ℝ) :
    Lower t (A.anchor X t) := by
  intro Y _ f
  erw [← anchor_prod, run_anchor]

lemma ok_upper_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
    Upper t (A.anchor X t) := by
  intro Y _ f
  erw [← anchor_prod, run_anchor]

lemma ok_upper_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
    Upper u x ↔ run (shear id) ((Wiring.pack (A.anchor X u) x)) = (Wiring.pack (A.anchor X u) x) := by
  refine ⟨fun h => h id, ?_⟩
  intro h Y _ f
  exact relay _ f (ok_upper_anchor A u f) h

/-- Cost to control permutations of fresh anchors.
The lookup lemma (`DigitPhase.LoopCost.read_bill`) is a reusable circuit construction
we apply to this cost. -/
def costs {A : StateSpace} {X : Type} (x : A X) (l : ℝ) : DigitPhase.LoopCost X where
  bill {Y} _ f := toll ((Wiring.pack x (A.anchor Y l))) (byKey f)
  free {Y} _ g := by
    apply le_of_eq
    rw [← free_toll]
    have h : Free (A.anchor Y l) g := A.run_anchor g l
    apply (h.pad x).via
    · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) (run_id _)) rfl (run_swap _ _)
    · intro; rfl
  mul_le f g := by
    rw [show byKey (f*g) = (byKey g).trans (byKey f) from Equiv.ext fun _ => rfl, add_comm]
    apply toll_trans
  inv_le f := by
    rw [show byKey f⁻¹ = (byKey f).symm from Equiv.ext fun _ => rfl, toll_symm]
  pad {Y Z V} _ _ _ f g e h := by
    rw [← A.run_anchor e.symm l, A.anchor_prod, ← toll_pad ((Wiring.pack x (A.anchor Y l))) _ (A.anchor Z l)]
    apply toll_via
    · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _) rfl))
        (Checks.ev_par (Checks.ev_par (run_id _) (run_id _)) (run_id _)) (self_seq_inv_cancel _ _)
        (Checks.ev_inv (run_assoc _ _ _))
    · intro p
      change ((p.1, (e (g p.1 p.2)).1), (e (g p.1 p.2)).2) =
        ((p.1, f p.1 (e p.2).1), (e p.2).2)
      simp [h]

lemma ok_lower_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
    Lower l x ↔ run (shear id) ((Wiring.pack x (A.anchor X l))) = (Wiring.pack x (A.anchor X l)) := by
  refine ⟨fun h => from_lower h id, ?_⟩
  intro h Y _ f
  have ht := (costs x l).read_bill f id
  have ha : Free ((Wiring.pack x (A.anchor X l))) (byKey fun p => Equiv.addRight p) := by
    apply (free h).inv.same
    intro
    rfl
  apply free_of_le
  refine ht.trans ?_
  unfold costs
  rw [free_toll] at ha
  simp [ha]

open scoped Alphabet in
abbrev groupFor (X : Type) [Alphabet X] : AddCommGroup X := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X).addCommGroup

/-! ## Tensor products -/

section
variable {A : StateSpace} {X Y Z W : Type}

lemma shuffle (x : A X) (y : A Y) (z : A Z) (w : A W) :
    run (prodProdProdComm ..) ((Wiring.pack (((Wiring.pack x y))) (Wiring.pack z w))) = (Wiring.pack (((Wiring.pack x z))) (Wiring.pack y w)) := by
  refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
      (Checks.ev_par (run_id _) (run_id _))) ?_ (Checks.ev_seq (Checks.ev_seq (run_assoc _ _ _) (Checks.ev_par
      (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _))))) (Checks.ev_inv (run_assoc _ _ _)))
  exact Equiv.ext fun _ => rfl

lemma pack_eq (x x' : A X) (y y' : A Y) :
    (Wiring.pack x y) = (Wiring.pack x' y') ↔ x = x' ∧ y = y' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, sq_pack, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]

  simp

variable [AddCommGroup X] [AddCommGroup Y]

lemma shear_id_pack (x x' : A X) (y y' : A Y) :
    run (shear id) ((Wiring.pack (((Wiring.pack x y))) (Wiring.pack x' y'))) = (Wiring.pack (((Wiring.pack x y))) (Wiring.pack x' y')) ↔
    run (shear id) ((Wiring.pack x x')) = (Wiring.pack x x') ∧ run (shear id) ((Wiring.pack y y')) = (Wiring.pack y y') := by
  let d := prodCongr (shear (@id X)) (shear (@id Y))
  rw [← (run_injective (prodProdProdComm ..)).eq_iff,
    run_conjugate (h := d) (shuffle x y x' y') ?_,
    shuffle, run_prod, pack_eq]
  intro; rfl

end

lemma ok_lower_pack {A : StateSpace} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
    Lower l ((Wiring.pack x y)) ↔ Lower l x ∧ Lower l y := by
  have := A.alphabet x
  have := A.alphabet y
  let := groupFor X
  let := groupFor Y
  erw [ok_lower_iff, ok_lower_iff, ok_lower_iff, anchor_prod, shear_id_pack]

lemma ok_upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (t : ℝ) (x : A X) (y : A Y) :
    Upper t ((Wiring.pack x y)) ↔ Upper t x ∧ Upper t y := by
  have := A.alphabet x
  have := A.alphabet y
  erw [ok_upper_iff, ok_upper_iff, ok_upper_iff, anchor_prod, shear_id_pack]

lemma caps_iff {A : StateSpace} {X : Type} [AddCommGroup X] (x : A X) (l u : ℝ) :
    Caps l u x ↔ l ≤ u ∧ Lower l x ∧ Upper u x :=
  ⟨fun h => ⟨h.ordered, h.lower, h.upper⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma ok_caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (l u : ℝ) (x : A X) (y : A Y) :
    Caps l u ((Wiring.pack x y)) ↔ Caps l u x ∧ Caps l u y := by
  rw [caps_iff, caps_iff, caps_iff, ok_lower_pack, ok_upper_pack]
  tauto

lemma ok_Lower_pack {A : StateSpace} {X Y : Type}
    {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
    Lower t ((Wiring.pack x y)) :=
  (ok_lower_pack ..).mpr ⟨hx,hy⟩

lemma ok_Upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
    Upper t ((Wiring.pack x y)) :=
  (ok_upper_pack ..).mpr ⟨hx,hy⟩

lemma ok_Caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
    Caps l u ((Wiring.pack x y)) :=
  (ok_caps_pack ..).mpr ⟨hx,hy⟩

/-! ## Waves: asymptotic flow towards readings -/

section

variable {A : StateSpace} {X Y Z W : Type}

def wave (f : X → Y) (s : ℝ≥0) (x : A X) : A X :=
  letI := A.alphabet x
  (A.readRay f).flow s x

lemma wave_eq [Alphabet X] (f : X → Y) (s : ℝ≥0) (x : A X) :
    wave f s x = (A.readRay f).flow s x := rfl

lemma wave_contract (f : X → Y) (s : ℝ≥0) (x y : A X) :
    dist (wave f s x) (wave f s y) ≤ dist x y :=
  letI := A.alphabet x
  (A.readRay f).dist_flow_le s x y

lemma wave_prod (f : X → Y) (g : Z → W) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (Prod.map f g) s ((Wiring.pack x z)) = (Wiring.pack (wave f s x) (wave g s z)) := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_prod, Ray.flow_pack]
  rfl

lemma wave_left (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.1) s (show A (X × Z) from Wiring.pack x z) = (Wiring.pack (wave f s x) z) := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_left, Ray.flow_pack, flow_const]
  rfl

lemma wave_id (s : ℝ≥0) (x : A X) :
    wave id s x = A.shift x s :=
  letI := A.alphabet x
  flow_id A s x

lemma wave_fst (s : ℝ≥0) (x : A X) (y : A Y) :
    wave Prod.fst s ((Wiring.pack x y)) = (Wiring.pack (A.shift x s) y) :=
  letI := A.alphabet x
  letI := A.alphabet y
  flow_fst A s x y

lemma wave_right (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.2) s ((Wiring.pack z x)) = (Wiring.pack z (wave f s x)) := by
  have := A.alphabet x
  have := A.alphabet z
  erw [wave_eq, ray_right, Ray.flow_pack, flow_const]
  rfl

lemma run_wave (s : ℝ≥0) (x : A X) {f : X → Z} {g : Y → W}
    {e : X ≃ Y} (d : Z ≃ W) (k : ∀ p, g (e p) = d (f p)) :
    run e (wave f s x) = wave g s (run e x) := by
  have := A.alphabet x
  have := A.alphabet (run e x)
  have h : A.readRay (fun p => g (e p)) = A.readRay f := by
    apply ray_congr
    · intro p q h
      dsimp only at h
      rw [k, k] at h
      exact d.injective h
    · intro p q h
      dsimp only
      rw [k, k, h]
  rw [wave_eq, wave_eq, ray_run A e g, h, Ray.flow_map]

lemma Free.wave {x : A X} {e : Perm X} (h : Free x e) (f : X → Y) (s : ℝ≥0)
    (d : Perm Y) (k : ∀ p, f (e p) = d (f p)) :
    Free (wave f s x) e := by
  rw [Free, run_wave _ _ d k, h.eq]

lemma toll_wave (x : A X) (e : Perm X) (f : X → Y) (s : ℝ≥0) (d : Perm Y)
    (k : ∀ p, f (e p) = d (f p)) :
    toll (wave f s x) e ≤ toll x e := by
  rw [toll, run_wave _ _ d k]
  apply wave_contract

lemma free_shift (x : A X) (e : Perm X) (s : ℝ) :
    Free (A.shift x s) e ↔ Free x e := by
  rw [free_toll, toll, run_shift, dist_shift_shift, dist_eq_zero]
  rfl

end

/-! ## Cap transport -/

lemma ok_lower_read (A : StateSpace) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    Lower 0 (A.read f t) := by
  intro Z _ g
  let s : ℝ≥0 := ⟨t,ht⟩
  have : wave f s (A.anchor X 0) = A.read f t := by
    simpa [wave_eq] using! (A.readRay f).flow_ray 0 s
  rw [← this, ← wave_left]
  apply (free (ok_lower_anchor A 0 g)).wave _ _ (Equiv.refl Y)
  intro; rfl

lemma ok_Lower_shift {A : StateSpace} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
    Lower (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Upper_shift {A : StateSpace} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
    Upper (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Caps_shift {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
    Caps (l+s) (u+s) (A.shift x s) :=
  ⟨by linarith [hx.ordered], ok_Lower_shift hx.lower s, ok_Upper_shift hx.upper s⟩

lemma ok_Lower_mono {A : StateSpace} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
    Lower k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨l-k, sub_nonneg.mpr hk⟩
  apply (free_shift _ _ s).mp
  rw [shift_pack, shift_anchor, show k + (s : ℝ) = l by change k + (l-k) = _; ring,
    ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl X) (fun _ => rfl)

lemma ok_Upper_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
    Upper k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨k-u, sub_nonneg.mpr hk⟩
  have he : k = u + (s : ℝ) := by change k = u + (k-u); ring
  rw [he, ← shift_anchor, ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl Y) (fun _ => rfl)

lemma ok_Caps_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  ⟨hl.trans (h.ordered.trans hu), ok_Lower_mono h.lower hl, ok_Upper_mono h.upper hu⟩

lemma ok_caps_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X]
    {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (A.anchor X t) :=
  ⟨hl.trans hu, ok_Lower_mono (ok_lower_anchor A t) hl, ok_Upper_mono (ok_upper_anchor A t) hu⟩

lemma ok_Lower_run {A : StateSpace} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
    Lower t (run e x) := by
  intro Z _ f
  apply (free (hx (fun p => f (e p)))).via
  · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par rfl (run_id _)))
      (Checks.ev_par (run_id _) (run_id _)) (self_seq_inv_cancel _ _) (run_id _)
  · intro p
    change (e.symm p.1, f p.1 p.2) = (e.symm p.1, f (e (e.symm p.1)) p.2)
    rw [e.apply_symm_apply]


lemma ok_Upper_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
    Upper t (run e.toEquiv x) := by
  intro Z _ f
  apply (free (hx (fun p => e.symm (f p)))).via
  · exact Checks.finished_state _ _ _ _ _ _ _ (Checks.ev_compile _ (Checks.ev_par (run_id _) rfl))
      (Checks.ev_par (run_id _) (run_id _)) (self_seq_inv_cancel _ _) (run_id _)
  · intro p
    change (p.1, e.symm (p.2 - f p.1)) = (p.1, e.symm p.2 - e.symm (f p.1))
    rw [map_sub]


lemma ok_Caps_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
    Caps l u (run e.toEquiv x) :=
  ⟨hx.ordered, ok_Lower_run hx.lower e.toEquiv, ok_Upper_run hx.upper e⟩

/-! ## Closure -/

lemma ok_isClosed_lower {A : StateSpace} {X : Type} (t : ℝ) :
    IsClosed {x : A X | Lower t x} := by
  unfold Lower
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => (Wiring.pack x (A.anchor Y t))) :=
    (isometry_pack_right _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_upper {A : StateSpace} {X : Type} [AddCommGroup X] (t : ℝ) :
    IsClosed {x : A X | Upper t x} := by
  unfold Upper
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => (Wiring.pack (A.anchor Y t) x)) :=
    (isometry_pack_left _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_caps {A : StateSpace} {X : Type} [AddCommGroup X] (l u : ℝ) :
    IsClosed {x : A X | Caps l u x} := by
  simp only [caps_iff, Set.ofPred_and]
  exact isClosed_const.inter ((ok_isClosed_lower _).inter (ok_isClosed_upper _))

lemma ok_Lower_chord {A : StateSpace} {X : Type} {v : ℝ} {x y : A X}
    (hx : Lower v x) (hy : Lower v y) (t : I) :
    Lower v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Upper_chord {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
    (hx : Upper v x) (hy : Upper v y) (t : I) :
    Upper v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Caps_chord {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l u y) (t : I) :
    Caps l u (chord x y t) :=
  ⟨hx.ordered, ok_Lower_chord hx.lower hy.lower t, ok_Upper_chord hx.upper hy.upper t⟩

lemma free_wCenter_pack {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (y : C(Circle,A Y))
    (e : Perm (X × Y)) (h : ∀ z, Free ((Wiring.pack (x z) (y z))) e) :
    Free ((Wiring.pack (wCenter x) (wCenter y))) e := by
  let z : C(Circle, A (X × Y)) := ⟨fun t => (Wiring.pack (x t) (y t)), continuous_pack.comp (x.continuous.prodMk y.continuous)⟩
  rw [PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)]
  exact (PreservesInterpolation.wMap_run (R := Type) (A := X × Y) (B := X × Y) e).map z z h

lemma ok_lower_wCenter {A : StateSpace} {X : Type} {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Lower v (x z)) :
    Lower v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_upper_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Upper v (x z)) :
    Upper v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_caps_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Caps l u (x z)) :
    Caps l u (wCenter x) :=
  ⟨(hx 1).ordered, ok_lower_wCenter x (fun z => (hx z).lower),
    ok_upper_wCenter x (fun z => (hx z).upper)⟩

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Shear
section

/-!
# The shear test (§D4)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))
local instance {V W : Type} [AddCommGroup V] [AddCommGroup W] :
    AddCommGroup (GateSystem.pair V W) := inferInstanceAs (AddCommGroup (V × W))

local instance fieldsch19624p0 : OAI.schProjectionType (@proveReading) := @proveReading
local instance fieldsch19624p1 : OAI.schProjectionType (@proveDefectLaw) := @proveDefectLaw

lemma ok_displacement_neg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    displacement (fun p => - f p) x y = displacement f x y := by
  unfold displacement
  rw [shear_neg]
  exact toll_symm ..

lemma disp_free {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    displacement f x y = 0 ↔ Free ((Wiring.pack x y)) (shear f) :=
  dist_eq_zero

lemma disp_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ displacement f x y := dist_nonneg

lemma ok_defect_eq_zero_of_caps {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    defect f x y = 0 :=
  defect_eq_zero f x y (ok_fix_shear f hx hy)

lemma free_length {A : StateSpace} {X : Type} [AddCommGroup X] {x y : A X}
    (h : Free ((Wiring.pack x y)) (shear id)) : A.length y ≤ A.length x := by
  have h₀ : D y x = 0 := defect_eq_zero id x y h
  have h₁ : 0 ≤ D x y := defect_nonneg id y x
  linarith [D_sub x y]

lemma ok_Lower_le_length {A : StateSpace} {X : Type} {l : ℝ} {x : A X} (h : Lower l x) :
    l * width X ≤ A.length x := by
  have := A.alphabet x
  let := groupFor X
  rw [← A.length_anchor X l]
  apply free_length
  exact from_lower h id

lemma ok_Upper_length_le {A : StateSpace} {X : Type} [AddCommGroup X] {u : ℝ} {x : A X} (h : Upper u x) :
    A.length x ≤ u * width X := by
  have := A.alphabet x
  rw [← A.length_anchor X u]
  exact free_length (h id)

lemma ok_D_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t s : ℝ) :
    D (A.anchor X t) (A.anchor X s) = width X * max (t-s) 0 := by
  have zero {u v : ℝ} (h : u ≤ v) : D (A.anchor X u) (A.anchor X v) = 0 :=
    ok_defect_eq_zero_of_caps id (ok_Lower_mono (ok_lower_anchor A v) h)
      (ok_upper_anchor A u)
  rcases le_total t s with h | h
  · rw [zero h, max_eq_right (sub_nonpos.mpr h), mul_zero]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have k := D_sub (A.anchor X t) (A.anchor X s)
    rw [zero h, length_anchor, length_anchor] at k
    linarith

/-! ## Displacement estimate -/

lemma ok_displacement_sq_le {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    displacement f x y ^ 2 ≤ 2 * (u-l) * defect f x y := by
  have := A.alphabet y
  have hs := sub_nonneg.mpr hl
  have hy' : Upper _ _ := ok_Upper_shift hy (-(u-l))
  rw [show u + -(u-l) = l by ring] at hy'
  have hfix := ok_fix_shear f hx hy'
  have hd :
      dist (run (shear f) ((Wiring.pack x y))) ((Wiring.pack x (A.shift y (-(u-l))))) ^ 2 =
        (u-l)^2 * width Y := by
    rw [← hfix, dist_run, dist_pack_left, dist_comm, A.dist_shift_sq]
    rw [dist_self]
    ring
  have h := dist_shift_right (run (shear f) ((Wiring.pack x y))) x (A.shift y (-(u-l))) hs
  rw [A.shift_shift, neg_add_cancel, A.shift_zero, hd, length_shift] at h
  rw [displacement, defect_run_expr]
  linear_combination h

/-! ## Signed swap -/

section

variable {A : StateSpace} {X : Type}

/-- Three-gate circuit: forward, reverse inverse, forward. -/
def weave (g : Perm (X × X)) : Perm (X × X) :=
  let d := prodComm X X
  (g.trans (d.trans (g.symm.trans d))).trans g

lemma toll_weave (g : Perm (X × X)) (x y : A X) :
    toll ((Wiring.pack x y)) (weave g) ≤ 2 * toll ((Wiring.pack x y)) g + toll ((Wiring.pack y x)) g := by
  let b := (prodComm X X).trans (g.symm.trans (prodComm X X))
  have hb : toll ((Wiring.pack x y)) b = toll ((Wiring.pack y x)) g := calc
    _ = toll ((Wiring.pack y x)) g.symm := by
      -- the order of ingredients is exchanged
      apply toll_via
      · exact run_swap x y
      · intro; rfl
    _ = _ := toll_symm ..
  refine (toll_trans _ (g.trans b) g).trans ?_
  have ht := toll_trans ((Wiring.pack x y)) g b
  rw [hb] at ht
  linarith

variable [AddCommGroup X]

lemma signed (x y : A X) :
    dist y x ^ 2 + dist (run (Equiv.neg X) x) y ^ 2 ≤
      (2 * displacement id x y + displacement id y x) ^ 2 := by
  have h : run (weave (shear id)) ((Wiring.pack x y)) = (Wiring.pack y (run (Equiv.neg X) x)) := by
    refine Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) rfl) ?_ (run_swap _ _)
    apply Equiv.ext
    intro p
    simp [weave]
    rfl
  rw [← sq_pack, ← h]
  exact pow_le_pow_left₀ dist_nonneg (toll_weave (shear id) x y) 2

end

lemma ok_dist_le_displacement {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    dist x y ≤ 2 * displacement id x y + displacement id y x := by
  have := disp_nonneg id x y
  have := disp_nonneg id y x
  rw [dist_comm]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (signed x y)

lemma one_way {A : StateSpace} {X : Type} [AddCommGroup X] {x y : A X} {l u : ℝ}
    (h : Free ((Wiring.pack x y)) (shear id)) (hy : Lower l y) (hx : Upper u x) (hlu : l ≤ u)
    (d : dist (run (Equiv.neg X) x) y = dist y x) :
    dist y x ^ 2 ≤ (u-l) * (A.length x - A.length y) := by
  have e : defect id y x = A.length x - A.length y := by
    have h₀ := defect_eq_zero id x y h
    rw [← D_sub, D, D, h₀, sub_zero]
  have s := signed x y
  rw [d, (disp_free ..).mpr h, mul_zero, zero_add] at s
  have ht := ok_displacement_sq_le id hy hx hlu
  rw [e] at ht
  linarith

lemma ok_Caps_dist_upper {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    dist x (A.anchor X u) ^ 2 ≤ (u-l) * (u * width X - A.length x) := by
  rw [← A.length_anchor X u]
  apply one_way (hx.upper id) hx.lower (ok_upper_anchor A u) hx.ordered
  rw [run_anchor, dist_comm]

lemma ok_Caps_dist_lower {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    dist x (A.anchor X l) ^ 2 ≤ (u-l) * (A.length x - l * width X) := by
  rw [← A.length_anchor X l, dist_comm]
  apply one_way (from_lower hx.lower id) (ok_lower_anchor A l) hx.upper hx.ordered
  rw [dist_comm, ← A.run_anchor (Equiv.neg X) l, dist_run, run_anchor]

lemma ok_Caps_eq_anchor {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
    {l : ℝ} {x : A X} (h : Caps l l x) :
    x = A.anchor X l := by
  have k := ok_Caps_dist_lower h
  rw [sub_self, zero_mul] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _)))

/-! ## Perturbation estimates -/

/-- Refinement bounds defect in terms of area cost for sending the label-function:
the joint entropy of the target with that label-function is unchanged by shear. -/
lemma defect_le_sqrt {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) (x : A X) (y : A Y) :
    defect f x y ≤ √(shannon f) * displacement f x y := by
  have := A.alphabet y
  have hr : Refines (Prod.map f (id : Y → Y)) Prod.snd :=
    fun _ _ h => congrArg (Prod.snd : Y × Y → Y) h
  have hs : entropy ((Wiring.pack x y)) (Prod.map f id) =
      entropy (run (shear f) ((Wiring.pack x y))) (Prod.map f id) :=
    lineup_map (shear id) (e := shear f) rfl (fun _ => rfl)
  have h := entropy_refines_lip hr ((Wiring.pack x y)) (run (shear f) ((Wiring.pack x y)))
  rw [hs, total_right, shannon_prod, shannon_id, shannon_snd, add_sub_cancel_right,
    dist_comm] at h
  rw [defect_run_expr, displacement]
  linarith

lemma ok_defect_le {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    defect f x y ≤ 8 * (u-l) * shannon f := by
  have ht := sub_nonneg.mpr hl
  have hf := shannon_nonneg f
  calc
    _ ≤ 2 * (u-l) * shannon f := by
      rcases (defect_nonneg f x y).eq_or_lt with he | he
      · rw [← he]
        positivity
      apply le_of_mul_le_mul_right _ he
      rw [← pow_two]
      refine (pow_le_pow_left₀ he.le (defect_le_sqrt ..) 2).trans ?_
      rw [mul_pow, Real.sq_sqrt hf]
      linear_combination (shannon f) * ok_displacement_sq_le f hx hy hl
    _ ≤ _ := by gcongr; norm_num

lemma ok_defect_le_perturb {A : StateSpace} {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f g : X → Y) {l u : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper u y) (hl : l ≤ u) :
    defect f x y ≤ defect g x y + 8 * (u-l) * shannon (fun p => f p - g p) := by
  have := A.alphabet y
  have h := defect_add g (fun p => f p - g p) x y (A.anchor Y u)
  have k := ok_defect_le (fun p => f p - g p) hx (ok_upper_anchor A u) hl
  have hz : D y (A.anchor Y u) = 0 := defect_eq_zero _ _ _ (hy id)
  rw [hz, add_zero] at h
  simp only [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl k)

lemma ok_entropy_le_perturb {A : StateSpace} {X K Y : Type} [Alphabet X] [AddCommGroup Y] [Alphabet Y]
    (e : X × Y ≃ Y × K) (f : X → Y)
    {l u : ℝ} {x : A X} {y : A Y} (hx : Lower l x) (hy : Caps l u y) :
    entropy ((Wiring.pack x y)) (fun p => (e p).1) ≤
    entropy ((Wiring.pack x y)) (fun p => p.2 - f p.1) +
      8 * (u-l) * shannon (fun p => (e p).1 - (p.2 - f p.1)) := by
  let z := A.anchor Y u
  let g (p : X × Y) := (e p).1 - (p.2 - f p.1)
  refine (entropy_key ((Wiring.pack x y)) z e g Equiv.addRight).trans ?_
  refine add_le_add (le_of_eq ?_) (ok_defect_le g (ok_Lower_pack hx hy.lower)
    (ok_upper_anchor A u) hy.ordered)
  have h := (free (hy.upper id)).inv
  have h' : (Wiring.pack x (run (shear id).symm ((Wiring.pack z y)))) = (Wiring.pack x (Wiring.pack z y)) :=
    congrArg ((Wiring.pack x ·)) h.eq
  calc
    _ = entropy ((Wiring.pack x (run (shear id).symm ((Wiring.pack z y))))) (fun p => p.2.2 - f p.1) := by
      apply lineup
      · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (run_id _) rfl) rfl (Checks.ev_seq
          (run_assoc _ _ _) (Checks.ev_par (run_id _) (run_swap _ _)))
      · intro p
        change p.1.2 + p.2 - f p.1.1 = _
        simp [g]
        abel
    _ = _ := by
      rw [h', ← entropy_pack_left ((Wiring.pack x y)) z]
      apply lineup
      · exact Checks.finished_state _ _ _ _ _ _ _ rfl (Checks.ev_par (Checks.ev_par (run_id _) (run_id _))
          (run_id _)) rfl (Checks.ev_seq (Checks.ev_par (run_id _) (run_swap _ _)) (Checks.ev_inv (run_assoc _ _
          _)))
      · intro; rfl

theorem proveControlLaw : ControlLaw where
  Lower_mono := @ok_Lower_mono
  Upper_mono := @ok_Upper_mono
  Caps_mono := @ok_Caps_mono
  lower_pack := @ok_lower_pack
  isClosed_lower := @ok_isClosed_lower
  Lower_pack := @ok_Lower_pack
  Lower_run := @ok_Lower_run
  Lower_shift := @ok_Lower_shift
  upper_pack := @ok_upper_pack
  isClosed_upper := @ok_isClosed_upper
  Upper_pack := @ok_Upper_pack
  Upper_run := @ok_Upper_run
  Upper_shift := @ok_Upper_shift
  caps_pack := @ok_caps_pack
  isClosed_caps := @ok_isClosed_caps
  Caps_pack := @ok_Caps_pack
  Caps_run := @ok_Caps_run
  Caps_shift := @ok_Caps_shift
  Lower_chord := @ok_Lower_chord
  lower_wCenter := @ok_lower_wCenter
  Upper_chord := @ok_Upper_chord
  upper_wCenter := @ok_upper_wCenter
  Caps_chord := @ok_Caps_chord
  caps_wCenter := @ok_caps_wCenter
  lower_iff := @ok_lower_iff
  upper_iff := @ok_upper_iff
  lower_anchor := @ok_lower_anchor
  upper_anchor := @ok_upper_anchor
  caps_anchor := @ok_caps_anchor
  lower_read := @ok_lower_read
  Lower_le_length := @ok_Lower_le_length
  Upper_length_le := @ok_Upper_length_le
  displacement_sq_le := @ok_displacement_sq_le
  fix_shear := @ok_fix_shear
  defect_eq_zero_of_caps := @ok_defect_eq_zero_of_caps
  defect_le := @ok_defect_le
  defect_le_perturb := @ok_defect_le_perturb
  D_anchor := @ok_D_anchor
  Caps_eq_anchor := @ok_Caps_eq_anchor
  entropy_le_perturb := @ok_entropy_le_perturb
  dist_le_displacement := @ok_dist_le_displacement
  Caps_dist_lower := @ok_Caps_dist_lower
  Caps_dist_upper := @ok_Caps_dist_upper
  displacement_neg := @ok_displacement_neg

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

end
end
end
