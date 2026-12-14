import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PrimesRound
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.AngularRadial
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressurePL2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Defs.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

/- Embedding by all real linear coordinates into the product of extended real lines. -/
def evalMomentum (x : Plane) : Plane → EReal :=
  fun u => ↑⟪u, x⟫

/- Momentum space `𝓜`: the closure of planar momenta, retaining all linear coordinates. -/
def Momentum : Type := ↥(closure (range evalMomentum))

namespace Momentum

instance : TopologicalSpace Momentum := inferInstanceAs (TopologicalSpace ↥(closure _))

/- View a planar point in momentum space. -/
def of (x : Plane) : Momentum :=
  ⟨evalMomentum x, subset_closure (mem_range_self x)⟩

instance : Zero Momentum := ⟨of 0⟩

/- Extended real coordinate: pairing with a site `u`. -/
def coord (P : Momentum) : Plane → EReal := P.1

/- Horizontal coordinate. -/
abbrev s (P : Momentum) : EReal := P.coord (EuclideanSpace.single 0 1)

/- Vertical coordinate. -/
abbrev r (P : Momentum) : EReal := P.coord (EuclideanSpace.single 1 1)

/- Closed addition relation (allows even opposite infinities on a coordinate). -/
def SumsTo (X Y Z : Momentum) : Prop :=
  (X,Y,Z) ∈ closure (range (fun xy : Plane × Plane => (of xy.1, of xy.2, of (xy.1 + xy.2))))

end Momentum

structure SpectralAlgebra (k : Type) [Field k] (m : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  /- Spectrum at a tag: where passing fails. -/
  spec : ℕ → carrier → Set Momentum
  isClosed_spec (i : ℕ) (x : carrier) : IsClosed (spec i x)
  spec_bot (x : carrier) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : carrier} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : carrier} : spec i x ⊆ spec m x
  spec_last_eq_empty {x : carrier} : spec m x = ∅ ↔ x = 0
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : carrier) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_smul_subset (i : ℕ) (c : k) (x : carrier) : spec i (c • x) ⊆ spec i x
  /- Contrapositive product rule. -/
  product {i : ℕ} {x y : carrier} {P : Momentum} (h : P ∈ spec i (x * y)) :
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ spec (a + 1) x ∧ Y ∈ spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
  /- Spectral splitting across an affine cut. Also allows `u=0` (trivial splitting). -/
  split (u : Plane) (b : ℝ) : ∃ L R : carrier →ₗ[k] carrier,
    (∀ x, L x + R x = x) ∧
    (∀ i x, spec i (L x) ⊆ spec i x ∩ {P | P.coord u ≤ b}) ∧
    (∀ i x, spec i (R x) ⊆ spec i x ∩ {P | (b : EReal) ≤ P.coord u})

namespace SpectralAlgebra

instance instRing :
    {k : Type} → [inst : Field k] → {m : ℕ} → (self : SpectralAlgebra k m) → CommRing self.carrier :=
  @ring

instance instAlgebra :
    {k : Type} → [inst : Field k] → {m : ℕ} → (self : SpectralAlgebra k m) → Algebra k self.carrier :=
  @algebra

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

instance : CoeSort (SpectralAlgebra k m) Type := ⟨carrier⟩

/- Passing a tag. -/
def Pass (i : ℕ) (x : A) (P : Momentum) : Prop := P ∉ A.spec i x

/- Highest passed tag up to the cutoff `m`. -/
def tau (x : A) (P : Momentum) : ℕ :=
  open scoped Classical in Nat.findGreatest (A.Pass · x P) m

end SpectralAlgebra

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/Tent.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology

/- Horizontal slope (= site x-coordinate) and intercept. -/

structure Line where
  a : ℝ
  b : ℝ

def Line.eval (l : Line) (x : ℝ) := l.a * x + l.b

instance : CoeFun Line (fun _ ↦ ℝ → ℝ) := ⟨Line.eval⟩

namespace Line

theorem apply (l : Line) (x : ℝ) : l x = l.a * x + l.b := rfl
@[simp] theorem mk_apply (a b x : ℝ) : (Line.mk a b) x = a * x + b := rfl
@[simp] theorem apply_zero (l : Line) : l 0 = l.b := by simp [apply]

theorem continuous (l : Line) : Continuous l := by
  exact (continuous_const.mul continuous_id).add continuous_const

theorem mono {l : Line} (h : 0 ≤ l.a) : Monotone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonneg_left h' h) _

theorem anti {l : Line} (h : l.a ≤ 0) : Antitone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonpos_left h' h) _

def lower (l : Line) (r : ℝ) : Line := ⟨l.a, l.b - r⟩

@[simp] theorem lower_a (l : Line) (r : ℝ) : (l.lower r).a = l.a := rfl
@[simp] theorem lower_b (l : Line) (r : ℝ) : (l.lower r).b = l.b - r := rfl

@[simp] theorem lower_apply (l : Line) (r x : ℝ) : l.lower r x = l x - r :=
  (add_sub_assoc ..).symm

@[simp] theorem lower_zero (l : Line) : l.lower 0 = l := by cases l; simp [lower]

end Line

/- Two clauses. The decreasing clause consists of a distinguished
line (`row`, dominant at zero) and the `side` lines. -/
structure Tent where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  [ne : Nonempty I]
  head : I → Line
  row : Line
  side : J → Line
  head_pos : ∀ i, 0 < (head i).a
  row_neg : row.a < 0
  side_neg : ∀ j, (side j).a < 0
  head_neg : ∀ i, (head i).b < 0
  head_lt : ∀ i, (head i).b < row.b
  side_lt : ∀ j, (side j).b < row.b

instance instTentFinI :
    (self : Tent) → Fintype self.I :=
  @Tent.finI

instance instTentFinJ :
    (self : Tent) → Fintype self.J :=
  @Tent.finJ

instance instTentNe :
    ∀ (self : Tent), Nonempty self.I :=
  @Tent.ne

namespace Tent

variable (t : Tent) {x y : ℝ}

/- Increasing branch -/
def f (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.head · x)

def branch : Option t.J → Line
  | none => t.row
  | some j => t.side j

/- Decreasing branch -/
def g (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.branch · x)

/- Mask/read profile -/
def W (x : ℝ) : ℝ := min (t.f x) (t.g x)

theorem head_le (x : ℝ) (i : t.I) : t.head i x ≤ t.f x :=
  Finset.le_sup' (t.head · x) (Finset.mem_univ i)

theorem row_le (x : ℝ) : t.row x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ none)

theorem side_le (x : ℝ) (j : t.J) : t.side j x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ (some j))

theorem f_le : t.f x ≤ y ↔ ∀ i, t.head i x ≤ y := by simp [f]

theorem f_lt : t.f x < y ↔ ∀ i, t.head i x < y := by simp [f]

theorem g_le : t.g x ≤ y ↔ t.row x ≤ y ∧ ∀ j, t.side j x ≤ y := by simp [g, branch, Option.forall]

theorem g_lt : t.g x < y ↔ t.row x < y ∧ ∀ j, t.side j x < y := by simp [g, branch, Option.forall]

theorem continuous_f : Continuous t.f :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)

theorem continuous_g : Continuous t.g :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)

theorem continuous_W : Continuous t.W := t.continuous_f.min t.continuous_g

theorem f_mono : Monotone t.f := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.mono (t.head_pos i).le h)

theorem g_anti : Antitone t.g := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.anti (l := t.branch i) (by
    cases i with
    | none => exact t.row_neg.le
    | some j => exact (t.side_neg j).le) h)

theorem f_neg : t.f 0 < 0 := t.f_lt.mpr fun i ↦ by simpa using t.head_neg i
theorem f_lt_row : t.f 0 < t.row.b := t.f_lt.mpr fun i ↦ by simpa using t.head_lt i

@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le

@[simp] theorem W_zero : t.W 0 = t.f 0 := min_eq_left (by simpa using t.f_lt_row.le)

/- A horizontal cutoff used in the archimedean penalty estimate. -/
def ValidCut (d : ℝ) : Prop := 0 < d ∧ t.f d ≤ 0 ∧ t.f d ≤ t.g d

theorem exists_validCut : ∃ d, t.ValidCut d := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), t.ValidCut d := by
    have h₁ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < 0 :=
      t.continuous_f.continuousAt.eventually (gt_mem_nhds t.f_neg)
    have h₂ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < t.g d :=
      t.continuous_f.continuousAt.eventually_lt t.continuous_g.continuousAt
        (by simpa using t.f_lt_row)
    filter_upwards [self_mem_nhdsWithin, (h₁.and h₂).filter_mono nhdsWithin_le_nhds] with d hd h
    exact ⟨hd, h.1.le, h.2.le⟩
  exact h.exists

/- Global upper bound for the tent. -/
theorem W_le (x : ℝ) : t.W x ≤ t.row.b := by
  rcases le_total x 0 with h | h
  · exact (min_le_left _ _).trans ((t.f_mono h).trans t.f_lt_row.le)
  · exact (min_le_right _ _).trans ((t.g_anti h).trans (le_of_eq t.g_zero))

theorem ValidCut.nonpos {t : Tent} {d : ℝ} (h : t.ValidCut d) (hx : x ≤ d) :
    t.W x ≤ 0 :=
  (min_le_left _ _).trans ((t.f_mono hx).trans h.2.1)

/- Two straight lines supplied as the increasing and decreasing branches. -/
def straight (u v : Line) (hu : 0 < u.a) (hv : v.a < 0)
    (hneg : u.b < 0) (hlt : u.b < v.b) : Tent where
  I := Unit
  J := Empty
  head _ := u
  row := v
  side := fun i ↦ i.elim
  head_pos _ := hu
  row_neg := hv
  side_neg := fun i ↦ i.elim
  head_neg _ := hneg
  head_lt _ := hlt
  side_lt := fun i ↦ i.elim

@[simp] theorem f_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).f x = u x :=
  le_antisymm ((f_le _).mpr fun _ ↦ le_rfl) (head_le (straight u v hu hv hn hl) x ())

@[simp] theorem g_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).g x = v x :=
  le_antisymm ((g_le _).mpr ⟨le_rfl, fun i ↦ Empty.elim i⟩) (row_le (straight u v hu hv hn hl) _)

/- Lower all intercepts by `r`, the increasing branch by an additional `p`
and the non-row taps in the decreasing branch by an additional `q`.
Negative inputs are clipped to zero separately. -/
def damp (r p q : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0 + max p 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0 + max q 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  head_lt i := by
    simp only [Line.lower_b]
    linarith only [(t.head_lt i), le_max_right p 0]
  side_lt j := by
    simp only [Line.lower_b]
    linarith only [(t.side_lt j), le_max_right q 0]

/- Lower all intercepts by `r`, clipped below at zero. -/
def lower (r : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le (le_max_right _ _))
  head_lt i := sub_lt_sub_right (t.head_lt i) _
  side_lt j := sub_lt_sub_right (t.side_lt j) _

@[simp] theorem lower_zero : t.lower 0 = t := by simp [lower]; rfl

@[simp] theorem f_lower (r x : ℝ) : (t.lower r).f x = t.f x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem g_lower (r x : ℝ) : (t.lower r).g x = t.g x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [g_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem W_lower (r x : ℝ) : (t.lower r).W x = t.W x - max r 0 := by
  simp [W, sub_eq_add_neg, min_add_add_right]

end Tent

/- A finite family of sensors, the masks `tent` applied to the respective
signals `z` on labels `L`. -/
structure Sensors (R L : Type) where
  I : Type
  [fin : Fintype I]
  tent : I → Tent
  z : I → L → R

instance instSensorsFin :
    {R L : Type} → (self : Sensors R L) → Fintype self.I :=
  @Sensors.fin

namespace Sensors

variable {R R' L : Type} (S T : Sensors R L)

def empty : Sensors R L := ⟨Empty, Empty.elim, Empty.elim⟩

def append : Sensors R L where
  I := S.I ⊕ T.I
  tent := Sum.elim S.tent T.tent
  z := Sum.elim S.z T.z

instance : Append (Sensors R L) := ⟨append⟩

/- Lower sensors individually, with negative inputs clipped to zero. -/
def lower (r : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).lower (r i)
  z := S.z

@[simp] theorem lower_zero : S.lower (fun _ => 0) = S := by simp [lower]; rfl

/- See `Tent.damp`. -/
def damp (r p q : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).damp (r i) (p i) (q i)
  z := S.z

def map (f : R → R') : Sensors R' L where
  I := S.I
  tent := S.tent
  z i := f ∘ S.z i

/- Family contains this sensor. -/
def Has (z : L → R) (t : Tent) : Prop := ∃ i, S.z i = z ∧ S.tent i = t

@[simp] theorem has (i : S.I) : S.Has (S.z i) (S.tent i) := ⟨i, rfl, rfl⟩

variable {S} {z : L → R} {t : Tent}

theorem Has.inl (h : S.Has z t) : (S ++ T).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inl i, rfl, rfl⟩

theorem Has.inr (h : S.Has z t) : (T ++ S).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inr i, rfl, rfl⟩

theorem Has.map (f : R → R') (h : S.Has z t) : (S.map f).Has (f ∘ z) t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨i, rfl, rfl⟩

variable (S)

theorem lower_append (r : S.I → ℝ) (r' : T.I → ℝ) :
    (S ++ T).lower (Sum.elim r r') = S.lower r ++ T.lower r' := by
  change (S.append T).lower _ = (S.lower r).append _
  unfold append lower
  congr 1
  funext i
  cases i <;> rfl

theorem sum_append {M : Type*} [AddCommMonoid M] (f : (S ++ T).I → M) :
    ∑ i, f i = (∑ i, f (Sum.inl i)) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type _

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/Mask.lean -/
section

/- # Sensor as mask -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor

/- Line as an affine facet on the plane. -/
def Line.pair (l : Line) : Pair := ⟨l.a • axis, l.b⟩

@[simp] lemma Line.pair_apply (l : Line) (P : Plane) : l.pair P = l (P 0) := by
  simp [pair, apply, real_inner_smul_left]

@[simp] lemma Line.pair_site (l : Line) : l.pair.site = l.a • axis := rfl
@[simp] lemma Line.pair_b (l : Line) : l.pair.b = l.b := rfl

lemma Line.pair_lower (l : Line) (r : ℝ) :
    (l.lower r).pair = l.pair + ⟨0, -r⟩ := by
  apply Pair.ext <;> simp [sub_eq_add_neg]

namespace Tent

variable (t : Tent)

/- Two-clause mask: increasing branch is the head clause,
decreasing branch the unique side clause. -/
abbrev mask : Mask where
  Y := Unit
  I := t.I
  J _ := t.J
  row _ := t.row.pair
  head i := (t.head i).pair
  side _ j := (t.side j).pair
  head_lt i _ := t.head_lt i
  side_lt _ j := t.side_lt j

@[simp] lemma mask_headProfile (P : Plane) :
    t.mask.headProfile P = t.f (P 0) := by
  simp [Mask.headProfile, mask, f, finSup_eq_sup']

@[simp] lemma mask_sideProfile (y) (P : Plane) :
    t.mask.sideProfile y P = t.g (P 0) := by
  apply eq_of_forall_ge_iff
  intro
  simp [Mask.sideProfile, Option.forall, g_le, mask, Mask.sideFacet]

@[simp] lemma mask_profile (P : Plane) :
    t.mask.profile P = t.W (P 0) := by
  apply eq_of_forall_le_iff
  intro
  simp [Mask.profile, Option.forall, W, Mask.clause]

lemma mask_neg : t.mask.profile 0 < 0 := by simpa using t.f_neg

lemma mask_lower (r : ℝ) : (t.lower r).mask = t.mask.shift (-max r 0) := by
  simp [Mask.shift, mask, lower, Line.pair_lower]

end Tent

namespace Sensors

variable {R L : Type} (S : Sensors R L)

abbrev masks (i : S.I) : Mask := (S.tent i).mask

lemma neg (i : S.I) : (S.masks i).profile 0 < 0 :=
  (S.tent i).mask_neg

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Defs.lean -/
section

/- # Normalized pressure over centered labels

For applications of the mask bounds to classical data (sensors, probes).
The input of each mask is a genuine signal on labels; all rows are those
introduced by the masks themselves. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L α : Type} [CommRing R] [Field K] [Finite α]

/- Bose system applying a family of masks to genuine signals.
The base classical data is `V` (always with implicit centering). -/
abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))

/- Pressure less dummy costs (including base). A real number when labels
are nonempty, scale positive, and all masks have profile negative at zero;
otherwise may use the dummy value `0` from `EReal.toReal`. -/
def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/Defs.lean -/
section

/- # Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. Here we equip a sensor family with labels and a
price, and pass to the barred limit. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

/- Fixed barred limit: an ultrafilter on `t` tending to infinity. -/
abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)

lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _

lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le

namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor

variable {R L A : Type} (S : Sensors R L)

/- Total dummy subtraction. -/
def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t

variable [CommRing R] (V : View Plane L)

abbrev bose := V.maskBose S.masks S.z

variable [Finite L] [Field A] (P : Pricing R A)

/- Normalized pressure: after dummy subtraction; still includes
the base price of the centered label tensor. -/
def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z

/- Barred normalized pressure (same convention). -/
def bar : ℝ := limUnder barFilter (S.price V P)

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Local.lean -/
section

/- # Coefficient ring for local tag certificates

At a finite place we can construct certificates over the valuation ring in
the number field itself. (In particular we can use the same thermal fields
as in product-formula variations; no completion morphisms needed.) Package
a few corollaries of the place API in these terms. -/

noncomputable section

open NumberField IsLocalRing WithZero

namespace OAI.NumberTheory.Transcendence.Arith.FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/- Valuation ring at a finite place. -/
abbrev whole : ValuationSubring K := (v.valuation K).valuationSubring

lemma abv_whole_le_one (x : v.whole) : v.abv (x : K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr x.property

/- Inclusion of global integers into the coefficient ring. -/
def toWhole : 𝓞 K →+* v.whole :=
  (algebraMap (𝓞 K) K).codRestrict _ fun x => v.valuation_le_one x

@[simp] lemma coe_toWhole (x : 𝓞 K) : (v.toWhole x : K) = x := rfl

lemma residue_toWhole_eq_zero (x : 𝓞 K) :
    residue _ (v.toWhole x) = 0 ↔ x ∈ v.asIdeal := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact v.valuation_lt_one_iff_mem (K := K) x

/- At unramified places, congruence mod the maximal ideal implies congruence mod `p`. -/
lemma resPrime_dvd_whole (he : v.e = 1) (x : v.whole) (hx : residue _ x = 0) :
    (v.resPrime.val : v.whole) ∣ x := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← exp_zero] at hx
  apply (Valuation.valuationSubring.integers _).dvd_of_le
  rw [map_natCast, valuation_resPrime, he, Nat.cast_one]
  change v.valuation K (x : K) ≤ _
  generalize v.valuation K (x : K) = z at hx ⊢
  by_cases hz : z = 0
  · simp [hz]
  rw [← exp_log hz, exp_lt_exp] at hx
  rw [← exp_log hz, exp_le_exp]
  omega

end OAI.NumberTheory.Transcendence.Arith.FinPlace

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Window.lean -/
section

/- # Window containing the peak region of a sensor -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/- Conditions ensuring the tent has strictly negative profile outside a window
and is strictly below a peak bound. Require room at the left endpoint to use
it as a cutoff (`Tent.ValidCut`) for this and neighboring tents. -/
structure Tent.Window (t : Tent) (d u peak : ℝ) : Prop where
  pos : 0 < d
  lt : d < u
  f_neg : t.f d < 0
  f_lt : t.f d < t.g d
  g_neg : t.g u < 0
  bound (s : ℝ) : t.W s < peak

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Path.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L : Type} [CommRing R]

/- Sequence of mask steps from `T` to `U`, including the old rows via `e`, with
cumulative normalized cost ≤ `ε`. -/
inductive Path : {X Y : Type} → (T : Bose R L X) → (U : Bose R L Y) → (e : X → Y) → (ε : ℝ) → Prop
  | refl {X} (T : Bose R L X) {ε} (h : 0 ≤ ε) : Path T T id ε
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {g : PL} {ε}
      (hr : T.Read z g) (h : M.profile 0 < g 0)
      (bound : ∀ t : ℝ, 0 < t → ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
      Path T (T.mask M z) Sum.inl ε
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d ε δ}
      (h : Path T U e ε) (h' : Path U V d δ) : Path T V (d ∘ e) (ε + δ)

variable {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε δ : ℝ}

lemma Path.mono (h : T.Path U e ε) (hle : ε ≤ δ) : T.Path U e δ := by
  simpa using h.trans (.refl _ (sub_nonneg.mpr hle))

lemma Path.embeds (h : T.Path U e ε) : T.Embeds U e := by
  induction h with
  | refl => exact .refl _
  | mask M => exact (embeds_addRows _ M.row).trans (embeds_addTaps _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'

lemma Path.finite [hx : Finite X] (h : T.Path U e ε) : Finite Y := by
  revert hx
  induction h with
  | refl => intro hx; infer_instance
  | mask => intro hx; infer_instance
  | trans _ _ ih ih' =>
    intro hx
    have := ih
    exact ih'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Bend.lean -/
section

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter Set
open scoped Topology

/- Finite family of affine functions used to bend a clause. The `main` one is intended to have
highest intercept. -/
structure Bend where
  I : Type
  [fin : Fintype I]
  center : I → ℝ
  slope : I → ℝ
  intercept : I → ℝ
  main : I

instance instBendFin :
    (self : Bend) → Fintype self.I :=
  @Bend.fin

namespace Bend

variable (b : Bend)

instance : Nonempty b.I := ⟨b.main⟩

def piece (θ : b.I → ℝ) (i : b.I) (s : ℝ) : ℝ :=
  b.slope i * s + (b.intercept i + θ i)

/- Properties to maintain under perturbations θ. -/
structure Valid (d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  center_mem (i) : b.center i ∈ Icc d u
  slope_mem (i) : b.slope i ∈ Ioo 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ioo 0 η
  top (i) (hi : i ≠ b.main) :
    b.intercept i + θ i < b.intercept b.main + θ b.main
  close (i) {s} (hs : s ∈ Icc d u)
    (hmax : ∀ j, b.piece θ j s ≤ b.piece θ i s) :
    |Real.log s - Real.log (b.center i)| ≤ ρ

private lemma tangent_close {κ δ x y s v e e' : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (hnear : dist s x < δ / 2)
    (he : e' - e < κ * δ ^ 2 / 2)
    (h : κ * (2 * x) * s + (κ * (v - x ^ 2) + e) ≤
      κ * (2 * y) * s + (κ * (v - y ^ 2) + e')) :
    dist s y < δ := by
  rw [Real.dist_eq] at hnear ⊢
  have h₁ : (s - x) ^ 2 < (δ / 2) ^ 2 := sq_lt_sq.mpr (lt_of_lt_of_le hnear (le_abs_self _))
  rw [← abs_of_pos hδ, ← sq_lt_sq]
  apply lt_of_mul_lt_mul_left _ hκ.le
  linarith [mul_lt_mul_of_pos_left h₁ hκ, mul_nonneg hκ.le (sq_nonneg δ)]

/- Construct a bend valid also after small perturbations. -/
lemma exists_valid {d u ρ η : ℝ}
    (hd : 0 < d) (hu : d ≤ u) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ b : Bend, ∀ᶠ θ in 𝓝 0, b.Valid d u ρ η θ := by
  have hc : IsCompact (Icc d u) := isCompact_Icc
  have hcl : ContinuousOn Real.log (Icc d u) :=
    continuousOn_id.log fun _ hx => (hd.trans_le hx.1).ne'
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hcl) _ hρ
  obtain ⟨t, ht, htfin, ht'⟩ := hc.finite_cover_balls (half_pos hδ)
  let T := insert d t
  have htT : T ⊆ Icc d u := insert_subset_iff.mpr ⟨left_mem_Icc.mpr hu, ht⟩
  let := (htfin.insert d).fintype
  -- Tangents to κ * (v + s^2) at the points of T
  let v := u ^ 2 + 1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨κ, hκ, hκ'⟩ := exists_between (div_pos hη hv)
  have hκη := (lt_div_iff₀ hv).mp hκ'
  let b : Bend := {
    I := T
    center := fun i => i.val
    slope := fun i => κ * (2 * i.val)
    intercept := fun i => κ * (v - i.val ^ 2)
    main := ⟨d, mem_insert _ _⟩ }
  have hc' (i : b.I) : b.center i ∈ Icc d u := htT i.property
  have hp (i : b.I) : 0 < b.center i := hd.trans_le (hc' i).1
  have hs (i : b.I) : b.slope i ∈ Ioo 0 η := by
    change κ * (2 * b.center i) ∈ _
    refine ⟨mul_pos hκ (by have := hp i; positivity),
      (mul_le_mul_of_nonneg_left ?_ hκ.le).trans_lt hκη⟩
    dsimp only [v]
    linarith [(hc' i).2, sq_nonneg (u - 1)]
  have cont (i : b.I) :
      ContinuousAt (fun θ : b.I → ℝ => b.intercept i + θ i) 0 :=
    continuousAt_const.add (continuous_apply i).continuousAt
  have ei : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, b.intercept i + θ i ∈ Ioo 0 η := by
    rw [eventually_all]
    intro i
    apply (cont i).eventually
    apply isOpen_Ioo.mem_nhds
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) ∈ _
    refine ⟨mul_pos hκ (sub_pos.mpr <|
      (pow_le_pow_left₀ (hp i).le (hc' i).2 2).trans_lt (lt_add_one _)),
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hκ.le).trans_lt hκη⟩
  have et : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, i ≠ b.main →
      b.intercept i + θ i < b.intercept b.main + θ b.main := by
    simp only [eventually_all]
    intro i hi
    apply (cont i).eventually_lt (cont b.main)
    have hci : d < b.center i := (hc' i).1.lt_of_ne (fun he => hi (Subtype.ext he.symm))
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) < κ * (v - d ^ 2)
    gcongr
  have eδ : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i j, θ i - θ j < κ * δ ^ 2 / 2 := by
    simp only [eventually_all]
    intro i j
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simp only [Pi.zero_apply, sub_self]
    positivity
  refine ⟨b, ?_⟩
  filter_upwards [ei, et, eδ] with θ he ht₀ heδ
  refine ⟨hc', hs, he, ht₀, ?_⟩
  intro i s hsi hm
  obtain ⟨x, hx, hnear⟩ := mem_iUnion₂.mp (ht' hsi)
  let j : b.I := ⟨x, mem_insert_of_mem _ hx⟩
  rw [← Real.dist_eq]
  exact (hlog s hsi _ (hc' i)
    (tangent_close hκ hδ hnear (heδ i j) (hm j))).le

/- Actual bend value. -/
def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s

lemma piece_le_value (θ) (i) (s) : b.piece θ i s ≤ b.value θ s :=
  Finset.le_sup' (fun j => b.piece θ j s) (Finset.mem_univ i)

lemma exists_active (θ) (s) : ∃ i, b.value θ s = b.piece θ i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b.piece θ i s)
  exact ⟨i, hi⟩

variable {b} {θ φ : b.I → ℝ}

lemma value_loss {s : ℝ} {i : b.I} (hi : b.value θ s = b.piece θ i s) :
    b.value θ s - b.value φ s ≤ θ i - φ i := by
  rw [hi]
  calc
    _ ≤ _ := sub_le_sub_left (b.piece_le_value φ i s) _
    _ = _ := by unfold piece; ring

lemma Valid.value_mem {d u ρ η s : ℝ} (h : b.Valid d u ρ η θ) (hs : 0 ≤ s) :
    b.value θ s ∈ Ioo 0 (η * (s + 1)) := by
  obtain ⟨i, hi⟩ := b.exists_active θ s
  rw [hi, mul_add, mul_one]
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (h.slope_mem i).1.le hs) (h.intercept_mem i).1, add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (h.slope_mem i).2.le hs)
      (h.intercept_mem i).2⟩

end Bend

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Change.lean -/
section

/- # Changing ring or labels in a masked system -/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R S L L' X α : Type} [CommRing R] [CommRing S]

namespace Mask

variable (M : Mask) (j : M.Y → X) (z : Signal R L X)

lemma map_tapSig (φ : R →+* S) (i : M.Tap) :
    Signal.map φ (M.tapSig j z i) = M.tapSig j (Signal.map φ z) i := by
  cases i <;> simp [tapSig]

lemma comap_tapSig (f : L' → L) (i : M.Tap) :
    Signal.comap f (M.tapSig j z i) = M.tapSig j (Signal.comap f z) i := by
  cases i <;> simp [tapSig]

end Mask

variable [Finite α]

namespace Bose

variable (T : Bose R L X) (M : α → Mask) (z : α → Signal R L X)

lemma map_masks (φ : R →+* S) :
    (T.masks M z).map φ = (T.map φ).masks M (fun i => Signal.map φ (z i)) := by
  dsimp [map, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.map_tapSig, Signal.map_rename]

lemma comap_masks (f : L' → L) :
    (T.masks M z).comap f = (T.comap f).masks M (fun i => Signal.comap f (z i)) := by
  dsimp [comap, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.comap_tapSig, Signal.comap_rename]

end Bose

namespace View

variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma map_maskBose (φ : R →+* S) :
    (V.maskBose M x).map φ = V.maskBose M (fun i => φ ∘ x i) := by
  have : (Bose.empty R V).map φ = Bose.empty S V := by
    dsimp [Bose.empty, Bose.map]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.map_masks, this]

lemma comap_maskBose (f : L' → L) :
    (V.maskBose M x).comap f = (V.comap f).maskBose M (fun i => x i ∘ f) := by
  have : (Bose.empty R V).comap f = Bose.empty R (V.comap f) := by
    dsimp [Bose.empty, Bose.comap]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.comap_masks, this]

end View

namespace Pricing

variable {K : Type} [Field K] [Finite L]

lemma maskPrice_eq (P : Pricing R K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x =
      ((V.maskBose M x).press P t - (∑ᶠ i, (M i).dummy t : ℝ)).toReal := by
  simp [maskPrice, Bose.normPress, View.maskBose]

lemma maskPrice_comap [Bose.Law] [Finite L']
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (e : L' ≃ L) :
    P.maskPrice t (V.comap e) M (fun i => x i ∘ e) = P.maskPrice t V M x := by
  have h := (Bose.Law.at_scale P ht).press_comap (V.maskBose M x) e 1
  rw [map_one] at h
  rw [maskPrice_eq, maskPrice_eq, ← View.comap_maskBose, h]

lemma maskPrice_map (P : Pricing S K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (φ : R →+* S) :
    P.maskPrice t V M (fun i => φ ∘ x i) = (P.comp φ).maskPrice t V M x := by
  rw [maskPrice_eq, maskPrice_eq, ← View.map_maskBose, Bose.press_map]

end Pricing

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Momentum.lean -/
section

/- # Topology and linear coordinates of momentum space

We use ordinary topology of a compact subspace of a product. Note that since the indexing
is uncountable, it's important not to rely on sequential compactness. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Filter Topology
open scoped RealInnerProductSpace

instance : T2Space Momentum := inferInstanceAs (T2Space ↥(closure (range evalMomentum)))
instance : CompactSpace Momentum := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

@[simp] lemma of_zero : of 0 = 0 := rfl

@[simp] lemma of_coord (x u : Plane) : (of x).coord u = ↑⟪u, x⟫ := rfl

@[simp] lemma of_s (x : Plane) : (of x).s = (x 0 : EReal) := by
  simp [s, EuclideanSpace.inner_single_left]

@[simp] lemma of_r (x : Plane) : (of x).r = (x 1 : EReal) := by
  simp [r, EuclideanSpace.inner_single_left]

@[simp] lemma zero_coord (u : Plane) : (0 : Momentum).coord u = 0 := by
  rw [← of_zero, of_coord, inner_zero_right, EReal.coe_zero]

@[simp] lemma zero_s : (0 : Momentum).s = 0 := zero_coord _
@[simp] lemma zero_r : (0 : Momentum).r = 0 := zero_coord _

lemma ext {P Q : Momentum} (h : ∀ u, P.coord u = Q.coord u) : P = Q :=
  Subtype.ext (funext h)

lemma continuous_coord (u : Plane) : Continuous (fun P : Momentum => P.coord u) :=
  (continuous_apply u).comp continuous_subtype_val

lemma continuous_s : Continuous s := continuous_coord _
lemma continuous_r : Continuous r := continuous_coord _

lemma continuous_of : Continuous of :=
  (continuous_pi (fun _ => continuous_coe_real_ereal.comp
    (continuous_const.inner continuous_id))).subtype_mk _

lemma denseRange_of : DenseRange of := fun P => by
  apply closure_subtype.mpr
  change P.coord ∈ closure (coord '' range of)
  rw [← range_comp]
  exact P.2

lemma of_injective : Function.Injective of := by
  intro x y h
  have h0 := congrArg s h
  have h1 := congrArg r h
  simp only [of_s, of_r, EReal.coe_eq_coe_iff] at h0 h1
  ext i
  fin_cases i <;> assumption

@[simp] lemma coord_zero (P : Momentum) : P.coord 0 = 0 := by
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) continuous_const) ?_
  simp

lemma coord_neg (P : Momentum) (u : Plane) : P.coord (-u) = - P.coord u := by
  refine denseRange_of.induction_on P
    (isClosed_eq (continuous_coord _) (continuous_coord _).neg) ?_
  simp

lemma coord_smul (P : Momentum) (a : ℝ) (u : Plane) :
    P.coord (a • u) = a * P.coord u := by
  have c : Continuous fun Q : Momentum => (a : EReal) * Q.coord u :=
    continuous_iff_continuousAt.mpr fun _ =>
      EReal.Tendsto.const_mul ((continuous_coord u).tendsto _) (by simp) (by simp)
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) c) ?_
  simp [real_inner_smul_left]

/- Separation by a coordinate threshold, with nonnegative threshold if one allows swapping
the points. -/
lemma exists_separating_cut {P Q : Momentum} (h : P ≠ Q) :
    ∃ (u : Plane) (b : ℝ), 0 ≤ b ∧
      ((P.coord u < b ∧ (b : EReal) < Q.coord u) ∨
       (Q.coord u < b ∧ (b : EReal) < P.coord u)) := by
  obtain ⟨u, hu⟩ : ∃ u, P.coord u < Q.coord u := by
    by_contra! hf
    refine h (ext fun u => le_antisymm ?_ (hf u))
    simpa only [coord_neg, EReal.neg_le_neg_iff] using hf (-u)
  obtain ⟨b, hp, hq⟩ := EReal.exists_between_coe_real hu
  rcases le_total 0 b with hb | hb
  · exact ⟨u, b, hb, Or.inl ⟨hp, hq⟩⟩
  · refine ⟨-u, -b, neg_nonneg.mpr hb, Or.inr ?_⟩
    simpa only [coord_neg, EReal.coe_neg, EReal.neg_lt_neg_iff] using And.intro hq hp

lemma isClosed_sumsTo :
    IsClosed {q : Momentum × Momentum × Momentum | q.1.SumsTo q.2.1 q.2.2} :=
  isClosed_closure

lemma sumsTo_of (x y : Plane) : (of x).SumsTo (of y) (of (x + y)) :=
  subset_closure ⟨(x,y), rfl⟩

variable {X Y Z : Momentum}

lemma SumsTo.induction {p : Momentum → Momentum → Momentum → Prop} (h : X.SumsTo Y Z)
    (hc : IsClosed {v : Momentum × Momentum × Momentum | p v.1 v.2.1 v.2.2})
    (hf : ∀ x y, p (of x) (of y) (of (x + y))) : p X Y Z := by
  refine closure_minimal ?_ hc h
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact hf x y

lemma SumsTo.symm (h : X.SumsTo Y Z) : Y.SumsTo X Z := by
  refine h.induction (p := fun a b c => b.SumsTo a c) ?_ ?_
  · exact isClosed_sumsTo.preimage (by fun_prop :
      Continuous fun q : Momentum × Momentum × Momentum => (q.2.1, q.1, q.2.2))
  · exact fun x y => add_comm y x ▸ sumsTo_of y x

lemma SumsTo.coord_add (h : X.SumsTo Y Z) (u : Plane)
    (h₁ : X.coord u ≠ ⊤ ∨ Y.coord u ≠ ⊥) (h₂ : X.coord u ≠ ⊥ ∨ Y.coord u ≠ ⊤) :
    Z.coord u = X.coord u + Y.coord u := by
  have hc : ContinuousAt (fun z => z.1.coord u + z.2.1.coord u) (X, Y, Z) :=
    (EReal.continuousAt_add h₁ h₂).comp (by
      apply Continuous.continuousAt
      exact ((continuous_coord u).comp continuous_fst).prodMk
        ((continuous_coord u).comp (continuous_fst.comp continuous_snd)) : ContinuousAt
      (fun z => (z.1.coord u, z.2.1.coord u)) (X, Y, Z))
  refine tendsto_nhds_unique_of_frequently_eq
    (((continuous_coord u).comp (continuous_snd.comp continuous_snd)).tendsto _)
    hc ((mem_closure_iff_frequently.mp h).mono ?_)
  rintro _ ⟨_, rfl⟩
  simp [inner_add_right]

@[simp] lemma sumsTo_zero_right : X.SumsTo 0 Z ↔ Z = X := by
  constructor
  · intro h
    apply Momentum.ext; intro u
    simpa using h.coord_add u (by simp) (by simp)
  · rintro rfl
    refine denseRange_of.induction_on Z ?_ ?_
    · exact isClosed_sumsTo.preimage (by fun_prop :
        Continuous fun P : Momentum => (P, (0 : Momentum), P))
    · intro x
      simpa using sumsTo_of x 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Profile.lean -/
section

/- # Continuous extension of piecewise linear profiles to momentum space -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PL
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Momentum Filter

private lemma cont_add (c : ℝ) : Continuous (fun x : EReal => x + c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (EReal.continuousAt_add (p := (x,c)) (by simp) (by simp)).tendsto.comp
    (continuousAt_id.prodMk_nhds tendsto_const_nhds)

private lemma exists_extension (f : PL) :
    ∃ g : Momentum → EReal, Continuous g ∧ ∀ x, g (of x) = f x := by
  induction f using PL.induction with
  | pair a =>
    refine ⟨fun P => P.coord a.site + a.b,
      (cont_add _).comp (continuous_coord _), fun x => ?_⟩
    simp [Pair.apply_def]
  | sup f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.sup cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_max]⟩
  | inf f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.inf cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_min]⟩

/- Extension to momentum space. -/
def eval (f : PL) : Momentum → EReal := (exists_extension f).choose

lemma continuous_eval (f : PL) : Continuous f.eval :=
  (exists_extension f).choose_spec.1

@[simp] lemma eval_of (f : PL) (x : Plane) : f.eval (of x) = f x :=
  (exists_extension f).choose_spec.2 x

lemma eval_origin (f : PL) : f.eval 0 = f 0 := eval_of _ _

lemma eval_eq (f : PL) {g : Momentum → EReal} (cg : Continuous g) (h : ∀ x, (f x : EReal) = g (of x))
    (P : Momentum) : f.eval P = g P :=
  denseRange_of.induction_on P (isClosed_eq f.continuous_eval cg) fun x => (eval_of f x).trans (h x)

@[simp] lemma eval_pair (a : Pair) (P : Momentum) :
    a.pl.eval P = P.coord a.site + a.b :=
  eval_eq _ ((cont_add _).comp (continuous_coord _)) (by simp [Pair.apply_def]) P

@[simp] lemma eval_const (c : ℝ) (P : Momentum) : (PL.const c).eval P = c :=
  eval_eq _ continuous_const (by simp) P

@[simp] lemma eval_zero (P : Momentum) : (0 : PL).eval P = 0 := eval_const 0 P

lemma eval_mono {f g : PL} (h : f ≤ g) (P : Momentum) : f.eval P ≤ g.eval P := by
  refine denseRange_of.induction_on P (isClosed_le f.continuous_eval g.continuous_eval) ?_
  simpa only [eval_of, EReal.coe_le_coe_iff]

@[simp] lemma eval_sup (f g : PL) (P : Momentum) :
    (f ⊔ g).eval P = max (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.sup g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_max]) P

@[simp] lemma eval_inf (f g : PL) (P : Momentum) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.inf g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_min]) P

@[simp] lemma eval_neg (f : PL) (P : Momentum) : (-f).eval P = - f.eval P :=
  eval_eq _ f.continuous_eval.neg (by simp) P

@[simp] lemma eval_smul (f : PL) (c : ℝ) (P : Momentum) :
    (c • f).eval P = c * f.eval P := by
  have hc : Continuous fun X => (c : EReal) * f.eval X :=
    continuous_iff_continuousAt.mpr fun X =>
      EReal.Tendsto.const_mul (f.continuous_eval.tendsto X) (by simp) (by simp)
  exact eval_eq _ hc (by simp) P

lemma eval_add_const (f : PL) (c : ℝ) (P : Momentum) :
    (f + PL.const c).eval P = f.eval P + c :=
  eval_eq _ ((cont_add _).comp f.continuous_eval) (by simp) P

end OAI.NumberTheory.ExtendedRiemannHypothesis.PL

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Raw.lean -/
section

/- # Passing from a spectral ring to a virtual spectral algebra

For the transfer argument, we'll obtain spectra initially on a ring. Their zero kernel
(the ideal of elements with empty last spectrum) need not be trivial. This file isolates
the quotient step. We'll apply it once, directly on a ring of suitable *sequences* of signals;
thus we don't have to form an explicit quotient at each ultraproduct index. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/- Common spectral structure in the compactness argument, both before and after passage to
the limit. -/
structure Spectra (π : R →+* k) (L : Type) (m : ℕ) (B : Type) [CommRing B] where
  label : (L → R) →+* B
  spec : ℕ → B → Set Momentum
  spec_bot (x : B) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : B} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : B} : spec i x ⊆ spec m x
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : B) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_scalar (i : ℕ) (c : R) (x : B) : spec i (label (fun _ => c) * x) ⊆ spec i x
  spec_kernel {f : L → R} (h : π ∘ f = 0) : spec m (label f) = ∅

namespace Spectra

variable [CommRing B] (s : Spectra π L m B)

lemma spec_zero (i : ℕ) : s.spec i 0 = ∅ := by
  apply subset_empty_iff.mp
  rw [← map_zero s.label]
  exact (s.spec_subset_last i).trans (s.spec_kernel (by ext; simp)).subset

lemma spec_neg (i : ℕ) (x : B) : s.spec i (-x) = s.spec i x := by
  have h (x : B) : s.spec i (-x) ⊆ s.spec i x := by
    have hy : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
    simpa only [hy, map_neg, map_one, neg_mul, one_mul] using s.spec_scalar i (-1) x
  exact (h x).antisymm (by simpa only [neg_neg] using h (-x))

lemma spec_sub (i : ℕ) (x y : B) : s.spec i (x - y) ⊆ s.spec i x ∪ s.spec i y := by
  simpa only [sub_eq_add_neg, s.spec_neg] using s.spec_add i x (-y)

lemma spec_sum {ι : Type} (i : ℕ) (t : Finset ι) (f : ι → B)
    {P : Momentum} (h : P ∈ s.spec i (∑ j ∈ t, f j)) : ∃ j ∈ t, P ∈ s.spec i (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.spec_zero] at h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases s.spec_add _ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

/- Spectra in disjoint sets: summing cannot cause cancellation. -/
lemma subset_sum_of_disjoint {x y : B}
    (h : Disjoint (s.spec m x) (s.spec m y)) (j : ℕ) :
    s.spec j x ⊆ s.spec j (x + y) := by
  intro P hx
  have hs := s.spec_sub j (x + y) y
  rw [add_sub_cancel_right] at hs
  exact (hs hx).resolve_right fun hy =>
    Set.disjoint_left.mp h (s.spec_subset_last _ hx) (s.spec_subset_last _ hy)

def Product : Prop :=
  ∀ (i : ℕ) (x y : B) (P : Momentum), P ∈ s.spec i (x * y) →
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)

/- Components across a cut. We require an additive, scalar-closed relation giving a splitting
of each ring element; we will get actual linear operators after quotienting. -/
structure Split (u : Plane) (b : ℝ) where
  rel : B → B → Prop
  add {x y x' y' : B} : rel x y → rel x' y' → rel (x + x') (y + y')
  scalar (c : R) {x y : B} :
    rel x y → rel (s.label (fun _ => c) * x) (s.label (fun _ => c) * y)
  total (x : B) : ∃ y z, rel y z ∧ y + z = x
  fst (i : ℕ) {x y : B} : rel x y →
    s.spec i x ⊆ s.spec i (x + y) ∩ {P | P.coord u ≤ b}
  snd (i : ℕ) {x y : B} : rel x y →
    s.spec i y ⊆ s.spec i (x + y) ∩ {P | (b : EReal) ≤ P.coord u}

variable {s} {u : Plane} {b : ℝ}

lemma Split.sub (d : s.Split u b) {x y x' y' : B}
    (h : d.rel x y) (h' : d.rel x' y') : d.rel (x - x') (y - y') := by
  have he : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
  simpa only [sub_eq_add_neg, he, map_neg, map_one, neg_mul, one_mul]
    using! d.add h (d.scalar (-1) h')

def Split.reverse (d : s.Split (-u) (-b)) : s.Split u b where
  rel x y := d.rel y x
  add h h' := d.add h h'
  scalar c _ _ h := d.scalar c h
  total x := by
    obtain ⟨y, z, h, e⟩ := d.total x
    exact ⟨z, y, h, (add_comm z y).trans e⟩
  fst i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.snd i h
  snd i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.fst i h

/- ### Passing to the quotient

The product rule ensures we have a null ideal. We then get a label map from
`L → k` on the quotient, endowing it with a `k`-algebra structure. Spectra descend
using the addition rule. Any splitting descends too: the total additive relation
becomes single-valued on the quotient because a null input has null components
(by the subset hypotheses); the relation thus supplies linear maps. For most of
the argument we just assume a ring surjection with the given kernel. -/

def nullIdeal (h : s.Product) : Ideal B := {
  carrier := {x | s.spec m x = ∅}, add_mem' {a b} ha hb := by
    refine subset_empty_iff.mp ((s.spec_add m a b).trans ?_)
    change s.spec m a = ∅ at ha
    change s.spec m b = ∅ at hb
    rw [ha, hb, union_empty]
  zero_mem' := s.spec_zero _
  smul_mem' c x hx := by
    apply subset_empty_iff.mp
    intro P hP
    obtain ⟨_, _, _, _, _, _, hy, _⟩ := h m c x P hP
    exact ((show s.spec m x = ∅ from hx).subset (s.spec_subset_last _ hy)).elim }

variable {Q : Type} [CommRing Q] {q : B →+* Q}
  (surj : Function.Surjective q) (kernel : ∀ x, q x = 0 ↔ s.spec m x = ∅)

include kernel in
private lemma quotient_label (hπ : Function.Surjective π) :
    ∃ φ : (L → k) →+* Q, ∀ f, φ (π ∘ f) = q (s.label f) := by
  let r : (L → R) →+* (L → k) := RingHom.pi fun i => π.comp (Pi.evalRingHom _ i)
  have hr : Function.Surjective r := by
    intro f
    choose g hg using fun i => hπ (f i)
    exact ⟨g, funext hg⟩
  have hk : RingHom.ker r ≤ RingHom.ker (q.comp s.label) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    exact (kernel _).mpr (s.spec_kernel hf)
  exact ⟨r.liftOfSurjective hr ⟨_, hk⟩, r.liftOfSurjective_comp_apply hr ⟨_, hk⟩⟩

include surj kernel

private lemma quotient_spec :
    ∃ F : ℕ → Q → Set Momentum, ∀ i x, F i (q x) = s.spec i x := by
  have sub i x y (h : q x = q y) : s.spec i x ⊆ s.spec i y := by
    have h0 := subset_empty_iff.mp ((s.spec_subset_last i).trans
      ((kernel (x - y)).mp (by simp [h])).subset)
    simpa only [h0, sub_add_cancel, empty_union] using s.spec_add i (x - y) y
  obtain ⟨r, hr⟩ := surj.hasRightInverse
  exact ⟨fun i x => s.spec i (r x), fun i x =>
    (sub i _ _ (hr _)).antisymm (sub i _ _ (hr _).symm)⟩

omit surj in
private lemma split_unique (d : s.Split u b) {x y x' y' : B}
    (a : d.rel x y) (a' : d.rel x' y') (h : q (x + y) = q (x' + y')) :
    q x = q x' ∧ q y = q y' := by
  have he : s.spec m ((x - x') + (y - y')) = ∅ :=
    (kernel _).mp (by rw [sub_add_sub_comm, map_sub, h, sub_self])
  have hr := d.sub a a'
  rw [← sub_eq_zero, ← map_sub, kernel, ← sub_eq_zero (a := q y), ← map_sub, kernel]
  exact ⟨subset_empty_iff.mp (fun _ hx => he.subset (d.fst _ hr hx).1),
    subset_empty_iff.mp (fun _ hx => he.subset (d.snd _ hr hx).1)⟩

private lemma quotient_split (hπ : Function.Surjective π) (d : s.Split u b)
    [Algebra k Q] (action : ∀ c x, q (s.label (fun _ => c) * x) = π c • q x)
    {F : ℕ → Q → Set Momentum} (spec : ∀ i x, F i (q x) = s.spec i x) :
    ∃ L R : Q →ₗ[k] Q,
      (∀ x, L x + R x = x) ∧
      (∀ i x, F i (L x) ⊆ F i x ∩ {P | P.coord u ≤ b}) ∧
      (∀ i x, F i (R x) ⊆ F i x ∩ {P | (b : EReal) ≤ P.coord u}) := by
  have aux (z : Q) : ∃ x y, d.rel x y ∧ q (x + y) = z := by
    obtain ⟨t, rfl⟩ := surj z
    obtain ⟨x, y, a, rfl⟩ := d.total t
    exact ⟨x, y, a, rfl⟩
  choose x y hxy hadd using aux
  have add z z' : q (x (z + z')) = q (x z) + q (x z') ∧ q (y (z + z')) = q (y z) + q (y z') := by
    rw [← map_add, ← map_add]
    apply split_unique kernel d (hxy _) (d.add (hxy z) (hxy z'))
    rw [hadd, add_add_add_comm, map_add, hadd, hadd]
  have smul (c : k) z : q (x (c • z)) = c • q (x z) ∧ q (y (c • z)) = c • q (y z) := by
    obtain ⟨a, rfl⟩ := hπ c
    rw [← action, ← action]
    apply split_unique kernel d (hxy _) (d.scalar a (hxy z))
    rw [hadd, ← mul_add, action, hadd]
  refine ⟨{ toFun := fun z => q (x z)
            map_add' := fun z z' => (add z z').1
            map_smul' := fun c z => (smul c z).1 },
          { toFun := fun z => q (y z)
            map_add' := fun z z' => (add z z').2
            map_smul' := fun c z => (smul c z).2 }, ?_, ?_, ?_⟩
  · exact fun z => (map_add q _ _).symm.trans (hadd z)
  · intro i z
    simpa only [← spec, hadd] using! d.fst i (hxy z)
  · intro i z
    simpa only [← spec, hadd] using! d.snd i (hxy z)

private lemma descent (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  obtain ⟨φ, hφ⟩ := quotient_label kernel hπ
  obtain ⟨F, hF⟩ := quotient_spec surj kernel
  let : Algebra k Q := (φ.comp (Pi.constRingHom L k)).toAlgebra
  let ψ : (L → k) →ₐ[k] Q := { φ with commutes' := fun _ => rfl }
  have action (c : R) (x : B) : q (s.label (fun _ => c) * x) = π c • q x := by
    rw [map_mul, ← hφ, Algebra.smul_def]
    rfl
  refine ⟨{ carrier := Q
            spec := F
            isClosed_spec := ?_
            spec_bot := ?_
            spec_mono := ?_
            spec_subset_last := ?_
            spec_last_eq_empty := ?_
            spec_one_subset := ?_
            spec_add := ?_
            spec_smul_subset := ?_
            product := ?_
            split := fun u b => quotient_split surj kernel hπ (split u b).some action hF },
          ψ, fun i f => (congrArg (F i) (hφ f)).trans (hF _ _)⟩
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    simpa only [hF] using closed i y
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, s.spec_bot]
  · intro i j h x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_mono h
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_subset_last _
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, kernel]
  · rw [← map_one q, hF]
    exact s.spec_one_subset
  · intro i x y
    obtain ⟨_, rfl⟩ := surj x
    obtain ⟨_, rfl⟩ := surj y
    rw [← map_add, hF, hF, hF]
    exact s.spec_add ..
  · intro i c x
    obtain ⟨_, rfl⟩ := hπ c
    obtain ⟨_, rfl⟩ := surj x
    rw [← action, hF, hF]
    exact s.spec_scalar ..
  · intro i x y P
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    simpa only [← map_mul, hF] using prod i a b P

omit surj kernel

/- Descend to the quotient by the ideal of empty last spectrum. Label spectra pass through
the construction unchanged. -/
theorem descend (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, 0 ≤ b → Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  refine descent (q := Ideal.Quotient.mk (nullIdeal prod)) Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) hπ closed prod ?_
  intro u b
  rcases le_total 0 b with hb | hb
  · exact split u b hb
  · exact (split (-u) (-b) (neg_nonneg.mpr hb)).map Split.reverse

end Spectra

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Ulim.lean -/
section

/- # Ultralimits of sets via ultralimits of witnesses -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Topology Set

variable {I X : Type} [TopologicalSpace X]

/- Ultrafilter limit of sets. Equivalently, every neighborhood of `x` meets almost all
of the sets. We formulate it as: given any large set of indices and neighborhood,
some index therein works. -/
def ulim (U : Ultrafilter I) (S : I → Set X) : Set X :=
  {x | ∃ᶠ p in (U : Filter I) ×ˢ 𝓝 x, p.2 ∈ S p.1}

namespace ulim

variable {U : Ultrafilter I} {S : I → Set X} {x : X}

lemma isClosed (U : Ultrafilter I) (S : I → Set X) : IsClosed (ulim U S) := by
  refine isClosed_iff_frequently.mpr ?_
  intro x hx h
  obtain ⟨D, hD, V, hV, h⟩ := mem_prod_iff.mp h
  obtain ⟨y, hy, hyV⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hV)).exists
  exact hy (mem_prod_iff.mpr ⟨D, hD, V, hyV, h⟩)

lemma of_witness {J : Type} {V : Filter J} [NeBot V] {i : J → I} {y : J → X}
    (hi : Tendsto i V U) (hy : Tendsto y V (𝓝 x))
    (h : ∀ᶠ j in V, y j ∈ S (i j)) : x ∈ ulim U S := by
  intro bad
  exact h.frequently ((hi.prodMk hy).eventually bad)

/- To reason about a specified point of the limiting set, one may refine the index
so it becomes the limit of a net of witnesses. -/
lemma witness (hx : x ∈ ulim U S) :
    ∃ (J : Type) (V : Ultrafilter J) (i : J → I) (y : J → X),
      Tendsto i V U ∧ Tendsto y V (𝓝 x) ∧ ∀ᶠ j in V, y j ∈ S (i j) := by
  have := frequently_iff_neBot.mp hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (@Ultrafilter.of_le _ _ this)
  exact ⟨_, _, _, _, tendsto_fst.mono_left h₁, tendsto_snd.mono_left h₁,
    le_principal_iff.mp h₂⟩

lemma mono {T : I → Set X} (h : ∀ᶠ i in U, S i ⊆ T i) :
    ulim U S ⊆ ulim U T := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  exact of_witness hi hy ((hi.eventually h).mp (he.mono fun _ hmem hsub => hsub hmem))

lemma union (U : Ultrafilter I) (S T : I → Set X) :
    ulim U (fun i => S i ∪ T i) = ulim U S ∪ ulim U T :=
  Set.ext fun _ => frequently_or_distrib

lemma subset_closed {C : Set X} (hc : IsClosed C) (h : ∀ᶠ i in U, S i ⊆ C) :
    ulim U S ⊆ C := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  apply hc.mem_of_tendsto hy
  filter_upwards [hi.eventually h, he] with j hj hj' using hj hj'

lemma empty (h : ∀ᶠ i in U, S i = ∅) : ulim U S = ∅ :=
  subset_empty_iff.mp (subset_closed isClosed_empty (h.mono fun _ hi => hi.subset))

end ulim

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Compactness.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/- Which failure to arrange, subject to which closed constraints. -/
structure Problem (R L : Type) where
  D : Set Momentum
  closed : IsClosed D
  z : L → R
  n : ℕ
  /- Constraint on `Q` in the spectrum (at given label and tag), as a function of the
  momentum `P` of the failure. -/
  constraint : (L → R) → ℕ → Momentum → Momentum → Prop
  closed_constraint (f : L → R) (i : ℕ) :
    IsClosed {p : Momentum × Momentum | constraint f i p.1 p.2}

/- A cut with positive threshold. -/
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b

/- Neither point is strictly right of a cut for which the other is strictly left. -/
def Close (C : Finset Cut) (X Y : Momentum) : Prop :=
  ∀ c ∈ C, (X.coord c.u ≤ c.b ∧ Y.coord c.u ≤ c.b) ∨
    (c.b ≤ X.coord c.u ∧ c.b ≤ Y.coord c.u)

structure Stage (π : R →+* k) (m : ℕ) (p : Problem R L)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R)) where
  B : Type
  [ring : CommRing B]
  s : Spectra π L m B
  P : Momentum
  mem : P ∈ p.D
  fail : P ∈ s.spec p.n (s.label p.z)
  respects (f : L → R) (i : ℕ) (Q : Momentum) (h : Q ∈ s.spec i (s.label f)) :
    p.constraint f i P Q
  pool : ℕ → Set B
  mono : Monotone pool
  base (f : L → R) (h : f ∈ F) : s.label f ∈ pool 0
  operations (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j) :
    -x ∈ pool (j + 1) ∧ x + y ∈ pool (j + 1) ∧ x * y ∈ pool (j + 1)
  split (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool (j + 1), ∃ z ∈ pool (j + 1),
      y + z = x ∧ s.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      s.spec m z ⊆ {X | c.b < X.coord c.u}
  product (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j)
      (i : ℕ) (P : Momentum) (hp : P ∈ s.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0))

instance instStageRing :
    {R k L : Type} → [inst : CommRing R] → [inst_1 : Field k] → {π : R →+* k} → {m : ℕ} → {p : Problem R L} → {d : ℕ} → {C : Finset Cut} → {F : Finset (L → R)} → (self : Stage π m p d C F) → CommRing self.B :=
  @Stage.ring

/- A net of stages, growing to cover all finite requirements. -/
structure Net (π : R →+* k) (m : ℕ) (p : Problem R L) where
  I : Type
  U : Ultrafilter I
  d : I → ℕ
  C : I → Finset Cut
  F : I → Finset (L → R)
  large (j : ℕ) : ∀ᶠ i in U, j < d i
  cut (u : Plane) (b : ℝ) (hb : 0 ≤ b) : ∃ c : I → Cut,
    Tendsto (fun i => (c i).b) U (𝓝 b) ∧
    (∀ i, (c i).u = u) ∧ ∀ᶠ i in U, c i ∈ C i
  labels (f : L → R) : ∀ᶠ i in U, f ∈ F i
  st (i : I) : Stage π m p (d i) (C i) (F i)

variable {p : Problem R L}

/- Increase the thresholds by a positive infinitesimal (so that no finite stage
needs a cut through zero). -/
private lemma exists_net
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) : Nonempty (Net π m p) := by
  classical
  let A := Plane × {b : ℝ // 0 ≤ b}
  let I := ℕ × Finset A × Finset (L → R)
  let cut (i : I) (a : A) : Cut :=
    ⟨a.1, a.2 + 1 / (i.1 + 1 : ℝ), add_pos_of_nonneg_of_pos a.2.2 (by positivity)⟩
  let dummy : Cut := ⟨0, 1, one_pos⟩
  let U : Ultrafilter I := Ultrafilter.of atTop
  have big (i : I) : ∀ᶠ j in U, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  have td : Tendsto (fun i : I => i.1) U atTop :=
    tendsto_atTop.2 fun n => (big (n, ∅, ∅)).mono fun _ hi => hi.1
  refine ⟨⟨I, U, Prod.fst, fun i => insert dummy (i.2.1.image (cut i)), fun i => i.2.2,
    fun j => td.eventually (eventually_gt_atTop _), ?_, ?_,
    fun _ => (h _ _ _ (Finset.insert_nonempty ..)).some⟩⟩
  · intro u b hb
    let a : A := (u, ⟨b, hb⟩)
    refine ⟨fun i => cut i a, ?_, fun _ => rfl, ?_⟩
    · simpa only [add_zero] using!
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp td).const_add b
    · filter_upwards [big (0, {a}, ∅)] with i hi
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hi.2.1 (Finset.mem_singleton_self a)))
  · intro f
    filter_upwards [big (0, ∅, {f})] with i hi
    exact hi.2.2 (Finset.mem_singleton_self f)

namespace Net

variable (N : Net π m p)

/- Representative sequences of bounded complexity. -/
def Bounded (x : ∀ i, (N.st i).B) : Prop :=
  ∃ j, ∀ᶠ i in N.U, x i ∈ (N.st i).pool j

lemma bounded_label (f : L → R) : N.Bounded (fun i => (N.st i).s.label f) :=
  ⟨0, (N.labels f).mono fun i hi => (N.st i).base f hi⟩

lemma both {x y : ∀ i, (N.st i).B} (hx : N.Bounded x) (hy : N.Bounded y) :
    ∃ j, ∀ᶠ i in N.U, j < N.d i ∧
      x i ∈ (N.st i).pool j ∧ y i ∈ (N.st i).pool j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, N.large (max a b)] with i hx hy hd
  exact ⟨hd, (N.st i).mono (le_max_left ..) hx, (N.st i).mono (le_max_right ..) hy⟩

/- Boundedness is stable under ring operations by design of the pools. -/
def ring : Subring (∀ i, (N.st i).B) := {
  carrier := {x | N.Bounded x}
  zero_mem' := by simpa using! N.bounded_label 0
  one_mem' := by simpa using! N.bounded_label 1
  neg_mem' hx := by
    obtain ⟨j, h⟩ := N.both hx hx
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).1⟩, add_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.1⟩
  mul_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.2⟩ }

def spectra : Spectra π L m N.ring where
  label := (RingHom.pi (fun i => (N.st i).s.label)).codRestrict _ N.bounded_label
  spec j x := ulim N.U (fun i => (N.st i).s.spec j (x.val i))
  spec_bot x := ulim.empty (.of_forall fun i => (N.st i).s.spec_bot _)
  spec_mono h x := ulim.mono (.of_forall fun i => (N.st i).s.spec_mono h)
  spec_subset_last j x := ulim.mono (.of_forall fun i => (N.st i).s.spec_subset_last _)
  spec_one_subset := ulim.subset_closed isClosed_singleton
    (.of_forall fun i => (N.st i).s.spec_one_subset)
  spec_add j x y := by
    rw [← ulim.union]
    exact ulim.mono (.of_forall fun i => (N.st i).s.spec_add j (x.val i) (y.val i))
  spec_scalar j c x := ulim.mono (.of_forall fun i => (N.st i).s.spec_scalar j c (x.val i))
  spec_kernel h := ulim.empty (.of_forall fun i => (N.st i).s.spec_kernel h)

/- ### Obtaining spectral splittings -/

/- Strict separation of spectra at almost all finite stages. -/
private def Sides (c : N.I → Cut) (x y : N.ring) : Prop :=
  ∀ᶠ i in N.U, (N.st i).s.spec m (x.val i) ⊆ {X | X.coord (c i).u < (c i).b} ∧
    (N.st i).s.spec m (y.val i) ⊆ {X | (c i).b < X.coord (c i).u}

/- Find splittings of sequence elements from the stage splittings; the summands can be
taken with bounded complexity. -/
private lemma sides_total (c : N.I → Cut) (hc : ∀ᶠ i in N.U, c i ∈ N.C i)
    (x : N.ring) : ∃ y z, N.Sides c y z ∧ y + z = x := by
  classical
  obtain ⟨j, h⟩ := N.both x.property x.property
  have loc (i : N.I) (hi : c i ∈ N.C i ∧ j < N.d i ∧ x.val i ∈ (N.st i).pool j) :
      ∃ y ∈ (N.st i).pool (j + 1),
        (N.st i).s.spec m y ⊆ {X | X.coord (c i).u < (c i).b} ∧
        (N.st i).s.spec m (x.val i - y) ⊆ {X | (c i).b < X.coord (c i).u} := by
    obtain ⟨y, hy, z, _, e, hL, hR⟩ := (N.st i).split _ hi.2.1 _ hi.2.2 _ hi.1
    rw [← e]
    exact ⟨y, hy, hL, by simpa only [add_sub_cancel_left]⟩
  choose! y hy using loc
  have hyb : N.Bounded y := by
    refine ⟨j + 1, ?_⟩
    filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).1
  refine ⟨⟨y, hyb⟩, x - ⟨y, hyb⟩, ?_, add_sub_cancel ..⟩
  filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).2

private lemma sides_disjoint {c : N.I → Cut} {x y : N.ring} (h : N.Sides c x y) :
    ∀ᶠ i in N.U, Disjoint ((N.st i).s.spec m (x.val i)) ((N.st i).s.spec m (y.val i)) := by
  filter_upwards [h] with i hi
  exact Set.disjoint_left.mpr fun P hx hy =>
    lt_asymm (show P.coord _ < (c i).b from hi.1 hx) (hi.2 hy)

lemma witness {P : Momentum} {x : N.ring} {j : ℕ} (hp : P ∈ N.spectra.spec j x) :
    ∃ (J : Type) (V : Ultrafilter J) (f : J → N.I) (X : J → Momentum),
      Tendsto f V N.U ∧ Tendsto X V (𝓝 P) ∧
      ∀ᶠ t in V, X t ∈ (N.st (f t)).s.spec j (x.val (f t)) :=
  ulim.witness (S := fun i => (N.st i).s.spec j (x.val i)) hp

lemma split (u : Plane) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty (N.spectra.Split u b) := by
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have tb := EReal.tendsto_coe.mpr hb
  refine ⟨{ rel := N.Sides c
            total := N.sides_total c hc
            add := ?_
            scalar := ?_
            fst := ?_
            snd := ?_ }⟩
  · intro x y x' y' h h'
    filter_upwards [h, h'] with i hi hi'
    exact ⟨((N.st i).s.spec_add _ _ _).trans (union_subset hi.1 hi'.1),
      ((N.st i).s.spec_add _ _ _).trans (union_subset hi.2 hi'.2)⟩
  · intro a x y h
    filter_upwards [h] with i hi
    exact ⟨((N.st i).s.spec_scalar _ a _).trans hi.1,
      ((N.st i).s.spec_scalar _ a _).trans hi.2⟩
  · intro j x y h
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd => (N.st i).s.subset_sum_of_disjoint hd j)
    · intro P hp
      obtain ⟨J, V, f, X, hf, hx, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto
        (((Momentum.continuous_coord u).tendsto _).comp hx) (tb.comp hf)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change (X t).coord u ≤ _
      rw [← hu (f t)]
      exact le_of_lt (hi.1 ht)
  · intro j x y h
    rw [add_comm]
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd =>
        (N.st i).s.subset_sum_of_disjoint hd.symm j)
    · intro P hp
      obtain ⟨J, V, f, Y, hf, hy, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto (tb.comp hf)
        (((Momentum.continuous_coord u).tendsto _).comp hy)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change _ ≤ (Y t).coord u
      rw [← hu (f t)]
      exact le_of_lt (hi.2 ht)

/- ### Obtaining the product rule -/

variable {J : Type} {V : Ultrafilter J} {f : J → N.I}

/- Cut cells shrink in the limit. -/
lemma eq_of_close {x y : J → Momentum} {X Y : Momentum} (hf : Tendsto f V N.U)
    (tx : Tendsto x V (𝓝 X)) (ty : Tendsto y V (𝓝 Y))
    (h : ∀ᶠ t in V, Close (N.C (f t)) (x t) (y t)) : X = Y := by
  by_contra hne
  obtain ⟨u, b, hb, hsep⟩ := Momentum.exists_separating_cut hne
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have sx := ((Momentum.continuous_coord u).tendsto _).comp tx
  have sy := ((Momentum.continuous_coord u).tendsto _).comp ty
  have sb := (EReal.tendsto_coe.mpr hb).comp hf
  rcases hsep with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨t, ht, hc, hx, hy⟩ := (h.and ((hf.eventually hc).and ((sx.eventually_lt sb hl).and
      (sb.eventually_lt sy hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hy.not_ge he.2) (fun he => hx.not_ge he.1)
  · obtain ⟨t, ht, hc, hy, hx⟩ := (h.and ((hf.eventually hc).and ((sy.eventually_lt sb hl).and
      (sb.eventually_lt sx hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hx.not_ge he.1) (fun he => hy.not_ge he.2)

private lemma choose_tag {i : ℕ} {q : J → ℕ → Prop} (h : ∀ᶠ t in V, ∃ a < i, q t a) :
    ∃ a < i, ∀ᶠ t in V, q t a := by
  refine (Ultrafilter.finite_biUnion_mem_iff (s := fun a => {t | q t a})
    (Set.finite_Iio i)).mp ?_
  refine Filter.mem_of_superset h ?_
  intro t ht
  obtain ⟨a, ha, h⟩ := ht
  exact mem_iUnion₂_of_mem (show a ∈ Set.Iio i from ha) h

private lemma limit (V : Ultrafilter J) (x : J → Momentum) :
    ∃ X, Tendsto x V (𝓝 X) :=
  ⟨_, (V.map x).le_nhds_lim⟩

lemma product : N.spectra.Product := by
  intro i x y P hp
  obtain ⟨J, V, f, R, hf, tR, hr⟩ := N.witness hp
  obtain ⟨j, hj⟩ := N.both x.property y.property
  have he : ∀ᶠ t in V, ∃ a < i, ∃ b < i,
      ∃ X Y X' Y' : Momentum,
        X ∈ (N.st (f t)).s.spec (a + 1) (x.val (f t)) ∧
        Y ∈ (N.st (f t)).s.spec (b + 1) (y.val (f t)) ∧
        Close (N.C (f t)) X X' ∧ Close (N.C (f t)) Y Y' ∧
        X'.SumsTo Y' (R t) ∧
        (a + b < i ∨ (Close (N.C (f t)) X 0 ∧ Close (N.C (f t)) Y 0)) := by
    filter_upwards [hr, hf.eventually hj] with t ht hj
    obtain ⟨X, Y, X', Y', a, b, hc, hd, hs, hx, hy, ha, hb, hab⟩ :=
      (N.st _).product _ hj.1 _ hj.2.1 _ hj.2.2 _ _ ht
    exact ⟨a, ha, b, hb, X, Y, X', Y', hx, hy, hc, hd, hs, hab⟩
  obtain ⟨a, ha, he⟩ := choose_tag he
  obtain ⟨b, hb, he⟩ := choose_tag he
  obtain ⟨u, he⟩ := he.choice
  obtain ⟨v, he⟩ := he.choice
  obtain ⟨u', he⟩ := he.choice
  obtain ⟨v', he⟩ := he.choice
  simp only [eventually_and] at he
  obtain ⟨hu, hv, hc, hd, hs, hab⟩ := he
  obtain ⟨X, tx⟩ := limit V u
  obtain ⟨Y, ty⟩ := limit V v
  obtain ⟨X', tx'⟩ := limit V u'
  obtain ⟨Y', ty'⟩ := limit V v'
  obtain rfl := N.eq_of_close hf tx tx' hc
  obtain rfl := N.eq_of_close hf ty ty' hd
  refine ⟨X, Y, a, b, Momentum.isClosed_sumsTo.mem_of_tendsto
    (tx'.prodMk_nhds (ty'.prodMk_nhds tR)) hs, ?_, ?_, ha, hb, ?_⟩
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (a + 1) (x.val i)) hf tx hu
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (b + 1) (y.val i)) hf ty hv
  · rcases Ultrafilter.eventually_or.mp hab with h | h
    · exact fun _ => h.exists.choose_spec
    · intro hn
      obtain ⟨hc, hd⟩ := eventually_and.mp h
      obtain rfl := N.eq_of_close hf tx tendsto_const_nhds hc
      obtain rfl := N.eq_of_close hf ty tendsto_const_nhds hd
      simp at hn

end Net

/- If finite pools can be constructed at arbitrarily large finite depth for arbitrary
finite sets of cuts and labels, we obtain an actual virtual spectral algebra over the
residue field witnessing the failure, with all initial spectral constraints. -/
theorem compactness
    (hπ : Function.Surjective π)
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A), ∃ P ∈ p.D,
      P ∈ A.spec p.n (φ (π ∘ p.z)) ∧
      ∀ f i Q, Q ∈ A.spec i (φ (π ∘ f)) → p.constraint f i P Q := by
  obtain ⟨N⟩ := exists_net h
  obtain ⟨A, φ, hφ⟩ := Spectra.descend hπ
    (fun j x => ulim.isClosed N.U (fun i => (N.st i).s.spec j (x.val i))) N.product N.split
  obtain ⟨P, tp⟩ := Net.limit N.U (fun i => (N.st i).P)
  refine ⟨A, φ, P, p.closed.mem_of_tendsto tp (.of_forall fun i => (N.st i).mem), ?_, ?_⟩
  · rw [hφ]
    change P ∈ ulim N.U (fun i => (N.st i).s.spec p.n ((N.st i).s.label p.z))
    apply ulim.of_witness tendsto_id tp
    exact .of_forall fun i => (N.st i).fail
  · intro f j Q
    rw [hφ]
    intro hq
    obtain ⟨J, V, i, y, hi, ty, hy⟩ := N.witness hq
    exact (p.closed_constraint f j).mem_of_tendsto ((tp.comp hi).prodMk_nhds ty)
      (hy.mono fun _ h => (N.st _).respects _ _ _ h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Cover.lean -/
section

/- # Extraction: sensor coverage hypotheses

An eventual version of the multiplicative fundamental-domain covering
condition in the Frobenius read lemma. -/

section
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/- All sites (slopes) of the sensor lie on a bounded segment. -/
def Tent.Small (t : Tent) (C : ℝ) : Prop :=
  |t.row.a| ≤ C ∧ (∀ i, |(t.head i).a| ≤ C) ∧ (∀ j, |(t.side j).a| ≤ C)

namespace Sensors
variable {R L : Type}

/- Every sufficiently large point on the positive axis is covered
by a Frobenius dilate of some sensor's good region.
Used for copying a signal mod the prime `q`. -/
def Covers (S : Sensors R L) (z : L → R) (q : ℕ) (v : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)

/- Like `Covers`, using only sensors with bounded sites.
Used for copying exact signals via an auxiliary prime. -/
def CoversSmall (S : Sensors R L) (z : L → R) (q : ℕ) (v C : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ t.Small C ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)

variable {S T : Sensors R L} {z : L → R} {q : ℕ} {v C : ℝ}

/- Coverage persists as more sensors are appended. -/
theorem Covers.mono (h : S.Covers z q v)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) :
    T.Covers z q v := by
  filter_upwards [h] with s hs
  obtain ⟨n, t, h, h'⟩ := hs
  exact ⟨n, t, hST h, h'⟩

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/LogInterval.lean -/
section

/- # Logarithmic intervals

Small distances between logarithms control distances multiplicatively, and conversely.
Throughout, the scale variable is positive. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open Real

variable {s t r z : ℝ}

/- The closed interval centered on `exp z` in logarithmic coordinates. -/
lemma mem_log_Icc :
    s ∈ Set.Icc (exp (z - r)) (exp (z + r)) ↔ 0 < s ∧ |log s - z| ≤ r := by
  constructor
  · rintro ⟨hs₁, hs₂⟩
    have hs := (exp_pos _).trans_le hs₁
    rw [← le_log_iff_exp_le hs] at hs₁
    rw [← log_le_iff_le_exp hs] at hs₂
    exact ⟨hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_le]
    rintro ⟨hs, hs₁, hs₂⟩
    exact ⟨(le_log_iff_exp_le hs).mp (by linarith),
      (log_le_iff_le_exp hs).mp (by linarith)⟩

lemma abs_sub_le_of_log_close
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : |log s - log t| ≤ r) :
    |s - t| ≤ 2 * r * s := by
  rw [abs_sub_comm] at h ⊢
  rw [← div_le_iff₀ hs]
  convert (abs_exp_sub_one_le (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)) using 1
  rw [exp_sub, exp_log ht, exp_log hs, div_sub_one hs.ne']
  rw [abs_div, abs_of_pos hs]

lemma le_abs_sub_of_log_far
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : r ≤ |log s - log t|) :
    r * s ≤ 2 * |s - t| := by
  rcases le_total r 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' hs.le).trans (by positivity)
  have hexp := add_one_le_exp r
  rcases le_abs.mp h with h | h
  · have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log hs, exp_log ht, le_div_iff₀ ht] at h'
    calc
      _ = r * (s - t) + r * t := by ring
      _ ≤ |s - t| + |s - t| := by
        refine add_le_add ?_ (le_trans ?_ (le_abs_self _))
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr').trans
            (mul_le_of_le_one_left (abs_nonneg _) hr)
        · linarith
      _ = _ := by ring
  · rw [neg_sub] at h
    have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log ht, exp_log hs, le_div_iff₀ hs] at h'
    linarith [neg_le_abs (s - t), abs_nonneg (s - t)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Near.lean -/
section

/- # Straight sensor centered at one scale

The simple tents used for low and high sensors. The positive part reaches
slope near `a` about scale `S`, falling steeply to zero on either side. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent

open Real

variable {a C S : ℝ}

/- Straight tent with target depth `a` at `S`, losing `C` times distance from `S`. -/
def near (ha : 0 < a) (hC : a < C) (hS : 0 < S) : Tent :=
  have hC' := ha.trans hC
  have hp := mul_pos hC' hS
  .straight ⟨a + C, -(C * S)⟩ ⟨a - C, C * S⟩ (add_pos ha hC') (sub_neg.mpr hC)
    (neg_neg_of_pos hp) ((neg_neg_of_pos hp).trans hp)

variable (ha : 0 < a) (hC : a < C) (hS : 0 < S) {s r : ℝ}

lemma f_near (s : ℝ) : (near ha hC hS).f s = a * s + C * (s - S) := by
  simp only [near, f_straight, Line.mk_apply]
  ring

lemma g_near (s : ℝ) : (near ha hC hS).g s = a * s - C * (s - S) := by
  simp only [near, g_straight, Line.mk_apply]
  ring

lemma W_near (s : ℝ) : (near ha hC hS).W s = a * s - C * |s - S| := by
  rw [W, f_near, g_near, sub_eq_add_neg (a * s), min_add_add_left]
  have hm (x : ℝ) : min x (-x) = -|x| := by
    change min x (-x) = -max x (-x)
    simpa only [min_comm, neg_neg] using min_neg_neg x (-x)
  rw [hm, abs_mul, abs_of_pos (ha.trans hC)]
  rfl

lemma near_left (hs : s < S) : (near ha hC hS).f s < (near ha hC hS).g s := by
  rw [f_near, g_near]
  linarith only [mul_neg_of_pos_of_neg (ha.trans hC) (sub_neg.mpr hs)]

lemma near_right (hs : S < s) : (near ha hC hS).g s < (near ha hC hS).f s := by
  rw [f_near, g_near]
  linarith only [mul_pos (ha.trans hC) (sub_pos.mpr hs)]

lemma near_peak (s : ℝ) : (near ha hC hS).W s ≤ a * S := by
  rw [W_near]
  have : a * (s - S) ≤ C * |s - S| := calc
    _ ≤ a * |s - S| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (abs_nonneg _)
  linarith only [this]

lemma near_validCut (hs : 0 < s) (hs' : s ≤ S / 2) : (near ha hC hS).ValidCut s := by
  refine ⟨hs, ?_, (near_left _ _ _ (hs'.trans_lt (half_lt_self hS))).le⟩
  rw [f_near]
  have hn : s - S ≤ -s := by linarith
  linarith only [mul_le_mul_of_nonneg_left hn (ha.trans hC).le,
    mul_le_mul_of_nonneg_right hC.le hs.le]

lemma near_reach (hs : 0 < s) (hr : r ≤ 1) (h : |log s - log S| ≤ r) :
    (a - C * (2 * r)) * s ≤ (near ha hC hS).W s := by
  rw [W_near, sub_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (abs_sub_le_of_log_close hs hS hr h) (ha.trans hC).le) _

lemma near_support (hr : r ≤ 1) (hsteep : 2 * a < C * r)
    (h : 0 ≤ (near ha hC hS).W s) : 0 < s ∧ |log s - log S| < r := by
  let t := near ha hC hS
  have hs : 0 < s :=
    lt_of_not_ge fun hn => (not_lt_of_ge (h.trans (min_le_left _ _)))
      ((t.f_mono hn).trans_lt t.f_neg)
  refine ⟨hs, lt_of_not_ge fun hfar => ?_⟩
  rw [W_near, sub_nonneg] at h
  have hd := le_abs_sub_of_log_far hs hS hr hfar
  linarith only [h, mul_le_mul_of_nonneg_left hd (ha.trans hC).le,
    mul_lt_mul_of_pos_right hsteep hs]

lemma near_small :
    let t := near ha hC hS
    |t.row.a| ≤ 2 * C ∧ (∀ i, |(t.head i).a| ≤ 2 * C) ∧ ∀ j, |(t.side j).a| ≤ 2 * C := by
  refine ⟨?_, fun _ => ?_, fun j => Empty.elim j⟩
  · change |a - C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |a + C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Tune.lean -/
section

/- # Choosing the low sensor resolution

Two errors must be kept small: one from the finite resolution of the tents,
and one (entropy) per installed sensor. The latter decays exponentially in
the parameter used to pay archimedean expenses.

For convenience we take archimedean parameter `3 * b`, and tune the resolution
using `η = exp (-b)`. There will be only `O(1 / η²)` sensors per low signal,
up to polynomial factors in `b`. This variant of the choice in the paper
uses our *polynomial* bounds on the parameters of the low signals.

Here we record sufficient inequalities as `Tuned`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Filter Real
open scoped Topology

/- Sensor resolution parameter. -/
structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16

/- Sufficient inequalities on `η` at scale `b`, given the common log-length
`L` of the bands and the polynomial bound `B`. The rate of mesh refinement has
to overcome even the number of signals in the cost analysis; but its spacing
should not be so small that the entropy costs per installed sensor would add
up to too much. -/
structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b

lemma Resolution.eventually_tuned (L : ℝ) (d : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ r : Resolution, r.Tuned L (b ^ d) b := by
  have base (k : ℕ) : Tendsto (fun b => exp (-b) * (b ^ d) ^ k) atTop (𝓝 0) := by
    simpa only [pow_mul, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * k)
  have lengths : Tendsto (fun b => L + 8 * (exp (-b) * (b ^ d) ^ 1)) atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((base 1).const_mul 8).const_add L
  -- After multiplying both errors by the count bound B = b^d and
  -- substituting η, the terms are polynomials times decaying exponentials.
  have cost := (lengths.mul ((base 2).const_mul 4)).add ((base 3).const_mul 8)
  have fee := ((base 2).const_mul (8 * L)).add
    (((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul (base 3)).const_mul 8)
  simp only [mul_zero, add_zero] at cost fee
  filter_upwards [eventually_ge_atTop 2, tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num), cost.eventually_le_const zero_lt_one,
    fee.eventually_le_const zero_lt_one, (lengths.mul_const 12).eventually_le_const
      (lt_add_one (L * 12)), eventually_ge_atTop (L * 12 + 1)]
    with b hb hsmall hcost hfee hlen hb'
  have hB : 0 < b ^ d := pow_pos (by linarith only [hb]) _
  refine ⟨⟨exp (-b), exp_pos _, hsmall⟩, hb, hB, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hcost
    dsimp
    ring
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hfee
    dsimp
    rw [show -(3 * b) = ((3 : ℕ) : ℝ) * (-b) by norm_num, exp_nat_mul]
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (hlen.trans hb')
    dsimp; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Net.lean -/
section

/- # Low sensors: the profiles

Place straight tents along a logarithmic net in the frequency band. Some
tent reaches the required depth at each point near the band. Conversely a
tent is positive only in a slight enlargement of its corresponding interval.

Here we use a mesh of size `η²` and a relative slope increase of `4η`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Primes Real Set

variable (r : Resolution)

private lemma mesh_pos : 0 < r.η ^ 2 := pow_pos r.pos _

/- ### Logarithmic net -/

private lemma grid {a b x d : ℝ} (hd : 0 < d) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : Fin (⌊(b - a) / d⌋₊ + 1), |x - (a + i.val * d)| ≤ d := by
  have hb' := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hb a) hd.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb'⟩, ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x - a) / d))
  dsimp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- One sensor index per grid point per interval. -/
def Index (B : Band) : Type :=
  Σ I : B.intervals, Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)

instance (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance

private lemma ratio_nonneg {B : Band} (I : ℝ × ℝ) (hI : I ∈ B.intervals) :
    0 ≤ (log I.2 - log I.1) / r.η ^ 2 :=
  div_nonneg (sub_nonneg.mpr (log_le_log (B.pos I hI) (B.lt I hI).le)) r.mesh_pos.le

lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / r.η ^ 2 + B.card := by
  have hcard : Fintype.card (r.Index B) = ∑ I : B.intervals,
      Fintype.card (Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)) :=
    Fintype.card_sigma
  simp only [hcard, Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∑ I : B.intervals, ((log I.val.2 - log I.val.1) / r.η ^ 2 + 1) :=
      Finset.sum_le_sum fun I _ => add_le_add_left (Nat.floor_le (r.ratio_nonneg _ I.property)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort B.intervals (fun I => log I.2 - log I.1)]
      simp [Band.logLength, Band.card]

variable {B : Band} {x : ℝ}

private def center (j : r.Index B) : ℝ := exp (log j.1.val.1 + j.2.val * r.η ^ 2)

private lemma center_pos (j : r.Index B) : 0 < r.center j := exp_pos _

private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  obtain ⟨⟨I, hI⟩, ⟨n, hn⟩⟩ := j
  apply B.interval_subset hI
  have hp := B.pos I hI
  change exp (log I.1 + n * r.η ^ 2) ∈ Icc I.1 I.2
  constructor
  · rw [← log_le_iff_le_exp hp]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← le_log_iff_exp_le (hp.trans (B.lt I hI))]
    exact add_le_of_le_sub_left ((le_div_iff₀ r.mesh_pos).mp
      ((Nat.le_floor_iff (r.ratio_nonneg I hI)).mp (Nat.le_of_lt_succ hn)))

private lemma net (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.η ^ 2 := by
  obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨i, hi⟩ := grid r.mesh_pos (log_le_log (B.pos I hI) hlo)
    (log_le_log (B.pos_of_mem hx) hhi)
  exact ⟨⟨⟨I, hI⟩, i⟩, by simpa only [center, log_exp] using hi⟩

/- ### Low sensor tents -/

variable {v s : ℝ}

lemma factor_le : 1 + 4 * r.η ≤ 3 / 2 := by linarith [r.small]

private lemma slope_lt (hv : 0 < v) : (1 + 4 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]

/- Tent centered at the grid point indexed by `j`. -/
def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)

variable (hv : 0 < v)

lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))

lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 4 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))

/- Low sensor coverage persists across a neighborhood of the band. -/
lemma reach (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j, hj⟩ := r.net hx
  have he : (1 + 4 * r.η) * v - v / r.η * (2 * (r.η ^ 2 + r.η ^ 2)) = v := by
    field_simp [r.pos.ne']
    ring
  exact ⟨j, le_trans (le_of_eq (congrArg (· * s) he.symm)) (Tent.near_reach _ _ _ hs
    (by nlinarith [r.pos, r.small]) ((abs_sub_le _ _ _).trans (add_le_add h hj)))⟩

lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 4 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 4 * r.η) * v) < v / r.η * (4 * r.η) := by
    rw [show v / r.η * (4 * r.η) = 4 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Allowance.lean -/
section

/- # Paying for low sensors on widened bands

The positive profiles are supported in slight enlargements of the frequency
bands. Given a nonnegative homogeneous allowance for all sensors on one low
signal, we can restrict it to these strips. This gives an integrable allowance
with cost equal to the total widened log length times the angular integral. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open MeasureTheory Real Set Primes
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable (r : Resolution)

/- A shared allowance (`g`) on the low sensors, obtained from a homogeneous
one (`f`) by summing its restrictions to the widened strips. -/
lemma widen (B : Band) {v : ℝ} (hv : 0 < v) {f : Plane → ℝ} (cf : Continuous f)
    (hf : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = s * f x)
    (hn : ∀ x, 0 ≤ f x)
    (hz : ∀ x : Plane, x 0 ≤ 0 → f x = 0) :
    ∃ g : Plane → ℝ, (∀ x, 0 ≤ g x) ∧ Integrable g radial ∧
      (∫ x, g x ∂radial) = (B.logLength + B.card * (8 * r.η)) * (∫ x, f x ∂angular) ∧
      (∀ (j : r.Index B) (x : Plane), 0 ≤ (r.tent hv j).W (x 0) → f x ≤ g x) := by
  let horiz (x : Plane) := x 0
  let strip (I : ℝ × ℝ) :=
    horiz ⁻¹' Icc (exp (log I.1 - 4 * r.η)) (exp (log I.2 + 4 * r.η))
  let term I := (strip I).indicator f
  have ch : Continuous horiz := by unfold horiz; fun_prop
  have key (I) (hI : I ∈ B.intervals) :
      Integrable (term I) radial ∧
      (∫ x, term I x ∂radial) =
        (log I.2 - log I.1 + 8 * r.η) * (∫ x, f x ∂angular) := by
    have hms : MeasurableSet (strip I) := ch.measurable measurableSet_Icc
    unfold term strip
    rw [integrable_indicator_iff hms, integral_indicator hms]
    have hle : exp (log I.1 - 4 * r.η) ≤ exp (log I.2 + 4 * r.η) :=
      exp_le_exp.mpr (by linarith [log_le_log (B.pos I hI) (B.lt I hI).le, r.pos])
    obtain ⟨hi, he⟩ := shell_integral (exp_pos _) hle ch cf (fun _ _ _ => rfl) hf hz
    refine ⟨hi, he.trans ?_⟩
    rw [log_exp, log_exp]
    ring
  have hnn (x : Plane) (I) (_ : I ∈ B.intervals) : 0 ≤ term I x :=
    indicator_nonneg (fun x _ => hn x) _
  have hi := fun I hi => (key I hi).1
  refine ⟨fun x => ∑ I ∈ B.intervals, term I x, fun x => Finset.sum_nonneg (hnn x),
    integrable_finsetSum _ hi, ?_, ?_⟩
  · rw [integral_finsetSum _ hi, Finset.sum_congr rfl (fun I hi => (key I hi).2),
      ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro j x hx
    obtain ⟨hs, y, hy, hd⟩ := r.support hv j hx
    obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hy
    have hm : x ∈ strip I := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hd
      constructor
      · exact (le_log_iff_exp_le hs).mp (by linarith [log_le_log (B.pos I hI) hlo])
      · exact (log_le_iff_le_exp hs).mp (by linarith [log_le_log (B.pos_of_mem hy) hhi])
    calc
      _ = term I x := (indicator_of_mem hm f).symm
      _ ≤ _ := Finset.single_le_sum (hnn x) hI

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Parameters.lean -/
section

/- # Budget and height parameters -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/- Initial normalized budget. -/
def budget (s : Scale q P) : ℝ := (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60

/- Height allowance for each new signal. -/
def height (s : Scale q P) (d : ℕ) (C : ℝ) : ℝ :=
  s.m * (log q / d) + C * √(log s.m)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Batch.lean -/
section

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

/- Log-radius of the outer windows. Small enough that scales therein are comparable. -/
structure Radius where
  outer : ℝ
  outer_pos : 0 < outer
  outer_small : outer ≤ 1 / 4

namespace Radius

variable (r : Radius)

/- Log-radius of each core interval. -/
def inner : ℝ := r.outer / 1000

lemma inner_pos : 0 < r.inner := div_pos r.outer_pos (by norm_num)

lemma inner_small : r.inner ≤ 1 / 4 := by unfold inner; linarith [r.outer_small]

end Radius

inductive Stage
| first
| second
| third

namespace Stage

def depth : Stage → ℝ
| first => 1 / 2
| second => 1 / 5
| third => 1 / 16

lemma depth_bounds (i : Stage) : 1 / 16 ≤ i.depth ∧ i.depth ≤ 1 / 2 := by
  cases i <;> norm_num [depth]

/- Stage transition with at least a factor two of depth slack. -/
def CanBack (source target : Stage) : Prop := target.depth ≤ source.depth / 2

lemma first_canBack : first.CanBack second := by norm_num [CanBack, depth]

lemma second_canBack : second.CanBack third := by norm_num [CanBack, depth]

end Stage

/- A batch, with center in logarithmic coordinates. -/
structure Batch where
  stage : Stage
  center : ℝ

namespace Batch

variable (b : Batch) (r : Radius)

def scale : ℝ := exp b.center

lemma scale_pos : 0 < b.scale := exp_pos _

lemma log_scale : log b.scale = b.center := log_exp _

def left : ℝ := exp (b.center - r.outer)
def right : ℝ := exp (b.center + r.outer)
def window : Set ℝ := Set.Icc (b.left r) (b.right r)
def core : Set ℝ := Set.Icc (exp (b.center - r.inner)) (exp (b.center + r.inner))
def halfCore : Set ℝ :=
  Set.Icc (exp (b.center - r.inner / 2)) (exp (b.center + r.inner / 2))

lemma left_pos : 0 < b.left r := exp_pos _

lemma left_lt_scale : b.left r < b.scale := exp_lt_exp.mpr (by linarith [r.outer_pos])

lemma scale_lt_right : b.scale < b.right r := exp_lt_exp.mpr (by linarith [r.outer_pos])

private lemma exp_outer_le : exp r.outer ≤ 2 := by
  have hro : |r.outer| ≤ 1 := by rw [abs_of_pos r.outer_pos]; linarith [r.outer_small]
  have h := (abs_le.mp (abs_exp_sub_one_le hro)).2
  rw [abs_of_pos r.outer_pos] at h
  linarith [r.outer_small]

lemma half_scale_le_left : b.scale / 2 ≤ b.left r := by
  rw [left, exp_sub]
  exact div_le_div_of_nonneg_left b.scale_pos.le (exp_pos _) (exp_outer_le r)

lemma right_le : b.right r ≤ b.scale * 2 := by
  rw [right, exp_add]
  exact mul_le_mul_of_nonneg_left (exp_outer_le r) b.scale_pos.le

variable {b r} {s : ℝ}

lemma mem_window : s ∈ b.window r ↔ 0 < s ∧ |log s - b.center| ≤ r.outer :=
  mem_log_Icc

lemma mem_core : s ∈ b.core r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner :=
  mem_log_Icc

lemma mem_halfCore : s ∈ b.halfCore r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner / 2 :=
  mem_log_Icc

lemma halfCore_subset_window : b.halfCore r ⊆ b.window r := by
  intro s hs
  rw [mem_halfCore] at hs
  exact mem_window.mpr ⟨hs.1, hs.2.trans (by unfold Radius.inner; linarith [r.outer_pos])⟩

lemma core_of_near_halfCore {t : ℝ} (hs : s ∈ b.halfCore r) (ht : 0 < t)
    (hnear : |log t - log s| ≤ r.inner / 2) : t ∈ b.core r := by
  rw [mem_halfCore] at hs
  exact mem_core.mpr ⟨ht, (abs_sub_le _ (log s) _).trans (by linarith [hs.2])⟩

end Batch

/- A group of batches to install at once. -/
abbrev Block := List Batch

/- Installation schedule, newest block first. -/
abbrev Hist := List Block

/- Already installed half-core can back `target` at `s`. -/
def backed (r : Radius) (hist : Hist) (target : Stage) (s : ℝ) : Prop :=
  ∃ b ∈ hist.flatten, b.stage.CanBack target ∧ s ∈ b.halfCore r

/- The schedule covers large horizontal coordinates modulo dilation by `ell`. -/
def Covers (r : Radius) (hist : Hist) (ell : ℝ) : Prop :=
  ∀ᶠ s in Filter.atTop, ∃ n : ℕ, ∃ b ∈ hist.flatten, s / ell ^ n ∈ b.core r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Schedule.lean -/
section

/- # Interface for the scheduling theorem

This is the numerical part of the high sensor proof. We schedule arbitrarily small
but finitely many scales to cover dilation classes, controlling the total sensor cost.
The connection with number theory and prices is only through

* the prime excess at one regular scale (in the sense of `Primes.Scale`);
* Chebotarev lower bounds near zero for each of two weight functions;
* a cost bound for adding a single block of batches in a situation of surplus.

We normalize cost and budget by the number of lanes. In the second and third stages
each block will be just one batch. We'll use a fixed upper bound 3 on total incremental
cost; no need to optimize constants or prove the cost tends to zero. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/- Radius for the high sensors. Does not vary as `s.m` tends to infinity. -/
def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..

/- Lower bound on the weights. No rate, no uniformity in the band. -/
def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w

/- A situation of surplus: throughout the windows of all new batches, there is
enough combined weight in the two bands.

Here `s.core` is the paper's `L°`, from the low sensors. The `boost` band records
half-radius cores of some already installed high sensors. -/
structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb

/- Cost bound for adding any new block with a surplus guaranteed throughout.
The budget `U` can depend on the whole prior history. Only its initial value
is specified. -/
def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)

/- Desired property of a regular scale. -/
def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Cap.lean -/
section

/- # Capping a mask with another clause

This adds the third clause for the independent signal (catalyst). -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask) (a : Pair) (ha : M.profile 0 < a.b)

/- Include the affine clause `a`. -/
def cap (ha : M.profile 0 < a.b) : Mask where
  Y := Option M.Y
  I := M.I
  J y := y.elim Empty M.J
  finiteJ
    | none => inferInstanceAs (Finite Empty)
    | some y => M.finiteJ y
  row y := y.elim a M.row
  head := M.head
  side
    | none => Empty.elim
    | some y => M.side y
  head_lt i
    | none => by
        have h : (M.head i).b ≤ M.profile 0 := by simpa using M.head_le i 0
        exact h.trans_lt ha
    | some y => M.head_lt i y
  side_lt
    | none => fun j => Empty.elim j
    | some y => M.side_lt y

theorem sideProfile_cap_none :
    (M.cap a ha).sideProfile none = a.pl := by
  refine le_antisymm ?_ ((M.cap a ha).row_le none)
  have : Finite ((M.cap a ha).J none) := inferInstanceAs (Finite Empty)
  apply finSup_le
  rintro (_ | j)
  · exact le_rfl
  · exact Empty.elim j

theorem profile_cap : (M.cap a ha).profile = M.profile ⊓ a.pl := by
  apply eq_of_forall_le_iff
  intro f
  simp only [profile, le_finInf_iff, Option.forall, clause_none, clause_some, le_inf_iff]
  change (f ≤ M.headProfile ∧ ∀ _y : Option M.Y, _) ↔ _
  rw [Option.forall, sideProfile_cap_none, @and_comm (f ≤ a.pl), ← and_assoc]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Decode.lean -/
section

/- # Decoding through a shared label

A specialization of the sector kernel comparison with the degrees,
row/tap geometry and coefficients kept exactly unchanged. A site
decodes a new copy via a local map combined with contraction of an
auxiliary label, also allowing arbitrary coefficients at the center. -/

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L C X I J : Type} [Field K] [Finite L] [Fintype C] [Finite X] [Finite I]

/- Decode a new copy of `g` at `s` by summing over an auxiliary label `c`.
`A` is used at the center, `D` at the copy site. -/
theorem pressure_decode [Law]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v) (hp : ∀ x, v x ≤ 1)
    (a : Graded K (L × C) X I) (b : Graded K L X I)
    (hrow : a.row = b.row) (htap : a.tap = b.tap) (hscore : a.score = b.score)
    (hcoeff : ∀ l c, a.coeff (l, c) = b.coeff l)
    (V : View Plane L) (s : Plane) (g : L → J)
    (ha : V.comap Prod.fst ≤ a.label)
    (hb : b.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : a.label.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    b.pressure p ≤ a.pressure p := by
  let U (x : L × C) (d e : Deg X I) (j : J) :=
    (if d = e then (1 : K) else 0) * (A x * D x j)
  refine le_trans ((Law.press p).kernel_copy a b (RingHom.id K) hp Prod.fst V.center
    ((V.comap_center_le _).trans (View.center_mono ha)) s g ?_ U ?_ ?_ ?_ (η := 0) ?_) (by simp)
  · rw [← View.center_sup_left]
    exact View.center_mono hb
  · have hdeg : a.degreeView = b.degreeView := by simp [degreeView, hrow, htap]
    rw [hdeg]
    dsimp only [U]
    apply View.Pure.mul
    · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2.1)
    · apply View.Pure.mul
      · exact View.Has.pure (s := 0) (fun _ _ h => congrArg A (h.1.2 rfl))
      · exact View.Has.pure (s := s) (fun _ _ h => congr (hD h.1.1) (h.2.2.2 rfl))
  · intro x e j
    refine (Set.finite_singleton e).subset ?_
    intro d hd
    by_contra! h
    exact hd (by simp [U, Set.mem_singleton_iff.not.mp h])
  · intro l e j
    let F : C ≃ {x : L × C // x.1 = l} :=
      { toFun := fun c => ⟨(l, c), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl) }
    rw [← finsum_comp_equiv F, finsum_eq_sum_of_fintype]
    calc
      _ = b.coeff l e * ∑ c, A (l, c) * D (l, c) j := by rw [hdecode]; split <;> simp
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [finsum_eq_single _ e (by intro d hd; simp [U, hd])]
        simp [F, U, hcoeff]
  · intro x d e j h
    have : d = e := by_contra fun hd => h (by simp [U, hd])
    simp [this, hscore]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/MaskPrice/Join.lean -/
section

/- # Accumulating cost estimates on views -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/- Iterate a price inequality for joining a single view. -/
theorem price_join_le_add {S X : Type} {I R : Type*} [Fintype I]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : View S X → R) (V : View S X) (u : I → View S X) (cost : I → R)
    (h : ∀ W ≥ V, ∀ i, f (W ⊔ u i) ≤ f W + cost i) :
    f (V ⊔ join u) ≤ f V + ∑ i, cost i := by
  classical
  rw [join_eq_sup]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm (u i), ← sup_assoc, Finset.sum_insert hi, add_comm (cost i), ← add_assoc]
    exact (h _ le_sup_left i).trans (add_le_add_left ih _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/SpectralAlgebra.lean -/
section

/- # Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

@[simp] lemma spec_zero (i : ℕ) : A.spec i 0 = ∅ :=
  subset_empty_iff.mp ((A.spec_subset_last i).trans (A.spec_last_eq_empty.mpr rfl).subset)

lemma spec_one (i : ℕ) : A.spec i 1 ⊆ {0} :=
  (A.spec_subset_last i).trans A.spec_one_subset

lemma spec_smul (i : ℕ) {c : k} (hc : c ≠ 0) (x : A) :
    A.spec i (c • x) = A.spec i x := by
  refine (A.spec_smul_subset _ _ _).antisymm ?_
  simpa only [inv_smul_smul₀ hc] using A.spec_smul_subset i c⁻¹ (c • x)

@[simp] lemma spec_neg (i : ℕ) (x : A) : A.spec i (-x) = A.spec i x := by
  simpa using A.spec_smul i (neg_ne_zero.mpr one_ne_zero) x

lemma spec_sub (i : ℕ) (x y : A) :
    A.spec i (x - y) ⊆ A.spec i x ∪ A.spec i y := by
  simpa only [sub_eq_add_neg, spec_neg] using A.spec_add i x (-y)

@[simp] lemma pass_bot (x : A) (P : Momentum) : A.Pass 0 x P := by
  simp [Pass, A.spec_bot]

@[simp] lemma pass_zero (i : ℕ) (P : Momentum) : A.Pass i 0 P := by
  simp [Pass]

@[simp] lemma not_pass : ¬A.Pass i x P ↔ P ∈ A.spec i x := not_not

lemma pass_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ u ∈ s, A.Pass i (f u) P) : A.Pass i (∑ u ∈ s, f u) P :=
  Finset.sum_induction f (A.Pass i · P)
    (fun a b ha hb hp => (A.spec_add i a b hp).elim ha hb)
    (A.pass_zero _ _) h

lemma pass_tau (x : A) (P : Momentum) : A.Pass (A.tau x P) x P :=
  open scoped Classical in Nat.findGreatest_spec (P := (A.Pass · x P))
    (Nat.zero_le m) (A.pass_bot x P)

lemma tau_le (x : A) (P : Momentum) : A.tau x P ≤ m :=
  open scoped Classical in Nat.findGreatest_le m

variable {A}

lemma Pass.of_le (h : A.Pass j x P) (hle : i ≤ j) : A.Pass i x P :=
  fun hp => h (A.spec_mono hle hp)

lemma Pass.of_last (h : A.Pass m x P) (i : ℕ) : A.Pass i x P :=
  fun hp => h (A.spec_subset_last i hp)

lemma Pass.add (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x + y) P :=
  fun hp => (A.spec_add i x y hp).elim hx hy

lemma Pass.sub (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x - y) P :=
  fun hp => (A.spec_sub i x y hp).elim hx hy

lemma Pass.smul (hx : A.Pass i x P) (c : k) : A.Pass i (c • x) P :=
  fun hp => hx (A.spec_smul_subset i c x hp)

lemma Pass.neg (hx : A.Pass i x P) : A.Pass i (-x) P := by
  simpa only [Pass, spec_neg] using hx

lemma Pass.le_tau (hx : A.Pass i x P) (hi : i ≤ m) : i ≤ A.tau x P :=
  open scoped Classical in Nat.le_findGreatest hi hx

variable (A)

lemma pass_iff (hi : i ≤ m) : A.Pass i x P ↔ i ≤ A.tau x P :=
  ⟨fun h => h.le_tau hi, fun h => (A.pass_tau x P).of_le h⟩

lemma tau_lt (h : P ∈ A.spec i x) : A.tau x P < i :=
  lt_of_not_ge fun hle => (A.pass_tau x P).of_le hle h

/- Failure of tag `i` on a product is witnessed by a momentum splitting across which
the factors' passed tags would be inadequate to force it. -/
lemma spec_mul (h : P ∈ A.spec i (x * y)) :
    ∃ X ∈ A.spec m x, ∃ Y ∈ A.spec m y,
      X.SumsTo Y P ∧ max (A.tau x X) (A.tau y Y) < i ∧
      (X ≠ 0 ∨ Y ≠ 0 → A.tau x X + A.tau y Y < i) := by
  obtain ⟨X,Y,a,b,hp,hx,hy,ha,hb,hadd⟩ := A.product h
  have hxa := Nat.lt_succ_iff.mp (A.tau_lt hx)
  have hyb := Nat.lt_succ_iff.mp (A.tau_lt hy)
  exact ⟨_, A.spec_subset_last _ hx, _, A.spec_subset_last _ hy, hp,
    by omega, fun hn => (add_le_add hxa hyb).trans_lt (hadd hn)⟩

lemma pass_mul_of_forall (h :
    ∀ X ∈ A.spec m x, ∀ Y ∈ A.spec m y, X.SumsTo Y P →
      i ≤ max (A.tau x X) (A.tau y Y) ∨
      ((X ≠ 0 ∨ Y ≠ 0) ∧ i ≤ A.tau x X + A.tau y Y)) :
    A.Pass i (x * y) P := by
  intro hp
  obtain ⟨X,hx,Y,hy,hp',hi,hi'⟩ := A.spec_mul hp
  rcases h X hx Y hy hp' with hmax | ⟨hne, hadd⟩
  · exact hi.not_ge hmax
  · exact (hi' hne).not_ge hadd

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

end

end
