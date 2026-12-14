import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.FiniteProduct
section

/-!
# Finite products of limit states

A map into a product defines a morphism precisely when all of its coordinate
maps do. Products respect the lattice operations.
-/

section
noncomputable section

open OAI.Analysis

section
open OAI.NumberTheory.Transcendence.Schanuel
variable {ι : Type*}

theorem OAI.Analysis.Scale.eval_finsetSum {J : Type*} (s : Scale ι) (t : Finset J) (f : ι → J → ℝ) :
    s.eval (fun i => ∑ j ∈ t, f i j) = ∑ j ∈ t, s.eval (fun i => f i j) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert _ _ hj ih => simp only [Finset.sum_insert hj, s.eval_add, ih]

end

section
open OAI.NumberTheory.Transcendence.Schanuel
open scoped Alphabet
variable {J : Type}

theorem OAI.NumberTheory.Transcendence.Schanuel.width_fiber_pi [Fintype J] (W : J → Type)
    [∀ j, Alphabet (W j)] :
    width (∀ j, W j) = ∑ j, width (W j) := by
  unfold width
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod]
  exact fun j _ => (Nat.cast_pos.mpr (Alphabet.card_pos (W j))).ne'

end

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*}

variable {B : ScaledFamily ι} {J : Type} {X Y : J → ι → Type} {Z : ι → Type}

theorem ScaledFamily.mass_fiber_pi [Fintype J] (B : ScaledFamily ι) (X : J → ι → Type)
    [∀ j i, Alphabet (X j i)] :
    B.mass (fun i => ∀ j, X j i) = ∑ j, B.mass (X j) := by
  simp only [mass, width_fiber_pi, Scale.eval_finsetSum]

namespace StateFamily

/-- Product at each index. -/
def packPi [Finite J] (x : ∀ j, StateFamily B (X j)) : StateFamily B (fun i => ∀ j, X j i) :=
  fun i => Circuit.packPi (fun j => x j i)

variable (B X) in
theorem packPi_anchor [Finite J] [∀ j i, Alphabet (X j i)] (t : ℝ) :
    packPi (fun j => anchor B (X j) t) = anchor B (fun i => ∀ j, X j i) t :=
  funext fun i => ((B.arena i).anchor_pi (fun j => X j i) t).symm

theorem length_packPi [Fintype J] (x : ∀ j, StateFamily B (X j)) :
    length (packPi x) = ∑ j, length (x j) := by
  simp only [length, packPi, StateSpace.length_packPi, Scale.eval_finsetSum]

theorem sq_packPi [Fintype J] (x x' : ∀ j, StateFamily B (X j)) :
    sq (packPi x) (packPi x') = ∑ j, sq (x j) (x' j) := by
  simp only [sq, packPi, StateSpace.sq_packPi, Scale.eval_finsetSum]

theorem shift_packPi [Finite J] (x : ∀ j, StateFamily B (X j)) (t : ℝ) :
    shift (packPi x) t = packPi (fun j => shift (x j) t) :=
  funext fun i => (B.arena i).shift_packPi (fun j => x j i) t

theorem geo_packPi [Finite J] (x x' : ∀ j, StateFamily B (X j)) (t : I) :
    geo (packPi x) (packPi x') t = packPi (fun j => geo (x j) (x' j) t) :=
  funext fun i => StateSpace.chord_packPi (fun j => x j i) (fun j => x' j i) t

variable [StateSpace.Facts]

theorem defect_packPi [Fintype J] [∀ j i, AddCommGroup (Y j i)]
    (f : ∀ j i, X j i → Y j i) (x : ∀ j, StateFamily B (X j)) (y : ∀ j, StateFamily B (Y j)) :
    defect (fun i p j => f j i (p j)) (packPi x) (packPi y) =
      ∑ j, defect (f j) (x j) (y j) := by
  unfold defect
  rw [← Scale.eval_finsetSum]
  exact B.eval_congr (.of_forall fun i => StateSpace.defect_packPi (fun j => f j i) ..)

theorem defect_packPi_src [Finite J] [∀ i, AddCommGroup (Z i)] (j : J)
    (f : ∀ i, X j i → Z i) (x : ∀ j, StateFamily B (X j)) (z : StateFamily B Z) :
    defect (fun i p => f i (p j)) (packPi x) z = defect f (x j) z := by
  unfold defect packPi
  exact B.eval_congr (.of_forall fun i => StateSpace.defect_packPi_src (X := fun j => X j i)
    j (f i) (fun j => x j i) (z i))

variable [∀ j i, AddCommGroup (X j i)]

theorem defect_packPi_tgt [Finite J] [DecidableEq J] (j : J)
    (f : ∀ i, Z i → X j i) (z : StateFamily B Z) (x : ∀ j, StateFamily B (X j)) :
    defect (fun i p => Pi.single j (f i p)) z (packPi x) = defect f z (x j) := by
  unfold defect packPi
  exact B.eval_congr (.of_forall fun i => StateSpace.defect_packPi_tgt (Y := fun j => X j i)
    j (f i) (z i) (fun j => x j i))

theorem D_packPi [Fintype J] (x x' : ∀ j, StateFamily B (X j)) :
    D (packPi x) (packPi x') = ∑ j, D (x j) (x' j) :=
  defect_packPi (fun _ _ => id) x' x

variable [Finite J] {x x' : ∀ j, StateFamily B (X j)} {l u : ℝ}

theorem caps_packPi : Caps l u (packPi x) ↔ l ≤ u ∧ ∀ j, Caps l u (x j) := by
  simp only [Caps, packPi, StateSpace.caps_packPi, eventually_and, eventually_const, eventually_all]

theorem Caps.packPi (hle : l ≤ u) (h : ∀ j, Caps l u (x j)) : Caps l u (packPi x) :=
  caps_packPi.mpr ⟨hle, h⟩

theorem Bounded.packPi (h : ∀ j, (x j).Bounded) : (packPi x).Bounded := by
  choose l u hlim using h
  obtain ⟨L, hL⟩ := (Set.finite_range l).bddBelow
  obtain ⟨U, hU⟩ := (Set.finite_range u).bddAbove
  exact ⟨L, max L U, .packPi (le_max_left ..) fun j =>
    (hlim j).enlarge (hL ⟨j, rfl⟩) ((hU ⟨j, rfl⟩).trans (le_max_right ..))⟩

theorem Equivalent.packPi (h : ∀ j, (x j).Equivalent (x' j)) : (packPi x).Equivalent (packPi x') := by
  let := Fintype.ofFinite J
  constructor
  · rw [D_packPi]; exact Finset.sum_eq_zero fun j _ => (h j).le
  · rw [D_packPi]; exact Finset.sum_eq_zero fun j _ => (h j).ge

theorem Admissible.packPi (h : ∀ j, (x j).Admissible) : (packPi x).Admissible := by
  let := Fintype.ofFinite J
  exact ⟨.packPi (fun j => (h j).bounded),
    (Equivalent.packPi fun j => (h j).equivalent).le,
    (defect_packPi (fun _ _ a => -a) x x).trans
      (Finset.sum_eq_zero fun j _ => (h j).self_neg)⟩

theorem live_packPi : (packPi x).Admissible ↔ ∀ j, (x j).Admissible := by
  refine ⟨?_, Admissible.packPi⟩
  let := Fintype.ofFinite J
  intro h j
  obtain ⟨l, u, hu⟩ := h.bounded
  constructor
  · exact ⟨l, u, (caps_packPi.mp hu).2 j⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg ..)).mp
      ((defect_packPi (fun _ _ => id) x x).symm.trans h.self_id) j (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg ..)).mp
      ((defect_packPi (fun _ _ a => -a) x x).symm.trans h.self_neg) j (Finset.mem_univ _)

end StateFamily

variable [StateSpace.Facts]
variable [∀ j i, AddCommGroup (X j i)] [∀ j i, Alphabet (X j i)]

def LimitState.packPi [Finite J] (a : ∀ j, LimitState B (X j)) : LimitState B (fun i => ∀ j, X j i) :=
  (StateFamily.packPi (fun j => (a j).rep)).obj

theorem StateFamily.Represents.packPi [Finite J] {x : ∀ j, StateFamily B (X j)} {a : ∀ j, LimitState B (X j)}
    (h : ∀ j, (x j).Represents (a j)) : (packPi x).Represents (LimitState.packPi a) :=
  (Admissible.packPi (fun j => (a j).live_rep)).represents.congr
    (.packPi (fun j => (h j).live)) (.packPi (fun j => (h j).equivalent (a j).represents))

namespace LimitState

theorem packPi_represents [Finite J] (a : ∀ j, LimitState B (X j)) :
    (StateFamily.packPi (fun j => (a j).rep)).Represents (packPi a) :=
  .packPi (fun j => (a j).represents)

variable [∀ j i, AddCommGroup (Y j i)] [∀ j i, Alphabet (Y j i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

theorem length_packPi [Fintype J] (a : ∀ j, LimitState B (X j)) :
    length (packPi a) = ∑ j, length (a j) := by
  rw [← (packPi_represents a).length_eq, StateFamily.length_packPi]
  rfl

theorem defect_packPi [Fintype J] {f : ∀ j i, X j i → Y j i}
    (hf : ∀ j, B.QuasiAdditive (f j)) (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    defect (fun i p j => f j i (p j)) (packPi a) (packPi b) =
      ∑ j, defect (f j) (a j) (b j) := by
  rw [← (packPi_represents a).defect_eq (packPi_represents b) (Scale.QuasiAdditive.piMap hf),
    StateFamily.defect_packPi f]
  rfl

theorem D_packPi [Fintype J] (a a' : ∀ j, LimitState B (X j)) :
    D (packPi a) (packPi a') = ∑ j, D (a j) (a' j) :=
  defect_packPi (f := fun _ _ => id) (fun _ => .id) a' a

section

variable [Finite J]

theorem defect_packPi_src (j : J) {f : ∀ i, X j i → Z i}
    (hf : B.QuasiAdditive f) (a : ∀ j, LimitState B (X j)) (z : LimitState B Z) :
    defect (fun i p => f i (p j)) (packPi a) z = defect f (a j) z := by
  rw [← (packPi_represents a).defect_eq z.represents (hf.comp (.proj (Y := X) j))]
  exact StateFamily.defect_packPi_src (X := X) j f _ _

theorem defect_packPi_tgt [DecidableEq J] (j : J) {f : ∀ i, Z i → X j i}
    (hf : B.QuasiAdditive f) (z : LimitState B Z) (a : ∀ j, LimitState B (X j)) :
    defect (fun i p => Pi.single j (f i p)) z (packPi a) = defect f z (a j) := by
  rw [← z.represents.defect_eq (packPi_represents a) ((Scale.QuasiAdditive.single (Y := X) j).comp hf)]
  exact StateFamily.defect_packPi_tgt (X := X) j f _ _

variable (B X) in
theorem packPi_anchor (t : ℝ) :
    packPi (fun j => anchor B (X j) t) = anchor B (fun i => ∀ j, X j i) t :=
  (StateFamily.Represents.packPi (fun j => StateFamily.represents_anchor B (X j) t)).unique
    (StateFamily.represents_anchor ..) (StateFamily.packPi_anchor ..)

theorem shift_packPi (a : ∀ j, LimitState B (X j)) (t : ℝ) :
    shift (packPi a) t = packPi (fun j => shift (a j) t) :=
  ((packPi_represents a).shift t).unique (.packPi fun j => (a j).represents.shift t) (StateFamily.shift_packPi ..)

theorem geo_packPi (a a' : ∀ j, LimitState B (X j)) (t : I) :
    geo (packPi a) (packPi a') t = packPi (fun j => geo (a j) (a' j) t) :=
  ((packPi_represents a).geo (packPi_represents a') t).unique
    (.packPi fun j => (a j).represents.geo (a' j).represents t) (StateFamily.geo_packPi ..)

variable {a a' : ∀ j, LimitState B (X j)} {l u : ℝ}

theorem packPi_le_iff : packPi a ≤ packPi a' ↔ ∀ j, a j ≤ a' j := by
  let := Fintype.ofFinite J
  simp only [le_def, D_packPi, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => D_nonneg ..),
    Finset.mem_univ, forall_const]

theorem packPi_mono (h : ∀ j, a j ≤ a' j) : packPi a ≤ packPi a' := packPi_le_iff.mpr h

theorem packPi_inj : packPi a = packPi a' ↔ ∀ j, a j = a' j := by
  simp only [le_antisymm_iff, packPi_le_iff, forall_and]

theorem band_packPi : Band l u (packPi a) ↔ l ≤ u ∧ ∀ j, Band l u (a j) := by
  constructor
  · rintro ⟨hle, hl, hu⟩
    rw [← packPi_anchor, packPi_le_iff] at hl hu
    exact ⟨hle, fun j => ⟨hle, hl j, hu j⟩⟩
  · rintro ⟨hle, h⟩
    refine ⟨hle, ?_, ?_⟩
    · rw [← packPi_anchor, packPi_le_iff]
      exact fun j => (h j).lower
    · rw [← packPi_anchor, packPi_le_iff]
      exact fun j => (h j).upper

theorem Band.packPi (hle : l ≤ u) (h : ∀ j, Band l u (a j)) : Band l u (packPi a) :=
  band_packPi.mpr ⟨hle, h⟩

theorem represents_packPi {x : ∀ j, StateFamily B (X j)} :
    (StateFamily.packPi x).Represents (packPi a) ↔ ∀ j, (x j).Represents (a j) := by
  refine ⟨fun h j => ?_, StateFamily.Represents.packPi⟩
  have hx := StateFamily.live_packPi.mp h.live
  have e := packPi_inj.mp ((StateFamily.Represents.packPi fun k => (hx k).represents).unique h rfl) j
  exact e ▸ (hx j).represents

theorem packPi_inf (a a' : ∀ j, LimitState B (X j)) :
    packPi (fun j => a j ⊓ a' j) = packPi a ⊓ packPi a' := by
  let := Fintype.ofFinite J
  refine eq_of_length_le (le_inf (packPi_mono fun _ => inf_le_left)
    (packPi_mono fun _ => inf_le_right)) ?_
  simp [length_inf, length_packPi, D_packPi, Finset.sum_sub_distrib]

theorem packPi_sup (a a' : ∀ j, LimitState B (X j)) :
    packPi (fun j => a j ⊔ a' j) = packPi a ⊔ packPi a' := by
  let := Fintype.ofFinite J
  symm
  refine eq_of_length_le (sup_le (packPi_mono fun _ => le_sup_left)
    (packPi_mono fun _ => le_sup_right)) ?_
  simp [length_sup, length_packPi, D_packPi, Finset.sum_add_distrib]

theorem clip_packPi (a : ∀ j, LimitState B (X j)) (l u : ℝ) :
    clip l u (packPi a) = packPi (fun j => clip l u (a j)) := by
  simp only [clip, packPi_inf, packPi_sup, packPi_anchor]

end

/-! ### Arrows -/

section
variable {J' : Type*} {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Alphabet (W i)]

theorem Map.sum_finset {t : Finset J'} {f : ∀ i, W i → J' → Z i} {w : LimitState B W} {z : LimitState B Z}
    (h : ∀ j ∈ t, Map (fun i p => f i p j) w z) :
    Map (fun i p => ∑ j ∈ t, f i p j) w z := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using Map.zero w z
  | @insert a _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

variable {a : ∀ j, LimitState B (X j)} {b : ∀ j, LimitState B (Y j)} {z : LimitState B Z}

section
variable [Finite J]

theorem map_single [DecidableEq J] (a : ∀ j, LimitState B (X j)) (j : J) :
    Map (fun _ => Pi.single j) (a j) (packPi a) :=
  ⟨.single j, (defect_packPi_tgt j (f := fun _ => id) .id (a j) a).trans (D_self _)⟩

theorem map_eval (a : ∀ j, LimitState B (X j)) (j : J) :
    Map (fun _ p => p j) (packPi a) (a j) :=
  ⟨.proj j, (defect_packPi_src j (f := fun _ => id) .id a (a j)).trans (D_self _)⟩

theorem map_to_packPi {f : ∀ i, Z i → ∀ j, X j i} :
    Map f z (packPi a) ↔ ∀ j, Map (fun i p => f i p j) z (a j) := by
  classical
  let := Fintype.ofFinite J
  refine ⟨fun h j => (map_eval a j).comp h, fun h => ?_⟩
  have : Map (fun i p => ∑ j, Pi.single j (f i p j)) z (packPi a) :=
    .sum_finset fun j _ => (map_single a j).comp (h j)
  exact this.congr fun _ _ => Finset.univ_sum_single _

theorem Map.pi {f : ∀ i, Z i → ∀ j, X j i} (h : ∀ j, Map (fun i p => f i p j) z (a j)) :
    Map f z (packPi a) :=
  map_to_packPi.mpr h

theorem map_from_packPi [DecidableEq J] {f : ∀ i, (∀ j, X j i) → Z i}
    (hf : B.QuasiAdditive f) :
    Map f (packPi a) z ↔ ∀ j, Map (fun i p => f i (Pi.single j p)) (a j) z := by
  let := Fintype.ofFinite J
  refine ⟨fun h j => h.comp (map_single a j), fun h => (map_near hf.columns).mpr ?_⟩
  exact .sum_finset fun j _ => (h j).comp (map_eval a j)

theorem map_piMap_iff {f : ∀ j i, X j i → Y j i} :
    Map (fun i p j => f j i (p j)) (packPi a) (packPi b) ↔ ∀ j, Map (f j) (a j) (b j) := by
  classical
  rw [map_to_packPi]
  exact ⟨fun h j => ((h j).comp (map_single a j)).congr (by simp),
    fun h j => (h j).comp (map_eval a j)⟩

theorem Map.piMap {f : ∀ j i, X j i → Y j i} (h : ∀ j, Map (f j) (a j) (b j)) :
    Map (fun i p j => f j i (p j)) (packPi a) (packPi b) :=
  map_piMap_iff.mpr h

variable {w : LimitState B (fun i => ∀ j, X j i)}

theorem le_packPi [DecidableEq J] :
    w ≤ packPi a ↔ ∀ j, Map (fun _ => Pi.single j) (a j) w :=
  map_id_iff.symm.trans (map_from_packPi .id)

theorem packPi_le :
    packPi a ≤ w ↔ ∀ j, Map (fun _ p => p j) w (a j) :=
  map_id_iff.symm.trans map_to_packPi

end

theorem map_row_pi_iff [Fintype J] {f : ∀ j i, X j i → Z i} :
    Map (fun i p => ∑ j, f j i (p j)) (packPi a) z ↔ ∀ j, Map (f j) (a j) z := by
  classical
  constructor
  · intro h j
    refine ((h.comp (map_single a j)).sub
      (map_thin (.const fun i => ∑ k ∈ Finset.univ.erase j, f k i 0) ..)).congr ?_
    intro i p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Pi.single_eq_same]
    refine (congrArg (fun x => (f j i p + x) - _) (Finset.sum_congr rfl ?_)).trans
      (add_sub_cancel_right ..)
    intro k hk
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
  · exact fun h => .sum_finset fun j _ => (h j).comp (map_eval a j)

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.ContinuousRepresentatives
section

/-!
# Continuous representatives from local estimates
-/

section
noncomputable section

open OAI.Analysis

section
open OAI.NumberTheory.Transcendence.Schanuel
open Metric Filter
open scoped Topology
variable {ι K : Type*} [PseudoMetricSpace K] [CompactSpace K]

theorem OAI.Analysis.Scale.coarse_le {s : Scale ι} (hw : Tendsto s.weight s.U (𝓝 0))
    {f : ι → K × K → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ ∀ z w : ι → K,
      (∀ᶠ i in s.U, dist (z i) (w i) < δ i) →
      s.eval (fun i => f i (z i, w i)) ≤ s.eval (fun i => f i (w i, w i)) := by
  choose δ hδ h using (fun i => Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hf i)) 1 one_pos)
  have e : s.eval (fun _ => 1) = 0 := s.eval_eq_zero_iff.mpr (by simpa using hw)
  refine ⟨δ,hδ, fun z w hn => ?_⟩
  refine le_trans ?_ ((add_le_add (le_refl _) e.le).trans_eq (add_zero _))
  rw [← s.eval_add]
  refine s.eval_mono (hn.mono fun i hi => ?_)
  have t : dist (f i (z i, w i)) (f i (w i, w i)) < 1 :=
    h i (by simp [Prod.dist_eq, hi])
  rw [Real.dist_eq] at t
  exact sub_le_iff_le_add'.mp (abs_lt.mp t).2.le

end

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

open scoped unitInterval Topology

variable {K : Type*} [PseudoMetricSpace K] [CompactSpace K]

/-- Continuous selection by gluing. Compare `CAT.LoopApprox` for a density
lemma; we similarly use patching here, phrased as a convex constraint
varying over the compact space. -/
theorem mix_select
    {W : Type*} [TopologicalSpace W] (mix : W → W → I → W)
    (mix_zero : ∀ a b, mix a b 0 = a) (mix_one : ∀ a b, mix a b 1 = b)
    (mix_cont : Continuous (fun p : W × W × I => mix p.1 p.2.1 p.2.2))
    (S : K → W → Prop)
    (convex : ∀ z a b, S z a → S z b → ∀ t, S z (mix a b t))
    (h : ∀ z, ∃ g : K → W, Continuous g ∧ ∀ᶠ y in 𝓝 z, S y (g y)) :
    ∃ g : K → W, Continuous g ∧ ∀ z, S z (g z) := by
  classical
  choose g hg he using h
  choose r hr hs using (fun z => Metric.eventually_nhds_iff.mp (he z))
  cases isEmpty_or_nonempty K
  · exact ⟨isEmptyElim, continuous_of_discreteTopology, isEmptyElim⟩
  let U (z : K) := ball z (r z / 2)
  have aux (s : Finset K) :
      ∃ f : K → W, Continuous f ∧ ∀ w ∈ s, ∀ y ∈ U w, S y (f y) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, hg (Classical.arbitrary K), by simp⟩
    | @insert z s _ ih =>
      obtain ⟨f, hf, hs'⟩ := ih
      let t (y : K) := Set.projIcc 0 1 zero_le_one ((r z - dist y z)/(r z/2))
      have ht : Continuous t := by unfold t; fun_prop
      refine ⟨fun y => mix (f y) (g z y) (t y),
        mix_cont.comp (hf.prodMk ((hg z).prodMk ht)), ?_⟩
      intro w hw y hy
      dsimp only
      rcases Finset.mem_insert.mp hw with he|hw
      · subst w
        change dist y z < r z / 2 at hy
        have ht1 : t y = 1 := Set.projIcc_of_right_le zero_le_one
          ((le_div_iff₀ (half_pos (hr z))).mpr (by linarith))
        rw [ht1, mix_one]
        exact hs z (hy.trans (half_lt_self (hr z)))
      specialize hs' w hw y hy
      by_cases hn : dist y z < r z
      · exact convex y _ _ hs' (hs z hn) _
      · have ht0 : t y = 0 := Set.projIcc_of_le_left zero_le_one
          ((div_le_iff₀ (half_pos (hr z))).mpr (by linarith))
        rw [ht0, mix_zero]
        exact hs'
  obtain ⟨s, hc⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, mem_ball_self (half_pos (hr z))⟩)
  obtain ⟨f, hf, hs'⟩ := aux s
  refine ⟨f, hf, fun z => ?_⟩
  obtain ⟨w, hw, hz⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ z))
  exact hs' w hw z hz

variable {ι : Type*}

variable [StateSpace.Facts]

private def fee {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :=
  StateSpace.D x y + StateSpace.D y x

private theorem fee_choice {A : StateSpace} {X : Type} [AddCommGroup X] (x y z : A X) (t : I) :
    fee (chord x y t) z ≤ fee x z ∨ fee (chord x y t) z ≤ fee y z := by
  have h : fee (chord x y t) z ≤ (1 - t : ℝ) * fee x z + t * fee y z := by
    have h₁ := StateSpace.defect_chord id x y z z t
    have h₂ := StateSpace.defect_chord id z z x y t
    rw [chord_same] at h₁ h₂
    unfold fee StateSpace.D
    linarith
  rcases le_total (fee x z) (fee y z) with hle|hle
  · right
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (unitInterval.le_one t))]
  · left
    linarith [mul_le_mul_of_nonneg_left hle (unitInterval.nonneg t)]

variable {B : ScaledFamily ι} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

private theorem represents_fee {a : LimitState B X} {x y z : StateFamily B X}
    (hx : x.Represents a) (hz : z.Represents a)
    (hy : y.Bounded)
    (he : ∀ i, fee (y i) (z i) ≤ fee (x i) (z i)) :
    y.Represents a := by
  have h : y.D z + z.D y ≤ x.D z + z.D x := by
    unfold StateFamily.D StateFamily.defect
    rw [← Scale.eval_add, ← Scale.eval_add]
    exact B.eval_mono (.of_forall he)
  rw [(hx.equivalent hz).le, (hx.equivalent hz).ge] at h
  refine hz.of_equivalent hy ⟨?_, ?_⟩ <;> linarith [y.D_nonneg z, z.D_nonneg y]

/-- Flexible patching criterion on a compact pseudometric space.

The candidate witnesses need only be valid locally on each radius patch.
They need to be continuous as a function of `z`, not of the patch index `w`. -/
theorem HasContinuousRep.of_patch {x : (ι → K) → LimitState B X}
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (p : ∀ i, K → K → B.arena i (X i))
    (hp : ∀ i w, Continuous (p i w))
    (hc : ∀ i w z, StateSpace.Caps 0 1 (p i w z))
    (hs : ∀ w z : ι → K, (∀ i, dist (z i) (w i) < δ i) →
      StateFamily.Represents (fun i => p i (w i) (z i)) (x z)) :
    HasContinuousRep x := by
  let S (i) (z : K) (y : B.arena i (X i)) :=
    StateSpace.Caps 0 1 y ∧
    ∃ w, dist z w < δ i ∧ fee y (p i z z) ≤ fee (p i w z) (p i z z)
  have h (i) : ∃ g : K → B.arena i (X i), Continuous g ∧ ∀ z, S i z (g z) := by
    apply mix_select chord chord_zero chord_one (continuous_chord continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
    · rintro z a b ⟨ha, wa, dwa, ea⟩ ⟨hb, wb, dwb, eb⟩ t
      refine ⟨ha.chord hb t, ?_⟩
      rcases fee_choice a b (p i z z) t with h|h
      · exact ⟨wa, dwa, h.trans ea⟩
      · exact ⟨wb, dwb, h.trans eb⟩
    · exact fun w => ⟨_, hp i w, Metric.eventually_nhds_iff.mpr
        ⟨δ i, hδ i, fun {z} hz => ⟨hc i w z, w, hz, le_rfl⟩⟩⟩
  choose g hg s using h
  refine ⟨g, hg, fun i z => (s i z).1, fun z => ?_⟩
  choose w hw e using (fun i => (s i (z i)).2)
  exact represents_fee (hs w z hw) (hs z z (fun i => by simpa using hδ i))
    ⟨_, _, .of_forall fun i => (s i (z i)).1⟩ e

theorem HasContinuousRep.of_coarse {x : (ι → K) → LimitState B X}
    (p : ∀ i, K → B.arena i (X i))
    (hc : ∀ i z, StateSpace.Caps 0 1 (p i z))
    (hs : ∀ z, StateFamily.Represents (fun i => p i (z i)) (x z))
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (he : ∀ z w, (∀ i, dist (z i) (w i) < δ i) → x z = x w) :
    HasContinuousRep x :=
  .of_patch hδ (fun i w _ => p i w) (fun _ _ => continuous_const)
    (fun i w _ => hc i w)
    (fun w z h => by rw [he z w h]; exact hs w)

/-- The converse: hasContinuousRep implies local constancy, for infinitesimal weights. -/
theorem HasContinuousRep.coarse {x : (ι → K) → LimitState B X} (hx : HasContinuousRep x)
    (hw : Tendsto B.weight B.U (𝓝 0)) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ ∀ z w : ι → K,
      (∀ᶠ i in B.U, dist (z i) (w i) < δ i) → x z = x w := by
  obtain ⟨p,hp,_,hs⟩ := hx
  let f (i) (a : K × K) := StateSpace.defect id (p i a.2) (p i a.1)
  have hc (i) : Continuous (f i) := by
    have h : Continuous (fun a : K × K => (p i a.2, p i a.1)) :=
      ((hp i).comp continuous_snd).prodMk ((hp i).comp continuous_fst)
    -- Infer composed function type without an expected type, for performance.
    have H := (StateSpace.continuous_defect id).comp h
    exact H
  obtain ⟨δ,hδ,h⟩ := Scale.coarse_le hw hc
  have he (z w : ι → K) (hn : ∀ᶠ i in B.U, dist (z i) (w i) < δ i) : x z ≤ x w := by
    refine LimitState.le_def.mpr (le_antisymm ?_ (LimitState.D_nonneg ..))
    refine le_trans ((hs z).D_eq (hs w)).ge (le_trans ?_
      (((hs w).D_eq (hs w)).le.trans_eq (LimitState.D_self _)))
    exact h z w hn
  exact ⟨δ,hδ, fun z w hn => (he z w hn).antisymm (he w z
    (hn.mono fun i hi => (dist_comm ..).trans_lt hi))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.ProductMaps
section

/-!
# Grading and change of labels for finite products
-/

section
noncomputable section

open OAI.Analysis

section
open OAI.NumberTheory.Transcendence.Schanuel
variable {ι : Type*} {J : Type} [Finite J] {X Y : J → ι → Type}
variable [∀ j i, AddCommGroup (X j i)] [∀ j i, AddCommGroup (Y j i)]

theorem OAI.Analysis.Scale.QuasiAdditiveEquiv.piCongrRight {s : Scale ι} {e : ∀ j i, X j i ≃ Y j i}
    (he : ∀ j, s.QuasiAdditiveEquiv (e j)) :
    s.QuasiAdditiveEquiv (fun i => Equiv.piCongrRight (fun j => e j i)) :=
  Scale.QuasiAdditive.piMap (fun j => (he j).quasi)

end

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable {J : Type} [Finite J] {X Y : J → ι → Type}
variable [∀ j i, AddCommGroup (X j i)] [∀ j i, AddCommGroup (Y j i)]

namespace LimitState

variable [StateSpace.Facts]

section

variable [∀ j i, Alphabet (X j i)] [∀ j i, Alphabet (Y j i)]

theorem relabel_piCongrRight {e : ∀ j i, X j i ≃ Y j i}
    (he : ∀ j, B.QuasiAdditiveEquiv (e j)) (a : ∀ j, LimitState B (X j)) :
    relabel (fun i => Equiv.piCongrRight (fun j => e j i)) (packPi a) =
      packPi (fun j => relabel (e j) (a j)) :=
  (relabel_eq_iff (.piCongrRight he)).mpr
    ⟨Map.piMap fun j => map_relabel (he j) _, Map.piMap fun j => map_relabel_symm (he j) _⟩

theorem packPi_splitAt [DecidableEq J] (a : ∀ j, LimitState B (X j)) (j : J) :
    packPi a = relabel (fun i => (Equiv.piSplitAt j (fun j => X j i)).symm)
      (pack (a j) (packPi fun k : {k // k ≠ j} => a k)) :=
  (packPi_represents a).unique
    (((a j).represents.pack (packPi_represents (fun k : {k // k ≠ j} => a k))).run
      (fun i => (Circuit.peelAdd j (fun j => X j i)).symm))
    (funext fun i => Circuit.packPi_splitAt (fun j => (a j).rep i) j)

theorem packPi_pack (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    packPi (fun j => pack (a j) (b j)) =
      relabel (fun i => (Equiv.arrowProdEquivProdArrow J (fun j => X j i) (fun j => Y j i)).symm)
        (pack (packPi a) (packPi b)) :=
  (StateFamily.Represents.packPi (fun j => (a j).represents.pack (b j).represents)).unique
    (((packPi_represents a).pack (packPi_represents b)).run (fun i =>
      { (Equiv.arrowProdEquivProdArrow J (fun j => X j i) (fun j => Y j i)).symm with
        map_add' := fun _ _ => rfl }))
    (funext fun i => Circuit.packPi_pack (fun j => (a j).rep i) (fun j => (b j).rep i))

variable {f : ∀ j i, X j i → Y j i}

theorem graphQuotient_packPi (hf : ∀ j, B.QuasiAdditive (f j))
    (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    graphQuotient (fun i p j => f j i (p j)) (packPi a) (packPi b) =
      packPi (fun j => graphQuotient (f j) (a j) (b j)) := by
  symm
  apply eq_of_length_le
  · exact (le_graphQuotient (.piMap hf)).mpr
      ⟨Map.piMap (fun j => map_graphQuotient (hf j) ..), packPi_mono fun j => graphQuotient_le (hf j) ..⟩
  · let := Fintype.ofFinite J
    rw [length_graphQuotient (.piMap hf), length_packPi, defect_packPi hf, length_packPi,
      ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun j _ => (length_graphQuotient (hf j) ..).symm).le

theorem graphKernel_packPi (hf : ∀ j, B.QuasiAdditive (f j))
    (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    graphKernel (fun i p j => f j i (p j)) (packPi a) (packPi b) =
      packPi (fun j => graphKernel (f j) (a j) (b j)) := by
  apply eq_of_length_le
  · exact (graphKernel_le (.piMap hf)).mpr
      ⟨packPi_mono (fun j => le_graphKernel (hf j) ..), Map.piMap (fun j => map_graphKernel (hf j) ..)⟩
  · let := Fintype.ofFinite J
    rw [length_packPi, length_graphKernel (.piMap hf), length_packPi, defect_packPi hf,
      ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun j _ => length_graphKernel (hf j) ..).le

theorem forward_packPi (hf : ∀ j, B.QuasiAdditive (f j)) (u : ℝ) (a : ∀ j, LimitState B (X j)) :
    forward (fun i p j => f j i (p j)) u (packPi a) =
      packPi (fun j => forward (f j) u (a j)) := by
  simp only [forward_def]
  rw [← packPi_anchor, graphQuotient_packPi hf]

theorem back_packPi (hf : ∀ j, B.QuasiAdditive (f j)) (l : ℝ) (b : ∀ j, LimitState B (Y j)) :
    back (fun i p j => f j i (p j)) l (packPi b) =
      packPi (fun j => back (f j) l (b j)) := by
  simp only [back_def]
  rw [← packPi_anchor, graphKernel_packPi hf]

end

/-! ### Also useful for products: change of labels -/

variable {U V U' V' : ι → Type}
variable [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
variable [∀ i, AddCommGroup (U' i)] [∀ i, AddCommGroup (V' i)]

variable {f : ∀ i, U i → V i} {g : ∀ i, U' i → V' i}
variable {e : ∀ i, U i ≃ U' i} {d : ∀ i, V i ≃ V' i}

omit [StateSpace.Facts] in
private theorem flip_square (hf : B.QuasiAdditive f) (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (sq : B.Near (fun i p => d i (f i p)) (fun i p => g i (e i p))) :
    B.QuasiAdditive g ∧ B.Near (fun i p => (d i).symm (g i p)) (fun i p => f i ((e i).symm p)) := by
  have sq' : B.Near (fun i p => d i (f i ((e i).symm p))) g := by
    simpa using sq.comp_right (fun i p => (e i).symm p)
  exact ⟨sq'.quasi (hd.quasi.comp (hf.comp he.symm.quasi)), by
    simpa using hd.symm.quasi.map_near sq'.symm⟩

variable [∀ i, Alphabet (U i)] [∀ i, Alphabet (V i)]
variable [∀ i, Alphabet (U' i)] [∀ i, Alphabet (V' i)]

theorem forward_relabel_square (hf : B.QuasiAdditive f) (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (sq : B.Near (fun i p => d i (f i p)) (fun i p => g i (e i p))) (u : ℝ) (a : LimitState B U) :
    forward g u (relabel e a) = relabel d (forward f u a) := by
  obtain ⟨hg, sq'⟩ := flip_square hf he hd sq
  symm
  rw [relabel_eq_iff hd, forward_def, forward_def]
  exact ⟨map_graphQuotient_square hf hg sq (map_relabel he a) (map_anchor hd.quasi u),
    map_graphQuotient_square hg hf sq' (map_relabel_symm he a) (map_anchor hd.symm.quasi u)⟩

theorem back_relabel_square (hf : B.QuasiAdditive f) (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (sq : B.Near (fun i p => d i (f i p)) (fun i p => g i (e i p))) (l : ℝ) (b : LimitState B V) :
    back g l (relabel d b) = relabel e (back f l b) := by
  obtain ⟨hg, sq'⟩ := flip_square hf he hd sq
  symm
  rw [relabel_eq_iff he, back_def, back_def]
  exact ⟨map_graphKernel_square hf hg sq (map_anchor he.quasi l) (map_relabel hd b),
    map_graphKernel_square hg hf sq' (map_anchor he.symm.quasi l) (map_relabel_symm hd b)⟩

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Products
section

/-!
Registers of slots as products of coordinate registers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Register
open Growth

variable {ι J : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite J]

/-- Coordinate registers to a slot register. -/
def lineup (x : J → Register B n Unit) : Register B n J :=
  LimitState.relabel (fun _ => (ComplexDigits.singles ..).symm.toEquiv) (LimitState.packPi x)

/-- Arbitrary blocks of coordinate registers. -/
def deck {α : J → Type} [∀ j, Finite (α j)]
    (x : ∀ j, Register B n (α j)) : Register B n (Sigma α) :=
  LimitState.relabel (fun _ => (ComplexDigits.sigma ..).symm.toEquiv) (LimitState.packPi x)

end OAI.NumberTheory.Transcendence.Schanuel.Register

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscInterpolation
section

/-!
# Transport of disc interpolation on order intervals

When a contraction preserves the difference in length across an interval,
interpolation commutes with the contraction throughout the interval.
-/

section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

variable {ι : Type*}

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

/-- Criterion for commuting with disks on retained intervals.

For example if we project from register X to Y (forward), it is enough to
verify: D contracts, meets are preserved, clouds are preserved, taking the
image of a disk and then refilling from the boundary gives a pointwise lower
bound for the image. This will suffice on any order interval whose length
doesn't drop. Similarly in the opposite orientation (back).
-/
structure DiscContraction (F : LimitState B X → LimitState B Y) : Prop extends IntervalContraction F where
  disks {x} (hx : Disc x) : SubDisc (F ∘ x) ∨ SuperDisc (F ∘ x)

namespace DiscContraction

variable {F : LimitState B X → LimitState B Y} (hF : DiscContraction F)

include hF

/-- Disk preservation when the length change is constant. -/
theorem disc_of_length {x} (hx : Disc x) {c : RealGerm B.U}
    (he : ∀ z, (F (x z)).length - (x z).length = c) :
    Disc (fun z => F (x z)) := by
  have h := hF.disks hx
  have hc : HasContinuousRep (F ∘ x) := h.elim (·.hasContinuousRep) (·.hasContinuousRep)
  have hg := hc.disc_discExtension
  refine hg.congr fun z => ?_
  have e := (hg.levelShade_length.sub hx.levelShade_length).const_of_rim
    (a := c) (fun ζ => by rw [hc.discExtension_rim]; exact he _) z
  have e' : (discExtension (F ∘ x) z).length = (F (x z)).length :=
    sub_left_inj.mp (e.trans (he z).symm)
  rcases h with s|s
  · exact (LimitState.eq_of_length_le (s.le z) e'.le).symm
  · exact LimitState.eq_of_length_le (s.ge z) e'.ge

theorem disc {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : Disc x) (hm : ∀ z, x z ∈ Set.Icc a b) :
    Disc (fun z => F (x z)) := by
  refine hF.disc_of_length hx (c := (F (x 0)).length - (x 0).length) fun z => ?_
  linarith [hF.length_sub h (hm 0) (hm z)]

end DiscContraction

/-- Comparison with arbitrary lower endpoint. -/
theorem Disc.lower_of_rim {x : (ι → ClosedUnitDisc) → LimitState B X} (hx : Disc x) {a : LimitState B X}
    (hr : ∀ ζ, a ≤ x (rim ζ)) (z) : a ≤ x z := by
  have u := (hr 1).trans (hx.band _).upper
  let a' := a ⊔ LimitState.anchor B X 0
  have d : Disc (fun _ => a') := .const
    ⟨zero_le_one, le_sup_right, sup_le u (LimitState.anchor_mono zero_le_one)⟩
  exact le_sup_left.trans (d.le_of_rim hx
    (fun ζ => sup_le (hr ζ) (hx.band _).lower) z)

theorem Disc.upper_of_rim {x : (ι → ClosedUnitDisc) → LimitState B X} (hx : Disc x) {b : LimitState B X}
    (hr : ∀ ζ, x (rim ζ) ≤ b) (z) : x z ≤ b := by
  have l := (hx.band _).lower.trans (hr 1)
  let b' := b ⊓ LimitState.anchor B X 1
  have d : Disc (fun _ => b') := .const
    ⟨zero_le_one, le_inf l (LimitState.anchor_mono zero_le_one), inf_le_right⟩
  exact (hx.le_of_rim d (fun ζ => le_inf (hr ζ) (hx.band _).upper) z).trans
    inf_le_left

theorem HasContinuousRep.extendBoundary_mem {x : (ι → Circle) → LimitState B X} (hx : HasContinuousRep x)
    {a b} (hm : ∀ ζ, x ζ ∈ Set.Icc a b) (z) :
    extendBoundary x z ∈ Set.Icc a b :=
  ⟨hx.disc_extendBoundary.lower_of_rim (fun ζ => by rw [hx.extendBoundary_rim]; exact (hm ζ).1) z,
   hx.disc_extendBoundary.upper_of_rim (fun ζ => by rw [hx.extendBoundary_rim]; exact (hm ζ).2) z⟩

namespace DiscContraction

variable {F : LimitState B X → LimitState B Y} (hF : DiscContraction F)

include hF

theorem extendBoundary_eq {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : HasContinuousRep x) (hm : ∀ ζ, x ζ ∈ Set.Icc a b) (z) :
    extendBoundary (fun ζ => F (x ζ)) z = F (extendBoundary x z) :=
  ((hF.disc h hx.disc_extendBoundary (hx.extendBoundary_mem hm)).eq_extendBoundary
    (loop := fun ζ => F (x ζ))
    (fun ζ => congrArg F (hx.extendBoundary_rim ζ)) z).symm

theorem disc_iff_on_rim {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : HasContinuousRep (fun ζ => x (rim ζ))) (hm : ∀ z, x z ∈ Set.Icc a b) :
    Disc (fun z => F (x z)) ↔ Disc x := by
  refine ⟨fun d => ?_, fun d => hF.disc h d hm⟩
  refine hx.disc_extendBoundary.congr fun z => ?_
  apply hF.injOn h (hx.extendBoundary_mem (fun _ => hm _) z) (hm z)
  rw [← hF.extendBoundary_eq h hx (fun _ => hm _)]
  exact d.discExtension_eq z

theorem disc_iff {a b}
    (h : (F b).length - (F a).length = b.length - a.length)
    {x} (hx : HasContinuousRep x) (hm : ∀ z, x z ∈ Set.Icc a b) :
    Disc (fun z => F (x z)) ↔ Disc x :=
  hF.disc_iff_on_rim h hx.on_rim hm

end DiscContraction

/-! ### Grades -/

section

variable {Q K : ι → Type}
variable [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
variable [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Q i × K i}
variable {L : Type*} [TopologicalSpace L]

theorem gradeQuotient_continuous {A : StateSpace} {W U V : Type} (e : W ≃ U × V) :
    Continuous (StateSpace.gradeQuotient (A := A) e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
    simpa using StateSpace.dist_gradeQuotient e x y)).continuous

theorem HasContinuousRep.gradeQuotient {x : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (he : Tile e) :
    HasContinuousRep (fun z => (x z).gradeQuotient e) :=
  let ⟨p,hp,hc,hs⟩ := hx
  ⟨fun i z => StateSpace.gradeQuotient (e i) (p i z),
   fun i => (gradeQuotient_continuous (e i)).comp (hp i),
   fun i z => (hc i z).gradeQuotient (he i), fun z => (hs z).gradeQuotient he⟩

theorem gradeKernel_continuous {A : StateSpace} {W U V : Type} (e : W ≃ U × V) :
    Continuous (StateSpace.gradeKernel (A := A) e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
    simpa using StateSpace.dist_gradeKernel e x y)).continuous

theorem HasContinuousRep.gradeKernel {x : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (he : Tile e) :
    HasContinuousRep (fun z => (x z).gradeKernel e) :=
  let ⟨p,hp,hc,hs⟩ := hx
  ⟨fun i z => StateSpace.gradeKernel (e i) (p i z),
   fun i => (gradeKernel_continuous (e i)).comp (hp i),
   fun i z => (hc i z).gradeKernel (he i), fun z => (hs z).gradeKernel he⟩

variable {x : (ι → ClosedUnitDisc) → LimitState B X}

theorem HasContinuousRep.discExtension_gradeQuotient (hx : HasContinuousRep x) (he : Tile e) (z) :
    discExtension (fun z => (x z).gradeQuotient e) z ≤ (discExtension x z).gradeQuotient e :=
  (LimitState.le_gradeQuotient he).mpr (hx.map_discExtension (hx.gradeQuotient he)
    (fun ζ => LimitState.map_proj he (x (rim ζ))) z)

theorem HasContinuousRep.discExtension_gradeKernel (hx : HasContinuousRep x) (he : Tile e) (z) :
    (discExtension x z).gradeKernel e ≤ discExtension (fun z => (x z).gradeKernel e) z :=
  (LimitState.gradeKernel_le he).mpr ((hx.gradeKernel he).map_discExtension hx
    (fun ζ => LimitState.map_incl he (x (rim ζ))) z)

theorem SuperDisc.gradeQuotient (hx : SuperDisc x) (he : Tile e) :
    SuperDisc (fun z => (x z).gradeQuotient e) where
  hasContinuousRep := hx.hasContinuousRep.gradeQuotient he
  ge z := (hx.hasContinuousRep.discExtension_gradeQuotient he z).trans (LimitState.gradeQuotient_mono he (hx.ge z))

theorem SubDisc.gradeKernel (hx : SubDisc x) (he : Tile e) :
    SubDisc (fun z => (x z).gradeKernel e) where
  hasContinuousRep := hx.hasContinuousRep.gradeKernel he
  le z := (LimitState.gradeKernel_mono he (hx.le z)).trans (hx.hasContinuousRep.discExtension_gradeKernel he z)

theorem Disc.gradeQuotient (hx : Disc x) (he : Tile e) {a : RealGerm B.U}
    (hl : ∀ z, ((x z).gradeQuotient e).length = a) :
    Disc (fun z => (x z).gradeQuotient e) :=
  (hx.superDisc.gradeQuotient he).disc hl

theorem Tile.discContraction_gradeQuotient (he : Tile e) :
    DiscContraction (LimitState.gradeQuotient (B := B) e) where
  toIntervalContraction := LimitState.intervalContraction_gradeQuotient he
  disks hx := .inr (hx.superDisc.gradeQuotient he)

theorem Disc.gradeKernel (hx : Disc x) (he : Tile e) {a : RealGerm B.U}
    (hl : ∀ z, ((x z).gradeKernel e).length = a) :
    Disc (fun z => (x z).gradeKernel e) :=
  (hx.subDisc.gradeKernel he).disc hl

theorem Tile.discContraction_gradeKernel (he : Tile e) :
    DiscContraction (LimitState.gradeKernel (B := B) e) where
  toIntervalContraction := LimitState.intervalContraction_gradeKernel he
  disks hx := .inl (hx.subDisc.gradeKernel he)

theorem HasContinuousRep.inf {x y : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (hy : HasContinuousRep y) :
    HasContinuousRep (fun z => x z ⊓ y z) :=
  ((hx.pack hy).gradeQuotient Tile.diff).congr (fun _ => LimitState.gradeQuotient_diff ..)

theorem SuperDisc.inf {y} (hx : SuperDisc x) (hy : SuperDisc y) :
    SuperDisc (fun z => x z ⊓ y z) := by
  simp_rw [← LimitState.gradeQuotient_diff]
  exact (hx.pack hy).gradeQuotient Tile.diff

theorem Disc.inf {y} (hx : Disc x) (hy : Disc y) {a : RealGerm B.U}
    (hl : ∀ z, (x z ⊓ y z).length = a) :
    Disc (fun z => x z ⊓ y z) :=
  (hx.superDisc.inf hy.superDisc).disc hl

theorem HasContinuousRep.sup {x y : (ι → L) → LimitState B X} (hx : HasContinuousRep x) (hy : HasContinuousRep y) :
    HasContinuousRep (fun z => x z ⊔ y z) :=
  ((hx.pack hy).gradeKernel Tile.diff).congr (fun _ => LimitState.gradeKernel_diff ..)

theorem SubDisc.sup {y} (hx : SubDisc x) (hy : SubDisc y) :
    SubDisc (fun z => x z ⊔ y z) := by
  simp_rw [← LimitState.gradeKernel_diff]
  exact (hx.pack hy).gradeKernel Tile.diff

theorem Disc.sup {y} (hx : Disc x) (hy : Disc y) {a : RealGerm B.U}
    (hl : ∀ z, (x z ⊔ y z).length = a) :
    Disc (fun z => x z ⊔ y z) :=
  (hx.subDisc.sup hy.subDisc).disc hl

end

theorem LimitState.discContraction_inf (y : LimitState B X) (hy : LimitState.Band 0 1 y) :
    DiscContraction (fun x => x ⊓ y) where
  toIntervalContraction := LimitState.intervalContraction_inf y
  disks hx := .inr (hx.superDisc.inf (Disc.const hy).superDisc)

theorem LimitState.discContraction_sup (y : LimitState B X) (hy : LimitState.Band 0 1 y) :
    DiscContraction (fun x => x ⊔ y) where
  toIntervalContraction := LimitState.intervalContraction_sup y
  disks hx := .inl (hx.subDisc.sup (Disc.const hy).subDisc)

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
section

/-!
## Register products

Coherence recipe (arbitrary permuted product trees): `apply Growth.LimitState.eq_by_maps`,
then simp `Register.map_to_pair`, `Register.map_to_reindex`, etc. This leaves equivalence
of conjunctions over the leaves, matching when the lineup maps match.
See examples below.

The quantitative invariants, bands and order are multiplicative in the appropriate senses.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState
open scoped Alphabet unitInterval

variable {ι : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}
variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

namespace Growth.LimitState

theorem eq_by_maps {x y : LimitState B Z}
    (h : ∀ z, Map (fun _ => id) z x ↔ Map (fun _ => id) z y) :
    x = y := by
  simp only [map_id_iff] at h
  exact le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

theorem band_iff_relabel {l u} {e : ∀ i, Z i ≃ Y i} (he : B.QuasiAdditiveEquiv e) {x : LimitState B Z} :
    Band l u (relabel e x) ↔ Band l u x :=
  ⟨fun h => relabel_symm_cancel he x ▸ h.relabel he.symm, (·.relabel he)⟩

end Growth.LimitState

namespace Register

theorem map_to_conj {α : Type} [Finite α] {x : Register B n α} {z : LimitState B Z}
    {f : ∀ i, Z i → ComplexDigits (n i) α} :
    Map f z (conj x) ↔ Map (fun i p a => Line.bar _ (f i p a)) z x :=
  map_to_relabel (.addEquiv _)

section

variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {x y : Register B n α}

variable (x y)

theorem length_reindex :
    length (reindex e x) = length x := by
  rw [reindex, length_relabel (.addEquiv _)]

theorem D_reindex :
    D (reindex e x) (reindex e y) = D x y := by
  simp only [reindex]
  rw [D_relabel (.addEquiv _)]

variable {x y}

theorem map_to_reindex {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) α'} :
    Map f z (reindex e x) ↔
      Map (fun i p a => f i p (e a)) z x :=
  map_to_relabel (.addEquiv _)

theorem reindex_le_reindex :
    reindex e x ≤ reindex e y ↔ x ≤ y := by
  simp only [reindex]
  rw [relabel_le_relabel (.addEquiv _)]

theorem reindex_mono (h : x ≤ y) :
    reindex e x ≤ reindex e y :=
  (reindex_le_reindex e).mpr h

theorem reindex_inj :
    reindex e x = reindex e y ↔ x = y := by
  simp only [le_antisymm_iff, reindex_le_reindex]

theorem reindex_anchor (t : ℝ) :
    reindex e (anchor B (fun i => ComplexDigits (n i) α) t) = anchor B (fun i => ComplexDigits (n i) α') t := by
  rw [reindex, relabel_anchor (.addEquiv _)]

theorem band_reindex {l u} :
    Band l u (reindex e x) ↔ Band l u x := by
  rw [reindex, band_iff_relabel (.addEquiv _)]

theorem represents_reindex {r : StateFamily B (fun i => ComplexDigits (n i) α)}
    (h : r.Represents x) :
    (r.run (fun _ => (ComplexDigits.reindex _ e).toEquiv)).Represents (reindex e x) :=
  h.run _

variable (x y)

theorem conj_reindex :
    conj (reindex e x) = reindex e (conj x) := by
  apply eq_by_maps
  intro z
  simp only [map_to_reindex, map_to_conj]

theorem shift_reindex (t : ℝ) :
    shift (reindex e x) t = reindex e (shift x t) := by
  unfold reindex
  rw [← relabel_shift (.addEquiv _)]

theorem geo_reindex (t : I) :
    geo (reindex e x) (reindex e y) t = reindex e (geo x y t) := by
  unfold reindex
  rw [← relabel_geo (.addEquiv _)]

theorem reindex_inf :
    reindex e (x ⊓ y) = reindex e x ⊓ reindex e y := by
  unfold reindex
  rw [relabel_inf (.addEquiv _)]

theorem reindex_sup :
    reindex e (x ⊔ y) = reindex e x ⊔ reindex e y := by
  unfold reindex
  rw [relabel_sup (.addEquiv _)]

theorem clip_reindex (l u : ℝ) :
    clip l u (reindex e x) = reindex e (clip l u x) := by
  simp only [clip, reindex_inf, reindex_sup, reindex_anchor]

end

section

variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {x₁ y₁ : Register B n α₁} {x₂ y₂ : Register B n α₂}

variable (x₁ y₁ x₂ y₂)

theorem length_pair :
    length (pair x₁ x₂) = length x₁ + length x₂ := by
  rw [pair, length_relabel (.addEquiv _), length_pack]

theorem D_pair :
    D (pair x₁ x₂) (pair y₁ y₂) = D x₁ y₁ + D x₂ y₂ := by
  simp only [pair]
  rw [D_relabel (.addEquiv _), D_pack]

variable {x₁ y₁ x₂ y₂}

theorem map_to_pair {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) (α₁ ⊕ α₂)} :
    Map f z (pair x₁ x₂) ↔
      Map (fun i p a => f i p (Sum.inl a)) z x₁ ∧ Map (fun i p a => f i p (Sum.inr a)) z x₂ :=
  (map_to_relabel (.addEquiv _)).trans map_to_pack

theorem pair_le_pair :
    pair x₁ x₂ ≤ pair y₁ y₂ ↔ x₁ ≤ y₁ ∧ x₂ ≤ y₂ := by
  simp only [pair]
  rw [relabel_le_relabel (.addEquiv _), pack_le_iff]

theorem pair_mono (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    pair x₁ x₂ ≤ pair y₁ y₂ :=
  pair_le_pair.mpr ⟨h₁,h₂⟩

theorem pair_inj :
    pair x₁ x₂ = pair y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  simp only [le_antisymm_iff, pair_le_pair]
  exact and_and_and_comm

theorem pair_anchor (t : ℝ) :
    pair (anchor B (fun i => ComplexDigits (n i) α₁) t) (anchor B (fun i => ComplexDigits (n i) α₂) t) =
      anchor B (fun i => ComplexDigits (n i) (α₁ ⊕ α₂)) t := by
  rw [pair, pack_anchor, relabel_anchor (.addEquiv _)]

theorem band_pair {l u} :
    Band l u (pair x₁ x₂) ↔ Band l u x₁ ∧ Band l u x₂ := by
  rw [pair, band_iff_relabel (.addEquiv _), band_pack]

theorem represents_pair {r₁ : StateFamily B (fun i => ComplexDigits (n i) α₁)} {r₂ : StateFamily B (fun i => ComplexDigits (n i) α₂)}
    (h₁ : r₁.Represents x₁) (h₂ : r₂.Represents x₂) :
    ((StateFamily.pack r₁ r₂).run (fun _ => (ComplexDigits.binary _ α₁ α₂).symm.toEquiv)).Represents (pair x₁ x₂) :=
  (h₁.pack h₂).run _

variable (x₁ x₂ y₁ y₂)

theorem conj_pair :
    conj (pair x₁ x₂) = pair (conj x₁) (conj x₂) := by
  apply eq_by_maps
  intro z
  simp only [map_to_pair, map_to_conj]

theorem shift_pair (t : ℝ) :
    shift (pair x₁ x₂) t = pair (shift x₁ t) (shift x₂ t) := by
  unfold pair
  rw [← relabel_shift (.addEquiv _), shift_pack]

theorem geo_pair (t : I) :
    geo (pair x₁ x₂) (pair y₁ y₂) t = pair (geo x₁ y₁ t) (geo x₂ y₂ t) := by
  unfold pair
  rw [← relabel_geo (.addEquiv _), geo_pack]

theorem pair_inf :
    pair (x₁ ⊓ y₁) (x₂ ⊓ y₂) = pair x₁ x₂ ⊓ pair y₁ y₂ := by
  unfold pair
  rw [pack_inf, relabel_inf (.addEquiv _)]

theorem pair_sup :
    pair (x₁ ⊔ y₁) (x₂ ⊔ y₂) = pair x₁ x₂ ⊔ pair y₁ y₂ := by
  unfold pair
  rw [pack_sup, relabel_sup (.addEquiv _)]

theorem clip_pair (l u : ℝ) :
    clip l u (pair x₁ x₂) = pair (clip l u x₁) (clip l u x₂) := by
  simp only [clip, pair_inf, pair_sup, pair_anchor]

end

section

variable {J : Type} {α : J → Type} [∀ j, Finite (α j)]
variable {x y : ∀ j, Register B n (α j)}

variable (x y)

theorem length_deck [Fintype J] :
    length (deck x) = ∑ j, length (x j) := by
  rw [deck, length_relabel (.addEquiv _), length_packPi]

theorem D_deck [Fintype J] :
    D (deck x) (deck y) = ∑ j, D (x j) (y j) := by
  simp only [deck]
  rw [D_relabel (.addEquiv _), D_packPi]

variable {x y}
variable [Finite J]

theorem map_to_deck {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) (Sigma α)} :
    Map f z (deck x) ↔
      ∀ j, Map (fun i p a => f i p (Sigma.mk j a)) z (x j) :=
  (map_to_relabel (.addEquiv _)).trans map_to_packPi

theorem deck_le_deck :
    deck x ≤ deck y ↔ ∀ j, (x j) ≤ (y j) := by
  simp only [deck]
  rw [relabel_le_relabel (.addEquiv _), packPi_le_iff]

theorem deck_mono (h : ∀ j, x j ≤ y j) :
    deck x ≤ deck y :=
  deck_le_deck.mpr h

theorem deck_inj :
    deck x = deck y ↔ ∀ j, (x j) = (y j) := by
  simp only [le_antisymm_iff, deck_le_deck, forall_and]

theorem deck_anchor (t : ℝ) :
    deck (fun j => anchor B (fun i => ComplexDigits (n i) (α j)) t) = anchor B (fun i => ComplexDigits (n i) (Sigma α)) t := by
  rw [deck, packPi_anchor, relabel_anchor (.addEquiv _)]

theorem band_deck {l u} :
    Band l u (deck x) ↔ l ≤ u ∧ ∀ j, Band l u (x j) := by
  rw [deck, band_iff_relabel (.addEquiv _), band_packPi]

theorem represents_deck {r : ∀ j, StateFamily B (fun i => ComplexDigits (n i) (α j))}
    (h : ∀ j, (r j).Represents (x j)) :
    ((StateFamily.packPi r).run (fun _ => (ComplexDigits.sigma _ α).symm.toEquiv)).Represents (deck x) :=
  (StateFamily.Represents.packPi h).run _

variable (x y)

theorem conj_deck :
    conj (deck x) = deck (fun j => conj (x j)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_deck, map_to_conj]

theorem shift_deck (t : ℝ) :
    shift (deck x) t = deck (fun j => shift (x j) t) := by
  unfold deck
  rw [← relabel_shift (.addEquiv _), shift_packPi]

theorem geo_deck (t : I) :
    geo (deck x) (deck y) t = deck (fun j => geo (x j) (y j) t) := by
  unfold deck
  rw [← relabel_geo (.addEquiv _), geo_packPi]

theorem deck_inf :
    deck (fun j => (x j) ⊓ (y j)) = deck x ⊓ deck y := by
  unfold deck
  rw [packPi_inf, relabel_inf (.addEquiv _)]

theorem deck_sup :
    deck (fun j => (x j) ⊔ (y j)) = deck x ⊔ deck y := by
  unfold deck
  rw [packPi_sup, relabel_sup (.addEquiv _)]

theorem clip_deck (l u : ℝ) :
    clip l u (deck x) = deck (fun j => clip l u (x j)) := by
  simp only [clip, deck_inf, deck_sup, deck_anchor]

end

section

variable {J : Type}
variable {x y : J → Register B n Unit}

variable (x y)

theorem length_lineup [Fintype J] :
    length (lineup x) = ∑ j, length (x j) := by
  rw [lineup, length_relabel (.addEquiv _), length_packPi]

theorem D_lineup [Fintype J] :
    D (lineup x) (lineup y) = ∑ j, D (x j) (y j) := by
  simp only [lineup]
  rw [D_relabel (.addEquiv _), D_packPi]

variable {x y}
variable [Finite J]

theorem map_to_lineup {z : LimitState B Z} {f : ∀ i, Z i → ComplexDigits (n i) J} :
    Map f z (lineup x) ↔
      ∀ j, Map (fun i p _ => f i p j) z (x j) :=
  (map_to_relabel (.addEquiv _)).trans map_to_packPi

theorem lineup_le_lineup :
    lineup x ≤ lineup y ↔ ∀ j, (x j) ≤ (y j) := by
  simp only [lineup]
  rw [relabel_le_relabel (.addEquiv _), packPi_le_iff]

theorem lineup_mono (h : ∀ j, x j ≤ y j) :
    lineup x ≤ lineup y :=
  lineup_le_lineup.mpr h

theorem lineup_inj :
    lineup x = lineup y ↔ ∀ j, (x j) = (y j) := by
  simp only [le_antisymm_iff, lineup_le_lineup, forall_and]

theorem lineup_anchor (t : ℝ) :
    lineup (fun _ => anchor B (fun i => ComplexDigits (n i) Unit) t) = anchor B (fun i => ComplexDigits (n i) J) t := by
  rw [lineup, packPi_anchor, relabel_anchor (.addEquiv _)]

theorem band_lineup {l u} :
    Band l u (lineup x) ↔ l ≤ u ∧ ∀ j, Band l u (x j) := by
  rw [lineup, band_iff_relabel (.addEquiv _), band_packPi]

theorem represents_lineup {r : J → StateFamily B (fun i => ComplexDigits (n i) Unit)}
    (h : ∀ j, (r j).Represents (x j)) :
    ((StateFamily.packPi r).run (fun _ => (ComplexDigits.singles _ J).symm.toEquiv)).Represents (lineup x) :=
  (StateFamily.Represents.packPi h).run _

variable (x y)

theorem conj_lineup :
    conj (lineup x) = lineup (fun j => conj (x j)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_lineup, map_to_conj]

theorem shift_lineup (t : ℝ) :
    shift (lineup x) t = lineup (fun j => shift (x j) t) := by
  unfold lineup
  rw [← relabel_shift (.addEquiv _), shift_packPi]

theorem geo_lineup (t : I) :
    geo (lineup x) (lineup y) t = lineup (fun j => geo (x j) (y j) t) := by
  unfold lineup
  rw [← relabel_geo (.addEquiv _), geo_packPi]

theorem lineup_inf :
    lineup (fun j => (x j) ⊓ (y j)) = lineup x ⊓ lineup y := by
  unfold lineup
  rw [packPi_inf, relabel_inf (.addEquiv _)]

theorem lineup_sup :
    lineup (fun j => (x j) ⊔ (y j)) = lineup x ⊔ lineup y := by
  unfold lineup
  rw [packPi_sup, relabel_sup (.addEquiv _)]

theorem clip_lineup (l u : ℝ) :
    clip l u (lineup x) = lineup (fun j => clip l u (x j)) := by
  simp only [clip, lineup_inf, lineup_sup, lineup_anchor]

end

/-! ### Coherence -/

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]

@[simp] theorem reindex_refl (x : Register B n α) : reindex (Equiv.refl α) x = x :=
  relabel_refl _

theorem reindex_trans (e : α ≃ β) (d : β ≃ γ) (x : Register B n α) :
    reindex (e.trans d) x = reindex d (reindex e x) := by
  apply eq_by_maps
  intro z
  simp only [map_to_reindex, Equiv.trans_apply]

@[simp] theorem reindex_symm_cancel (e : α ≃ β) (x : Register B n α) :
    reindex e.symm (reindex e x) = x := by rw [← reindex_trans]; simp

@[simp] theorem reindex_symm_cancel' (e : α ≃ β) (x : Register B n β) :
    reindex e (reindex e.symm x) = x := reindex_symm_cancel e.symm x

@[simp] theorem lineup_unit (x : Unit → Register B n Unit) : lineup x = x () := by
  apply eq_by_maps
  intro z
  rw [map_to_lineup]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem reindex_lineup (e : α ≃ β) (x : α → Register B n Unit) :
    reindex e (lineup x) = lineup (fun j => x (e.symm j)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_reindex, map_to_lineup]
  exact e.forall_congr (fun a => by rw [e.symm_apply_apply])

theorem lineup_sum (x : α ⊕ β → Register B n Unit) :
    lineup x = pair (lineup (fun a => x (.inl a))) (lineup (fun b => x (.inr b))) := by
  apply eq_by_maps
  intro z
  simp only [map_to_lineup, map_to_pair, Sum.forall]

theorem lineup_sigma {β : α → Type} [∀ a, Finite (β a)] (x : Sigma β → Register B n Unit) :
    lineup x = deck (fun a => lineup (fun b => x ⟨a,b⟩)) := by
  apply eq_by_maps
  intro z
  simp only [map_to_lineup, map_to_deck, Sigma.forall]

theorem reindex_swap (x : Register B n α) (y : Register B n β) :
    reindex (Equiv.sumComm α β) (pair x y) = pair y x := by
  apply eq_by_maps
  intro z
  simp only [map_to_pair, map_to_reindex]
  exact and_comm

theorem reindex_assoc (x : Register B n α) (y : Register B n β) (z : Register B n γ) :
    reindex (Equiv.sumAssoc α β γ) (pair (pair x y) z) = pair x (pair y z) := by
  apply eq_by_maps
  intro w
  simp only [map_to_pair, map_to_reindex]
  exact and_assoc

theorem reindex_pair {α' β' : Type} [Finite α'] [Finite β']
    (e : α ≃ α') (d : β ≃ β') (x : Register B n α) (y : Register B n β) :
    reindex (e.sumCongr d) (pair x y) = pair (reindex e x) (reindex d y) := by
  apply eq_by_maps
  intro z
  simp only [map_to_pair, map_to_reindex]
  rfl

end Register
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscOperations
section

/-!
# Order operations on discs

Joins and pullbacks preserve subdiscs. Meets and pushforwards preserve
superdiscs. Constant length gives the corresponding closure results for discs.
-/

section
noncomputable section

open OAI.Analysis

section
open OAI.NumberTheory.Transcendence.Schanuel
variable {ι K : Type*} [PseudoMetricSpace K] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

/-- Parameterized family of quasi-maps that are Near for close parameters. -/
structure OAI.Analysis.Scale.LocallyClose (s : Scale ι) (f : ∀ i, K → X i → Y i) : Prop where
  quasi (z : ι → K) : s.QuasiAdditive (fun i => f i (z i))
  small : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
    ∀ z w : ι → K, (∀ i, dist (z i) (w i) < δ i) →
      s.Near (fun i => f i (z i)) (fun i => f i (w i))

variable {f : ∀ i, K → X i → Y i}

theorem OAI.Analysis.Scale.LocallyClose.mix {s : Scale ι} (hf : s.LocallyClose f) :
    s.LocallyClose (fun i z t => mixQuot (f i z) t) where
  quasi z := (hf.quasi z).mix.quasi
  small := by
    obtain ⟨δ,hδ,e⟩ := hf.small
    exact ⟨δ,hδ, fun z w h =>
      (((e z w h).comp_right (fun _ => Prod.fst)).add (.refl (fun _ => Prod.snd))).pair
        (.refl (fun _ => Prod.fst))⟩

end

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

open Circuit

variable {ι : Type*}

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

section

variable {A : StateSpace} {S T : Type} [AddCommGroup T] [Alphabet T]

private def warm (f : S → T) (p : A S) : A T :=
  StateSpace.gradeQuotient (mixQuot f) (Circuit.pack p (A.anchor T 1))

private theorem warm_continuous (f : S → T) : Continuous (warm (A := A) f) :=
  (gradeQuotient_continuous (mixQuot f)).comp
    (continuous_pack.comp (continuous_id.prodMk continuous_const))

private theorem warm_caps [AddCommGroup S] (f : S → T) {p : A S} (h : StateSpace.Caps 0 1 p) :
    StateSpace.Caps 0 1 (warm f p) :=
  have ha : StateSpace.Caps 0 1 (A.anchor T 1) := StateSpace.caps_anchor _ zero_le_one le_rfl
  ⟨zero_le_one, StateSpace.Lower.gradeQuotient (StateSpace.Lower.pack h.lower ha.lower) _, StateSpace.upper_gradeQuotient_mix _ _ ha.upper⟩

end

section Vary

variable {K : Type*} [PseudoMetricSpace K] {f : ∀ i, K → X i → Y i}

variable [CompactSpace K] {x : (ι → K) → LimitState B X} {y : (ι → K) → LimitState B Y}

theorem HasContinuousRep.relabel_vary (hx : HasContinuousRep x) {e : ∀ i, K → X i ≃ Y i}
    (he : B.LocallyClose (fun i z t => e i z t)) :
    HasContinuousRep (fun z => (x z).relabel (fun i => e i (z i))) := by
  obtain ⟨δ,hδ,sm⟩ := he.small
  obtain ⟨p,hp,hc,hs⟩ := hx
  refine .of_patch hδ (fun i w z => warm (e i w) (p i z))
    (fun i _ => (warm_continuous _).comp (hp i))
    (fun i _ z => warm_caps _ (hc i z)) ?_
  intro w z h
  rw [LimitState.relabel_near (he.quasi z) (sm z w h)]
  exact (hs z).transit (.of_forall fun i => hc i _) (he.quasi w)

theorem HasContinuousRep.graphQuotient_vary (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => LimitState.graphQuotient (fun i => f i (z i)) (x z) (y z)) := by
  simp_rw [LimitState.graphQuotient_def]
  exact ((hx.pack hy).relabel_vary hf.mix).gradeQuotient .refl

theorem HasContinuousRep.graphKernel_vary (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => LimitState.graphKernel (fun i => f i (z i)) (x z) (y z)) := by
  simp_rw [LimitState.graphKernel_def]
  exact ((hx.pack hy).relabel_vary hf.mix).gradeKernel .refl

theorem HasContinuousRep.forward_vary (hx : HasContinuousRep x) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => (x z).forward (fun i => f i (z i)) 1) := by
  simp_rw [LimitState.forward_def]
  exact hx.graphQuotient_vary (.const (LimitState.band_anchor B Y zero_le_one le_rfl)) hf

theorem HasContinuousRep.back_vary (hy : HasContinuousRep y) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => (y z).back (fun i => f i (z i)) 0) := by
  simp_rw [LimitState.back_def]
  exact HasContinuousRep.graphKernel_vary (.const (LimitState.band_anchor B X le_rfl zero_le_one)) hy hf

end Vary

variable {f : ∀ i, X i → Y i} {e : ∀ i, X i ≃ Y i}

section

variable {K : Type*} [TopologicalSpace K]
variable {x : (ι → K) → LimitState B X} {y : (ι → K) → LimitState B Y}

theorem HasContinuousRep.relabel (hx : HasContinuousRep x) (he : B.QuasiAdditiveEquiv e) :
    HasContinuousRep (fun z => (x z).relabel e) :=
  let ⟨p, hp, hc, hs⟩ := hx
  ⟨fun i z => warm (e i) (p i z), fun i => (warm_continuous _).comp (hp i),
   fun i z => warm_caps _ (hc i z), fun z => (hs z).transit (.of_forall fun i => hc i _) he⟩

theorem HasContinuousRep.graphQuotient (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => LimitState.graphQuotient f (x z) (y z)) := by
  simp_rw [LimitState.graphQuotient_def]
  exact ((hx.pack hy).relabel hf.mix).gradeQuotient .refl

theorem HasContinuousRep.graphKernel (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => LimitState.graphKernel f (x z) (y z)) := by
  simp_rw [LimitState.graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem HasContinuousRep.forward (hx : HasContinuousRep x) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => (x z).forward f 1) := by
  simp_rw [LimitState.forward_def]
  exact hx.graphQuotient (.const (LimitState.band_anchor B Y zero_le_one le_rfl)) hf

theorem HasContinuousRep.back (hy : HasContinuousRep y) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => (y z).back f 0) := by
  simp_rw [LimitState.back_def]
  exact HasContinuousRep.graphKernel (.const (LimitState.band_anchor B X le_rfl zero_le_one)) hy hf

end

variable {x : (ι → ClosedUnitDisc) → LimitState B X} {y : (ι → ClosedUnitDisc) → LimitState B Y}

theorem HasContinuousRep.discExtension_relabel (hx : HasContinuousRep x) (he : B.QuasiAdditiveEquiv e) (z) :
    discExtension (fun z => (x z).relabel e) z = (discExtension x z).relabel e :=
  let hy := hx.relabel he
  ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map_discExtension hy (fun _ => LimitState.map_relabel he _) z,
     hy.map_discExtension hx (fun _ => LimitState.map_relabel_symm he _) z⟩).symm

theorem Disc.relabel (hx : Disc x) (he : B.QuasiAdditiveEquiv e) :
    Disc (fun z => (x z).relabel e) :=
  (hx.hasContinuousRep.relabel he).disc_discExtension.congr
    (fun z => by rw [hx.hasContinuousRep.discExtension_relabel he, hx.discExtension_eq])

theorem SubDisc.congr (hx : SubDisc x) {x'} (e : ∀ z, x z = x' z) : SubDisc x' :=
  (funext e : x = x') ▸ hx

theorem SuperDisc.congr (hx : SuperDisc x) {x'} (e : ∀ z, x z = x' z) : SuperDisc x' :=
  (funext e : x = x') ▸ hx

theorem SuperDisc.relabel (hx : SuperDisc x) (he : B.QuasiAdditiveEquiv e) :
    SuperDisc (fun z => (x z).relabel e) where
  hasContinuousRep := hx.hasContinuousRep.relabel he
  ge z := by rw [hx.hasContinuousRep.discExtension_relabel he]; exact LimitState.relabel_mono he (hx.ge z)

theorem SuperDisc.graphQuotient (hx : SuperDisc x) (hy : SuperDisc y) (hf : B.QuasiAdditive f) :
    SuperDisc (fun z => LimitState.graphQuotient f (x z) (y z)) := by
  simp_rw [LimitState.graphQuotient_def]
  exact ((hx.pack hy).relabel hf.mix).gradeQuotient .refl

theorem SuperDisc.forward (h : SuperDisc x) (hf : B.QuasiAdditive f) :
    SuperDisc (fun z => (x z).forward f 1) := by
  simp_rw [LimitState.forward_def]
  exact h.graphQuotient (Disc.const (LimitState.band_anchor B Y zero_le_one le_rfl)).superDisc hf

theorem Disc.forward (h : Disc x) (hf : B.QuasiAdditive f) {a : RealGerm B.U}
    (hl : ∀ z, ((x z).forward f 1).length = a) :
    Disc (fun z => (x z).forward f 1) :=
  (h.superDisc.forward hf).disc hl

theorem SubDisc.relabel (hx : SubDisc x) (he : B.QuasiAdditiveEquiv e) :
    SubDisc (fun z => (x z).relabel e) where
  hasContinuousRep := hx.hasContinuousRep.relabel he
  le z := by rw [hx.hasContinuousRep.discExtension_relabel he]; exact LimitState.relabel_mono he (hx.le z)

theorem SubDisc.graphKernel (hx : SubDisc x) (hy : SubDisc y) (hf : B.QuasiAdditive f) :
    SubDisc (fun z => LimitState.graphKernel f (x z) (y z)) := by
  simp_rw [LimitState.graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem SubDisc.back (h : SubDisc y) (hf : B.QuasiAdditive f) :
    SubDisc (fun z => (y z).back f 0) := by
  simp_rw [LimitState.back_def]
  exact (Disc.const (LimitState.band_anchor B X le_rfl zero_le_one)).subDisc.graphKernel h hf

theorem Disc.back (h : Disc y) (hf : B.QuasiAdditive f) {a : RealGerm B.U}
    (hl : ∀ z, ((y z).back f 0).length = a) :
    Disc (fun z => (y z).back f 0) :=
  (h.subDisc.back hf).disc hl

theorem LimitState.discContraction_forward (hf : B.QuasiAdditive f) :
    DiscContraction (LimitState.forward f 1 : LimitState B X → LimitState B Y) where
  toIntervalContraction := LimitState.intervalContraction_forward hf _
  disks hx := .inr (hx.superDisc.forward hf)

theorem LimitState.discContraction_back (hf : B.QuasiAdditive f) :
    DiscContraction (LimitState.back f 0 : LimitState B Y → LimitState B X) where
  toIntervalContraction := LimitState.intervalContraction_back hf _
  disks hx := .inl (hx.subDisc.back hf)

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.DiskProducts
section

/-!
Disc and Register products. Includes Growth object product induction for family properties.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Growth

open LimitState
open scoped Alphabet

variable [StateSpace.Facts]

section

variable {ι : Type*} {B : ScaledFamily ι}

theorem prod_family {Z : Type*}
    (P : ∀ {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)], (Z → LimitState B X) → Prop)
    (cold : ∀ {X} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)],
      P (fun _ => anchor B X 0))
    (pair : ∀ {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
      {x : Z → LimitState B X} {y : Z → LimitState B Y},
      P x → P y → P (fun z => pack (x z) (y z)))
    (run : ∀ {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
      {x : Z → LimitState B X} (e : ∀ i, X i ≃+ Y i),
      P x → P (fun z => relabel (fun i => (e i).toEquiv) (x z)))
    {J : Type} [fj : Finite J] {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
    [∀ j i, Alphabet (X j i)]
    {x : ∀ j, Z → LimitState B (X j)} (h : ∀ j, P (x j)) :
    P (fun z => packPi (fun j => x j z)) := by
  induction J, fj using Circuit.nary_induction_fin with
  | empty =>
    convert cold (X := fun i => ∀ j, X j i) using 1
    funext z
    rw [← packPi_anchor, packPi_inj]
    exact fun j => isEmptyElim j
  | peel J j ih =>
    rw [funext (fun z => packPi_splitAt (fun k => x k z) j)]
    exact run (fun i => (Circuit.peelAdd j (fun k => X k i)).symm)
      (pair (h j) (ih (X := fun k => X k) (x := fun k => x k) fun k => h k))

variable {J : Type} [Finite J] {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
  [∀ j i, Alphabet (X j i)]
variable {K : Type*} [TopologicalSpace K]

theorem HasContinuousRep.packPi {x : ∀ j, (ι → K) → LimitState B (X j)} (h : ∀ j, HasContinuousRep (x j)) :
    HasContinuousRep (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family HasContinuousRep ((HasContinuousRep.const (band_anchor B _ le_rfl zero_le_one)))
    HasContinuousRep.pack (fun _ hx => hx.relabel (.addEquiv _)) h

theorem Disc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, Disc (x j)) :
    Disc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family Disc ((Disc.const (band_anchor B _ le_rfl zero_le_one)))
    Disc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

theorem SubDisc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, SubDisc (x j)) :
    SubDisc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family SubDisc ((Disc.const (band_anchor B _ le_rfl zero_le_one)).subDisc)
    SubDisc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

theorem SuperDisc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, SuperDisc (x j)) :
    SuperDisc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family SuperDisc ((Disc.const (band_anchor B _ le_rfl zero_le_one)).superDisc)
    SuperDisc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

end

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ}
variable {K : Type*} [TopologicalSpace K]

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem HasContinuousRep.reindex {x : (ι → K) → Register B n α}
    (h : HasContinuousRep x) :
    HasContinuousRep (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem HasContinuousRep.conj {x : (ι → K) → Register B n α}
    (h : HasContinuousRep x) : HasContinuousRep (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

theorem Disc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : Disc x) :
    Disc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem Disc.conj {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : Disc x) : Disc (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

theorem SubDisc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SubDisc x) :
    SubDisc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem SubDisc.conj {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SubDisc x) : SubDisc (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

theorem SuperDisc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SuperDisc x) :
    SuperDisc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

theorem SuperDisc.conj {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : SuperDisc x) : SuperDisc (fun z => Register.conj (x z)) :=
  h.relabel (.addEquiv _)

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem HasContinuousRep.pair {x₁ : (ι → K) → Register B n α₁} {x₂ : (ι → K) → Register B n α₂}
    (h₁ : HasContinuousRep x₁) (h₂ : HasContinuousRep x₂) :
    HasContinuousRep (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

theorem Disc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : Disc x₁) (h₂ : Disc x₂) :
    Disc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

theorem SubDisc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : SubDisc x₁) (h₂ : SubDisc x₂) :
    SubDisc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

theorem SuperDisc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : SuperDisc x₁) (h₂ : SuperDisc x₂) :
    SuperDisc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem HasContinuousRep.deck {x : ∀ j, (ι → K) → Register B n (α j)}
    (h : ∀ j, HasContinuousRep (x j)) :
    HasContinuousRep (fun z => Register.deck (fun j => (x j) z)) :=
  (HasContinuousRep.packPi h).relabel (.addEquiv _)

theorem Disc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, Disc (x j)) :
    Disc (fun z => Register.deck (fun j => (x j) z)) :=
  (Disc.packPi h).relabel (.addEquiv _)

theorem SubDisc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, SubDisc (x j)) :
    SubDisc (fun z => Register.deck (fun j => (x j) z)) :=
  (SubDisc.packPi h).relabel (.addEquiv _)

theorem SuperDisc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, SuperDisc (x j)) :
    SuperDisc (fun z => Register.deck (fun j => (x j) z)) :=
  (SuperDisc.packPi h).relabel (.addEquiv _)

end

section
variable {J : Type} [Finite J]

theorem HasContinuousRep.lineup {x : J → (ι → K) → Register B n Unit}
    (h : ∀ j, HasContinuousRep (x j)) :
    HasContinuousRep (fun z => Register.lineup (fun j => (x j) z)) :=
  (HasContinuousRep.packPi h).relabel (.addEquiv _)

theorem Disc.lineup {x : J → (ι → ClosedUnitDisc) → Register B n Unit}
    (h : ∀ j, Disc (x j)) :
    Disc (fun z => Register.lineup (fun j => (x j) z)) :=
  (Disc.packPi h).relabel (.addEquiv _)

theorem SubDisc.lineup {x : J → (ι → ClosedUnitDisc) → Register B n Unit}
    (h : ∀ j, SubDisc (x j)) :
    SubDisc (fun z => Register.lineup (fun j => (x j) z)) :=
  (SubDisc.packPi h).relabel (.addEquiv _)

theorem SuperDisc.lineup {x : J → (ι → ClosedUnitDisc) → Register B n Unit}
    (h : ∀ j, SuperDisc (x j)) :
    SuperDisc (fun z => Register.lineup (fun j => (x j) z)) :=
  (SuperDisc.packPi h).relabel (.addEquiv _)

end

end Growth
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
