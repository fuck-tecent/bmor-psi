import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.OtherPart01
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Ring.Real

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Asymptotic.lean -/
section
section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

private def vanishing : Submodule ℝ (ι → ℝ) := {
  carrier := {f | Tendsto f u (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  , add_mem' {f g} hf hg := by
    show Tendsto (fun i => f i + g i) u (𝓝 0)
    simpa using Tendsto.add hf hg
  smul_mem' c f hf := by
    show Tendsto (fun i => c * f i) u (𝓝 0)
    simpa using Tendsto.const_mul c hf
}

def Asymptotic := (ι → ℝ) ⧸ vanishing u

namespace Asymptotic

instance : AddCommGroup (Asymptotic u) := inferInstanceAs (AddCommGroup (_ ⧸ vanishing u))

instance : Module ℝ (Asymptotic u) := inferInstanceAs (Module ℝ (_ ⧸ vanishing u))

def mk : (ι → ℝ) →ₗ[ℝ] Asymptotic u := (vanishing u).mkQ

theorem mk_surjective : Function.Surjective (mk u) := (vanishing u).mkQ_surjective

def const : ℝ →ₗ[ℝ] Asymptotic u := (mk u).comp (LinearMap.pi fun _ => .id)

theorem mk_const (a : ℝ) : mk u (fun _ => a) = const u a := by rw [const]; rfl

variable {u} {f g : ι → ℝ} {a b : ℝ}

theorem mk_eq :
    mk u f = mk u g ↔ Tendsto (fun i => f i - g i) u (𝓝 0) :=
  Submodule.Quotient.eq _ (x := f) (y := g)

theorem mk_eq_const : mk u f = const u a ↔ Tendsto f u (𝓝 a) := by
  rw [← mk_const, mk_eq, tendsto_sub_nhds_zero_iff]

theorem mk_eq_zero : mk u f = 0 ↔ Tendsto f u (𝓝 0) := by
  simpa using mk_eq_const (u := u) (f := f) (a := 0)

theorem mk_congr (h : f =ᶠ[u] g) : mk u f = mk u g := by
  apply mk_eq.mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [hi]

@[simp]
theorem const_inj : const u a = const u b ↔ a = b := by
  constructor
  · rw [← mk_const u a, mk_eq_const]
    exact tendsto_nhds_unique tendsto_const_nhds
  · exact congrArg _

@[simp]
theorem const_eq_zero : const u a = 0 ↔ a = 0 := by
  simpa only [map_zero] using const_inj (u := u) (a := a) (b := 0)

def rep (x : Asymptotic u) : ι → ℝ := (mk_surjective u x).choose

@[simp]
theorem mk_rep (x : Asymptotic u) : mk u x.rep = x := (mk_surjective u x).choose_spec

private def Pre (u : Ultrafilter ι) (f g : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε

private theorem pre_eq (h : mk u f = mk u g) : Pre u f g := by
  intro ε hε
  filter_upwards [(mk_eq.mp h).eventually (ge_mem_nhds hε)] with i hi
  change f i - g i ≤ ε at hi
  linarith

private theorem pre_ev (h : f ≤ᶠ[u] g) : Pre u f g := by
  intro ε hε
  filter_upwards [h] with i hi
  linarith

private theorem Pre.trans {k : ι → ℝ} (h : Pre u f g) (h' : Pre u g k) : Pre u f k := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
  linarith

instance : LinearOrder (Asymptotic u) where
  le x y := Pre u x.rep y.rep
  le_refl _ := pre_eq rfl
  le_trans _ _ _ := Pre.trans
  le_antisymm x y h h' := by
    rw [← mk_rep x, ← mk_rep y]
    apply mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  le_total x y := by
    have : x.rep ≤ᶠ[u] y.rep ∨ y.rep ≤ᶠ[u] x.rep :=
      Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
    exact this.imp pre_ev pre_ev
  toDecidableLE := Classical.decRel _

theorem mk_le :
    mk u f ≤ mk u g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε := by
  change Pre u _ _ ↔ Pre u f g
  exact ⟨fun h => ((pre_eq (mk_rep _).symm).trans h).trans (pre_eq (mk_rep _)),
    fun h => ((pre_eq (mk_rep _)).trans h).trans (pre_eq (mk_rep _).symm)⟩

theorem mk_mono (h : f ≤ᶠ[u] g) : mk u f ≤ mk u g :=
  mk_le.mpr (pre_ev h)

theorem monotone_mk : Monotone (mk u) :=
  fun _ _ h => mk_mono (Eventually.of_forall h)

theorem mk_lt :
    mk u f < mk u g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in u, f i + ε < g i := by
  rw [← not_le, mk_le]
  push Not
  simp only

theorem mk_lt_eventually (h : mk u f < mk u g) : ∀ᶠ i in u, f i < g i := by
  obtain ⟨ε, hε, hm⟩ := mk_lt.mp h
  filter_upwards [hm] with i hi
  linarith

instance : IsOrderedAddMonoid (Asymptotic u) :=
 { add_le_add_left x y h z := by
    obtain ⟨f, rfl⟩ := mk_surjective _ x
    obtain ⟨g, rfl⟩ := mk_surjective _ y
    obtain ⟨k, rfl⟩ := mk_surjective _ z
    rw [← map_add, ← map_add, mk_le]
    intro ε hε
    filter_upwards [mk_le.mp h ε hε] with i hi
    simp only [Pi.add_apply]
    linarith
}

private theorem smul_pos_aux (ha : 0 < a) (x : Asymptotic u) (hx : 0 < x) : 0 < a • x := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← map_zero (mk u), mk_lt] at hx
  obtain ⟨ε, hε, hm⟩ := hx
  rw [← map_smul, ← map_zero (mk u), mk_lt]
  refine ⟨a * ε, mul_pos ha hε, ?_⟩
  filter_upwards [hm] with i hi
  simpa using mul_lt_mul_of_pos_left hi ha

instance : IsStrictOrderedModule ℝ (Asymptotic u) where
  smul_lt_smul_of_pos_left _ ha _ _ h := by
    rw [← sub_pos, ← smul_sub]
    exact smul_pos_aux ha _ (sub_pos.mpr h)
  smul_lt_smul_of_pos_right _ hx _ _ h := by
    rw [← sub_pos, ← sub_smul]
    exact smul_pos_aux (sub_pos.mpr h) _ hx

theorem const_strictMono : StrictMono (const u) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ (fun h => hab.ne (const_inj.mp h))
  rw [← mk_const, ← mk_const]
  exact monotone_mk fun _ => hab.le

@[simp]
theorem const_le : const u a ≤ const u b ↔ a ≤ b := const_strictMono.le_iff_le

@[simp]
theorem const_lt : const u a < const u b ↔ a < b := const_strictMono.lt_iff_lt

@[simp]
theorem const_nonneg : 0 ≤ const u a ↔ 0 ≤ a := by rw [← map_zero (const u), const_le]

@[simp]
theorem const_nonpos : const u a ≤ 0 ↔ a ≤ 0 := by rw [← map_zero (const u), const_le]

@[simp]
theorem const_pos : 0 < const u a ↔ 0 < a := by rw [← map_zero (const u), const_lt]

instance : Nontrivial (Asymptotic u) :=
  ⟨⟨_, _, (const_pos.mpr one_pos).ne⟩⟩

theorem const_max (x y : ℝ) :
    const u (max x y) = max (const u x) (const u y) :=
  const_strictMono.monotone.map_max

theorem const_min (x y : ℝ) :
    const u (min x y) = min (const u x) (const u y) :=
  const_strictMono.monotone.map_min

theorem const_abs (x : ℝ) : const u |x| = |const u x| := by
  simp only [abs_eq_max_neg, const_max, map_neg]

theorem mk_max (f g : ι → ℝ) :
    mk u (fun i => max (f i) (g i)) = max (mk u f) (mk u g) := by
  have : f ≤ᶠ[u] g ∨ g ≤ᶠ[u] f :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [max_eq_right (mk_mono h)]
    exact mk_congr (h.mono fun _ => max_eq_right)
  · rw [max_eq_left (mk_mono h)]
    exact mk_congr (h.mono fun _ => max_eq_left)

theorem mk_min (f g : ι → ℝ) :
    mk u (fun i => min (f i) (g i)) = min (mk u f) (mk u g) := by
  have : f ≤ᶠ[u] g ∨ g ≤ᶠ[u] f :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [min_eq_left (mk_mono h)]
    exact mk_congr (h.mono fun _ => min_eq_left)
  · rw [min_eq_right (mk_mono h)]
    exact mk_congr (h.mono fun _ => min_eq_right)

theorem mk_abs (f : ι → ℝ) : mk u (fun i => |f i|) = |mk u f| := by
  simpa only [abs_eq_max_neg, map_neg, Pi.neg_apply] using (mk_max (u := u) f (-f))

variable {x y : Asymptotic u}

theorem le_of_forall_le_add_const (h : ∀ ε : ℝ, 0 < ε → x ≤ y + const u ε) : x ≤ y := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  obtain ⟨g, rfl⟩ := mk_surjective _ y
  apply mk_le.mpr
  intro ε hε
  specialize h _ (half_pos hε)
  rw [← mk_const, ← map_add, mk_le] at h
  filter_upwards [h _ (half_pos hε)] with i hi
  simp only [Pi.add_apply] at hi
  linarith

theorem eq_of_forall_abs_sub_le_const (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ const u ε) : x = y := by
  have : |x - y| ≤ 0 := le_of_forall_le_add_const fun ε hε => by simpa using h ε hε
  simpa [sub_eq_zero] using this

theorem exists_eq_const (hx : const u a ≤ x) (hx' : x ≤ const u b) :
    ∃ c : ℝ, x = const u c := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← mk_const, mk_le] at hx hx'
  have : (u.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (a-1) (b+1)) := by
    rw [le_principal_iff]
    change ∀ᶠ i in u, f i ∈ Set.Icc (a-1) (b+1)
    filter_upwards [hx _ one_pos, hx' _ one_pos] with i hi hi'
    exact ⟨by linarith, hi'⟩
  obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (u.map f) this
  exact ⟨c, mk_eq_const.mpr hc⟩

def st : Asymptotic u →ₗ[ℝ] ℝ := (const u).leftInverse

@[simp]
theorem st_const (a : ℝ) : st (const u a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr const_strictMono.injective) _

theorem const_st (hx : const u a ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := by
  obtain ⟨c, rfl⟩ := exists_eq_const hx hx'
  simp

theorem const_st_of_nonneg (hx : 0 ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := const_st (a := 0) (by simpa using hx) hx'

theorem const_mul (a b : ℝ) : const u (a*b) = a • const u b :=
  map_smul (const u) a b

theorem mk_add (f g : ι → ℝ) :
    mk u (fun i => f i + g i) = mk u f + mk u g := map_add (mk u) f g

theorem mk_sub (f g : ι → ℝ) :
    mk u (fun i => f i - g i) = mk u f - mk u g := map_sub (mk u) f g

theorem mk_neg (f : ι → ℝ) :
    mk u (fun i => -f i) = -mk u f := map_neg (mk u) f

theorem mk_const_mul (a : ℝ) (f : ι → ℝ) :
    mk u (fun i => a * f i) = a • mk u f := map_smul (mk u) a f

theorem mk_sum {J : Type*} (s : Finset J) (f : J → ι → ℝ) :
    mk u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mk u (f j) := by
  rw [← map_sum]
  simp [← Finset.sum_apply]

end Asymptotic

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Asymptotic/Iteration.lean -/
section
section
noncomputable section

open Filter

namespace OAI.NumberTheory.Beal

variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)

def tensor : Ultrafilter (ι × κ) :=
  u.bind fun i => v.map (Prod.mk i)

theorem eventually_tensor {p : ι × κ → Prop} :
    (∀ᶠ ik in tensor u v, p ik) ↔ ∀ᶠ i in u, ∀ᶠ k in v, p (i,k) := Iff.rfl

namespace Asymptotic

private theorem iterMono {f g : ι × κ → ℝ}
    (h : ∀ᶠ i in u, mk v (fun k => f (i,k)) ≤ mk v (fun k => g (i,k))) :
    mk (tensor u v) f ≤ mk (tensor u v) g :=
  mk_le.mpr fun ε hε => (eventually_tensor ..).mpr (h.mono fun _ hi => mk_le.mp hi ε hε)

private theorem iterEq {f g : ι × κ → ℝ}
    (h : ∀ i, mk v (fun k => f (i,k)) = mk v (fun k => g (i,k))) :
    mk (tensor u v) f = mk (tensor u v) g :=
  le_antisymm (iterMono _ _ (.of_forall fun i => (h i).le))
    (iterMono _ _ (.of_forall fun i => (h i).ge))

def pack : (ι → Asymptotic v) →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun x := mk (tensor u v) fun ik => (x ik.1).rep ik.2
  map_add' x y := by
    rw [← map_add]
    apply iterEq
    intro i
    simp [mk_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply iterEq
    intro i
    simp [mk_const_mul]

theorem pack_mk (f : ι → κ → ℝ) :
    pack u v (fun i => mk v (f i)) = mk (tensor u v) (fun ik => f ik.1 ik.2) :=
  iterEq _ _ (fun i => mk_rep (mk v (f i)))

theorem pack_surjective : Function.Surjective (pack u v) := by
  rintro z
  obtain ⟨f, rfl⟩ := mk_surjective _ z
  exact ⟨_, pack_mk u v (fun i k => f (i,k))⟩

@[simp]
theorem pack_const_const (a : ℝ) :
    pack u v (fun _ => const v a) = const _ a := by
  simp_rw [← mk_const, pack_mk]

variable {u v} {x y : ι → Asymptotic v}

theorem pack_mono (h : x ≤ᶠ[u] y) : pack u v x ≤ pack u v y :=
  iterMono _ _ (by simp; exact h)

theorem pack_congr (h : x =ᶠ[u] y) : pack u v x = pack u v y :=
  le_antisymm (pack_mono h.le) (pack_mono h.ge)

theorem monotone_pack : Monotone (pack u v) := fun _ _ h => pack_mono (.of_forall h)

theorem pack_add (x y : ι → Asymptotic v) :
    pack u v (fun i => x i + y i) = pack u v x + pack u v y := map_add (pack u v) x y

theorem pack_sub (x y : ι → Asymptotic v) :
    pack u v (fun i => x i - y i) = pack u v x - pack u v y := map_sub (pack u v) x y

theorem pack_sum {J : Type*} (s : Finset J) (f : J → ι → Asymptotic v) :
    pack u v (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, pack u v (f j) := by
  rw [← map_sum]; simp [← Finset.sum_apply]

theorem pack_lt_eventually (h : pack u v x < pack u v y) : ∀ᶠ i in u, x i < y i :=
  (Ultrafilter.eventually_or.mp (.of_forall fun i => lt_or_ge (x i) (y i))).resolve_right
    (fun hh => h.not_ge (pack_mono hh))

theorem pack_le :
    pack u v x ≤ pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, x i ≤ y i + const v ε := by
  constructor
  · intro h ε hε
    have hh : pack u v x < pack u v (y + fun _ => const v ε) := by
      rw [map_add, pack_const_const]
      exact h.trans_lt (lt_add_of_pos_right _ (const_pos.mpr hε))
    exact (pack_lt_eventually hh).mono fun _ hi => hi.le
  · intro h
    apply le_of_forall_le_add_const
    intro ε hε
    rw [← pack_const_const, ← map_add]
    exact pack_mono (h ε hε)

theorem pack_max (x y : ι → Asymptotic v) :
    pack u v (fun i => max (x i) (y i)) = max (pack u v x) (pack u v y) := by
  have : x ≤ᶠ[u] y ∨ y ≤ᶠ[u] x :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [max_eq_right (pack_mono h)]
    exact pack_congr (h.mono fun _ => max_eq_right)
  · rw [max_eq_left (pack_mono h)]
    exact pack_congr (h.mono fun _ => max_eq_left)

theorem pack_abs (x : ι → Asymptotic v) :
    pack u v (fun i => |x i|) = |pack u v x| := by
  simpa only [abs_eq_max_neg, Pi.neg_apply, map_neg] using pack_max (u := u) x (-x)

theorem pack_eq :
    pack u v x = pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, |x i - y i| ≤ const v ε := by
  simp_rw [abs_sub_le_iff, sub_le_iff_le_add', eventually_and, forall_and]
  rw [← pack_le, ← pack_le, le_antisymm_iff]

variable (u v)

theorem pack_const_le {f g : ι → ℝ} :
    pack u v (fun i => const v (f i)) ≤ pack u v (fun i => const v (g i)) ↔
    mk u f ≤ mk u g := by
  simp_rw [pack_le, mk_le, ← map_add, const_le]

private def outerFn (z : Asymptotic u) : Asymptotic (tensor u v) :=
  pack u v (fun i => const v (z.rep i))

private theorem outerFn_mk (f : ι → ℝ) :
    outerFn u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := by
  have : outerFn u v (mk u f) = pack u v (fun i => const v (f i)) := by
    rw [outerFn, le_antisymm_iff, pack_const_le, pack_const_le, mk_rep]
    exact ⟨le_rfl, le_rfl⟩
  simp_rw [this, ← mk_const, pack_mk]

def outer : Asymptotic u →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun := outerFn u v
  map_add' z t := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    obtain ⟨g,rfl⟩ := mk_surjective _ t
    rw [← map_add, outerFn_mk, outerFn_mk, outerFn_mk, ← map_add]
    rfl
  map_smul' c z := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    rw [← map_smul, outerFn_mk, outerFn_mk, ← map_smul]
    rfl

theorem outer_mk (f : ι → ℝ) :
    outer u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := outerFn_mk ..

theorem pack_const (f : ι → ℝ) :
    pack u v (fun i => const v (f i)) = outer u v (mk u f) := by
  simp_rw [← mk_const, pack_mk, outer_mk]

@[simp]
theorem outer_const (a : ℝ) :
    outer u v (const u a) = const _ a := by simp_rw [← mk_const, outer_mk]

variable {u v} {z t : Asymptotic u}

@[simp]
theorem outer_le : outer u v z ≤ outer u v t ↔ z ≤ t := by
  change outerFn .. ≤ outerFn .. ↔ _
  rw [outerFn, outerFn, pack_const_le, mk_rep, mk_rep]

@[simp]
theorem outer_inj : outer u v z = outer u v t ↔ z = t := by
  rw [le_antisymm_iff, outer_le, outer_le, ← le_antisymm_iff]

theorem strictMono_outer : StrictMono (outer u v) :=
  fun _ _ h => lt_of_not_ge (fun hh => h.not_ge (outer_le.mp hh))

theorem outer_abs (z : Asymptotic u) : outer u v |z| = |outer u v z| := by
  rw [abs_eq_max_neg, strictMono_outer.monotone.map_max, map_neg, ← abs_eq_max_neg]

end Asymptotic
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/LocalModel.lean -/
section
section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

def ι (B : Type) : Type := ℕ × Finset (ℕ → B)

def U (B : Type) : Ultrafilter (ι B) :=
  (Ultrafilter.of atTop : Ultrafilter (ℕ × Finset (ℕ → B)))

variable {B : Type}

def prec (i : ι B) : ℕ := i.1 + 1

theorem prec_pos (i : ι B) : 0 < prec i := Nat.succ_pos _

theorem eventually_ge_mem (k : ℕ) (s : Finset (ℕ → B)) :
    ∀ᶠ i in U B, k ≤ prec i ∧ s ⊆ i.2 := by
  filter_upwards [show ∀ᶠ (i : ι B) in U B, (k, s) ≤ (i : ℕ × Finset (ℕ → B)) from
    Ultrafilter.of_le (atTop : Filter (ℕ × Finset (ℕ → B))) (eventually_ge_atTop (k, s))] with i hi
  exact ⟨le_trans hi.1 (Nat.le_add_right ..), hi.2⟩

theorem tendsto_prec : Tendsto prec (U B).toFilter atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_mem k ∅).mono fun _ hi => hi.1

end LocalModel

open LocalModel in

structure LocalModel (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    extends PriceAt B where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty (AlgebraicClosure ℚ →+* B)

  O : Subring B
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O

  S : ι B → Subring B
  S_le_O : ∀ i, S i ≤ O
  eventually_mem_S_seq : ∀ (x : ℕ → B), (∀ n, x n ∈ O) →
    ∀ᶠ i in U B, x (prec i) ∈ S i

  R : ι B → Type
  [commRing : ∀ i, CommRing (R i)]
  [finite : ∀ i, Finite (R i)]
  π : ∀ i, S i →+* R i
  π_surj : ∀ i, Function.Surjective (π i)
  π_eq_zero : ∀ {i} (x : S i), π i x = 0 ↔ av x ≤ av p.val ^ prec i

instance instNumberTheoryBealLocalModelLocalModelcommRing : OAI.fieldType (@LocalModel.commRing) := @LocalModel.commRing
instance instNumberTheoryBealLocalModelLocalModelfinite : OAI.fieldType (@LocalModel.finite) := @LocalModel.finite

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem mem_O_of_isIntegral (hx : IsIntegral ℤ x) : x ∈ L.O :=
  L.mem_O_of_alg
    (OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral L.ultra hx)
    (hx.tower_top.isAlgebraic)

theorem av_le_one (hx : x ∈ L.O) : L.av x ≤ 1 :=
  L.mem_int.mp (L.O_le_int hx)

theorem av_le_one_of_mem (hx : x ∈ L.S i) : L.av x ≤ 1 :=
  L.av_le_one (L.S_le_O i hx)

theorem eventually_mem_S (hx : x ∈ L.O) : ∀ᶠ i in U B, x ∈ L.S i :=
  L.eventually_mem_S_seq (fun _ => x) fun _ => hx

theorem av_p_pos : 0 < L.av p.val :=
  L.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)

def threshold (i : ι B) : ℝ := L.av p.val ^ prec i

theorem threshold_pos (i : ι B) : 0 < L.threshold i :=
  pow_pos L.av_p_pos _

theorem threshold_lt (i : ι B) : L.threshold i < 1 :=
  pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (prec_pos i).ne'

open scoped Topology in
theorem tendsto_threshold : Tendsto L.threshold (U B) (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt).comp tendsto_prec

theorem π_eq_iff {x y : L.S i} :
    L.π i x = L.π i y ↔ L.av ((x : B) - y) ≤ L.threshold i := by
  rw [← sub_eq_zero, ← map_sub]
  exact L.π_eq_zero (x - y)

instance (i : ι B) : Nontrivial (L.R i) :=
  nontrivial_of_ne (L.π i 1) 0 fun h =>
    (L.threshold_lt i).not_ge (by simpa [threshold] using (L.π_eq_zero _).mp h)

def red (i : ι B) (x : B) : L.R i :=
  if h : x ∈ L.S i then L.π i ⟨x, h⟩ else 0

theorem red_of_mem (hx : x ∈ L.S i) : L.red i x = L.π i ⟨x, hx⟩ :=
  dite_eq_left hx

@[simp] theorem red_coe (x : L.S i) : L.red i x = L.π i x :=
  L.red_of_mem x.property

theorem red_eq_iff (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i x = L.red i y ↔ L.av (x - y) ≤ L.threshold i := by
  rw [L.red_of_mem hx, L.red_of_mem hy]
  exact L.π_eq_iff

@[simp] theorem red_zero (i : ι B) : L.red i 0 = 0 :=
  (L.red_of_mem (L.S i).zero_mem).trans (map_zero (L.π i))

@[simp] theorem red_one (i : ι B) : L.red i 1 = 1 :=
  (L.red_of_mem (L.S i).one_mem).trans (map_one (L.π i))

theorem red_add (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x + y) = L.red i x + L.red i y := by
  rw [L.red_of_mem ((L.S i).add_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_add (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

theorem red_mul (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x * y) = L.red i x * L.red i y := by
  rw [L.red_of_mem ((L.S i).mul_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_mul (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

theorem red_sub (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x - y) = L.red i x - L.red i y := by
  rw [L.red_of_mem ((L.S i).sub_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] theorem red_neg (i : ι B) (x : B) : L.red i (-x) = -L.red i x := by
  by_cases hx : x ∈ L.S i
  · simpa using L.red_sub (L.S i).zero_mem hx
  · simp [red, hx]

theorem red_pow (hx : x ∈ L.S i) (n : ℕ) :
    L.red i (x ^ n) = L.red i x ^ n := by
  rw [L.red_of_mem ((L.S i).pow_mem hx _), L.red_of_mem hx]
  exact map_pow (L.π i) ⟨x, hx⟩ n

@[simp] theorem red_natCast (i : ι B) (n : ℕ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_natCast (L.π i) n)

@[simp] theorem red_intCast (i : ι B) (n : ℤ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_intCast (L.π i) n)

theorem lift_aux (i : ι B) (x : L.R i) :
    ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, (L.S i).zero_mem, (L.red_zero _).trans hx.symm, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := L.π_surj i x
  exact ⟨y, y.property, (L.red_coe y).trans hy, fun h => (hx h).elim⟩

def lift (i : ι B) (x : L.R i) : B := (L.lift_aux i x).choose

theorem lift_mem (x : L.R i) : L.lift i x ∈ L.S i :=
  (L.lift_aux i x).choose_spec.1

theorem lift_av (x : L.R i) : L.av (L.lift i x) ≤ 1 :=
  L.av_le_one_of_mem (L.lift_mem x)

@[simp] theorem red_lift (x : L.R i) : L.red i (L.lift i x) = x :=
  (L.lift_aux i x).choose_spec.2.1

@[simp] theorem lift_zero (i : ι B) : L.lift i 0 = 0 :=
  (L.lift_aux i 0).choose_spec.2.2 rfl

theorem lift_red_sub (hx : x ∈ L.S i) :
    L.av (L.lift i (L.red i x) - x) ≤ L.threshold i :=
  (L.red_eq_iff (L.lift_mem _) hx).mp (L.red_lift _)

end LocalModel

end
end OAI.NumberTheory.Beal

end
end

/- OAI/NumberTheory/Beal/Degree/Power.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Real
open scoped Classical

namespace PriceModel

variable (L : PriceModel)

def scl (t : ℝ) : L.K :=
  if t = 0 then 1 else (L.onto _ (exp_pos (-t))).choose

@[simp] theorem scl_zero : L.scl 0 = 1 := by simp [scl]

@[simp] theorem av_scl (t : ℝ) : L.av (L.scl t) = exp (-t) := by
  by_cases h : t = 0
  · simp [h]
  · simpa only [scl, ite_eq_right h] using (L.onto _ (exp_pos (-t))).choose_spec

@[simp] theorem scl_ne_zero (t : ℝ) : L.scl t ≠ 0 :=
  L.av.pos_iff.mp ((L.av_scl t).symm ▸ exp_pos _)

theorem scl_mem_int {t} : L.scl t ∈ L.int ↔ 0 ≤ t := by
  simp [L.mem_int]

variable {X : Type} {M : Submodule L.int (X → L.K)} {f : X → L.K}

theorem smul_mem {a} (ha : L.av a ≤ 1) (hf : f ∈ M) : a • f ∈ M :=
  M.smul_mem ⟨a, ha⟩ hf

theorem shrink {a b} (hab : L.av a ≤ L.av b) (h : b • f ∈ M) : a • f ∈ M := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact M.zero_mem
  have bp := (L.av.pos ha).trans_le hab
  have bi : L.av (a / b) ≤ 1 := by rw [map_div₀]; exact (div_le_one bp).mpr hab
  have := L.smul_mem bi h
  rwa [smul_smul, div_mul_cancel₀ _ (L.av.pos_iff.mp bp)] at this

theorem shrink_scl {s t} (hst : s ≤ t) (h : L.scl s • f ∈ M) : L.scl t • f ∈ M :=
  L.shrink (by simpa using hst) h

section

open Polynomial

private theorem pow_span [Finite X] {f : X → L.K} (hf : ∀ x, L.av (f x) ≤ 1)
    (i : ℕ) : f ^ i ∈ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
  let := Fintype.ofFinite X
  let a (x : X) : L.int := ⟨f x, hf x⟩
  let p : Polynomial L.int := ∏ x, (Polynomial.X - C (a x))
  have hm : p.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hd : p.natDegree = Nat.card X := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [Nat.card_eq_fintype_card]
  have hz : Polynomial.aeval f p = 0 := by
    funext x
    unfold p
    rw [map_prod, Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [map_sub, aeval_X, aeval_C, Pi.sub_apply]
    exact sub_self _
  have le : (Algebra.adjoin L.int {f}).toSubmodule ≤ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
    rw [← Submodule.span_range_natDegree_eq_adjoin hm hz, hd]
    apply Submodule.span_mono
    intro y hy
    let : DecidableEq (X → L.K) := fun _ _ => Classical.propDecidable _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  exact le ((Algebra.adjoin ..).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)

end

theorem pow_mem [Finite X] (hf : ∀ x, L.av (f x) ≤ 1) {h : X → L.K} (i : ℕ)
    (hmem : ∀ j, j ≤ i → j < Nat.card X → h * f ^ j ∈ M) :
    h * f ^ i ∈ M := by
  by_cases hi : i < Nat.card X
  · exact hmem i le_rfl hi
  have le : Submodule.span L.int (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) ≤
      M.comap (LinearMap.mulLeft L.int h) :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j =>
      hmem j.val (j.isLt.le.trans (not_lt.mp hi)) j.isLt
  exact le (L.pow_span hf i)

end PriceModel

namespace Leg

variable {L : PriceModel} {X Y I : Type}

def Closed (M : Leg L X) : Prop := M + M = M

variable {M N : Leg L X} {f g : X → L.K}

theorem Closed.mul_mem (h : M.Closed) (hf : f ∈ M.space) (hg : g ∈ M.space) :
    f * g ∈ M.space :=
  (congrArg space h).le (Submodule.mul_mem_mul hf hg)

theorem le_add_left (M N : Leg L X) : M ≤ M + N := le_add_of_nonneg_right N.nonneg

theorem le_add_right (M N : Leg L X) : N ≤ M + N := le_add_of_nonneg_left M.nonneg

theorem Closed.of_le (h : M + M ≤ M) : M.Closed :=
  le_antisymm h (le_add_left ..)

theorem Closed.of_mul (h : ∀ f ∈ M.space, ∀ g ∈ M.space, f*g ∈ M.space) : M.Closed :=
  .of_le (Submodule.mul_le.mpr h)

theorem Closed.pow_mem (h : M.Closed) (hf : f ∈ M.space) (n : ℕ) : f ^ n ∈ M.space := by
  induction n with
  | zero => rw [pow_zero]; exact M.one
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih hf

@[simp] theorem closed_zero : Closed (0 : Leg L X) := zero_add _

theorem Closed.add (h : M.Closed) (k : N.Closed) : (M+N).Closed :=
  (add_add_add_comm M N M N).trans (congrArg₂ (· + ·) h k)

theorem Closed.comap (h : M.Closed) (p : Y → X) : (M.comap p).Closed :=
  (comap_add ..).symm.trans (congrArg (·.comap p) h)

theorem Closed.add_le (h : M.Closed) {A B : Leg L X} (ha : A ≤ M) (hb : B ≤ M) :
    A + B ≤ M := (add_le_add ha hb).trans h.le

theorem Closed.absorb (h : M.Closed) (hle : N ≤ M) : M + N = M :=
  le_antisymm (h.add_le le_rfl hle) (le_add_left ..)

theorem Closed.sum {s : Finset I} {A : I → Leg L X} (h : ∀ i ∈ s, (A i).Closed) :
    (∑ i ∈ s, A i).Closed :=
  Finset.sum_induction _ _ (fun _ _ => Closed.add) closed_zero h

theorem Closed.sum_le (h : M.Closed) {s : Finset I} {A : I → Leg L X}
    (hle : ∀ i ∈ s, A i ≤ M) : ∑ i ∈ s, A i ≤ M :=
  Finset.sum_induction _ (· ≤ M) (fun _ _ => h.add_le) M.nonneg hle

theorem const_mem (M : Leg L X) (a : L.K) (ha : L.av a ≤ 1) : (fun _ : X => a) ∈ M.space := by
  have : a • (1 : X → L.K) = fun _ => a := funext fun _ => mul_one _
  exact this ▸ L.smul_mem ha M.one

def Closed.subalgebra (h : M.Closed) : Subalgebra L.int (X → L.K) := {
  carrier := M.space
  , add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2
}

def Closed.subring (h : M.Closed) : Subring (X → L.K) := h.subalgebra.toSubring

@[simp] theorem Closed.mem_subalgebra (h : M.Closed) :
    f ∈ h.subalgebra ↔ f ∈ M.space := Iff.rfl

@[simp] theorem Closed.mem_subring (h : M.Closed) :
    f ∈ h.subring ↔ f ∈ M.space := Iff.rfl

@[simp] theorem closed_tap [Finite X] (p : X → Y) : (tap L p).Closed := by
  apply Closed.of_mul
  intro f hf g hg
  exact ⟨fun x => L.int.mul_mem (hf.1 x) (hg.1 x),
    fun x y h => congrArg₂ (· * ·) (hf.2 x y h) (hg.2 x y h)⟩

variable [Finite X] {pen : ℕ → ℝ}

theorem series_one (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    1 ∈ Submodule.span L.int
      (Set.range (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val)) := by
  cases isEmpty_or_nonempty X
  · exact Subsingleton.elim (1 : X → L.K) 0 ▸ Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨0,Nat.card_pos⟩, by simp [h]⟩

def series (L : PriceModel) (f : X → L.K) (pen : ℕ → ℝ) : Leg L X :=
  if h : pen 0 = 0 then span L _ (series_one L f h) else 0

theorem gen_series_card (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    (series L f pen).Gen (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val) := by
  rw [series, dite_eq_left h]
  exact gen_span ..

omit [Finite X] in
theorem Gen.rescale {a b : I → L.K} {p : I → X → L.K}
    (h : M.Gen (fun i => a i • p i)) (he : ∀ i, L.av (b i) = L.av (a i)) :
    M.Gen (fun i => b i • p i) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => L.shrink (he i).le (h.mem i))
  · rw [← h]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      L.shrink (he i).ge (Submodule.subset_span ⟨i,rfl⟩))

theorem gen_series (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0) (hm : Monotone pen) :
    (series L f pen).Gen (fun i => L.scl (pen i) • f ^ i) := by
  have H := gen_series_card L f h
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    change (fun _ => L.scl (pen i)) * f ^ i ∈ _
    apply L.pow_mem hf
    exact fun j hji hj => L.shrink_scl (hm hji) (H.mem ⟨j,hj⟩)
  · rw [← H]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨i.val,rfl⟩)

theorem comap_series [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0)
    (hm : Monotone pen) (p : Y → X) :
    (series L f pen).comap p = series L (f ∘ p) pen :=
  ((gen_series hf h hm).comap p).unique (gen_series (f := f ∘ p) (fun _ => hf _) h hm)

def power (L : PriceModel) (f : X → L.K) : Leg L X :=
  if ∀ x, L.av (f x) ≤ 1 then series L f 0 else 0

theorem series_zero_pen (hf : ∀ x, L.av (f x) ≤ 1) :
    series L f 0 = power L f := (ite_eq_left hf).symm

theorem gen_power_card (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : Fin (Nat.card X) => f ^ i.val) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series_card L f (pen := 0) rfl)

theorem gen_power (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : ℕ => f ^ i) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series hf (pen := 0) rfl monotone_const)

theorem mem_power (hf : ∀ x, L.av (f x) ≤ 1) : f ∈ (power L f).space := by
  simpa only [pow_one] using (gen_power hf).mem 1

theorem comap_power [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (p : Y → X) :
    (power L f).comap p = power L (f ∘ p) :=
  ((gen_power hf).comap p).unique (gen_power (f := f ∘ p) (fun _ => hf _))

@[simp] theorem closed_power (L : PriceModel) (f : X → L.K) : (power L f).Closed := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · have h := gen_power hf
    apply Closed.of_le
    exact (h.add h).le fun ij => by
      simpa only [pow_add] using h.mem (ij.1+ij.2)
  · rw [power, ite_eq_right hf]; exact closed_zero

theorem Closed.power_le (h : M.Closed) (hf : f ∈ M.space) : power L f ≤ M := by
  by_cases hb : ∀ x, L.av (f x) ≤ 1
  · exact (gen_power hb).le fun i => h.pow_mem hf i
  · rw [power, ite_eq_right hb]
    exact M.nonneg

theorem Closed.power_le_iff (h : M.Closed) (hf : ∀ x, L.av (f x) ≤ 1) :
    power L f ≤ M ↔ f ∈ M.space :=
  ⟨fun h => h (mem_power hf), h.power_le⟩

@[simp] theorem power_const (L : PriceModel) (a : L.K) : power L (fun _ : X => a) = 0 := by
  by_cases ha : ∀ _x : X, L.av a ≤ 1
  · refine le_antisymm (closed_zero.power_le ?_) (nonneg _)
    cases isEmpty_or_nonempty X
    · rw [Subsingleton.elim (fun _ : X => a) 0]
      exact Submodule.zero_mem _
    · exact const_mem _ _ (ha (Classical.ofNonempty))
  · exact ite_eq_right ha

@[simp] theorem power_zero (L : PriceModel) : power L (0 : X → L.K) = 0 := power_const L _

theorem power_add_le (hf : ∀ x, L.av (f x) ≤ 1) (hg : ∀ x, L.av (g x) ≤ 1) :
    power L (f + g) ≤ power L f + power L g :=
  ((closed_power ..).add (closed_power ..)).power_le
    (Submodule.add_mem _ (le_add_left _ _ (mem_power hf)) (le_add_right _ _ (mem_power hg)))

theorem power_mul_le (hf : ∀ x, L.av (f x) ≤ 1) (hg : ∀ x, L.av (g x) ≤ 1) :
    power L (f * g) ≤ power L f + power L g :=
  ((closed_power ..).add (closed_power ..)).power_le
    (Submodule.mul_mem_mul (mem_power hf) (mem_power hg))

theorem power_smul_le {a b : L.K} (hab : L.av a ≤ L.av b)
    (hb : ∀ x, L.av (b*f x) ≤ 1) :
    power L (a • f) ≤ power L (b • f) :=
  (closed_power ..).power_le (L.shrink hab (mem_power (f := b • f) hb))

theorem power_smul_eq {a b : L.K} (hab : L.av a = L.av b) (f : X → L.K) :
    power L (a • f) = power L (b • f) := by
  have eqv (x) : L.av ((a • f) x) = L.av ((b • f) x) := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hab]
  by_cases hb : ∀ x, L.av ((b • f) x) ≤ 1
  · exact le_antisymm (power_smul_le hab.le hb)
      (power_smul_le hab.ge (fun x => (eqv x).trans_le (hb x)))
  · rw [power, power, ite_eq_right hb, ite_eq_right]
    exact fun ha => hb (fun x => (eqv x).symm.trans_le (ha x))

@[simp] theorem power_neg (f : X → L.K) : power L (-f) = power L f := by
  simpa only [neg_smul, one_smul] using power_smul_eq (L.av.map_neg 1) f

theorem power_scl_le (hf : ∀ x, L.av (f x) ≤ 1)
    {s t} (hst : s ≤ t) (hs : 0 ≤ s) :
    power L (L.scl t • f) ≤ power L (L.scl s • f) :=
  power_smul_le (by simpa using hst) fun x =>
    L.int.mul_mem (L.scl_mem_int.mpr hs) (hf x)

theorem gen_power_smul_card {a : L.K} (hf : ∀ x, L.av (a * f x) ≤ 1) :
    (power L (a • f)).Gen (fun i : Fin (Nat.card X) => a^i.val • (f^i.val)) := by
  simpa only [smul_pow] using gen_power_card (f := a • f) hf

theorem gen_power_smul {a : L.K} (hf : ∀ x, L.av (a * f x) ≤ 1) :
    (power L (a • f)).Gen (fun i : ℕ => a^i • (f^i)) := by
  simpa only [smul_pow] using gen_power (f := a • f) hf

theorem power_le_tap {p : X → Y}
    (hp : ∀ x y, p x = p y → f x = f y) :
    power L f ≤ tap L p := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · exact (closed_tap p).power_le ⟨hf,hp⟩
  · rw [power, ite_eq_right hf]; exact nonneg _

end Leg
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/LocalModel/Construction.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel

open Cone Filter Polynomial
open scoped Classical

namespace Construction

private theorem primitive {B : Type} [Field B] [CharZero B] {x : B}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hn))

private theorem integral_of_primitive {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]}
    (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have hx : IsAlgebraic (ZMod p) x := by
    refine ⟨f.map (algebraMap ℤ (ZMod p)), ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) h
  exact isIntegral_trans x hx.isIntegral

section

variable {B : Type} [Field B] (p : Nat.Primes) (P : PriceAt B)
variable {S : Subring B}

private def ball (hS : S ≤ P.int) (n : ℕ) : Ideal S := {
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  , add_mem' {x y} hx hy := (P.ultra (x : B) y).trans (max_le hx hy)
  zero_mem' := (map_zero P.av).le.trans (pow_nonneg (P.av.nonneg _) _)
  smul_mem' r x hx := (map_mul P.av (r : B) x).le.trans <|
    (mul_le_of_le_one_left (P.av.nonneg _) (hS r.property)).trans hx
}

private abbrev RingAt (hS : S ≤ P.int) (n : ℕ) := S ⧸ ball p P hS n

private abbrev π (hS : S ≤ P.int) (n : ℕ) : S →+* RingAt p P hS n :=
  Ideal.Quotient.mk (ball p P hS n)

private theorem aeval_zero (hS : S ≤ P.int) (n : ℕ) (x : S) (f : ℤ[X]) :
    aeval (π p P hS n x) f = 0 ↔ P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
  change aeval ((π p P hS n).toIntAlgHom x) f = 0 ↔
    P.av (aeval (S.subtype.toIntAlgHom x) f) ≤ _
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem cast_pow (hS : S ≤ P.int) (n : ℕ) :
    ((p.val ^ n : ℕ) : RingAt p P hS n) = 0 := by
  rw [← map_natCast (π p P hS n)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av (((p.val ^ n : ℕ) : S) : B) ≤ P.av p.val ^ n
  simp

private def scalars : Subring B :=
  ((integralClosure ℤ (RingAt p P le_rfl 1)).toSubring.comap (π p P le_rfl 1)).map
    P.int.subtype

private theorem scalars_le_int : scalars p P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  exact x.property

private theorem alg_mem [CharZero B] {x : B}
    (hx : P.av x ≤ 1) (ha : IsAlgebraic ℚ x) :
    x ∈ scalars p P := by
  obtain ⟨f, hf, he⟩ := primitive ha
  let y : P.int := ⟨x, hx⟩
  have hzero : (p.val : RingAt p P le_rfl 1) = 0 := by
    simpa using cast_pow p P le_rfl 1
  refine ⟨y, integral_of_primitive p.property hzero (x := π p P le_rfl 1 y) hf ?_, rfl⟩
  refine (aeval_zero p P le_rfl 1 y f).mpr ?_
  change P.av (aeval x f) ≤ _
  rw [he, map_zero]
  exact pow_nonneg (P.av.nonneg _) _

private theorem lt_mem [CharZero B] {x : B}
    (hx : P.av x < 1) : x ∈ scalars p P := by
  have hp := P.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp hx
  let y : P.int := ⟨x, hx.le⟩
  refine ⟨y, ?_, rfl⟩
  change IsIntegral ℤ (π p P le_rfl 1 y)
  refine ⟨X ^ k, monic_X_pow _, ?_⟩
  refine (aeval_zero p P le_rfl 1 y (X ^ k)).mpr ?_
  simpa using hk.le

private theorem integral (hS : S ≤ P.int) (h : S ≤ scalars p P)
    (n : ℕ) (x : S) : IsIntegral ℤ (π p P hS n x) := by
  obtain ⟨y, hy, he⟩ := h x.property
  change (y : B) = x at he
  change IsIntegral ℤ (π p P le_rfl 1 y) at hy
  obtain ⟨f, hf, hy⟩ := hy
  have hh := (aeval_zero p P le_rfl 1 y f).mp hy
  rw [pow_one, he] at hh
  refine ⟨f ^ n, hf.pow _, ?_⟩
  refine (aeval_zero p P hS n x (f ^ n)).mpr ?_
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (P.av.nonneg _) hh n

private theorem finite_of_cover {R T : Type} [CommRing R] [CommRing T]
    [Algebra.FiniteType ℤ T] (f : T →+* R) (hf : Function.Surjective f)
    (hint : ∀ x, IsIntegral ℤ (f x))
    (n : ℕ) (hn : n ≠ 0) (hr : (n : R) = 0) : Finite R := by
  have hI : Algebra.IsIntegral ℤ R := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact hint y
  have hF : Module.Finite ℤ R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hI, Algebra.FiniteType.of_surjective f.toIntAlgHom hf⟩
  let : NeZero n := ⟨hn⟩
  let : Algebra (ZMod n) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod n) R
  exact Module.finite_of_finite (ZMod n)

private theorem finite (hS : S ≤ P.int) (h : S ≤ scalars p P)
    [Algebra.FiniteType ℤ S] (n : ℕ) :
    Finite (RingAt p P hS n) :=
  finite_of_cover (π p P hS n) Ideal.Quotient.mk_surjective
    (integral p P hS h n) _ (pow_ne_zero n p.property.ne_zero)
    (cast_pow p P hS n)

private theorem finiteType_closure {s : Set B} (hs : s.Finite) :
    Algebra.FiniteType ℤ (Subring.closure s) :=
  (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨s, hs, Algebra.adjoin_int s⟩)

end
end Construction

open Construction

variable {B : Type} [Field B] [CharZero B]

theorem exists_of_price (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    ∃ L : LocalModel B p, L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  let O := scalars p P
  let s (i : ι B) := ((base : Set B) ∪ ((fun f : ℕ → B => f (prec i)) '' i.2)) ∩ O
  have hs (i) : (s i).Finite :=
    (base.finite_toSet.union (i.2.finite_toSet.image _)).inter_of_left _
  let S (i) := Subring.closure (s i)
  have hO (i) : S i ≤ O := Subring.closure_le.mpr fun _ h => h.2
  have hS (i) : S i ≤ P.int := (hO i).trans (scalars_le_int p P)
  have hft (i) : Algebra.FiniteType ℤ (S i) := finiteType_closure (hs i)
  have hev : ∀ (x : ℕ → B), (∀ n, x n ∈ O) → ∀ᶠ i in U B, x (prec i) ∈ S i := by
    intro x hx
    filter_upwards [eventually_ge_mem 0 {x}] with i hi
    exact Subring.subset_closure
      ⟨Or.inr ⟨x, hi.2 (Finset.mem_singleton_self x), rfl⟩, hx _⟩
  let L : LocalModel B p := {
    toPriceAt := P
    av_p_lt := hp
    hasQbar := halg
    O := O
    O_le_int := scalars_le_int p P
    mem_O_of_lt := lt_mem p P
    mem_O_of_alg := alg_mem p P
    S := S
    S_le_O := hO
    eventually_mem_S_seq := hev
    R := fun i => RingAt p P (hS i) (prec i)
    finite := fun i => Construction.finite p P (hS i) (hO i) _
    π := fun i => Construction.π p P (hS i) _
    π_surj := fun _ => Ideal.Quotient.mk_surjective
    π_eq_zero := fun _ => Ideal.Quotient.eq_zero_iff_mem }
  exact ⟨L, rfl, fun _ hx ho _ => Subring.subset_closure ⟨Or.inl hx, ho⟩⟩

def withPrice {p : Nat.Primes} (L : LocalModel B p) (P : PriceAt B) (h : L.toPriceAt = P) :
    LocalModel B p :=
  { L with
    toPriceAt := P
    av_p_lt := by subst P; exact L.av_p_lt
    O_le_int := by subst P; exact L.O_le_int
    mem_O_of_lt := by subst P; exact L.mem_O_of_lt
    mem_O_of_alg := by subst P; exact L.mem_O_of_alg
    π_eq_zero := by subst P; exact L.π_eq_zero }

def make (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    LocalModel B p :=
  (exists_of_price p P hp halg base).choose.withPrice P
    (exists_of_price p P hp halg base).choose_spec.1

theorem mem_make {p : Nat.Primes} {P : PriceAt B} {hp : P.av p.val < 1}
    {halg : Nonempty (AlgebraicClosure ℚ →+* B)} {base : Finset B} {x : B} (hx : x ∈ base)
    (ho : x ∈ (make p P hp halg base).O) (i : ι B) :
    x ∈ (make p P hp halg base).S i :=
  (exists_of_price p P hp halg base).choose_spec.2 _ hx ho i

end OAI.NumberTheory.Beal.LocalModel

end
end
end

/- OAI/NumberTheory/Beal/Degree/DegreeBound.lean -/
section
section

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Real Filter Cone
open scoped Topology BigOperators

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

def Rate {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ) : Prop :=
  Tendsto b u atTop ∧
    ∃ C : ℝ, ∀ᶠ ω in u, b ω * (-log ((L ω).av p.val)) ≤ C

abbrev flat (B : Type) {Ω : Type} (u : Ultrafilter Ω) : Ultrafilter (Ω × LocalModel.ι B) :=
  u.bind fun ω => (LocalModel.U B).map (Prod.mk ω)

section determinant
variable {J I : Type} [Fintype J]
variable {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)

def oneCost (S : Sector) (d : Plane) (h : J → Plane) (s : J → ℝ) : Asymptotic (flat B u) :=
  Asymptotic.mk _ fun z =>
    let l := L z.1
    let line j := Leg.power l.lab ((l.lab.scl (s j / b z.1)) • l.lift z.2)
    (Body.tap l.lab d id + ∑ j, (line j).atSite (h j)).cost (Env.atom S _)

def Exposed [DecidableEq J] (S : Sector) (d : Plane) (h : J → Plane)
    (s a : J → ℝ) : Prop :=
  ∀ j : J, ∃ f, HasDerivAt f (-a j) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    oneCost u L b S d h (s + Pi.single j t) - oneCost u L b S d h s =
      Asymptotic.const _ (f t)

abbrev Legs (J I : Type) (L : Ω → LocalModel B p) :=
  ∀ z : Ω × LocalModel.ι B, J → Leg (L z.1).lab (I → (L z.1).R z.2)

variable [Fintype I]

def multiCost (S : I → Sector) (d : Plane) (h : J → Plane) (M : Legs J I L) :
    Asymptotic (flat B u) := Asymptotic.mk _ fun z =>
  (Body.tap (L z.1).lab d id + ∑ j, (M z j).atSite (h j)).cost
    (Env.pi fun i => Env.atom (S i) _)

def valAt (s : I → J → ℝ) (z : Ω × LocalModel.ι B) (j : J) (i : I) :
    (I → (L z.1).R z.2) → B :=
  fun x => (L z.1).lab.scl (s i j / b z.1) * (L z.1).lift z.2 (x i)

def plain (s : I → J → ℝ) : Legs J I L :=
  fun z j => ∑ i, Leg.power (L z.1).lab (valAt L b s z j i)

def Bonus (s : I → J → ℝ) (M : Legs J I L)
    (g : Ω → J → (I → ℕ) → ℝ) : Prop :=
  ∀ᶠ z in flat B u, ∀ j k,
    (L z.1).lab.scl (-g z.1 j k) • ∏ i, valAt L b s z j i ^ k i ∈ (M z j).space

end determinant

def segreCount {K : ℕ} (k : Bool × Fin K → ℕ) : ℕ :=
  min ((∑ i, k (false,i)) - K) (∑ i, k (true,i))

class SegreTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {J : Type} [Fintype J] [DecidableEq J]
      {K : ℕ} (S : Bool × Fin K → Sector) (d : Plane) (h : J → Plane)
      (s a e : J → ℝ)
      (M : Legs J (Bool × Fin K) L)
      (hs : ∀ j, 0 < s j)
      (hes : ∀ j, e j ≤ s j) (he : ∀ j, 0 ≤ e j) (ha : ∀ j, 0 ≤ a j)
      (hex : ∀ i, Exposed u L b (S i) d h s a)
      (bonus : Bonus u L b (fun _ => s) M (fun ω j k => e j / b ω * segreCount k)) :
    Asymptotic.const _ ((2*(K:ℝ) - √(2*(K:ℝ)))/2 * ∑ j, e j * a j) ≤
      multiCost u L S d h M - multiCost u L S d h (plain L b (fun _ => s))

class PenaltyTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {X : Ω → Type} [∀ ω, Finite (X ω)] [∀ ω, Nonempty (X ω)]
      (A : ∀ ω, Env (X ω)) (c : ∀ ω, Body (L ω).lab (X ω))
      (S : Sector) (Z : ∀ ω, X ω → B)
      (d h s : ℝ) (hd : d < h) (hs : 0 < s)
      (pen : Ω → ℕ → ℝ) (G : ℝ × ℝ → ℝ) (ct : ContinuousAt G (0, (h-d)*S.mass/s))
      (ok : ∀ᶠ ω in u, (c ω).Sep ∧ (A ω).Typed S (Z ω) ∧
        (∀ x, (L ω).av (Z ω x) < exp (-(s / b ω))) ∧
        pen ω 0 = 0 ∧ Monotone (pen ω) ∧
        ∀ n [NeZero n] k, (𝔼 w : WeakComposition n k, pen ω (w.val 0)) ≤ G (1/b ω, (k:ℝ)/n/b ω)) :
    Asymptotic.mk u (fun ω =>
      (c ω + (Leg.series _ (Z ω) 0).atSite (up h)).cost (A ω)) ≤
      Asymptotic.mk u (fun ω =>
        (c ω + (Leg.series _ (Z ω) (pen ω)).atSite (up h) +
          Body.tap _ (up d) (Z ω)).cost (A ω)) +
      Asymptotic.const u (G (0, (h-d)*S.mass/s))

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/PowerBody.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open Real

variable {L : PriceModel} {X Y : Type} [Finite X] {f : X → L.K}

theorem slide_power_scl {s₀ s₁ sm t : ℝ} {a₀ a₁ am : Plane}
    (hs : sm = (1-t)*s₀ + t*s₁)
    (ha : am = (1-t) • a₀ + t • a₁)
    (h₀ : ∀ x, L.av (f x) ≤ exp s₀)
    (h₁ : ∀ x, L.av (f x) ≤ exp s₁)
    (hm : ∀ x, L.av (f x) ≤ exp sm) :
    Slide t ((Leg.power L (L.scl s₀ • f)).atSite a₀)
      ((Leg.power L (L.scl s₁ • f)).atSite a₁)
      ((Leg.power L (L.scl sm • f)).atSite am) := by
  have int {s : ℝ} (h : ∀ x, L.av (f x) ≤ exp s) (x) : L.av (L.scl s * f x) ≤ 1 := by
    rw [map_mul, L.av_scl, exp_neg]
    exact (inv_mul_le_one₀ (exp_pos _)).mpr (h x)
  subst am
  let c (s : ℝ) (i : Fin (Nat.card X)) := L.scl s ^ i.val
  have ne (s) (i) : c s i ≠ 0 := pow_ne_zero _ (L.scl_ne_zero s)
  refine Slide.leg (fun i : Fin (Nat.card X) => f ^ i.val) (c s₀) (c s₁) (c sm) _ _
    (ne _) (ne _) (ne _) (Leg.gen_power_smul_card (int h₀))
    (Leg.gen_power_smul_card (int h₁)) (Leg.gen_power_smul_card (int hm)) ?_
  intro i
  simp only [c, map_pow, L.av_scl, log_pow, log_exp, hs]
  ring

theorem wire_power [Costs] {v : X → Y} {s : ℝ}
    (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ exp (-s)) (a p : Plane) :
    (tap L a v + (Leg.power L f).atSite p).FrameLE (tap L a v)
      (boseCost (dist a p) s) := by
  by_cases h : a = p
  · subst p
    rw [dist_self, boseCost_zero_left]
    apply frameLE_of_le
    rw [← Leg.tap_atSite, ← Leg.atSite_add]
    exact Leg.atSite_mono ((Leg.closed_tap v).add_le le_rfl (Leg.power_le_tap hv)) _
  have g := Leg.gen_power_card (fun x => (hf x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
  refine (Costs.wire g v ?_ (fun i => i.val * s) ?_ h).mono ?_
  · intro x y e i
    simp only [Pi.pow_apply, hv x y e]
  · intro i x
    rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (L.av.nonneg _) (hf x) _
  · simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
      (d := dist a p) dist_nonneg hs (Nat.card X)

section
omit [Finite X]

theorem frameLE_context_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f g : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE (b + g i) (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE (b + ∑ i ∈ S, g i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    refine ((h a (Finset.mem_insert_self ..)).add_right _).trans ?_
    rw [add_comm b (g a), add_assoc, add_assoc]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).add_left _

theorem frameLE_pay_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE b (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE b (∑ i ∈ S, e i) := by
  simpa using frameLE_context_sum S b (f := f) (e := e) (g := fun _ => 0)
    (fun i hi => (add_zero b).symm ▸ h i hi)
variable [Costs] {a b c d : Body L X} {e : ℝ}

theorem FrameLE.sandwich (h : b.FrameLE c e) (hab : a ≤ b) (hcd : c ≤ d) :
    a.FrameLE d e := by
  simpa using ((frameLE_of_le hab).trans h).trans (frameLE_of_le hcd)

theorem FrameLE.context {g : Body L X} (h : (b + a).FrameLE (b + c) e) (hg : g + b ≤ g) :
    (g + a).FrameLE (g + c) e :=
  (h.add_left g).sandwich
    (add_le_add le_rfl (le_add_of_nonneg_left b.nonneg))
    (by rw [← add_assoc]; exact add_le_add hg le_rfl)

theorem FrameLE.pay_context {g : Body L X} (h : (b + a).FrameLE b e) (hg : g + b ≤ g) :
    (g + a).FrameLE g e :=
  (h.add_left g).sandwich (add_le_add le_rfl (le_add_of_nonneg_left b.nonneg)) hg

end

end OAI.NumberTheory.Beal.Cone.Body

end
end
end
