import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.UnitInterval
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Recurrence.Tree
section

/-!
# Orbit trees
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Recurrence

open scoped unitInterval

inductive Tree (A : Type*)
| leaf
| node (a : A) (child : Tree A)
| chord (left right : Tree A) (t : I)

def Tree.run {A X : Type*} (node' : A → X → X) (chord' : X → X → I → X) (x : X) :
    Tree A → X
  | .leaf => x
  | .node a child => node' a (child.run node' chord' x)
  | .chord left right t => chord' (left.run node' chord' x) (right.run node' chord' x) t

end OAI.NumberTheory.Transcendence.Schanuel.Recurrence

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Recurrence.Projection
section

/-!
# Joint projections by orbit trees

For an arbitrary family of nonexpansive maps on a CAT space, the common fixed point
projection can be obtained using just chords, given maps, and limits. Even jointly
for two inputs: there is one finite expression approximating simultaneously.

Hypotheses: a common fixed point exists, and the generated chordal orbit has complete
closure.
-/

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Schanuel.Recurrence

open CAT
open scoped unitInterval

noncomputable section

variable {X Y A : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

section

def fixed (T : A → X → X) : Set X := {x | ∀ a, T a x = x}

def orbit (T : A → X → X) (x : X) : Set X := Set.range (Tree.run T chord x)

structure Stable (T : A → X → X) (x : X) : Prop where
  contract (a : A) (v w : X) : dist (T a v) (T a w) ≤ dist v w
  nonempty : (fixed T).Nonempty
  complete : IsComplete (closure (orbit T x))

end

variable {T : A → X → X} {S : A → Y → Y} {x : X} {y : Y}

private theorem Stable.lip (h : Stable T x) (a : A) : LipschitzWith 1 (T a) :=
  .of_dist_le_mul fun v w => by simpa using h.contract a v w

private theorem Stable.geoFixed (h : Stable T x) : Geoconvex (fixed T) :=
  fun _ hv _ hw t a => Geoconvex.fixed (h.lip a) (hv a) (hw a) t

private theorem Stable.closedFixed (h : Stable T x) : IsClosed (fixed T) := by
  rw [fixed, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (h.lip a).continuous continuous_id

private theorem self_orbit : x ∈ orbit T x :=
  ⟨.leaf, by rw [Tree.run]⟩

private theorem geoOrbit : Geoconvex (orbit T x) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
  exact ⟨.chord a b t, by rw [Tree.run]⟩

private theorem Stable.maps (h : Stable T x) (a : A) :
    Set.MapsTo (T a) (closure (orbit T x)) (closure (orbit T x)) :=
  Set.MapsTo.closure (by
    rintro _ ⟨c, rfl⟩
    exact ⟨.node a c, by rw [Tree.run]⟩) (h.lip a).continuous

private theorem Stable.exists_min (h : Stable T x) :
    ∃ p ∈ closure (orbit T x), Projects (fixed T) x p := by
  let s := closure (orbit T x)
  have hs : x ∈ s := subset_closure self_orbit
  have gs : Geoconvex s := geoOrbit.closure
  have ps := gs.projects h.complete ⟨_, hs⟩
  have inv {z} (hz : z ∈ fixed T) : project s z ∈ s ∩ fixed T := by
    refine ⟨(ps z).mem, fun a => (ps z).unique (h.maps a (ps z).mem) ?_⟩
    simpa only [hz a] using h.contract a z (project s z)
  obtain ⟨u, hu⟩ := h.nonempty
  have hp := (gs.inter h.geoFixed).projects (by
      intro f cf hf
      have := cf.1
      obtain ⟨z, hz, hzf⟩ := h.complete f cf (hf.trans (principal_mono.mpr Set.inter_subset_left))
      exact ⟨z, ⟨hz, h.closedFixed.mem_of_tendsto (show Tendsto id f (𝓝 z) by rwa [tendsto_id'])
        (Eventually.mono (le_principal_iff.mp hf : ∀ᶠ x in f, x ∈ s ∩ fixed T) fun _ hy => hy.2)⟩, hzf⟩)
    ⟨_, inv hu⟩ x
  refine ⟨_, hp.mem.1, hp.mem.2, ?_⟩
  refine fun _ hz => (quad_dist (fixed T) x).variance h.geoFixed hp.mem.2
    (isMinOn_iff.mpr fun z hz => ?_) hz
  refine pow_le_pow_left₀ dist_nonneg ((hp.dist_le (inv hz)).trans ?_) _
  simpa only [project_self hs] using (ps x).contract (ps z)

theorem Stable.projects (h : Stable T x) :
    Projects (fixed T) x (project (fixed T) x) := by
  obtain ⟨p, -, hp⟩ := h.exists_min
  rw [project, dite_eq_left (show ∃ p, Projects (fixed T) x p from ⟨p, hp⟩)]
  exact Exists.choose_spec _

private theorem Stable.in_orbit (h : Stable T x) :
    project (fixed T) x ∈ closure (orbit T x) := by
  obtain ⟨p, hp, hproj⟩ := h.exists_min
  rwa [hproj.unique h.projects.mem (h.projects.dist_le hproj.mem)]

section prod
open WithLp

omit [Space X] [Space Y] in
private theorem sq (p q : (WithLp 2 (X × Y))) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [prod_dist_eq_add (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

local instance : Space (WithLp 2 (X × Y)) where
  segment p q t := by
    refine ⟨toLp _ (chord p.fst q.fst t, chord p.snd q.snd t), ?_⟩
    intro r
    simp [sq]
    linear_combination cn p.fst q.fst t r.fst + cn p.snd q.snd t r.snd

private theorem chord_eq (p q : (WithLp 2 (X × Y))) (t : I) :
    chord p q t = toLp _ (chord p.fst q.fst t, chord p.snd q.snd t) := by
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  symm
  apply eq_chord <;> refine le_of_sq_le_sq ?_ (by positivity) <;>
    simp [mul_pow, sq, mul_add]

private def pair (T : A → X → X) (S : A → Y → Y) (a : A) (p : (WithLp 2 (X × Y))) : (WithLp 2 (X × Y)) :=
  toLp 2 (T a p.fst, S a p.snd)

private theorem run_pair (t : Tree A) :
    t.run (pair T S) chord (toLp 2 (x, y)) =
      toLp 2 (t.run T chord x, t.run S chord y) := by
  induction t with
  | leaf => simp only [Tree.run]
  | node _ _ h => rw [Tree.run, Tree.run, Tree.run, h]; rfl
  | chord _ _ _ h k => rw [Tree.run, Tree.run, Tree.run, h, k, chord_eq]; rfl

omit [MetricSpace X] [MetricSpace Y] [Space X] [Space Y] in
private theorem mem_pair {p : (WithLp 2 (X × Y))} :
    p ∈ fixed (pair T S) ↔ p.fst ∈ fixed T ∧ p.snd ∈ fixed S :=
  ⟨fun h => ⟨fun a => congrArg WithLp.fst (h a), fun a => congrArg WithLp.snd (h a)⟩,
    fun h a => by rw [pair, h.1, h.2]; rfl⟩

private theorem Stable.paired (h : Stable T x) (k : Stable S y) :
    Stable (pair T S) (toLp 2 (x, y)) where
  contract a p q := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [sq, sq p q]
    exact add_le_add (pow_le_pow_left₀ dist_nonneg (h.contract a p.fst q.fst) _)
      (pow_le_pow_left₀ dist_nonneg (k.contract a p.snd q.snd) _)
  nonempty := h.nonempty.elim fun m hm => k.nonempty.elim fun n hn =>
    ⟨toLp 2 (m, n), mem_pair.mpr ⟨hm, hn⟩⟩
  complete := by
    let O := closure (orbit (pair T S) (toLp 2 (x, y)))
    intro f cf hf
    have := cf.1
    have uf : UniformContinuous (WithLp.fst : (WithLp 2 (X × Y)) → X) :=
      uniformContinuous_fst.comp (prod_uniformContinuous_ofLp 2 X Y)
    have us : UniformContinuous (WithLp.snd : (WithLp 2 (X × Y)) → Y) :=
      uniformContinuous_snd.comp (prod_uniformContinuous_ofLp 2 X Y)
    have m₁ : Set.MapsTo WithLp.fst O (closure (orbit T x)) :=
      Set.MapsTo.closure (by rintro _ ⟨t, rfl⟩; rw [run_pair]; exact ⟨t, rfl⟩) uf.continuous
    have m₂ : Set.MapsTo WithLp.snd O (closure (orbit S y)) :=
      Set.MapsTo.closure (by rintro _ ⟨t, rfl⟩; rw [run_pair]; exact ⟨t, rfl⟩) us.continuous
    have hf' : ∀ᶠ z in f, z ∈ O := le_principal_iff.mp hf
    obtain ⟨p, -, hp⟩ := h.complete _ (cf.map uf) (le_principal_iff.mpr (hf'.mono m₁))
    obtain ⟨q, -, hq⟩ := k.complete _ (cf.map us) (le_principal_iff.mpr (hf'.mono m₂))
    have hlim : Tendsto id f (𝓝 (toLp 2 (p, q))) :=
      ((prod_continuous_toLp 2 X Y).tendsto (p, q)).comp
        ((show Tendsto WithLp.fst f _ from hp).prodMk_nhds hq)
    exact ⟨_, isClosed_closure.mem_of_tendsto hlim hf', tendsto_id'.mp hlim⟩

private theorem projPair (h : Stable T x) (k : Stable S y) :
    project (fixed (pair T S)) (toLp 2 (x, y)) =
      toLp 2 (project (fixed T) x, project (fixed S) y) := by
  symm
  let a := project (fixed (pair T S)) (toLp 2 (x, y))
  have hp := (h.paired k).projects
  refine hp.unique (mem_pair.mpr ⟨h.projects.mem, k.projects.mem⟩)
    (le_of_sq_le_sq ?_ dist_nonneg)
  rw [sq, sq (q := a)]
  obtain ⟨h₁, h₂⟩ := mem_pair.mp hp.mem
  exact add_le_add (pow_le_pow_left₀ dist_nonneg (h.projects.dist_le h₁) _)
    (pow_le_pow_left₀ dist_nonneg (k.projects.dist_le h₂) _)

/-- Simultaneous approximation by common expressions. -/
theorem Stable.approx (h : Stable T x) (k : Stable S y) :
    ∃ t : ℕ → Tree A, Tendsto (fun n => (t n).run T chord x) atTop (𝓝 (project (fixed T) x))
      ∧ Tendsto (fun n => (t n).run S chord y) atTop (𝓝 (project (fixed S) y)) := by
  have h' := (h.paired k).in_orbit
  rw [projPair h k] at h'
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp h'
  choose t ht using hp
  rw [← funext ht] at hlim
  simp only [run_pair] at hlim
  have h'' := ((prod_continuous_ofLp 2 X Y).tendsto _).comp hlim
  exact ⟨t, (continuous_fst.tendsto _).comp h'', (continuous_snd.tendsto _).comp h''⟩

end prod

end
end OAI.NumberTheory.Transcendence.Schanuel.Recurrence

end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.PairingBound
section

/-!
# Pairing bound for a state with upper and lower bounds

The difference between pairings with two states is bounded by their directed
defect times the width of the bounding interval.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open Filter Circuit
open scoped Alphabet unitInterval

variable {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] [Reading]
variable {z : A X} {l u : ℝ}

/-- Pairing against a capped probe controlled by D. -/
theorem Caps.pairing_le (hz : Caps l u z) (x y : A X) :
    dist y z ^ 2 + dist x (A.anchor X l) ^ 2 ≤
      dist x z ^ 2 + dist y (A.anchor X l) ^ 2 + 2 * (u-l) * D x y := by
  let p := Circuit.run (byKey Equiv.subLeft) ((Wiring.pack x y))
  let q := Circuit.run (shear id) ((Wiring.pack y x))
  let gate : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X)) := (GateSystem.seq swapG (GateSystem.seq (shear id) swapG))
  have g : Circuit.run gate p = q := by
    have e : (GateSystem.seq (byKey (@Equiv.subLeft X _)) gate) = (GateSystem.seq swapG (shear id)) := by
      apply Equiv.ext
      rintro ⟨a,b⟩
      change (a - (a-b),a-b) = (b,a-b)
      simp
    rw [← run_seq, e, run_seq, run_swap]
  have dq : dist q ((Wiring.pack z (A.anchor X u))) = dist p ((Wiring.pack z (A.anchor X u))) := by
    have fix : Circuit.run gate ((Wiring.pack z (A.anchor X u))) = (Wiring.pack z (A.anchor X u)) := by
      rw [run_seq, run_swap, run_seq, hz.upper id, run_swap]
    rw [← dist_run gate p, fix, g]
  have pc :
      dist p ((Wiring.pack z (A.anchor X l)))^2 = dist x z ^ 2 + dist y (A.anchor X l) ^ 2 := by
    rw [← hz.lower Equiv.subLeft, dist_run, sq_pack]
  have qc :
      dist q ((Wiring.pack z (A.anchor X l)))^2 = dist y z ^ 2 + dist x (A.anchor X l) ^ 2 := by
    have fix : Circuit.run (shear id) ((Wiring.pack z (A.anchor X l))) = _ := hz.lower _
    rw [← fix, dist_run, sq_pack]
  have qx : entropy q Prod.fst = - A.length y := by
    rw [entropy_run, ← entropy_id y]
    exact entropy_pack_left y x id
  have py : entropy p Prod.snd = D x y - A.length x := by
    rw [D, defect, add_sub_cancel_right, entropy_run, ← run_swap y x, entropy_run]
    rfl
  have lq : A.length q = A.length y + A.length x := by simp [q]
  have hs := sub_nonneg.mpr hz.ordered
  have up : A.shift (A.anchor X l) (u-l) = A.anchor X u := by simp
  have h := dist_shift_right p z (A.anchor X l) hs
  rw [up, pc, py] at h
  have k := dist_shift_left q z (A.anchor X u) hs
  erw [dq, qx, ← up, ← A.shift_pack, dist_comm q, A.dist_shift_sq, length_pack, lq,
    width_prod, dist_comm _ q, qc, up] at k
  linear_combination h + k

theorem Caps.sq_dist_le (hz : Caps l u z) (x : A X) {y : A X} (hy : Caps l u y) :
    dist y z ^ 2 + dist x y ^ 2 ≤
      dist x z ^ 2 + 2 * (u-l) * (D x y + D y x) := by
  have h := hy.pairing_le y x
  rw [dist_self] at h
  linear_combination h + hz.pairing_le x y

theorem Caps.dist_via_D (hz : Caps l u z) {x : A X} (hx : Caps l u x) :
    dist x z ^ 2 ≤ (u-l) * (D x z + D z x) := by
  have h := hx.sq_dist_le x hz
  rw [dist_self, dist_comm z] at h
  linear_combination h / 2

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Root
section

section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter
open scoped Topology

variable {ι : Type*}

variable (s : Scale ι) {f : ι → ℝ} {a b r : ℝ}

/-- Scale for evaluating distances when evaluating squared distances at `s`. -/
abbrev root : Scale ι :=
  { s with weight := fun i => √(s.weight i), nonneg := fun _ => Real.sqrt_nonneg _ }

theorem root_eval_eq_of_sq (hf : ∀ᶠ i in s.U, 0 ≤ f i)
    (h : s.eval (fun i => (f i)^2) = algebraMap ℝ _ r) :
    s.root.eval f = algebraMap ℝ _ (√r) := by
  apply s.root.eval_tendsto_iff.mpr
  refine (s.eval_tendsto_iff.mp h).sqrt.congr' (hf.mono fun i hi => ?_)
  dsimp
  rw [Real.sqrt_mul (s.nonneg _), Real.sqrt_sq hi]

theorem eval_sq_eq_of_root (h : s.root.eval f = algebraMap ℝ _ r) :
    s.eval (fun i => (f i)^2) = algebraMap ℝ _ (r^2) := by
  apply s.eval_tendsto_iff.mpr
  refine ((s.root.eval_tendsto_iff.mp h).pow 2).congr' (Eventually.of_forall fun i => ?_)
  change (√(s.weight i) * f i)^2 = s.weight i * (f i)^2
  rw [mul_pow, Real.sq_sqrt (s.nonneg _)]

theorem root_eval_eq_iff (hf : ∀ᶠ i in s.U, 0 ≤ f i) (hr : 0 ≤ r) :
    s.root.eval f = algebraMap ℝ _ r ↔
      s.eval (fun i => (f i)^2) = algebraMap ℝ _ (r^2) :=
  ⟨s.eval_sq_eq_of_root, fun h => by simpa only [Real.sqrt_sq hr] using s.root_eval_eq_of_sq hf h⟩

theorem root_eval_eq_zero_iff (hf : ∀ᶠ i in s.U, 0 ≤ f i) :
    s.root.eval f = 0 ↔ s.eval (fun i => (f i)^2) = 0 := by
  simpa only [zero_pow (by decide : 2 ≠ 0), map_zero] using s.root_eval_eq_iff hf (le_refl 0)

theorem read_range (ha : algebraMap ℝ _ a ≤ s.eval f)
    (hb : s.eval f ≤ algebraMap ℝ _ b) :
    ∃ r ∈ Set.Icc a b, s.eval f = algebraMap ℝ _ r := by
  have h : s.eval f = algebraMap ℝ _ (s.eval f).toReal := trim_bounded ha hb
  exact ⟨_, ⟨(algebraMap_strictMono _).le_iff_le.mp (ha.trans_eq h),
    (algebraMap_strictMono _).le_iff_le.mp (h.ge.trans hb)⟩, h⟩

theorem read_nonneg (h0 : 0 ≤ s.eval f) (hb : s.eval f ≤ algebraMap ℝ _ b) :
    ∃ r ∈ Set.Icc 0 b, s.eval f = algebraMap ℝ _ r :=
  s.read_range (by rwa [map_zero]) hb

theorem root_eval_le_iff (hf : ∀ᶠ i in s.U, 0 ≤ f i) (hr : 0 ≤ r) :
    s.root.eval f ≤ algebraMap ℝ _ r ↔
      s.eval (fun i => (f i)^2) ≤ algebraMap ℝ _ (r^2) := by
  constructor
  · intro h
    obtain ⟨x, ⟨hx, hxr⟩, hxe⟩ := s.root.read_nonneg (s.root.eval_nonneg hf) h
    rw [s.eval_sq_eq_of_root hxe]
    exact (algebraMap_strictMono _).monotone (pow_le_pow_left₀ hx hxr 2)
  · intro h
    have h0 := s.eval_nonneg (Eventually.of_forall fun i => sq_nonneg (f i))
    obtain ⟨x, ⟨_, hxr⟩, hxe⟩ := s.read_nonneg h0 h
    rw [s.root_eval_eq_of_sq hf hxe]
    exact (algebraMap_strictMono _).monotone (Real.sqrt_le_iff.mpr ⟨hr, hxr⟩)

end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Topology

variable {ι : Type*}

namespace StateFamily

variable {B : ScaledFamily ι} {X : ι → Type} (x y z : StateFamily B X)

/-- Macroscopic distance (at the square root scale). -/
def distRoot : RealGerm B.U := B.root.eval fun i => dist (x i) (y i)

lemma distRoot_nonneg : 0 ≤ x.distRoot y :=
  B.root.eval_nonneg (Eventually.of_forall fun _ => dist_nonneg)

lemma distRoot_comm : x.distRoot y = y.distRoot x :=
  B.root.eval_congr (Eventually.of_forall fun _ => dist_comm ..)

@[simp]
lemma distRoot_self : x.distRoot x = 0 := by
  simp [distRoot]

lemma distRoot_triangle : x.distRoot z ≤ x.distRoot y + y.distRoot z := by
  rw [distRoot, distRoot, distRoot, ← Scale.eval_add]
  exact B.root.eval_mono (Eventually.of_forall fun _ => dist_triangle ..)

lemma distRoot_eq_zero_iff :
    x.distRoot y = 0 ↔ x.sq y = 0 :=
  B.root_eval_eq_zero_iff (Eventually.of_forall fun _ => dist_nonneg)

lemma distRoot_le_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y ≤ algebraMap ℝ _ r ↔ x.sq y ≤ algebraMap ℝ _ (r^2) :=
  B.root_eval_le_iff (Eventually.of_forall fun _ => dist_nonneg) hr

lemma distRoot_eq_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y = algebraMap ℝ _ r ↔ x.sq y = algebraMap ℝ _ (r^2) :=
  B.root_eval_eq_iff (Eventually.of_forall fun _ => dist_nonneg) hr

end StateFamily

end OAI.NumberTheory.Transcendence.Schanuel.Growth

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence
section

/-!
# Normalization and joint recurrence

When possible, normalization chooses a state in the prescribed normal class
at squared distance zero from the given state.
The joint projection uses orbit trees to select a common fixed point.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

section

structure Local (x y : LimitState B X) : Prop where
  finite : ∃ c : ℝ, D x y ≤ algebraMap ℝ _ c
  finite' : ∃ c : ℝ, D y x ≤ algebraMap ℝ _ c

def fee (x y : LimitState B X) (s : ℝ) : RealGerm B.U := D x y - D (x.shift (-s)) y

/-- Right-continuity at zero of shifted D's. -/
def Soft (x y : LimitState B X) : Prop :=
  ∀ ε > (0:ℝ), ∃ s > (0:ℝ), fee x y s ≤ algebraMap ℝ _ ε

structure Normal (x y : LimitState B X) : Prop extends Local x y where
  soft : Soft x y
  soft' : Soft y x

def SqLim (x : ℕ → LimitState B X) (y : LimitState B X) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, sq (x n) y ≤ algebraMap ℝ _ ε

/-- d-order. -/
def SqLE (x y : LimitState B X) : Prop := sq x (x ⊓ y) = 0

end

/-- Normalize x w.r.t. reference point r. -/
def normalize (r x : LimitState B X) : LimitState B X := by
  classical
  exact if h : ∃ y, Normal r y ∧ sq x y = 0 then h.choose else r

theorem normalize_of_exists {r x : LimitState B X} (h : ∃ y, Normal r y ∧ sq x y = 0) :
    Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  rw [normalize, dite_eq_left h]
  exact h.choose_spec

variable {A : Type*}

section

structure Here (r x : LimitState B X) : Prop where
  band : Band 0 1 x
  normal : Normal r x

/-- A system of return operations contracting D and squared distance,
the latter in particular on local pairs. -/
structure Nice (T : A → LimitState B X → LimitState B X) (r : LimitState B X) : Prop where
  band : Band 0 1 r
  stays (a) {x} : Band 0 1 x → Band 0 1 (T a x)
  seed (a) : sq (T a r) r = 0
  D_le (a) {x y} : Band 0 1 x → Band 0 1 y → D (T a x) (T a y) ≤ D x y
  sq_le (a) {x y} : Band 0 1 x → Band 0 1 y → Local x y → sq (T a x) (T a y) ≤ sq x y

def turn (T : A → LimitState B X → LimitState B X) (r : LimitState B X) (a : A) (x : LimitState B X) : LimitState B X :=
  normalize r (T a x)

def evalTree (T : A → LimitState B X → LimitState B X) (r x : LimitState B X) (t : Recurrence.Tree A) : LimitState B X :=
  t.run (turn T r) geo x

structure Fixed (T : A → LimitState B X → LimitState B X) (r x : LimitState B X) : Prop extends Here r x where
  sq_turn (a) : sq (T a x) x = 0

structure Projects (T : A → LimitState B X → LimitState B X) (r x y : LimitState B X) : Prop where
  fixed : Fixed T r y
  least {z} : Fixed T r z → sq x y ≤ sq x z

end

/-- Jointly recurrent projector. -/
def project (T : A → LimitState B X → LimitState B X) (r x : LimitState B X) : LimitState B X := by
  classical
  exact if h : ∃ y, Projects T r x y then h.choose else r

theorem projects_of_exists {T : A → LimitState B X → LimitState B X} {r x}
    (h : ∃ y, Projects T r x y) : Projects T r x (project T r x) := by
  rw [project, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance
section

/-!
# Squared distance on limit states

The pairing bound makes squared distance independent of representatives,
even when their distances are unbounded.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}

namespace StateFamily

@[simp] theorem sq_self (x : StateFamily B X) : sq x x = 0 := by simp [sq]

theorem sq_comm (x y : StateFamily B X) : sq x y = sq y x := by simp [sq, dist_comm]

theorem sq_ge_zero (x y : StateFamily B X) : 0 ≤ sq x y :=
  B.eval_nonneg (Eventually.of_forall fun _ => sq_nonneg _)

theorem sq_triangle (x y z : StateFamily B X) : sq x z ≤ 2 * (sq x y + sq y z) := by
  rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2]
  simp only [sq, ← Scale.eval_add, ← Scale.eval_const_mul]
  refine B.eval_mono (Eventually.of_forall fun i => ?_)
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle (x i) (y i) (z i)) 2).trans ?_
  linear_combination sq_nonneg (dist (x i) (y i) - dist (y i) (z i))

theorem sq_trans {x y z : StateFamily B X} (h : sq x y = 0) (k : sq y z = 0) : sq x z = 0 :=
  le_antisymm (by simpa [h, k] using sq_triangle x y z) (sq_ge_zero x z)

theorem sq_pack (x x' : StateFamily B X) (y y' : StateFamily B Y) :
    sq (pack x y) (pack x' y') = sq x x' + sq y y' := by
  simp [sq, pack, Circuit.sq_pack, Scale.eval_add]

theorem sq_shift (x y : StateFamily B X) (s : ℝ) :
    sq (shift x s) y =
      sq x y + 2 * algebraMap ℝ _ s * (x.length - y.length) +
      algebraMap ℝ _ s ^ 2 * B.mass X := by
  simp [sq, shift, StateSpace.dist_shift_sq, length, ScaledFamily.mass, map_ofNat,
    Scale.eval_add, Scale.eval_sub, Scale.eval_const_mul]

@[simp] theorem sq_shift_shift (x y : StateFamily B X) (s : ℝ) :
    sq (shift x s) (shift y s) = sq x y := by simp [sq, shift]

theorem sq_geo (z x y : StateFamily B X) (t : I) :
    sq z (geo x y t) ≤
      (1 - algebraMap ℝ _ t) * sq z x + algebraMap ℝ _ t * sq z y -
      (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * sq x y := by
  simpa only [sq, geo, Scale.eval_add, Scale.eval_sub, Scale.eval_const_mul, map_sub,
    map_one, map_mul] using
    B.eval_mono (Eventually.of_forall fun i => CAT.cn (x i) (y i) t (z i))

theorem sq_geo_time (x y : StateFamily B X) (s t : I) :
    sq (geo x y s) (geo x y t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * sq x y := by
  simp [sq, geo, mul_pow, Subtype.dist_eq, Real.dist_eq, Scale.eval_const_mul]

variable [∀ i, Alphabet (X i)]

variable (B X) in
theorem sq_anchor (s t : ℝ) :
    sq (anchor B X s) (anchor B X t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * B.mass X := by
  simp [sq, anchor, ScaledFamily.mass, StateSpace.dist_anchor_sq, Scale.eval_const_mul]

variable [∀ i, AddCommGroup (X i)] [StateSpace.Facts]
variable {l u : ℝ} {x y z : StateFamily B X}

theorem Caps.pairing_le (hz : Caps l u z) (x y : StateFamily B X) :
    sq y z + sq x (anchor B X l) ≤
      sq x z + sq y (anchor B X l) + 2 * algebraMap ℝ _ (u-l) * D x y := by
  rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul]
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono (hz.mono fun _ h => h.pairing_le ..)

theorem Caps.sq_dist_le (hz : Caps l u z) (x : StateFamily B X) (hy : Caps l u y) :
    sq y z + sq x y ≤
      sq x z + 2 * algebraMap ℝ _ (u-l) * (D x y + D y x) := by
  rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul]
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hz.and hy).mono fun _ h => h.1.sq_dist_le _ h.2)

theorem Caps.sq_le (hx : Caps l u x) (hy : Caps l u y) :
    sq x y ≤ algebraMap ℝ _ (u-l) * (D x y + D y x) := by
  simp only [sq, D, defect, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hx.and hy).mono fun _ h => h.2.dist_via_D h.1)

theorem Equivalent.pairing (h : x.Equivalent y) (hz : Caps l u z) :
    sq y z + sq x (anchor B X l) =
      sq x z + sq y (anchor B X l) := by
  apply le_antisymm
  · simpa [h.le] using hz.pairing_le x y
  · simpa [h.ge] using hz.pairing_le y x

theorem Equivalent.sq_eq_add (h : x.Equivalent y) (hy : y.Bounded) (hz : z.Bounded) :
    sq x z = sq x y + sq y z := by
  obtain ⟨_, _, hy, hz⟩ := hy.pair hz
  have e := h.pairing hy
  rw [sq_self] at e
  linear_combination e - h.pairing hz

theorem Equivalent.sq_zero (h : x.Equivalent y) (hx : x.Bounded) (hy : y.Bounded) : sq x y = 0 := by
  have e := h.sq_eq_add hy hx
  rw [sq_self, sq_comm y x] at e
  linear_combination -e / 2

theorem Equivalent.sq_left (h : x.Equivalent y) (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) :
    sq x z = sq y z := by
  rw [h.sq_eq_add hy hz, h.sq_zero hx hy, zero_add]

theorem Represents.sq_eq {a b : LimitState B X} (hx : x.Represents a) (hy : y.Represents b) :
    sq x y = LimitState.sq a b := by
  rw [(hx.equivalent a.represents).sq_left hx.live.bounded a.live_rep.bounded hy.live.bounded,
    sq_comm, (hy.equivalent b.represents).sq_left hy.live.bounded b.live_rep.bounded a.live_rep.bounded,
    sq_comm, LimitState.sq_rep]

end StateFamily

namespace LimitState

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

@[simp] theorem sq_self (a : LimitState B X) : sq a a = 0 := StateFamily.sq_self _

theorem sq_comm (a b : LimitState B X) : sq a b = sq b a := StateFamily.sq_comm ..

theorem sq_ge_zero (a b : LimitState B X) : 0 ≤ sq a b := StateFamily.sq_ge_zero ..

theorem sq_triangle (a b c : LimitState B X) : sq a c ≤ 2 * (sq a b + sq b c) :=
  StateFamily.sq_triangle ..

theorem sq_trans {a b c : LimitState B X} (h : sq a b = 0) (k : sq b c = 0) : sq a c = 0 :=
  StateFamily.sq_trans h k

variable (B X) in
theorem sq_anchor (s t : ℝ) :
    sq (anchor B X s) (anchor B X t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * B.mass X := by
  rw [← (StateFamily.represents_anchor B X s).sq_eq (StateFamily.represents_anchor B X t), StateFamily.sq_anchor]

theorem sq_pack (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (pack a b) (pack a' b') = sq a a' + sq b b' := by
  rw [← (a.represents.pack b.represents).sq_eq (a'.represents.pack b'.represents), StateFamily.sq_pack, sq_rep, sq_rep]

theorem sq_shift (a b : LimitState B X) (s : ℝ) :
    sq (shift a s) b =
      sq a b + 2 * algebraMap ℝ _ s * (a.length - b.length) +
      algebraMap ℝ _ s ^ 2 * B.mass X := by
  rw [← (a.represents.shift s).sq_eq b.represents, StateFamily.sq_shift, sq_rep,
    a.represents.length_eq, b.represents.length_eq]

@[simp] theorem sq_shift_shift (a b : LimitState B X) (s : ℝ) :
    sq (shift a s) (shift b s) = sq a b := by
  rw [← (a.represents.shift s).sq_eq (b.represents.shift s), StateFamily.sq_shift_shift, sq_rep]

theorem sq_geo (c a b : LimitState B X) (t : I) :
    sq c (geo a b t) ≤
      (1 - algebraMap ℝ _ t) * sq c a + algebraMap ℝ _ t * sq c b -
      (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * sq a b := by
  rw [← c.represents.sq_eq (a.represents.geo b.represents t)]
  exact StateFamily.sq_geo ..

theorem sq_geo_time (a b : LimitState B X) (s t : I) :
    sq (geo a b s) (geo a b t) =
      (algebraMap ℝ _ s - algebraMap ℝ _ t)^2 * sq a b := by
  rw [← (a.represents.geo b.represents s).sq_eq (a.represents.geo b.represents t), StateFamily.sq_geo_time, sq_rep]

theorem sq_geo_left (a b : LimitState B X) (t : I) :
    sq (geo a b t) a = algebraMap ℝ _ t ^ 2 * sq a b := by
  simpa using sq_geo_time a b t 0

theorem sq_geo_right (a b : LimitState B X) (t : I) :
    sq (geo a b t) b = (1 - algebraMap ℝ _ t)^2 * sq a b := by
  rw [sq_comm]
  simpa using sq_geo_time a b 1 t

variable {l u : ℝ} {a b c : LimitState B X}

theorem Band.pairing_le (hc : Band l u c) (a b : LimitState B X) :
    sq b c + sq a (anchor B X l) ≤
      sq a c + sq b (anchor B X l) + 2 * algebraMap ℝ _ (u-l) * D a b := by
  obtain ⟨z, sz, hz⟩ := hc.exists_rep
  have s := StateFamily.represents_anchor B X l
  simpa only [a.represents.sq_eq sz, b.represents.sq_eq sz, a.represents.sq_eq s, b.represents.sq_eq s,
    a.represents.D_eq b.represents] using hz.pairing_le a.rep b.rep

theorem Band.sq_le (ha : Band l u a) (hb : Band l u b) :
    sq a b ≤ algebraMap ℝ _ (u-l) * (D a b + D b a) := by
  obtain ⟨_, sx, hx⟩ := ha.exists_rep
  obtain ⟨_, sy, hy⟩ := hb.exists_rep
  simpa only [sx.sq_eq sy, sx.D_eq sy, sy.D_eq sx] using hx.sq_le hy

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs
section

/-!
# Normal pairs

Two objects are normal if their directed defects are bounded and right-
continuous at shift zero. Normality is an equivalence relation. Its classes are
order-convex sublattices, and grading preserves normality.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

variable {x y z u v : LimitState B X} {s t : ℝ}

/-! ## Locality -/

theorem Local.refl (x : LimitState B X) : Local x x :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem Local.symm (h : Local x y) : Local y x :=
  ⟨h.finite', h.finite⟩

omit [StateSpace.Facts] in
private theorem fin_mono {a b : (RealGerm B.U)}
    (ha : ∃ c, a ≤ (algebraMap ℝ (RealGerm B.U)) c) (h : b ≤ a) : ∃ c, b ≤ (algebraMap ℝ (RealGerm B.U)) c :=
  ha.imp fun _ => h.trans

omit [StateSpace.Facts] in
private theorem fin_add {a b : (RealGerm B.U)}
    (ha : ∃ c, a ≤ (algebraMap ℝ (RealGerm B.U)) c) (hb : ∃ c, b ≤ (algebraMap ℝ (RealGerm B.U)) c) :
    ∃ c, a + b ≤ (algebraMap ℝ (RealGerm B.U)) c := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨c+d, by rw [map_add]; exact add_le_add hc hd⟩

theorem Local.trans (h : Local x y) (k : Local y z) : Local x z :=
  ⟨fin_mono (fin_add h.finite k.finite) (D_triangle ..),
    fin_mono (fin_add k.finite' h.finite') (D_triangle ..)⟩

theorem Local.D_real (h : Local x y) : (algebraMap ℝ (RealGerm B.U)) (D x y).toReal = D x y := by
  obtain ⟨c, hc⟩ := h.finite
  symm
  have h' : (algebraMap ℝ (RealGerm B.U)) 0 ≤ D x y := (map_zero _).trans_le (D_nonneg ..)
  rw [← x.represents.D_eq y.represents] at hc h' ⊢
  exact trim_bounded h' hc

/-! ## Fee -/

theorem fee_via_sup (hs : 0 ≤ s) :
    fee x y s = D (x ⊔ y) (x.shift (-s) ⊔ y) := by
  rw [D_of_le (sup_le_sup_right (shift_le x (neg_nonpos.mpr hs)) y),
    length_sup x y, length_sup, add_sub_add_left_eq_sub]
  rfl

theorem fee_via_inf (hs : 0 ≤ s) :
    fee x y s = D (x ⊓ y.shift s) (x ⊓ y) := by
  rw [D_of_le (inf_le_inf_left x (le_shift y hs)), length_inf x _, length_inf,
    sub_sub_sub_cancel_left, ← D_shift x (y.shift s) (-s), shift_neg_cancel]
  rfl

theorem fee_nonneg (hs : 0 ≤ s) : 0 ≤ fee x y s := by
  rw [fee_via_sup hs]
  exact D_nonneg ..

theorem fee_le : fee x y s ≤ D x y :=
  sub_le_self _ (D_nonneg ..)

theorem fee_mono_left (hs : 0 ≤ s) (h : x ≤ y) (z : LimitState B X) :
    fee x z s ≤ fee y z s := by
  rw [fee_via_inf hs, fee_via_inf hs]
  simpa only [← inf_assoc, inf_right_comm y _ x, inf_eq_right.mpr h] using
    D_inf_right (y ⊓ z.shift s) (y ⊓ z) x

theorem fee_anti_right (hs : 0 ≤ s) (h : x ≤ y) (z : LimitState B X) :
    fee z y s ≤ fee z x s := by
  rw [fee_via_sup hs, fee_via_sup hs]
  simpa only [sup_assoc, sup_eq_right.mpr h] using D_sup_right (z ⊔ x) (z.shift (-s) ⊔ x) y

theorem fee_sup_of_le (hs : 0 ≤ s) (h : z ≤ y) :
    fee (x ⊔ z) y s = fee x y s := by
  rw [fee, fee, D_sup_left_of_le h, shift_sup,
    D_sup_left_of_le ((shift_le _ (neg_nonpos.mpr hs)).trans h)]

theorem fee_inf_of_le (hs : 0 ≤ s) (h : x ≤ z) :
    fee x (y ⊓ z) s = fee x y s := by
  rw [fee, fee, D_inf_right_of_le h,
    D_inf_right_of_le ((shift_le _ (neg_nonpos.mpr hs)).trans h)]

private theorem fee_chain (hs : 0 ≤ s) (hy : y ≤ x) (hz : z ≤ y) :
    fee x z s ≤ fee x y s + fee y z s := by
  -- splitting x−s∨z at y.
  let p := x.shift (-s) ⊔ z
  have h₁ : p ⊔ y = x.shift (-s) ⊔ y := by rw [show p = _ from rfl, sup_assoc, sup_eq_right.mpr hz]
  have h₂ : y.shift (-s) ⊔ z ≤ p ⊓ y :=
    le_inf (sup_le_sup_right (shift_mono_left hy _) z) (sup_le (shift_le _ (neg_nonpos.mpr hs)) hz)
  have hv := valuation p y
  have hl := length_mono h₂
  rw [h₁, length_sup] at hv
  change length (_ ⊔ _) ≤ _ at hl
  rw [length_sup] at hl
  have hp : length p = length z + D (x.shift (-s)) z := length_sup ..
  rw [fee, fee, fee, D_of_le (hz.trans hy), D_of_le hy, D_of_le hz]
  linarith

theorem fee_triangle (hs : 0 ≤ s) (x y z : LimitState B X) :
    fee x z s ≤ fee x y s + fee y z s := by
  let u := y ⊔ z
  refine (fee_mono_left hs (show x ≤ x ⊔ u from le_sup_left) z).trans ?_
  refine (fee_chain hs (show u ≤ x ⊔ u from le_sup_right) le_sup_right).trans ?_
  rw [fee_sup_of_le hs le_rfl, show fee u z s = fee y z s from fee_sup_of_le hs le_rfl]
  exact add_le_add_left (fee_anti_right hs le_sup_left x) _

theorem fee_mono (h : s ≤ t) : fee x y s ≤ fee x y t :=
  sub_le_sub_left (D_mono_left (shift_mono_right x (neg_le_neg h)) y) _

theorem fee_pack {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {a b : LimitState B Y} :
    fee (pack x a) (pack y b) s = fee x y s + fee a b s := by
  rw [fee, fee, fee, D_pack, shift_pack, D_pack]
  ring

theorem fee_shift (t : ℝ) : fee (x.shift t) (y.shift t) s = fee x y s := by
  rw [fee, fee, D_shift, shift_shift, add_comm, ← shift_shift, D_shift]

/-! ## Normality -/

theorem Soft.of_le (h : x ≤ y) : Soft x y :=
  fun ε hε => ⟨1, one_pos, fee_le.trans ((le_def.mp h).trans_le
    (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone hε.le))⟩

theorem Soft.at_right (h : Soft x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), fee x y s ≤ (algebraMap ℝ (RealGerm B.U)) ε := by
  obtain ⟨s, hs, hc⟩ := h ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hs)] with t ht
  exact (fee_mono ht).trans hc

theorem Soft.trans (h : Soft x y) (k : Soft y z) : Soft x z := by
  intro ε hε
  obtain ⟨s, hs, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
    ((h.at_right (half_pos hε)).and (k.at_right (half_pos hε)))).exists
  change 0 < s at hs
  refine ⟨s, hs, (fee_triangle hs.le x y z).trans ?_⟩
  exact (add_le_add h₁ h₂).trans (by rw [← map_add, add_halves])

theorem Normal.refl (x : LimitState B X) : Normal x x :=
  ⟨.refl _, .of_le le_rfl, .of_le le_rfl⟩

theorem Normal.symm (h : Normal x y) : Normal y x :=
  ⟨h.toLocal.symm, h.soft', h.soft⟩

theorem Normal.locality (h : Normal x y) : Local x y := h.toLocal

theorem Normal.trans (h : Normal x y) (k : Normal y z) : Normal x z :=
  ⟨h.toLocal.trans k.toLocal, h.soft.trans k.soft, k.soft'.trans h.soft'⟩

variable {Y Z : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
variable {p q : LimitState B Y}

theorem Soft.of_fee_le (h : Soft x y) (hf : ∀ s : ℝ, 0 ≤ s → fee p q s ≤ fee x y s) :
    Soft p q :=
  fun ε hε =>
    let ⟨s, hs, h⟩ := h ε hε
    ⟨s, hs, (hf s hs.le).trans h⟩

private theorem easy_normal (hp : p ≤ q) (h : Normal x y) (hd : D q p ≤ D x y)
    (hf : ∀ s : ℝ, 0 ≤ s → fee q p s ≤ fee x y s) : Normal p q :=
  ⟨⟨⟨0, by rw [le_def.mp hp, map_zero]⟩, fin_mono h.finite hd⟩, .of_le hp, h.soft.of_fee_le hf⟩

theorem Normal.middle (h : Normal x y) (hx : x ≤ z) (hy : z ≤ y) :
    Normal x z :=
  easy_normal hx h.symm (D_mono_left hy x) (fun _ hs => fee_mono_left hs hy x)

theorem Normal.between (h : Normal x y) (k : Normal x z)
    (hy : y ≤ u) (hz : u ≤ z) : Normal x u :=
  h.trans ((h.symm.trans k).middle hy hz)

theorem Normal.inf (h : Normal x y) (k : Normal x z) : Normal x (y ⊓ z) := by
  rw [inf_comm]
  refine h.trans (easy_normal (p := z ⊓ y) inf_le_right (h.symm.trans k) ?_ ?_).symm
  · exact (D_inf_right_of_le le_rfl _).le
  · exact fun _ hs => (fee_inf_of_le hs le_rfl).le

theorem Normal.sup (h : Normal x y) (k : Normal x z) : Normal x (y ⊔ z) :=
  k.trans (easy_normal le_sup_right (h.symm.trans k)
    (D_sup_left_of_le le_rfl _).le (fun _ hs => (fee_sup_of_le hs le_rfl).le))

theorem Normal.geo (h : Normal x y) (k : Normal x z) (t : I) : Normal x (LimitState.geo y z t) :=
  (h.inf k).between (h.sup k) (le_geo inf_le_left inf_le_right t)
    (geo_le le_sup_left le_sup_right t)

theorem Normal.preserve (f : LimitState B X → LimitState B Y)
    (hd : ∀ x y, D (f x) (f y) ≤ D x y)
    (hf : ∀ x y s, 0 ≤ s → fee (f x) (f y) s ≤ fee x y s)
    (h : Normal x y) : Normal (f x) (f y) :=
  ⟨⟨fin_mono h.finite (hd ..), fin_mono h.finite' (hd ..)⟩,
    h.soft.of_fee_le (hf x y), h.soft'.of_fee_le (hf y x)⟩

theorem Normal.shift (h : Normal x y) (t : ℝ) : Normal (x.shift t) (y.shift t) :=
  h.preserve (·.shift t) (fun _ _ => (D_shift ..).le)
    (fun _ _ _ _ => (fee_shift _).le)

section grade
variable {e : ∀ i, X i ≃ Y i × Z i}

theorem fee_gradeQuotient (he : Tile e) (hs : 0 ≤ s) :
    fee (gradeQuotient e x) (gradeQuotient e y) s ≤ fee x y s := by
  rw [fee_via_inf hs, fee_via_inf hs, ← gradeQuotient_shift he,
    ← gradeQuotient_inf he, ← gradeQuotient_inf he]
  exact D_gradeQuotient he _ _

theorem fee_gradeKernel (he : Tile e) (hs : 0 ≤ s) :
    fee (gradeKernel e x) (gradeKernel e y) s ≤ fee x y s := by
  rw [fee_via_sup hs, fee_via_sup hs, ← gradeKernel_shift he,
    ← gradeKernel_sup he, ← gradeKernel_sup he]
  exact D_gradeKernel he _ _

theorem Normal.gradeQuotient (h : Normal x y) (he : Tile e) :
    Normal (LimitState.gradeQuotient e x) (LimitState.gradeQuotient e y) :=
  h.preserve _ (D_gradeQuotient he) (fun _ _ _ => fee_gradeQuotient he)

theorem Normal.gradeKernel (h : Normal x y) (he : Tile e) :
    Normal (LimitState.gradeKernel e x) (LimitState.gradeKernel e y) :=
  h.preserve _ (D_gradeKernel he) (fun _ _ _ => fee_gradeKernel he)

end grade

theorem Normal.pack (h : Normal x y) (k : Normal p q) :
    Normal (LimitState.pack x p) (LimitState.pack y q) := by
  apply Normal.trans (y := LimitState.pack y p)
  · refine h.preserve (LimitState.pack · p) (by simp [D_pack]) (fun a b s hs => ?_)
    rw [fee_pack]
    exact add_le_of_nonpos_right (fee_le.trans (D_self p).le)
  · refine k.preserve (LimitState.pack y) (by simp [D_pack]) (fun a b s hs => ?_)
    rw [fee_pack]
    exact add_le_of_nonpos_left (fee_le.trans (D_self y).le)

theorem normal_pack : Normal (pack x p) (pack y q) ↔ Normal x y ∧ Normal p q :=
  ⟨fun h => ⟨by simpa using h.gradeQuotient Tile.refl, by simpa using h.gradeKernel Tile.refl⟩,
    fun h => h.1.pack h.2⟩

theorem normal_reflect
    (h : Normal p q)
    (d₁ : D x y ≤ D p q)
    (d₂ : D y x ≤ D q p)
    (s₁ : ∀ s : ℝ, 0 ≤ s → D (p.shift (-s)) q ≤ D (x.shift (-s)) y)
    (s₂ : ∀ s : ℝ, 0 ≤ s → D (q.shift (-s)) p ≤ D (y.shift (-s)) x) :
    Normal x y :=
  ⟨⟨fin_mono h.finite d₁, fin_mono h.finite' d₂⟩,
   h.soft.of_fee_le (fun _ hs => sub_le_sub d₁ (s₁ _ hs)),
   h.soft'.of_fee_le (fun _ hs => sub_le_sub d₂ (s₂ _ hs))⟩

theorem fee_le_mass (hs : 0 ≤ s) : fee x y s ≤ (algebraMap ℝ (RealGerm B.U)) s * B.mass X := by
  rw [fee_via_sup hs]
  refine (D_sup_right ..).trans ?_
  rw [D_of_le (shift_le x (neg_nonpos.mpr hs)), length_shift, map_neg]
  exact le_of_eq (by ring)

theorem soft_of_mass {c : ℝ} (hc : B.mass X ≤ (algebraMap ℝ (RealGerm B.U)) c) : Soft x y := by
  have hc' : 0 ≤ c := (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp (by
    rw [map_zero]
    exact (B.mass_nonneg X).trans hc)
  intro ε hε
  let s := ε/(c + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s, hs, (fee_le_mass hs.le).trans ?_⟩
  have hs' : 0 ≤ (algebraMap ℝ (RealGerm B.U)) s := by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone hs.le
  refine (mul_le_mul_of_nonneg_left hc hs').trans ?_
  rw [← map_mul]
  refine (algebraMap_strictMono (RealGerm B.U)).monotone ?_
  have : s * (c + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem normal_of_mass (x y : LimitState B X) {c : ℝ} (hc : B.mass X ≤ (algebraMap ℝ (RealGerm B.U)) c) :
    Normal x y := by
  have finite (x y : LimitState B X) : ∃ a, D x y ≤ (algebraMap ℝ (RealGerm B.U)) a := by
    obtain ⟨l, u, hx, hy⟩ := exists_band_pair x y
    refine ⟨(u - l) * c, ((D_mono_left hx.upper y).trans (D_anti_right hy.lower _)).trans ?_⟩
    rw [D_of_le (hx.lower.trans hx.upper), length_anchor, length_anchor, ← sub_mul,
      ← map_sub, map_mul]
    exact mul_le_mul_of_nonneg_left hc
      (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (sub_nonneg.mpr hx.ordered))
  exact ⟨⟨finite .., finite ..⟩, soft_of_mass hc, soft_of_mass hc⟩

theorem Here.geo (hx : Here x y) (hy : Here x z) (t : I) : Here x (LimitState.geo y z t) :=
  ⟨hx.band.geo hy.band t, hx.normal.geo hy.normal t⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.RootDistance
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet

variable {ι : Type*}

theorem root_eval_le_of_sq_le (s : Scale ι) {f g : ι → ℝ} (hg : ∀ᶠ i in s.U, 0 ≤ g i)
    (h : s.eval (fun i => (f i)^2) ≤ s.eval (fun i => (g i)^2)) :
    s.root.eval f ≤ s.root.eval g := by
  contrapose! h
  obtain ⟨ε, hε, he⟩ := trim_lt_iff.mp h
  refine trim_lt_iff.mpr ⟨ε^2, by positivity, ?_⟩
  apply (he.and hg).mono
  rintro i ⟨he, hg⟩
  have hgi := mul_nonneg (s.root.nonneg i) hg
  have hle := pow_le_pow_left₀ (add_nonneg hgi hε.le) he 2
  calc
    s.weight i * (g i)^2 + ε^2 = (s.root.weight i * g i)^2 + ε^2 := by
      rw [mul_pow, show (s.root.weight i)^2 = s.weight i from Real.sq_sqrt (s.nonneg _)]
    _ ≤ (s.root.weight i * g i + ε)^2 := by
      linear_combination 2 * mul_nonneg hgi hε.le
    _ ≤ (s.root.weight i * f i)^2 := hle
    _ = _ := by
      rw [mul_pow, show (s.root.weight i)^2 = s.weight i from Real.sq_sqrt (s.nonneg _)]

variable {B : ScaledFamily ι} {X Y : ι → Type}

namespace StateFamily

variable {x y : StateFamily B X} {z w : StateFamily B Y}

lemma distRoot_le_of_sq_le (h : x.sq y ≤ z.sq w) :
    x.distRoot y ≤ z.distRoot w :=
  root_eval_le_of_sq_le B.toScale (Eventually.of_forall fun _ => dist_nonneg) h

lemma distRoot_eq_of_sq_eq (h : x.sq y = z.sq w) :
    x.distRoot y = z.distRoot w :=
  le_antisymm (distRoot_le_of_sq_le h.le) (distRoot_le_of_sq_le h.ge)

lemma distRoot_real {r : ℝ} (h : x.distRoot y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y :=
  (trim_bounded (a := 0) (by rw [map_zero]; exact x.distRoot_nonneg y) h).symm

lemma distRoot_real_of_sq {r : ℝ} (h : x.sq y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y := by
  obtain ⟨t, ht, he⟩ := B.read_nonneg (x.sq_ge_zero y) h
  refine distRoot_real ((x.distRoot_eq_iff y (Real.sqrt_nonneg t)).mpr ?_).le
  rwa [Real.sq_sqrt ht.1]

end StateFamily

variable [StateSpace.Facts]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

namespace LimitState

variable (x y z : LimitState B X)

/-- Macroscopic distance (at square root scale). -/
def distRoot : RealGerm B.U := x.rep.distRoot y.rep

lemma distRoot_rep : x.rep.distRoot y.rep = x.distRoot y := rfl

lemma distRoot_nonneg : 0 ≤ x.distRoot y := StateFamily.distRoot_nonneg ..

lemma distRoot_comm : x.distRoot y = y.distRoot x := StateFamily.distRoot_comm ..

@[simp]
lemma distRoot_self : x.distRoot x = 0 := StateFamily.distRoot_self ..

lemma distRoot_triangle : x.distRoot z ≤ x.distRoot y + y.distRoot z :=
  StateFamily.distRoot_triangle ..

lemma distRoot_eq_zero_iff : x.distRoot y = 0 ↔ x.sq y = 0 :=
  StateFamily.distRoot_eq_zero_iff ..

lemma distRoot_le_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y ≤ algebraMap ℝ _ r ↔ x.sq y ≤ algebraMap ℝ _ (r^2) :=
  StateFamily.distRoot_le_iff _ _ hr

lemma distRoot_eq_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y = algebraMap ℝ _ r ↔ x.sq y = algebraMap ℝ _ (r^2) :=
  StateFamily.distRoot_eq_iff _ _ hr

variable {x y} {x' y' : LimitState B Y}

lemma distRoot_le_of_sq_le (h : x.sq y ≤ x'.sq y') :
    x.distRoot y ≤ x'.distRoot y' :=
  StateFamily.distRoot_le_of_sq_le h

lemma distRoot_eq_of_sq_eq (h : x.sq y = x'.sq y') :
    x.distRoot y = x'.distRoot y' :=
  StateFamily.distRoot_eq_of_sq_eq h

lemma distRoot_real {r : ℝ} (h : x.distRoot y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y :=
  StateFamily.distRoot_real h

lemma distRoot_real_of_sq {r : ℝ} (h : x.sq y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y :=
  StateFamily.distRoot_real_of_sq h

end LimitState

lemma StateFamily.Represents.distRoot_eq {x y : StateFamily B X} {a b : LimitState B X}
    (hx : x.Represents a) (hy : y.Represents b) :
    x.distRoot y = a.distRoot b :=
  distRoot_eq_of_sq_eq (hx.sq_eq hy)

end OAI.NumberTheory.Transcendence.Schanuel.Growth

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions
section

/-!
# Contraction and isometry estimates for squared distance
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z Q K : ι → Type}

namespace StateFamily

theorem run_trans (e : ∀ i, X i ≃ Y i) (d : ∀ i, Y i ≃ Z i) (x : StateFamily B X) :
    run (fun i => (e i).trans (d i)) x = run d (run e x) :=
  funext fun i => Circuit.run_seq (e i) (d i) (x i)

theorem run_symm_cancel (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) :
    run (fun i => (e i).symm) (run e x) = x :=
  funext fun i => Circuit.run_inv (e i) (x i)

theorem run_anchor [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    (e : ∀ i, X i ≃ Y i) (t : ℝ) :
    run e (anchor B X t) = anchor B Y t :=
  funext fun i => StateSpace.run_anchor _ (e i) t

theorem sq_run (e : ∀ i, X i ≃ Y i) (x y : StateFamily B X) :
    sq (run e x) (run e y) = sq x y := by
  simp only [sq, run, Circuit.dist_run]

variable [StateSpace.Facts]

theorem sq_grade (e : ∀ i, X i ≃ Q i × K i) (x y : StateFamily B X) :
    sq (gradeQuotient e x) (gradeQuotient e y) + sq (gradeKernel e x) (gradeKernel e y) ≤ sq x y := by
  simp only [sq, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.dist_grade ..)

theorem sq_gradeQuotient (e : ∀ i, X i ≃ Q i × K i) (x y : StateFamily B X) :
    sq (gradeQuotient e x) (gradeQuotient e y) ≤ sq x y :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_grade e x y)

theorem sq_gradeKernel (e : ∀ i, X i ≃ Q i × K i) (x y : StateFamily B X) :
    sq (gradeKernel e x) (gradeKernel e y) ≤ sq x y :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_grade e x y)

variable [∀ i, AddCommGroup (Y i)]

theorem sq_graphQuotient (f : ∀ i, X i → Y i) (x x' : StateFamily B X) (y y' : StateFamily B Y) :
    sq (graphQuotient f x y) (graphQuotient f x' y') ≤ sq x x' + sq y y' :=
  (sq_gradeQuotient _ _ _).trans_eq (sq_pack ..)

theorem sq_forward [∀ i, Alphabet (Y i)] (f : ∀ i, X i → Y i) (u : ℝ) (x x' : StateFamily B X) :
    sq (forward f u x) (forward f u x') ≤ sq x x' :=
  (sq_graphQuotient f x x' _ _).trans_eq (by rw [sq_self, add_zero])

end StateFamily

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

variable {e : ∀ i, X i ≃ Y i}

namespace LimitState

private theorem sq_relabel_le (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    sq (relabel e a) (relabel e a') ≤ sq a a' := by
  obtain ⟨_, _, ha, ha'⟩ := a.live_rep.bounded.pair a'.live_rep.bounded
  rw [← (a.represents.transit ha he).sq_eq (a'.represents.transit ha' he)]
  exact StateFamily.sq_forward ..

theorem sq_relabel (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    sq (relabel e a) (relabel e a') = sq a a' := by
  refine le_antisymm (sq_relabel_le he ..) ?_
  simpa only [relabel_symm_cancel he] using sq_relabel_le he.symm (relabel e a) (relabel e a')

end LimitState

namespace StateFamily

variable {x : StateFamily B X} {y : StateFamily B Y} {a : LimitState B X}

theorem Represents.equivalent_run (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a)) :
    (StateFamily.run e x).Equivalent y := by
  apply Equivalent.symm
  apply Equivalent.of_length
  · rw [D, defect_run]
    exact (hx.defect_eq hy he.quasi).trans (LimitState.map_relabel he a).vanishes
  · rw [length_run, hx.length_eq, hy.length_eq, LimitState.length_relabel he]

theorem Represents.close_run (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a)) :
    sq (StateFamily.run e x) y = 0 := by
  have sz := represents_anchor B Y 0
  have h := (hx.equivalent_run he hy).sq_eq_add hy.live.bounded sz.live.bounded
  rw [hy.sq_eq sz, ← LimitState.relabel_anchor he, LimitState.sq_relabel he, ← run_anchor e,
    sq_run, hx.sq_eq (represents_anchor ..)] at h
  linear_combination -h

theorem Represents.sq_run_eq {b : LimitState B Y} (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : y.Represents b) :
    sq (StateFamily.run e x) y = LimitState.sq (LimitState.relabel e a) b := by
  have s := (a.relabel e).represents
  rw [(hx.equivalent_run he s).sq_eq_add s.live.bounded hy.live.bounded, hx.close_run he s,
    s.sq_eq hy, zero_add]

theorem Represents.sq_two_run {d : ∀ i, Z i ≃ Y i} {z : StateFamily B Z} {c : LimitState B Z}
    (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hz : z.Represents c) (hd : B.QuasiAdditiveEquiv d) :
    sq (StateFamily.run e x) (StateFamily.run d z) = LimitState.sq (LimitState.relabel e a) (LimitState.relabel d c) := by
  rw [← sq_run (fun i => (d i).symm), run_symm_cancel, ← run_trans,
    hx.sq_run_eq (he.trans hd.symm) hz, LimitState.relabel_trans he hd.symm,
    ← LimitState.sq_relabel hd, LimitState.relabel_symm_cancel' hd]

end StateFamily

namespace LimitState

variable {e : ∀ i, X i ≃ Q i × K i}

theorem sq_grade (he : Tile e) (a a' : LimitState B X) :
    sq (gradeQuotient e a) (gradeQuotient e a') + sq (gradeKernel e a) (gradeKernel e a') ≤ sq a a' := by
  rw [← (a.represents.gradeQuotient he).sq_eq (a'.represents.gradeQuotient he),
    ← (a.represents.gradeKernel he).sq_eq (a'.represents.gradeKernel he)]
  exact StateFamily.sq_grade ..

theorem sq_gradeQuotient (he : Tile e) (a a' : LimitState B X) :
    sq (gradeQuotient e a) (gradeQuotient e a') ≤ sq a a' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_grade he a a')

theorem sq_gradeKernel (he : Tile e) (a a' : LimitState B X) :
    sq (gradeKernel e a) (gradeKernel e a') ≤ sq a a' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_grade he a a')

variable {f : ∀ i, X i → Y i}

theorem sq_box (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (graphQuotient f a b) (graphQuotient f a' b') + sq (graphKernel f a b) (graphKernel f a' b') ≤
      sq a a' + sq b b' := by
  rw [graphQuotient_def, graphQuotient_def, graphKernel_def, graphKernel_def]
  exact (sq_grade Tile.refl ..).trans_eq ((sq_relabel hf.mix ..).trans (sq_pack ..))

theorem sq_graphQuotient (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (graphQuotient f a b) (graphQuotient f a' b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_box hf ..)

theorem sq_graphKernel (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (graphKernel f a b) (graphKernel f a' b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_box hf ..)

theorem sq_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    sq (forward f u a) (forward f u a') ≤ sq a a' := by
  rw [forward_def, forward_def]
  exact (sq_graphQuotient hf ..).trans_eq (by rw [sq_self, add_zero])

theorem sq_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    sq (back f l b) (back f l b') ≤ sq b b' := by
  rw [back_def, back_def]
  exact (sq_graphKernel hf ..).trans_eq (by rw [sq_self, zero_add])

/-- Comparator contraction. -/
theorem sq_compare (a a' b b' : LimitState B X) :
    sq (a ⊓ b) (a' ⊓ b') + sq (a ⊔ b) (a' ⊔ b') ≤ sq a a' + sq b b' := by
  simpa only [graphQuotient_id, graphKernel_id] using sq_box (f := fun _ => id) .id a a' b b'

theorem sq_inf (a a' b b' : LimitState B X) : sq (a ⊓ b) (a' ⊓ b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_compare ..)

theorem sq_sup (a a' b b' : LimitState B X) : sq (a ⊔ b) (a' ⊔ b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_compare ..)

theorem sq_inf_left (a a' b : LimitState B X) : sq (a ⊓ b) (a' ⊓ b) ≤ sq a a' := by
  simpa using sq_inf a a' b b

theorem sq_sup_left (a a' b : LimitState B X) : sq (a ⊔ b) (a' ⊔ b) ≤ sq a a' := by
  simpa using sq_sup a a' b b

theorem sq_clip (l u : ℝ) (a b : LimitState B X) :
    sq (clip l u a) (clip l u b) ≤ sq a b :=
  (sq_inf_left ..).trans (sq_sup_left ..)

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.InvariantSets
section

/-! Normality commutes with the PP-operation vocabulary. -/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open scoped Alphabet

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {x x' : LimitState B X} {y y' : LimitState B Y} {e : ∀ i, X i ≃ Y i}

theorem Normal.relabel (hx : Normal x x') (he : B.QuasiAdditiveEquiv e) :
    Normal (LimitState.relabel e x) (LimitState.relabel e x') := by
  refine hx.preserve _ (fun a b => (D_relabel he a b).le) (fun a b s _ => ?_)
  rw [fee, fee, D_relabel he, ← relabel_shift he, D_relabel he]

theorem normal_relabel (he : B.QuasiAdditiveEquiv e) :
    Normal (relabel e x) (relabel e x') ↔ Normal x x' :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm,
    fun h => h.relabel he⟩

theorem Here.relabel (hx : Here x x') (he : B.QuasiAdditiveEquiv e) :
    Here (LimitState.relabel e x) (LimitState.relabel e x') :=
  ⟨hx.band.relabel he, hx.normal.relabel he⟩

theorem here_relabel (he : B.QuasiAdditiveEquiv e) :
    Here (relabel e x) (relabel e x') ↔ Here x x' :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm,
    fun h => h.relabel he⟩

theorem here_pack : Here (pack x y) (pack x' y') ↔ Here x x' ∧ Here y y' :=
  ⟨fun h =>
    let ⟨hx, hy⟩ := band_pack.mp h.band
    let ⟨nx, ny⟩ := normal_pack.mp h.normal
    ⟨⟨hx, nx⟩, ⟨hy, ny⟩⟩,
   fun h => ⟨h.1.band.pack h.2.band, h.1.normal.pack h.2.normal⟩⟩

variable {f : ∀ i, X i → Y i}

theorem Normal.graphQuotient (hx : Normal x x') (hy : Normal y y') (hf : B.QuasiAdditive f) :
    Normal (LimitState.graphQuotient f x y) (LimitState.graphQuotient f x' y') := by
  rw [graphQuotient_def, graphQuotient_def]
  exact ((hx.pack hy).relabel hf.mix).gradeQuotient .refl

theorem Normal.graphKernel (hx : Normal x x') (hy : Normal y y') (hf : B.QuasiAdditive f) :
    Normal (LimitState.graphKernel f x y) (LimitState.graphKernel f x' y') := by
  rw [graphKernel_def, graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem Normal.sup₂ {z z' : LimitState B X} (hx : Normal x x') (hz : Normal z z') :
    Normal (x ⊔ z) (x' ⊔ z') := by
  rw [← graphKernel_id, ← graphKernel_id]
  exact hx.graphKernel hz .id

theorem Normal.inf₂ {z z' : LimitState B X} (hx : Normal x x') (hz : Normal z z') :
    Normal (x ⊓ z) (x' ⊓ z') := by
  rw [← graphQuotient_id, ← graphQuotient_id]
  exact hx.graphQuotient hz .id

theorem Normal.forward (hx : Normal x x') (hf : B.QuasiAdditive f) (s : ℝ) :
    Normal (LimitState.forward f s x) (LimitState.forward f s x') := by
  rw [forward_def, forward_def]
  exact hx.graphQuotient (.refl _) hf

theorem Normal.back (hy : Normal y y') (hf : B.QuasiAdditive f) (s : ℝ) :
    Normal (LimitState.back f s y) (LimitState.back f s y') := by
  rw [back_def, back_def]
  exact (Normal.refl _).graphKernel hy hf

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.SquareLimits
section

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

theorem sq_geo_two (x y u v : LimitState B X) (t : I) :
    sq (geo x y t) (geo u v t) ≤ (1 - (algebraMap ℝ (RealGerm B.U)) t) * sq x u + (algebraMap ℝ (RealGerm B.U)) t * sq y v := by
  rw [← (x.represents.geo y.represents t).sq_eq (u.represents.geo v.represents t), ← sq_rep x u, ← sq_rep y v,
    ← map_one (algebraMap ℝ (RealGerm B.U)), ← map_sub]
  simp only [StateFamily.sq, ← Scale.eval_const_mul, ← Scale.eval_add]
  refine B.eval_mono (Eventually.of_forall fun i =>
    (pow_le_pow_left₀ dist_nonneg (CAT.dist_chord_le ..) 2).trans ?_)
  have ht := unitInterval.nonneg t
  have ht' := unitInterval.one_minus_nonneg t
  linear_combination
    ((t:ℝ) * (1 - (t:ℝ))) *
      sq_nonneg (dist (x.rep i) (u.rep i) - dist (y.rep i) (v.rep i))

theorem sq_geo_add (x y u v : LimitState B X) (t : I) :
    sq (geo x y t) (geo u v t) ≤ sq x u + sq y v :=
  (sq_geo_two ..).trans (add_le_add
    (mul_le_of_le_one_left (sq_ge_zero ..) (sub_le_self _
      (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.nonneg t))))
    (mul_le_of_le_one_left (sq_ge_zero ..)
      (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone t.property.2)))

theorem sq_small (h : ∀ ε > (0:ℝ), sq x y ≤ (algebraMap ℝ (RealGerm B.U)) ε) : sq x y = 0 := by
  refine le_antisymm ?_ (sq_ge_zero ..)
  rw [← sq_rep, ← map_zero (algebraMap ℝ (RealGerm B.U)), ← trim_const]
  apply trim_gap
  intro ε hε
  rw [trim_const, map_zero, zero_add]
  exact h ε hε

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

variable {p q : LimitState B Y}

theorem sq_backwards (h : sq x y = 0) : sq y x = 0 := (sq_comm ..).trans h

theorem SqLim.of_sq_zero (h : sq x y = 0) : SqLim (fun _ => x) y :=
  fun ε hε => Eventually.of_forall fun _ =>
    h.trans_le (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone hε.le)

theorem SqLim.const (x : LimitState B X) : SqLim (fun _ => x) x :=
  .of_sq_zero (sq_self _)

variable {a b : ℕ → LimitState B X} {c : ℕ → LimitState B Y}

theorem SqLim.mono (h : SqLim a x) (h' : ∀ n, sq (c n) p ≤ sq (a n) x) :
    SqLim c p :=
  fun ε hε => (h ε hε).mono fun n => (h' n).trans

private theorem triangle {ε : ℝ}
    (h : sq x y ≤ (algebraMap ℝ (RealGerm B.U)) (ε / 4)) (k : sq y z ≤ (algebraMap ℝ (RealGerm B.U)) (ε / 4)) :
    sq x z ≤ (algebraMap ℝ (RealGerm B.U)) ε :=
  (sq_triangle x y z).trans ((mul_le_mul_of_nonneg_left (add_le_add h k) (by norm_num)).trans
    (by rw [← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_add, ← map_mul]; apply le_of_eq; congr 1; ring))

theorem SqLim.unique (h : SqLim a x) (k : SqLim a y) : sq x y = 0 := by
  refine sq_small fun ε hε => ?_
  obtain ⟨n, hn, kn⟩ := ((h (ε/4) (by positivity)).and (k (ε/4) (by positivity))).exists
  exact triangle ((sq_comm ..).trans_le hn) kn

theorem SqLim.of_close (h : SqLim a x)
    (hb : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, sq (a n) (b n) ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    SqLim b x :=
  fun ε hε => ((h _ (by positivity : (0:ℝ) < ε/4)).and (hb _ (by positivity : (0:ℝ) < ε/4))).mono
    fun _ hn => triangle ((sq_comm ..).trans_le hn.2) hn.1

theorem SqLim.trans (h : SqLim a x) (hxy : sq x y = 0) : SqLim a y := by
  intro ε hε
  filter_upwards [h (ε/4) (by positivity)] with n hn
  exact triangle hn (hxy.trans_le (by positivity))

theorem SqLim.congr (h : SqLim a x) (h' : ∀ n, sq (a n) (b n) = 0) :
    SqLim b x :=
  h.of_close fun ε hε => Eventually.of_forall fun n => (h' n).trans_le (by positivity)

theorem SqLim.two {d : ℕ → LimitState B Z} {r : LimitState B Z} (h : SqLim a x) (k : SqLim c p)
    (h' : ∀ n, sq (d n) r ≤ sq (a n) x + sq (c n) p) :
    SqLim d r := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  exact (h' n).trans ((add_le_add hn kn).trans (by rw [← map_add, add_halves]))

theorem SqLim.inf (h : SqLim a x) (k : SqLim b y) :
    SqLim (fun n => a n ⊓ b n) (x ⊓ y) :=
  h.two k fun _ => sq_inf ..

theorem SqLim.sup (h : SqLim a x) (k : SqLim b y) :
    SqLim (fun n => a n ⊔ b n) (x ⊔ y) :=
  h.two k fun _ => sq_sup ..

theorem SqLim.geo (h : SqLim a x) (k : SqLim b y) (t : I) :
    SqLim (fun n => LimitState.geo (a n) (b n) t) (LimitState.geo x y t) :=
  h.two k fun _ => sq_geo_add ..

theorem SqLim.pack (h : SqLim a x) (k : SqLim c p) :
    SqLim (fun n => LimitState.pack (a n) (c n)) (LimitState.pack x p) :=
  h.two k fun _ => (sq_pack ..).le

theorem SqLim.shift (h : SqLim a x) (s : ℝ) :
    SqLim (fun n => (a n).shift s) (x.shift s) :=
  h.mono fun _ => (sq_shift_shift ..).le

theorem SqLim.gradeQuotient (h : SqLim a x) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLim (fun n => LimitState.gradeQuotient e (a n)) (LimitState.gradeQuotient e x) :=
  h.mono fun _ => sq_gradeQuotient he _ _

theorem SqLim.gradeKernel (h : SqLim a x) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLim (fun n => LimitState.gradeKernel e (a n)) (LimitState.gradeKernel e x) :=
  h.mono fun _ => sq_gradeKernel he _ _

theorem SqLim.relabel (h : SqLim a x) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLim (fun n => LimitState.relabel e (a n)) (LimitState.relabel e x) :=
  h.mono fun _ => (sq_relabel he _ _).le

theorem SqLim.of_D (ha : ∀ n, Band 0 1 (a n)) (hx : Band 0 1 x)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, D (a n) x ≤ (algebraMap ℝ (RealGerm B.U)) ε ∧ D x (a n) ≤ (algebraMap ℝ (RealGerm B.U)) ε) :
    SqLim a x := by
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with n hn
  refine ((ha n).sq_le hx).trans ?_
  rw [sub_zero, map_one, one_mul]
  exact (add_le_add hn.1 hn.2).trans (by rw [← map_add, add_halves])

/-! ## Order -/

theorem SqLE.of_le (h : x ≤ y) : SqLE x y := by simp [SqLE, inf_eq_left.mpr h]

theorem SqLE.refl (x : LimitState B X) : SqLE x x := .of_le le_rfl

theorem SqLE.of_lim (h : SqLim a x) (k : SqLim b y) (hab : ∀ n, SqLE (a n) (b n)) :
    SqLE x y :=
  (h.congr hab).unique (h.inf k)

theorem SqLE.congr (h : SqLE x y) (hx : sq x u = 0) (hy : sq y v = 0) : SqLE u v :=
  .of_lim (.of_sq_zero hx) (.of_sq_zero hy) fun _ => h

theorem SqLE.of_eq (h : sq x y = 0) : SqLE x y :=
  (SqLE.refl x).congr (sq_self x) h

theorem SqLE.antisymm (h : SqLE x y) (k : SqLE y x) : sq x y = 0 := by
  exact sq_trans h (sq_backwards (by rw [inf_comm]; exact k))

theorem SqLE.sup_eq (h : SqLE x y) : sq (x ⊔ y) y = 0 :=
  le_antisymm
    (by simpa [show sq x (x ⊓ y) = 0 from h] using sq_sup_left x (x ⊓ y) y)
    (sq_ge_zero ..)

theorem SqLE.trans (h : SqLE x y) (k : SqLE y z) : SqLE x z :=
  (SqLE.of_le (show x ⊓ y ≤ y ⊔ z from inf_le_right.trans le_sup_left)).congr
    (sq_backwards h) k.sup_eq

theorem SqLE.map (h : SqLE x y) (f : LimitState B X → LimitState B Y) (hf : Monotone f)
    (hc : ∀ x y, sq (f x) (f y) ≤ sq x y) : SqLE (f x) (f y) :=
  (SqLE.of_le (hf (show x ⊓ y ≤ y from inf_le_right))).congr
    (sq_backwards (le_antisymm ((hc ..).trans (show sq x _ = 0 from h).le) (sq_ge_zero ..)))
    (sq_self ..)

theorem SqLE.map₂ (h : SqLE x y) (k : SqLE p q)
    (f : LimitState B X → LimitState B Y → LimitState B Z)
    (hf : ∀ {x y p q}, x ≤ y → p ≤ q → f x p ≤ f y q)
    (hc : ∀ x y p q, sq (f x p) (f y q) ≤ sq x y + sq p q) :
    SqLE (f x p) (f y q) :=
  (h.map (f · p) (fun _ _ h => hf h le_rfl)
    (fun a b => by simpa using hc a b p p)).trans <|
  k.map (f y) (fun _ _ h => hf le_rfl h) (fun a b => by simpa using hc y y a b)

theorem SqLE.inf (h : SqLE x y) (k : SqLE u v) : SqLE (x ⊓ u) (y ⊓ v) :=
  h.map₂ k _ inf_le_inf sq_inf

theorem SqLE.sup (h : SqLE x y) (k : SqLE u v) : SqLE (x ⊔ u) (y ⊔ v) :=
  h.map₂ k _ sup_le_sup sq_sup

theorem SqLE.le_inf (h : SqLE x y) (k : SqLE x z) : SqLE x (y ⊓ z) := by simpa using h.inf k

theorem SqLE.sup_le (h : SqLE x z) (k : SqLE y z) : SqLE (x ⊔ y) z := by simpa using h.sup k

theorem SqLE.pack (h : SqLE x y) (k : SqLE p q) :
    SqLE (LimitState.pack x p) (LimitState.pack y q) :=
  h.map₂ k _ pack_mono (fun _ _ _ _ => (sq_pack ..).le)

theorem SqLE.geo (h : SqLE x y) (k : SqLE u v) (t : I) :
    SqLE (LimitState.geo x u t) (LimitState.geo y v t) :=
  h.map₂ k (LimitState.geo · · t) (fun hy hv => geo_mono hy hv t) (fun _ _ _ _ => sq_geo_add ..)

theorem SqLE.shift (h : SqLE x y) (s : ℝ) : SqLE (x.shift s) (y.shift s) :=
  h.map (·.shift s) (fun _ _ he => shift_mono_left he _) (fun _ _ => (sq_shift_shift ..).le)

theorem SqLE.gradeQuotient (h : SqLE x y) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLE (LimitState.gradeQuotient e x) (LimitState.gradeQuotient e y) :=
  h.map _ (fun _ _ => gradeQuotient_mono he) (sq_gradeQuotient he)

theorem SqLE.gradeKernel (h : SqLE x y) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLE (LimitState.gradeKernel e x) (LimitState.gradeKernel e y) :=
  h.map _ (fun _ _ => gradeKernel_mono he) (sq_gradeKernel he)

theorem SqLE.relabel (h : SqLE x y) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLE (LimitState.relabel e x) (LimitState.relabel e y) :=
  h.map _ (fun _ _ => relabel_mono he) fun _ _ => (sq_relabel he _ _).le

theorem sqLE_pack : SqLE (pack x p) (pack y q) ↔ SqLE x y ∧ SqLE p q :=
  ⟨fun h => ⟨by simpa using h.gradeQuotient .refl, by simpa using h.gradeKernel .refl⟩,
    fun h => h.1.pack h.2⟩

theorem sqLE_relabel {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLE (relabel e x) (relabel e y) ↔ SqLE x y :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm, fun h => h.relabel he⟩

theorem sqLim_pack : SqLim (fun n => pack (a n) (c n)) (pack x p) ↔ SqLim a x ∧ SqLim c p :=
  ⟨fun h => ⟨by simpa using h.gradeQuotient .refl, by simpa using h.gradeKernel .refl⟩,
    fun h => h.1.pack h.2⟩

theorem sqLim_relabel {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLim (fun n => relabel e (a n)) (relabel e x) ↔ SqLim a x :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm, fun h => h.relabel he⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalRegister
section

/-! Normality and square limit lemmas on digital registers. -/

section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register
open scoped Alphabet

variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts]
variable {α β : Type} [Finite α] [Finite β]
variable {n m : ι → ℕ}
variable {x x' : Register B n α} {y y' : Register B n β}

variable {a : ℕ → Register B n α} {b : ℕ → Register B n β}

namespace Register

theorem normal_pair : Normal (pair x y) (pair x' y') ↔ Normal x x' ∧ Normal y y' := by
  rw [pair, pair, normal_relabel (.addEquiv _), normal_pack]

theorem normal_conj : Normal (conj x) (conj x') ↔ Normal x x' := normal_relabel (.addEquiv _)

theorem normal_reindex (e : α ≃ β) : Normal (reindex e x) (reindex e x') ↔ Normal x x' :=
  normal_relabel (.addEquiv _)

theorem here_pair : Here (pair x y) (pair x' y') ↔ Here x x' ∧ Here y y' := by
  rw [pair, pair, here_relabel (.addEquiv _), here_pack]

theorem sqLim_pair :
    SqLim (fun j => pair (a j) (b j)) (pair x y) ↔ SqLim a x ∧ SqLim b y := by
  unfold pair
  rw [sqLim_relabel (.addEquiv _), sqLim_pack]

theorem sqLE_pair :
    SqLE (pair x y) (pair x' y') ↔ SqLE x x' ∧ SqLE y y' := by
  rw [pair, pair, sqLE_relabel (.addEquiv _), sqLE_pack]

end Register

namespace Growth.LimitState

theorem Normal.pair (h : Normal x x') (h' : Normal y y') :
    Normal (Register.pair x y) (Register.pair x' y') := normal_pair.mpr ⟨h,h'⟩

theorem Here.pair (h : Here x x') (h' : Here y y') :
    Here (Register.pair x y) (Register.pair x' y') := here_pair.mpr ⟨h,h'⟩

theorem Normal.lowBits (h : Normal x x') (e : m ≤ n) :
    Normal (Register.lowBits m x) (Register.lowBits m x') := by
  rw [lowBits_grade e, lowBits_grade e]
  exact h.gradeQuotient (tile_bitsChart _)

theorem Normal.highBits (h : Normal x x') (e : m ≤ n) :
    Normal (Register.highBits m x) (Register.highBits m x') := by
  rw [highBits_grade e, highBits_grade e]
  exact h.gradeKernel (tile_bitsChart _)

theorem SqLim.pair (h : SqLim a x) (h' : SqLim b y) :
    SqLim (fun j => Register.pair (a j) (b j)) (Register.pair x y) := sqLim_pair.mpr ⟨h,h'⟩

theorem SqLE.pair (h : SqLE x x') (h' : SqLE y y') :
    SqLE (Register.pair x y) (Register.pair x' y') := sqLE_pair.mpr ⟨h,h'⟩

end Growth.LimitState

end OAI.NumberTheory.Transcendence.Schanuel

end
end
