import Conjectures.Goldbach.OaiDec12B19Schanuel.Part022Barrier
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part082Distance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part106Invariance

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Phases
section

/-!
# Phase invariance of the orbit average

Unitary diagonalization reduces the phase action on copies of a graded string to a rotation of
the averaging circle on each copy.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix
open scoped Kronecker

variable {d : ℕ}

section Phase

variable {α : Type} [Fintype α] [DecidableEq α]

open scoped Matrix.Norms.Operator in
theorem exp_rowBlockDiagonal {β : Type} [Fintype β] [DecidableEq β] (F : α → (Matrix β β ℂ)) :
    NormedSpace.exp (rowBlockDiagonal F) =
      rowBlockDiagonal (fun i => NormedSpace.exp (F i)) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm β α)
  exact (NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional _).symm.trans
    (congrArg e ((Matrix.exp_blockDiagonal F).trans
      (congrArg _ (funext (Pi.coe_exp F)))))

private theorem exp_string (u : α → ℂ) (z : ℂ) :
    NormedSpace.exp (z • (diagonal u ⊗ₖ stem d)) =
      rowBlockDiagonal (fun i => vine d (z * u i)) := by
  simp only [vine_exp]
  rw [← exp_rowBlockDiagonal]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.smul_apply, kroneckerMap_apply, diagonal_apply, rowBlockDiagonal_apply]
  split <;> simp [mul_assoc]

end Phase

variable (m : Microstates) [StateSpace.Facts] [Ready] [GLAction]

omit [Ready] [GLAction] in
theorem OrbitDisk.prod {α β : Type} [Finite α] [Finite β]
    {f : Circle → α → m.Pad β} {y : α → m.Pad β}
    (h : ∀ i, OrbitDisk (fun v => f v i) (y i)) :
    OrbitDisk (fun v => m.tensorRows (f v)) (m.tensorRows y) := by
  refine ⟨m.continuous_tensorRows (fun i => (h i).continuous), ?_⟩
  conv_rhs => rw [← funext (fun i => (h i).eqn)]
  exact (m.tensorRows_wCenter _ _ (fun _ => rfl)).symm

omit [StateSpace.Facts] [Ready] [GLAction] in
theorem vine_inv (d : ℕ) (z : ℂ) : InversePair (vine d z) (vine d z)⁻¹ :=
  .of_isUnit (vine_isUnit ..)

section

/-- String orbit action. -/
def reel (d : ℕ) : IsometricOrbit (m.Pad (Fin d)) where
  act z := m.gl (vine d z)
  cont _ := continuous_iff_continuousAt.mpr fun _ =>
    m.tendsto_gl (vine_inv ..) ((vine_continuous d).tendsto _) tendsto_const_nhds
  iso _ := m.isometry_gl (vine_inv ..)
  walk _ := m.wMap_gl (vine_inv ..)
  rule z w x := by rw [vine_add, m.gl_mul (vine_inv ..) (vine_inv ..)]
  base x := by rw [vine_zero, m.gl_one]

variable {m}

/-- Parallel kinetics on α copies of the string. -/
def parallel (α : Type) [Finite α] (x : m.Pad (Fin d)) (δ : ℝ) (n : ℕ) :=
  m.tensorRows (fun _ : α => (reel m d).frame x δ n)

end

variable {m} {x : m.Pad (Fin d)} {α : Type} [Fintype α]

theorem frame_maxwell (hx : Maxwell x) (δ : ℝ) (n : ℕ) :
    Maxwell ((reel m d).frame x δ n) := by
  induction n with
  | zero => rw [IsometricOrbit.frame]; exact hx
  | succ n ih =>
    rw [IsometricOrbit.frame]
    exact Maxwell.wCenter fun _ => ih.gl (vine_inv ..)

theorem parallel_near {δ η r : ℝ} {n : ℕ}
    (h : (reel m d).Almost x r η) (hr : 0 < r) (hn : n * δ^2 ≤ r^2 / 16) :
    dist (parallel α x δ n) (m.tensorRows (fun _ => x)) ≤
      √(Fintype.card α) * (3*η) := by
  have e := congrArg Real.sqrt (m.dist_sq_power ((reel m d).frame x δ n) x α)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq dist_nonneg] at e
  exact e.le.trans (mul_le_mul_of_nonneg_left (h.slow hr hn) (by positivity))

variable [DecidableEq α]

private theorem diagonal_step (u : α → Circle) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => m.gl (NormedSpace.exp (((δ : ℂ)*v) •
        (diagonal (fun i => (u i : ℂ)) ⊗ₖ stem d))) (parallel α x δ n))
      (parallel α x δ (n+1)) := by
  apply (OrbitDisk.prod m (fun i => ((reel m d).update x δ n).rotate (u i))).congr
  intro v
  rw [exp_string, parallel, m.gl_tensorRows (fun _ => vine_inv ..)]
  simp only [mul_assoc, Circle.coe_mul]
  rfl

theorem parallel_step (hx : Maxwell x) {S : (Matrix α α ℂ)} (hs : Phase S) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => m.gl (NormedSpace.exp (((δ : ℂ)*v) • (S ⊗ₖ stem d))) (parallel α x δ n))
      (parallel α x δ (n+1)) := by
  obtain ⟨P,u,hS⟩ := hs
  have hP : InversePair P.val P.valᴴ := ⟨P.property.2,P.property.1⟩
  let J := P.val ⊗ₖ (1 : (Matrix (Fin d) (Fin d) ℂ))
  have hJ : InversePair J _ := hP.kronecker .one
  have fixed (k : ℕ) : m.gl J (parallel α x δ k) = parallel α x δ k :=
    (frame_maxwell hx δ k).fixed hP
  have h := (diagonal_step (x := x) u δ n).map (m.wMap_gl hJ)
  rw [fixed] at h
  apply h.congr
  intro v
  conv_rhs => rw [← fixed n]
  rw [← m.gl_mul hJ (.of_isUnit (Matrix.isUnit_exp _)),
    ← m.gl_mul (.of_isUnit (Matrix.isUnit_exp _)) hJ, through_exp]
  unfold J
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one, one_mul, hS, mul_assoc, P.property.1, mul_one]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Estimate
section

/-!
# Interpolation along a horizontal disk

A simultaneous walk in the parameter disk and the space of frames bounds the matching penalty at
a point where the frame equals the identity.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix Metric MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius

/-- A W-submean penalty on a pair of points. -/
structure Penalty {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [WSpace X] [WSpace Y] (P : X → Y → ℝ) : Prop where
  nonneg (x y) : 0 ≤ P x y
  lip (x y x' y') : P x y ≤ P x' y' + dist x x' + dist y y'
  continuous : Continuous (Function.uncurry P)
  submean {x y f g} : OrbitDisk f x → OrbitDisk g y →
    P x y ≤ ∫ z, P (f z) (g z) ∂circleMeasure

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

def Close (H : (Matrix α α ℂ)) : Prop := ‖H - 1‖ ≤ 1/2

theorem compact_close : IsCompact {H : (Matrix α α ℂ) | Close H} := by
  simpa only [closedBall, dist_eq_norm, Close] using!
    isCompact_closedBall (1 : (Matrix α α ℂ)) (1/2)

theorem Close.one : Close (1 : (Matrix α α ℂ)) := by simp [Close]

theorem Close.inv {H : (Matrix α α ℂ)} (h : Close H) : InversePair H H⁻¹ :=
  .of_isUnit (halfUnit h)

theorem Linked.close {p : α → Fin d} {U H} (l : Linked p U H) (h : Close U) :
    Close H := l.smaller.trans h

variable [StateSpace.Facts] [Ready] [GLAction] {m : Microstates}

private theorem edge {Y : ℂ → m.Pad α} {g : ℂ → (Matrix α α ℂ)}
    {v : m.Pad α}
    (cg : ContinuousOn g (closedBall (0 : ℂ) 1)) (cy : ContinuousOn Y (closedBall (0 : ℂ) 1))
    (matchUp : ∀ z : Circle, Y z = m.gl (g z) v) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ (closedBall (0 : ℂ) 1), ∀ H, Close H → 1 - s ≤ ‖z‖ →
      ‖H - g z‖ ≤ s → dist (Y z) (m.gl H v) ≤ 1 := by
  let S := (closedBall (0 : ℂ) 1) ×ˢ {H : (Matrix α α ℂ) | Close H}
  let ok (p : ℂ × (Matrix α α ℂ)) := max (1 - ‖p.1‖) ‖p.2 - g p.1‖
  let err (p : ℂ × (Matrix α α ℂ)) := dist (Y p.1) (m.gl p.2 v)
  have k : IsCompact S := (isCompact_closedBall ..).prod compact_close
  have cok : ContinuousOn ok S :=
    (continuousOn_const.sub continuousOn_fst.norm).sup
      (continuousOn_snd.sub (cg.comp (show ContinuousOn Prod.fst S from continuousOn_fst) (fun _ h => h.1))).norm
  have ce : ContinuousOn err S := fun p hp =>
    ((cy.comp (show ContinuousOn Prod.fst S from continuousOn_fst) (fun _ h => h.1)) p hp).dist
      (m.tendsto_gl (Close.inv hp.2) (continuousOn_snd p hp) tendsto_const_nhds)
  have pos (p) (hp : p ∈ S) : 0 < max (ok p) (1 - err p) := by
    rcases lt_or_ge 0 (ok p) with h | h
    · exact lt_max_of_lt_left h
    obtain ⟨he,hg⟩ := max_le_iff.mp h
    have h1 : ‖p.1‖ = 1 := le_antisymm (by simpa using hp.1) (by linarith)
    have hy : Y p.1 = m.gl (g p.1) v := matchUp ⟨_,mem_sphere_zero_iff_norm.mpr h1⟩
    unfold err
    rw [hy, sub_eq_zero.mp (norm_le_zero_iff.mp hg), dist_self]
    exact lt_max_of_lt_right (by norm_num)
  obtain ⟨s,hs,h⟩ := k.exists_forall_le'
    (cok.sup (continuousOn_const.sub ce)) pos
  refine ⟨s/2,half_pos hs, fun z hz H hH a b => ?_⟩
  have lt : ok (z,H) < s :=
    lt_of_le_of_lt (max_le (by linarith) b) (half_lt_self hs)
  have he := (le_max_iff.mp (h (z,H) ⟨hz,hH⟩)).resolve_left lt.not_ge
  change s ≤ 1 - dist (Y z) (m.gl H v) at he
  linarith

omit [StateSpace.Facts] [Ready] [GLAction] in
open scoped Matrix.Norms.Operator in
theorem Route.continuousOn {p : α → Fin d} {ε g} (hg : Route p ε g) : ContinuousOn g (closedBall (0 : ℂ) 1) :=
  hg.horiz.hol.continuousOn

/-- Quantitative interpolation test.
`B`: marker radius of the orbit of v.
`ρ`: penalty error on linked frames.
`η`: string interpolation error.
All at tive pad scale. -/
theorem fare (p : α → Fin d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {m : Microstates} {x : m.Pad (Fin d)} {v : m.Pad α}
        {P : m.Pad (α × Fin d) → m.Pad α → ℝ}
        {ε η ρ B : ℝ} {g : ℂ → (Matrix α α ℂ)} {Y : ℂ → m.Pad α},
      Maxwell x →
      (reel m d).Almost x (4*√ε) η →
      Penalty P →
      (∀ H, Close H → dist (m.gl H v) v ≤ B) →
      (∀ U H, Close U → Linked p U H →
        P (m.gl U (m.tensorRows (fun _ => x))) (m.gl H v) ≤ ρ) →
      Route p ε g →
      WHolo Y (closedBall (0 : ℂ) 1) →
      (∀ z : Circle, Y z = m.gl (g z) v) →
      ∀ z ∈ (closedBall (0 : ℂ) 1), g z = 1 →
        P (m.tensorRows (fun _ => x)) (Y z) ≤
          ρ + (6 * √(Fintype.card α)) * η + 1 + K * (ε * B) := by
  obtain ⟨K,hK,h⟩ := barrier p
  refine ⟨2*K, by positivity, ?_⟩
  intro m x v P ε η ρ B g Y hx almost hP marker link route hol rim z hz one
  obtain ⟨s,hs,bdry⟩ := edge route.continuousOn hol.continuousOn rim
  obtain ⟨N,δ,_,budget,run⟩ := h route hs
  have he := route.pos
  have hB := dist_nonneg.trans (marker _ Close.one)
  have near (n : ℕ) (hn : n ≤ N) :
      dist (parallel α x δ n) (m.tensorRows (fun _ => x)) ≤
        √(Fintype.card α) * (3*η) := by
    apply parallel_near almost (by positivity)
    rw [mul_pow, Real.sq_sqrt he.le]
    exact le_trans (by gcongr : _ ≤ (N:ℝ) * δ^2) (by linarith)
  let e (n : ℕ) (z : ℂ) (U : (Matrix (α × Fin d) (α × Fin d) ℂ)) :=
    P (m.gl U (parallel α x δ n)) (Y z)
  have crude (n : ℕ) (hn : n ≤ N) {z U H} (safe : Safe p z U H) :
      e n z U ≤ ρ + √(Fintype.card α) * (3*η) + dist (Y z) (m.gl H v) := by
    refine (hP.lip _ _ _ _).trans
      (add_le_add (add_le_add (link U H safe.half safe.link) ?_) le_rfl)
    rw [m.dist_gl (Close.inv safe.half)]
    exact near n hn
  have toll : Toll p g s (2*B) (ρ + √(Fintype.card α) * (3*η) + 1) N δ e := by
    constructor
    · intro n z U H hn safe
      have yz : dist (Y z) v ≤ B := by
        apply (hol.psh_dist (.const v _)).le_const_closedBall one_pos _ z safe.param
        intro z hz
        exact (congrArg (dist · v) (rim ⟨z,hz⟩)).le.trans
          (marker _ ((route.near _ (sphere_subset_closedBall hz)).trans route.lim))
      refine (crude n hn safe).trans ?_
      linarith only [yz, marker H (safe.link.close safe.half),
        dist_triangle (Y z) v (m.gl H v), dist_comm v (m.gl H v)]
    · intro n z U H hn safe h1 h2
      exact (crude n hn safe).trans
        (add_le_add le_rfl (bdry _ safe.param _ (safe.link.close safe.half) h1 h2))
    · intro z U H safe q map S phase n
      have iu := Close.inv safe.half
      have Xstep := (parallel_step hx phase δ n).map (m.wMap_gl iu)
      simp only [← m.gl_mul iu (.of_isUnit (Matrix.isUnit_exp _))] at Xstep
      have Ystep := OrbitDisk.affine hol map
      exact ⟨loop_integrable
          (hP.continuous.comp (Xstep.continuous.prodMk Ystep.continuous)),
        hP.submean Xstep Ystep⟩
  have fin := run (by positivity) toll z hz one
  unfold e at fin
  rw [m.gl_one] at fin
  refine (hP.lip _ _ (parallel α x δ N) (Y z)).trans ?_
  rw [dist_self, dist_comm]
  linarith only [fin, near N le_rfl]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Penalty
section

/-!
# A matching penalty

Take the infimum of φ(w) + d(x,a(w)) + d(y,b(w)) over witnesses w. Continuous selection of
approximate witnesses on loops transfers the submean inequality to this infimum.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open CAT MeasureTheory
open scoped unitInterval

structure Hull (W : Type*) [TopologicalSpace W] where
  mix : W → W → I → W
  zero : ∀ a b, mix a b 0 = a
  one : ∀ a b, mix a b 1 = b
  cont : Continuous (fun p : W × W × I => mix p.1 p.2.1 p.2.2)
  center : C(Circle, W) → W

namespace Hull

variable {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]
variable {X Y : Type*} [MetricSpace X] [Space X] [WSpace X]
    [MetricSpace Y] [Space Y] [WSpace Y]
variable (H : Hull W) (G : Hull V)

structure Plot (a : W → X) : Prop where
  continuous : Continuous a
  map (p q t) : a (H.mix p q t) = chord (a p) (a q) t
  halo (u : C(Circle, W)) : OrbitDisk (fun z => a (u z)) (a (H.center u))

structure Meter (φ : W → ℝ) : Prop where
  nonneg (p) : 0 ≤ φ p
  continuous : Continuous φ
  convex (p q t) : φ (H.mix p q t) ≤ (1 - t : ℝ) * φ p + t * φ q
  submean (u : C(Circle, W)) :
    φ (H.center u) ≤ ∫ z, φ (u z) ∂circleMeasure

def prod : Hull (W × V) where
  mix p q t := (H.mix p.1 q.1 t,G.mix p.2 q.2 t)
  zero _ _ := Prod.ext (H.zero ..) (G.zero ..)
  one _ _ := Prod.ext (H.one ..) (G.one ..)
  cont :=
    (H.cont.comp (continuous_fst.fst.prodMk
      (continuous_snd.fst.fst.prodMk continuous_snd.snd))).prodMk
    (G.cont.comp (continuous_fst.snd.prodMk
      (continuous_snd.fst.snd.prodMk continuous_snd.snd)))
  center u := (H.center ⟨_, u.continuous.fst⟩, G.center ⟨_, u.continuous.snd⟩)

theorem Plot.fst {H : Hull W} {a} (ha : H.Plot (X := X) a) :
    (H.prod G).Plot (fun p => a p.1) :=
  ⟨ha.continuous.comp continuous_fst,
    fun _ _ _ => ha.map .., fun u => ha.halo ⟨_, u.continuous.fst⟩⟩

theorem Plot.snd {G : Hull V} {a} (ha : G.Plot (X := X) a) :
    (H.prod G).Plot (fun p => a p.2) :=
  ⟨ha.continuous.comp continuous_snd,
    fun _ _ _ => ha.map .., fun u => ha.halo ⟨_, u.continuous.snd⟩⟩

theorem plot_const (x : X) : H.Plot (fun _ => x) :=
  ⟨continuous_const, fun _ _ _ => (chord_same ..).symm,
    fun _ => ⟨continuous_const,wCenter_const _⟩⟩

variable {H} {a : W → X} {b : W → Y} {φ ψ : W → ℝ}

theorem Plot.comp (ha : H.Plot a) {f : X → Y} (hi : Isometry f) (hw : WMap f) :
    H.Plot (fun w => f (a w)) :=
  ⟨hw.continuous.comp ha.continuous, fun _ _ _ => by rw [ha.map, hi.map_chord],
   fun u => (ha.halo u).map hw⟩

theorem Meter.add (hp : H.Meter φ) (hq : H.Meter ψ) :
    H.Meter (fun w => φ w + ψ w) where
  nonneg w := add_nonneg (hp.nonneg w) (hq.nonneg w)
  continuous := hp.continuous.add hq.continuous
  convex p q t := by linarith [hp.convex p q t,hq.convex p q t]
  submean u := by
    rw [integral_add]
    · exact add_le_add (hp.submean u) (hq.submean u)
    · exact loop_integrable (hp.continuous.comp u.continuous)
    · exact loop_integrable (hq.continuous.comp u.continuous)

theorem Meter.smul (hp : H.Meter φ) {r : ℝ} (hr : 0 ≤ r) :
    H.Meter (fun w => r * φ w) where
  nonneg w := mul_nonneg hr (hp.nonneg w)
  continuous := hp.continuous.const_mul _
  convex p q t := by linear_combination r * hp.convex p q t
  submean u := by rw [integral_const_mul]; gcongr; exact hp.submean u

section
variable (φ a b)

/-- Matching price. Data: witness charge, witness images. -/
def price (x : X) (y : Y) : ℝ :=
  ⨅ w, φ w + dist x (a w) + dist y (b w)

end

variable (hp : H.Meter φ)

include hp in
omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
theorem Meter.price_le (w : W) (x : X) (y : Y) :
    price a b φ x y ≤ φ w + dist x (a w) + dist y (b w) := by
  apply ciInf_le _ w
  use 0
  rintro _ ⟨p,rfl⟩
  have := hp.nonneg p
  positivity

variable [Nonempty W]

omit [TopologicalSpace W] [Space X] [WSpace X] [Space Y] [WSpace Y] in
theorem price_approx (a : W → X) (b : W → Y) (φ : W → ℝ) (x : X) (y : Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w, φ w + dist x (a w) + dist y (b w) < price a b φ x y + ε :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right (price a b φ x y) he)

include hp

omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
private theorem Meter.lip (x : X) (y : Y) (x' : X) (y' : Y) :
    price a b φ x y ≤ price a b φ x' y' + dist x x' + dist y y' := by
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  refine le_ciInf (fun w => ?_)
  linarith [hp.price_le (a:=a) (b:=b) w x y, dist_triangle x x' (a w), dist_triangle y y' (b w)]

omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
private theorem Meter.pc : Continuous (Function.uncurry (price a b φ)) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,y⟩ ⟨x',y'⟩
  simp only [Function.uncurry_apply_pair, Real.dist_eq, NNReal.coe_ofNat, Prod.dist_eq]
  rw [abs_le]
  constructor <;>
    linarith [hp.lip (a:=a) (b:=b) x y x' y', hp.lip (a:=a) (b:=b) x' y' x y,
      dist_comm x x', dist_comm y y', le_max_left (dist x x') (dist y y'),
      le_max_right (dist x x') (dist y y')]

private theorem Meter.select (ha : H.Plot a) (hb : H.Plot b)
    {f : Circle → X} {g : Circle → Y}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ u : C(Circle, W), ∀ z,
      φ (u z) + dist (f z) (a (u z)) + dist (g z) (b (u z)) ≤ price a b φ (f z) (g z) + ε := by
  let S (z : Circle) (w : W) :=
    φ w + dist (f z) (a w) + dist (g z) (b w) ≤ price a b φ (f z) (g z) + ε
  obtain ⟨u,cu,h⟩ : ∃ u : Circle → W, Continuous u ∧ ∀ z, S z (u z) := by
    apply Growth.mix_select H.mix H.zero H.one H.cont
    · intro z p q sp sq t
      unfold S at *
      rw [ha.map,hb.map]
      have d1 := dist_chord_le (f z) (f z) (a p) (a q) t
      have d2 := dist_chord_le (g z) (g z) (b p) (b q) t
      rw [chord_same] at d1 d2
      have ht : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.property.2
      have ht0 := unitInterval.nonneg t
      linear_combination d1 + d2 + hp.convex p q t + (1 - (t:ℝ))*sp + (t:ℝ)*sq
    · intro z
      obtain ⟨w,hw⟩ := price_approx a b φ (f z) (g z) he
      refine ⟨fun _ => w,continuous_const,?_⟩
      have o : IsOpen {t | φ w + dist (f t) (a w) + dist (g t) (b w) <
          price a b φ (f t) (g t) + ε} :=
        isOpen_lt (by fun_prop) ((hp.pc.comp (hf.prodMk hg)).add continuous_const)
      filter_upwards [o.mem_nhds hw] with t ht
      exact le_of_lt ht
  exact ⟨⟨u,cu⟩,h⟩

theorem Meter.penalty (ha : H.Plot a) (hb : H.Plot b) : Penalty (price a b φ) where
  nonneg x y := le_ciInf (fun w => by have := hp.nonneg w; positivity)
  lip := hp.lip
  continuous := hp.pc
  submean {x y f g} hf hg := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨u,hu⟩ := hp.select ha hb hf.continuous hg.continuous he
    refine (hp.price_le (H.center u) x y).trans ?_
    refine le_trans (add_le_add
      (add_le_add (hp.submean u) (hf.dist_le (ha.halo u))) (hg.dist_le (hb.halo u))) ?_
    have i := loop_integrable (hp.continuous.comp u.continuous)
    have ia := loop_integrable (hf.continuous.dist (ha.halo u).continuous)
    have ib := loop_integrable (hg.continuous.dist (hb.halo u).continuous)
    have ip : Integrable (fun z => price a b φ (f z) (g z)) circleMeasure :=
      loop_integrable (hp.pc.comp (hf.continuous.prodMk hg.continuous))
    have h := integral_mono ((i.add ia).add ib) (ip.add (integrable_const ε)) hu
    rw [integral_add' (i.add ia) ib, integral_add' i ia, integral_add' ip,
      integral_const, probReal_univ, one_smul] at h
    · exact h
    · exact integrable_const _

end Hull

theorem Penalty.comp {X Y X' Y' : Type*} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]
    [MetricSpace X'] [MetricSpace Y'] [WSpace X'] [WSpace Y']
    {P : X → Y → ℝ} (h : Penalty P)
    {a : X' → X} {b : Y' → Y}
    (ha : WMap a) (hb : WMap b) (ia : Isometry a) (ib : Isometry b) :
    Penalty (fun x y => P (a x) (b y)) where
  nonneg _ _ := h.nonneg ..
  lip _ _ _ _ := (h.lip ..).trans (by rw [ia.dist_eq, ib.dist_eq])
  continuous := h.continuous.comp
    ((ha.continuous.comp continuous_fst).prodMk (hb.continuous.comp continuous_snd))
  submean hu hv := h.submean (hu.map ha) (hv.map hb)

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Lifting
section

/-!
# Lifting interpolation to horizontal disks

The submean inequality for a matching penalty transfers approximate interpolation from Veronese
disks to horizontal disks shrinking to the identity.
-/

section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix Metric Growth Filter Topology

variable {ι : Type} {M : DigitScale ι} {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]

section
open scoped Matrix.Norms.Operator

variable {deg : α → ℤ}

private theorem horizontal_cancel (B V A : Matrix α α ℂ) (hB : B⁻¹ * B = 1) :
    (B * V)⁻¹ * (B * A) = V⁻¹ * A := by
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc V⁻¹, hB, Matrix.mul_one]

theorem Horizontal.left {g : ℂ → (Matrix α α ℂ)} (hg : Horizontal deg g)
    {B : (Matrix α α ℂ)} (hB : IsUnit B) :
    Horizontal deg (fun z => B * g z) where
  hol := analyticOnNhd_const.mul hg.hol
  step z hz := by
    have einv : B⁻¹ * B = 1 := (InversePair.of_isUnit hB).left
    erw [deriv_const_mul B ((hg.hol z hz).differentiableAt)]
    erw [horizontal_cancel B (g z) (deriv g z) einv]
    exact hg.step z hz

theorem Horizontal.continuousOn {g : ℂ → (Matrix α α ℂ)} (hg : Horizontal deg g) :
    ContinuousOn g (closedBall (0 : ℂ) 1) :=
  hg.hol.continuousOn

end

open scoped Matrix.Norms.Frobenius

abbrev weight (p : α → Fin d) (i : α) : ℤ := (p i).val

variable {p : α → Fin d} {g : ι → ℂ → (Matrix α α ℂ)}

theorem ShrinkingDisk.route (hg : ShrinkingDisk M.U (weight p) g) (B : ι → (Matrix α α ℂ))
    (hB : Tendsto B M.U (𝓝 1)) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε M.U (𝓝 0) ∧
      ∀ᶠ i in M.U, Route p (ε i) (fun z => B i * g i z) := by
  have : Nonempty (Metric.closedBall (0 : ℂ) 1) := ⟨0,by simp⟩
  have unit := hB.eventually (Units.isOpen.mem_nhds isUnit_one)
  let f i z := ‖B i * g i z - 1‖
  have hm : ∀ᶠ i in M.U, ∃ w : (Metric.closedBall (0 : ℂ) 1), IsMaxOn (f i) (Metric.closedBall (0 : ℂ) 1) w := by
    filter_upwards [hg.horiz] with i hi
    obtain ⟨w,hw,h⟩ := (isCompact_closedBall ..).exists_isMaxOn
      ⟨0,by simp⟩ (f:=f i)
      (((continuousOn_const.mul hi.continuousOn).sub continuousOn_const).norm)
    exact ⟨⟨w,hw⟩,h⟩
  let w i : (Metric.closedBall (0 : ℂ) 1) := Classical.epsilon fun z : (Metric.closedBall (0 : ℂ) 1) => IsMaxOn (f i) (Metric.closedBall (0 : ℂ) 1) z
  let ε i := f i (w i) + M.weight i
  have pos (i) : 0 < ε i := add_pos_of_nonneg_of_pos (norm_nonneg _) (M.weight_pos _)

  have small : Tendsto ε M.U (𝓝 0) := by
    simpa using! (((hB.mul (hg.tendsto w)).sub
      (tendsto_const_nhds (x:=(1 : (Matrix α α ℂ))))).norm.add M.weight_tendsto)
  refine ⟨ε,pos,small,?_⟩
  filter_upwards [hg.horiz,unit,hm, small.eventually (ge_mem_nhds (show 0 < (1:ℝ)/2 by norm_num))]
    with i hi hu max le
  have peak : IsMaxOn (f i) (Metric.closedBall (0 : ℂ) 1) (w i) := Classical.epsilon_spec max
  exact ⟨pos i, le, fun _ hz => le_add_of_le_of_nonneg (peak hz) (M.weight_pos i).le, hi.left hu⟩

/-- Frame sequences act pointwise on pad states. -/
def act [StateSpace.Facts] [Ready] (H : ι → (Matrix α α ℂ))
    (v : M.Micro α) : M.Micro α :=
  fun i => (M.microstates i).gl (H i) (v i)

/-- One string becomes many parallel copies. -/
def copies [StateSpace.Facts] (α : Type) [Finite α] {β : Type} [Finite β]
    (x : M.Micro β) : M.Micro (α × β) :=
  fun i => (M.microstates i).tensorRows (fun _ => x i)

variable [StateSpace.Facts] [Ready]

/-- Input about the string. -/
structure Seeds [GLAction] (x : M.Micro (Fin d)) : Prop where
  maxwell (i) : Maxwell (x i)
  nearly (r : ι → ℝ) (pos : ∀ i, 0 < r i) (small : Tendsto r M.U (𝓝 0)) :
    ∃ η : ι → ℝ, M.Negligible η ∧
      ∀ᶠ i in M.U, (reel (M.microstates i) d).Almost (x i) (r i) (η i)

/-- Orbit boundedness, tested by decaying factors. -/
def Marked (v : M.Micro α) : Prop :=
  ∀ H : ι → (Matrix α α ℂ), (∀ i, Close (H i)) →
    ∀ ε : ι → ℝ, Tendsto ε M.U (𝓝 0) →
      M.Negligible (fun i => ε i * dist (act H v i) (v i))

abbrev Fees (M : DigitScale ι) (α : Type) [Finite α] (d : ℕ) :=
  ∀ i : ι, (M.microstates i).Pad (α × Fin d) → (M.microstates i).Pad α → ℝ

/-- External criterion: a penalty matching states. -/
structure Test (p : α → Fin d) (e : M.Micro (α × Fin d)) (v : M.Micro α)
    (P : Fees M α d) : Prop where
  penalty (i) : Penalty (P i)
  linked (U : ι → (Matrix (α × Fin d) (α × Fin d) ℂ)) (H : ι → (Matrix α α ℂ))
    (hu : ∀ i, Close (U i)) (hl : ∀ i, Linked p (U i) (H i)) :
    M.Negligible (fun i => P i (act U e i) (act H v i))
  recognize (y : M.Micro α) (h : M.Negligible fun i => P i (e i) (y i)) :
    M.Negligible fun i => dist (v i) (y i)

variable {x : M.Micro (Fin d)} {v : M.Micro α} {P : Fees M α d}

private theorem Marked.uniform (h : Marked v)
    {ε : ι → ℝ} (pos : ∀ i, 0 < ε i) (small : Tendsto ε M.U (𝓝 0)) :
    ∃ B : ι → ℝ, M.Negligible (fun i => ε i * B i) ∧
      ∀ᶠ i in M.U, ∀ H, Close H → dist ((M.microstates i).gl H (v i)) (v i) ≤ B i := by
  have : Nonempty {H : (Matrix α α ℂ) // Close H} := ⟨1, Close.one⟩
  obtain ⟨b,hb,bd⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (H : {H : (Matrix α α ℂ) // Close H}) =>
      ε i * dist ((M.microstates i).gl H (v i)) (v i))
    (fun H => h _ (fun i => (H i).property) ε small)
  refine ⟨fun i => b i / ε i,
    hb.congr (.of_forall fun i => (mul_div_cancel₀ _ (pos i).ne').symm),
    bd.mono fun i hi H hH => ?_⟩
  exact (le_div_iff₀' (pos i)).mpr ((le_abs_self _).trans (hi ⟨H,hH⟩))

private theorem Test.uniform {e} (h : Test p e v P) :
    ∃ ρ, M.Negligible ρ ∧
      ∀ᶠ i in M.U, ∀ U H, Close U → Linked p U H →
        P i ((M.microstates i).gl U (e i)) ((M.microstates i).gl H (v i)) ≤ ρ i := by
  let X := {t : (Matrix (α × Fin d) (α × Fin d) ℂ) × (Matrix α α ℂ) // Close t.1 ∧ Linked p t.1 t.2}
  have : Nonempty X := ⟨(1,1), Close.one, Linked.one⟩
  obtain ⟨b,hb,bd⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (t : X) => P i ((M.microstates i).gl t.val.1 (e i)) ((M.microstates i).gl t.val.2 (v i)))
    (fun t => h.linked _ _ (fun i => (t i).property.1) (fun i => (t i).property.2))
  exact ⟨b,hb, bd.mono fun _ hi U H hu hl => (le_abs_self _).trans (hi ⟨(U,H),hu,hl⟩)⟩

variable [GLAction]

/-- Horizontal pad interpolation from string interpolation. -/
theorem emerge (seed : Seeds x) (marker : Marked v) (test : Test p (copies α x) v P)
    (hg : ShrinkingDisk M.U (weight p) g) :
    ∃ Y : ∀ i : ι, ℂ → (M.microstates i).Pad α,
      (∀ i, WHolo (Y i) (Metric.closedBall (0 : ℂ) 1)) ∧
      (∀ z : ι → (Metric.closedBall (0 : ℂ) 1), M.Negligible fun i =>
        dist ((M.microstates i).gl (g i (z i)) (v i)) (Y i (z i))) := by
  classical
  have good : ∀ᶠ i in M.U, Continuous
      (fun z : Circle => (M.microstates i).gl (g i z) (v i)) := by
    filter_upwards [hg.isUnit,hg.horiz] with i ui hi
    have cg := hi.continuousOn.comp_continuous (show Continuous (fun z : Circle => (z:ℂ))
      from continuous_subtype_val) (fun _ => by simp)
    exact continuous_iff_continuousAt.mpr fun z => (M.microstates i).tendsto_gl
      (.of_isUnit (ui _ (by simp))) (cg.tendsto z) tendsto_const_nhds
  let u i : C(Circle, (M.microstates i).Pad α) :=
    if h : Continuous _ then
      ⟨fun z => (M.microstates i).gl (g i z) (v i), h⟩ else .const _ (v i)
  refine ⟨fun i => fill (u i), fun _ => wholo_fill _, fun z => ?_⟩
  let inv i := (g i (z i))⁻¹
  obtain ⟨ε,pos,small,routes⟩ := hg.route inv (hg.tendsto_inv z)
  obtain ⟨B,hB,m⟩ := marker.uniform pos small
  obtain ⟨ρ,hρ,l⟩ := test.uniform
  obtain ⟨η,hη,a⟩ := seed.nearly (fun i => 4*√(ε i))
    (fun i => by have := pos i; positivity)
    (by simpa using small.sqrt.const_mul 4)
  obtain ⟨K,_,run⟩ := fare p
  have quiet : M.Negligible (fun i =>
      P i (copies α x i) ((M.microstates i).gl (inv i) (fill (u i) (z i)))) := by
    refine (((hρ.add (hη.const_mul (6 * √(Fintype.card α)))).add
      (Scale.negligible_const M.weight_tendsto 1)).add (hB.const_mul K)).mono
        (fun i => (test.penalty i).nonneg ..) ?_
    filter_upwards [good,hg.isUnit,routes,m,l,a] with i ci ui ri mi li ai
    have iu : InversePair (inv i) (g i (z i)) :=
      (InversePair.of_isUnit (ui _ (z i).property)).symm
    refine run (seed.maxwell i) ai (test.penalty i) mi li ri
      ((wholo_fill (u i)).map ((M.microstates i).wMap_gl iu)) ?_ _ (z i).property iu.right
    intro w
    rw [Function.comp_apply, fill_circle,
      Microstates.gl_mul _ iu (.of_isUnit (ui _ (by simp)))]
    simp only [u, dite_eq_left ci]
    rfl
  refine (test.recognize _ quiet).congr ?_
  filter_upwards [hg.isUnit] with i ui
  have iu := InversePair.of_isUnit (ui _ (z i).property)
  unfold inv
  rw [← (M.microstates i).dist_gl iu, Microstates.gl_gl _ iu]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Constraints
section

/-!
# Order and length constraints

Shear defects and length discrepancies measure the error in a prescribed constraint. The
resulting penalty satisfies a submean inequality.
-/

section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open CAT MeasureTheory Growth

namespace Hull.Plot

variable {A : StateSpace} {X Y : Type} {W : Type*} [TopologicalSpace W]
    {H : Hull W} {a : W → A X} {b : W → A Y}

open OAI.Analysis.Harmonic in
open scoped unitInterval in
private theorem pair_meter (ha : H.Plot a) (hb : H.Plot b) (F : A X → A Y → ℝ)
    (hn : ∀ x y, 0 ≤ F x y)
    (hc : Continuous (fun p : A X × A Y => F p.1 p.2))
    (hv : ∀ x x' y y' (t : I), F (chord x x' t) (chord y y' t) ≤
      (1 - t : ℝ) * F x y + t * F x' y')
    (hs : ∀ (x : C(Circle, A X)) (y : C(Circle, A Y)),
      F (wCenter x) (wCenter y) ≤ ∫ z, F (x z) (y z) ∂circleMeasure) :
    H.Meter (fun w => F (a w) (b w)) where
  nonneg p := hn (a p) (b p)
  continuous := hc.comp (ha.continuous.prodMk hb.continuous)
  convex p q t := by rw [ha.map, hb.map]; exact hv (a p) (a q) (b p) (b q) t
  submean u := by
    rw [← (ha.halo u).eqn, ← (hb.halo u).eqn]
    exact hs ⟨_, (ha.halo u).continuous⟩ ⟨_, (hb.halo u).continuous⟩

theorem defect [StateSpace.Facts] [AddCommGroup Y] (ha : H.Plot a) (hb : H.Plot b)
    (f : X → Y) :
    H.Meter (fun w => StateSpace.defect f (a w) (b w)) :=
  pair_meter ha hb (StateSpace.defect f) (StateSpace.defect_nonneg f)
    (StateSpace.continuous_defect f) (StateSpace.defect_chord f) (StateSpace.defect_wCenter f)

theorem length (ha : H.Plot a) (r : ℝ) :
    H.Meter (fun w => |A.length (a w) - r|) where
  nonneg _ := abs_nonneg _
  continuous := ((A.continuous_length.comp ha.continuous).sub continuous_const).abs
  convex p q t := by
    rw [ha.map, StateSpace.length_chord]
    have e (u v : ℝ) : (1 - t : ℝ) * u + t * v - r =
        (1 - t : ℝ) * (u - r) + t * (v - r) := by ring
    rw [e]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.property.2),
      abs_of_nonneg t.property.1]
  submean u := by
    rw [← (ha.halo u).eqn, StateSpace.length_wCenter]
    refine le_trans ?_ abs_integral_le_integral_abs
    rw [integral_sub _ (integrable_const _), integral_const, probReal_univ, one_smul]
    · exact le_rfl
    · exact loop_integrable (A.continuous_length.comp (ha.halo u).continuous)

end Hull.Plot

open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {α : Type} [Finite α]

section

abbrev SlotState (M : DigitScale ι) (α : Type) (i : ι) :=
  M.arena i (ComplexDigits (M.width i) α)

abbrev SlotRaw (M : DigitScale ι) (α : Type) :=
  StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α

abbrev Cell (M : DigitScale ι) (α : Type) (i : ι) :=
  {x : SlotState M α i // StateSpace.Caps 0 1 x}

theorem cell_nonempty (i : ι) : Nonempty (Cell M α i) :=
  ⟨_, StateSpace.caps_anchor _ le_rfl zero_le_one⟩

def cell (M : DigitScale ι) (α : Type) (i : ι) : Hull (Cell M α i) where
  mix p q t := ⟨_,p.property.chord q.property t⟩
  zero _ _ := Subtype.ext (chord_zero ..)
  one _ _ := Subtype.ext (chord_one ..)
  cont := by
    apply Continuous.subtype_mk
    exact continuous_chord (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  center u :=
    let v : C(Circle, SlotState M α i) := ⟨_,continuous_subtype_val.comp u.continuous⟩
    ⟨_, StateSpace.caps_wCenter v (fun _ => (u _).property)⟩

omit [Finite α] in
theorem plot_cell (i : ι) : (cell M α i).Plot Subtype.val :=
  ⟨continuous_subtype_val, fun _ _ _ => rfl,
    fun u => ⟨continuous_subtype_val.comp u.continuous,rfl⟩⟩

/-- Slot parameters. -/
structure Slot (M : DigitScale ι) (α : Type) [Finite α] where
  lo : FullRegister M α
  hi : FullRegister M α
  ref : FullRegister M α

namespace Slot

variable (S : Slot M α)

/-- Slot specification. -/
structure Fits (x : FullRegister M α) : Prop where
  band : LimitState.Band 0 1 x
  lower : S.lo ≤ x
  upper : x ≤ S.hi
  size : x.length = S.ref.length

/-- Cost for slot realization. -/
def charge (i : ι) (x : SlotState M α i) :=
  StateSpace.defect id x x + StateSpace.defect Neg.neg x x +
  StateSpace.D (S.lo.rep i) x + StateSpace.D x (S.hi.rep i) +
  |(M.arena i).length x - (M.arena i).length (S.ref.rep i)|

theorem charge_meter {W : Type*} [TopologicalSpace W] {H : Hull W} {i : ι}
    {a : W → SlotState M α i} (ha : H.Plot a) :
    H.Meter (fun w => S.charge i (a w)) :=
  ((((ha.defect ha id).add (ha.defect ha _)).add
    (ha.defect (H.plot_const _) _)).add
    ((H.plot_const _).defect ha _)).add (ha.length _)

theorem charge_nonneg (i : ι) (x : SlotState M α i) : 0 ≤ S.charge i x := by
  unfold charge StateSpace.D
  with_reducible repeat' first | apply add_nonneg | exact abs_nonneg _ | exact StateSpace.defect_nonneg ..

private theorem bill (a : SlotRaw M α) :
    M.eval (fun i => S.charge i (a i)) = 0 ↔
      ((((a.D a = 0 ∧ a.defect (fun _ => Neg.neg) a = 0) ∧ S.lo.rep.D a = 0) ∧
        a.D S.hi.rep = 0) ∧ a.length = S.ref.length) := by
  simp only [charge, Scale.eval_add, Scale.eval_abs, Scale.eval_sub]
  change a.D a + a.defect (fun _ => Neg.neg) a + S.lo.rep.D a +
    a.D S.hi.rep + |a.length - S.ref.length| = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg, abs_eq_zero, sub_eq_zero]

  all_goals with_reducible
    repeat' first | apply add_nonneg | exact abs_nonneg _ | exact StateFamily.D_nonneg .. | exact StateFamily.defect_nonneg ..

theorem charge_iff {a : SlotRaw M α} (cap : a.Caps 0 1) :
    M.eval (fun i => S.charge i (a i)) = 0 ↔ ∃ x, a.Represents x ∧ S.Fits x := by
  rw [S.bill]
  constructor
  · rintro ⟨⟨⟨⟨self,neg⟩,l⟩,u⟩,size⟩
    have live : a.Admissible := ⟨⟨_,_,cap⟩,self,neg⟩
    have h := live.represents
    exact ⟨_,h,h.band cap,(S.lo.represents.le_iff h).mpr l,(h.le_iff S.hi.represents).mpr u,
      h.length_eq.symm.trans size⟩
  · rintro ⟨x,h,f⟩
    exact ⟨⟨⟨⟨h.live.self_id,h.live.self_neg⟩,(S.lo.represents.le_iff h).mp f.lower⟩,
      (h.le_iff S.hi.represents).mp f.upper⟩,h.length_eq.trans f.size⟩

end Slot

end
end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Configuration
section

/-!
# Interpolation with three constraints

Maps from a middle component to two outer components impose compatibility conditions. Penalties
satisfying the submean inequality detect the pairs arising from such a configuration.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Growth Register FullRegister Microstates MovingFlags CAT
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts]

/-- Three-slot setup. -/
structure Clip (M : DigitScale ι) (α β γ : Type) [Finite α] [Finite β] [Finite γ] where
  left : Slot M α
  middle : Slot M β
  right : Slot M γ
  j : Matrix α β (UltraGerm M.U ℂ)
  p : Matrix γ β (UltraGerm M.U ℂ)

namespace Clip

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable {M : DigitScale ι} (C : Clip M α β γ)

structure Config (a : FullRegister M α) (b : FullRegister M β) (c : FullRegister M γ) : Prop where
  left : C.left.Fits a
  middle : C.middle.Fits b
  right : C.right.Fits c
  join : Arrow C.j b a
  view : Arrow C.p b c

def Bracket (x : M.Micro α) (y : M.Micro γ) : Prop :=
  ∃ a b c, C.Config a b c ∧ Pairs a x ∧ Pairs c y

private abbrev W (M : DigitScale ι) (α β γ : Type) (i : ι) :=
  Cell M α i × Cell M β i × Cell M γ i

private def bill (i : ι) (w : W M α β γ i) :=
  C.left.charge i w.1 + C.middle.charge i w.2.1 + C.right.charge i w.2.2 +
  StateSpace.defect (q M.width C.j i) w.1.val w.2.1.val +
  StateSpace.defect (q M.width C.p i) w.2.2.val w.2.1.val

private def table (M : DigitScale ι) (α β γ : Type) (i : ι) : Hull (W M α β γ i) :=
  (cell M α i).prod ((cell M β i).prod (cell M γ i))

private theorem meter (i : ι) : (table M α β γ i).Meter (C.bill i) := by
  let H := table M α β γ i
  have l : H.Plot (fun w => w.1.val) := (plot_cell i).fst _
  have m : H.Plot (fun w => w.2.1.val) := ((plot_cell i).fst _).snd _
  have r : H.Plot (fun w => w.2.2.val) := ((plot_cell i).snd _).snd _
  exact ((((C.left.charge_meter l).add (C.middle.charge_meter m)).add
    (C.right.charge_meter r)).add (l.defect m _)).add (r.defect m _)

omit [StateSpace.Facts] in
private theorem five {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {a b c d e : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    a + b + c + d + e = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have ab := add_nonneg ha hb
  have abc := add_nonneg ab hc
  rw [add_eq_zero_iff_of_nonneg (add_nonneg abc hd) he, add_eq_zero_iff_of_nonneg abc hd, add_eq_zero_iff_of_nonneg ab hc, add_eq_zero_iff_of_nonneg ha hb]

  simp only [and_assoc]

private theorem bill_iff [DigitScale.Facts] (w : ∀ i, W M α β γ i) :
    let A : SlotRaw M α := fun i => (w i).1
    let B : SlotRaw M β := fun i => (w i).2.1
    let D : SlotRaw M γ := fun i => (w i).2.2
    M.eval (fun i => C.bill i (w i)) = 0 ↔
      ∃ a b c, C.Config a b c ∧ A.Represents a ∧ B.Represents b ∧ D.Represents c := by
  intro A B D
  have ca : A.Caps 0 1 := .of_forall fun i => (w i).1.property
  have cb : B.Caps 0 1 := .of_forall fun i => (w i).2.1.property
  have cd : D.Caps 0 1 := .of_forall fun i => (w i).2.2.property
  simp only [bill, Scale.eval_add]
  change M.eval (fun i => C.left.charge i (A i)) +
    M.eval (fun i => C.middle.charge i (B i)) +
    M.eval (fun i => C.right.charge i (D i)) +
    A.defect (q _ C.j) B + D.defect (q _ C.p) B = 0 ↔ _
  rw [five, C.left.charge_iff ca, C.middle.charge_iff cb, C.right.charge_iff cd]
  · constructor
    · rintro ⟨⟨a,ha,fa⟩,⟨b,hb,fb⟩,⟨c,hc,fc⟩,aj,ap⟩
      exact ⟨a,b,c,⟨fa,fb,fc,ha.map hb (M.quasi_q ..) aj,hc.map hb (M.quasi_q ..) ap⟩,ha,hb,hc⟩
    · rintro ⟨a,b,c,h,ha,hb,hc⟩
      rw [ha.defect_eq hb (M.quasi_q ..),hc.defect_eq hb (M.quasi_q ..)]
      exact ⟨⟨a,ha,h.left⟩,⟨b,hb,h.middle⟩,⟨c,hc,h.right⟩,h.join.map.vanishes,h.view.map.vanishes⟩
  · exact M.eval_nonneg (.of_forall fun _ => C.left.charge_nonneg ..)
  · exact M.eval_nonneg (.of_forall fun _ => C.middle.charge_nonneg ..)
  · exact M.eval_nonneg (.of_forall fun _ => C.right.charge_nonneg ..)
  · exact StateFamily.defect_nonneg ..
  · exact StateFamily.defect_nonneg ..

def cost (i : ι) (x : (M.microstates i).Pad α) (y : (M.microstates i).Pad γ) : ℝ :=
  Hull.price (fun w : W M α β γ i => M.inset i w.1.val)
    (fun w => M.inset i w.2.2.val) (fun w => √(M.weight i) * C.bill i w) x.val y.val

private theorem inhabit_w (i : ι) : Nonempty (W M α β γ i) :=
  ⟨(cell_nonempty i).some,(cell_nonempty i).some,(cell_nonempty i).some⟩

theorem cost_penalty (i : ι) : Penalty (C.cost i) := by
  have := inhabit_w (M:=M) (α:=α) (β:=β) (γ:=γ) i
  have l : (table M α β γ i).Plot (fun w => w.1.val) := (plot_cell i).fst _
  have r : (table M α β γ i).Plot (fun w => w.2.2.val) := ((plot_cell i).snd _).snd _
  exact (((C.meter i).smul (Real.sqrt_nonneg (M.weight i))).penalty
    (l.comp (M.isometry_inset i) (M.wMap_inset i))
    (r.comp (M.isometry_inset i) (M.wMap_inset i))).comp
    Pad.wMap_val Pad.wMap_val Pad.isometry_val Pad.isometry_val

private theorem light (x : M.Micro α) (y : M.Micro γ) :
    (M.Negligible fun i => C.cost i (x i) (y i)) ↔
      ∃ w : ∀ i, W M α β γ i,
        M.eval (fun i => C.bill i (w i)) = 0 ∧
        (M.Negligible fun i => dist (x i).val (M.inset i (w i).1)) ∧
        (M.Negligible fun i => dist (y i).val (M.inset i (w i).2.2)) := by
  let f i w := √(M.weight i) * C.bill i w
  have meter (i) : (table M α β γ i).Meter (f i) :=
    (C.meter i).smul (by positivity)
  let a i (w : W M α β γ i) := M.inset i w.1.val
  let b i (w : W M α β γ i) := M.inset i w.2.2.val
  have nw (i) : Nonempty (W M α β γ i) := inhabit_w i
  have eqn (w : ∀ i, W M α β γ i) :
      M.eval (fun i => C.bill i (w i)) = 0 ↔ M.Negligible (fun i => f i (w i)) := by
    rw [Scale.eval_eq_zero_iff, Scale.negligible_iff]
    simp only [f, ← mul_assoc, Real.mul_self_sqrt (M.nonneg _)]
  constructor
  · intro h
    choose w hw using fun i =>
      Hull.price_approx (a i) (b i) (f i) (x i).val (y i).val one_pos
    have s := h.add (Scale.negligible_const M.weight_tendsto 1)
    have nf (i) := (meter i).nonneg (w i)
    exact ⟨w, (eqn w).mpr (s.mono nf (.of_forall fun i =>
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right dist_nonneg) dist_nonneg)
          (hw i).le)),
      s.bound_dist (.of_forall fun i =>
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (nf i)) dist_nonneg) (hw i).le),
      s.bound_dist (.of_forall fun i =>
        le_trans (le_add_of_nonneg_left (add_nonneg (nf i) dist_nonneg)) (hw i).le)⟩
  · rintro ⟨w,h,dx,dy⟩
    refine ((((eqn w).mp h).add dx).add dy).mono (fun i => (C.cost_penalty i).nonneg ..)
      (.of_forall fun i => ?_)
    exact (meter i).price_le (a := a i) (b := b i) ..

theorem cost_faint_iff [DigitScale.Facts] [RepDistance] (x : M.Micro α) (y : M.Micro γ) :
    (M.Negligible fun i => C.cost i (x i) (y i)) ↔ C.Bracket x y := by
  rw [light]
  constructor
  · rintro ⟨w,h,dx,dy⟩
    obtain ⟨a,b,c,e,ha,_,hc⟩ := (C.bill_iff w).mp h
    exact ⟨a,b,c,e,(pairs_iff ha).mpr dx,(pairs_iff hc).mpr dy⟩
  · rintro ⟨a,b,c,e,hx,hy⟩
    obtain ⟨A,ha,ca⟩ := e.left.band.exists_caps
    obtain ⟨B,hb,cb⟩ := e.middle.band.exists_caps
    obtain ⟨D,hc,cd⟩ := e.right.band.exists_caps
    let w i : W M α β γ i := (⟨_,ca i⟩,⟨_,cb i⟩,⟨_,cd i⟩)
    exact ⟨w, (C.bill_iff w).mpr ⟨a,b,c,e,ha,hb,hc⟩, hx.tracks ha, hy.tracks hc⟩

end Clip
end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.NormalProduct
section

/-!
# Normality of products
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Register

open Growth LimitState
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}

theorem normal_lineup {α : Type} [Finite α] {x y : α → Register B n Unit} :
    Normal (lineup x) (lineup y) ↔ ∀ i, Normal (x i) (y i) := by
  refine Finite.induction_empty_option
    (P := fun α => ∀ [Finite α] (x y : α → Register B n Unit),
      Normal (lineup x) (lineup y) ↔ ∀ i, Normal (x i) (y i)) ?_ ?_ ?_ α x y
  · intro α β e ih _ x y
    have := Finite.of_equiv β e.symm
    rw [← normal_reindex e.symm, reindex_lineup, reindex_lineup, ih]
    exact e.forall_congr (fun _ => Iff.rfl)
  · intro _ x y; rw [Subsingleton.elim x y]; simp; exact LimitState.Normal.refl _
  · intro α _ ih _ x y
    rw [← normal_reindex (Equiv.optionEquivSumPUnit.{0} α),
      reindex_lineup, reindex_lineup, lineup_sum, lineup_sum, normal_pair, ih,
      lineup_unit, lineup_unit, Option.forall]
    exact and_comm

end OAI.NumberTheory.Transcendence.Schanuel.Register
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Extension
section

/-!
# From Veronese disks to horizontal disks

The inclusion and projection of a graded subquotient yield interpolation constraints. Normality
gives uniqueness for these constraints and transfers interpolation to horizontal disks.
-/

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation
noncomputable section

open Matrix Filter Topology
open Growth Register FullRegister MovingFlags
open scoped Alphabet

variable {ι α β : Type} {M : DigitScale ι} {d : ℕ}

/-! ## Near-identity changes of frame -/

variable [Fintype α] [Fintype β]

section
variable [DecidableEq α]
open scoped Matrix.Norms.Frobenius

theorem closeGL (A : ι → Matrix α α ℂ) (h : ∀ᶠ i in M.U, Close (A i)) :
    M.SmallGL (matrixGerm M.U A) (matrixGerm M.U fun i => (A i)⁻¹) := by
  obtain ⟨X, x, toa⟩ := compact_close.ultrafilter_le_nhds
    (M.U.map A) (le_principal_iff.mpr h)
  change Close X at x
  change Tendsto A M.U (𝓝 X) at toa
  have sm {F : ι → Matrix α α ℂ} {Y} (t : Tendsto F M.U (𝓝 Y)) :
      M.Small (matrixGerm M.U F) := by
    intro a b
    obtain ⟨c, hc⟩ := (((continuous_apply_apply a b).tendsto Y).comp t).norm.isBoundedUnder_le
    exact M.K.log.sub_of_bounded c hc
  refine ⟨⟨?_, ?_⟩, sm toa, sm ((continuousAt_matrix_inv X ?_).tendsto.comp toa)⟩
  · rw [← matrixGerm_mul, ← matrixGerm_one]
    exact matrixGerm_congr (h.mono fun _ hi => hi.inv.right)
  · rw [← matrixGerm_mul, ← matrixGerm_one]
    exact matrixGerm_congr (h.mono fun _ hi => hi.inv.left)
  · rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det X).mp x.inv.isUnit).ne_zero

theorem nearGL {A : ι → Matrix α α ℂ} (h : Tendsto A M.U (𝓝 1)) :
    M.SmallGL (matrixGerm M.U A) (matrixGerm M.U fun i => (A i)⁻¹) := by
  refine closeGL A ((h.sub tendsto_const_nhds).norm.eventually
    (ge_mem_nhds (show ‖(1 : Matrix α α ℂ) - 1‖ < 1/2 by simp)))

end

variable [StateSpace.Facts]

/-! ## Macroscopic slots -/

structure Stack (M : DigitScale ι) (d : ℕ) where
  x : Fin d → FullRegister M Unit
  anti : Antitone x
  cap : ∀ i, LimitState.Band 0 1 (x i)
  max : ∀ i, Maxwell M (x i)
  norm : ∀ i j, LimitState.Normal (x i) (x j)

namespace Stack

variable (S : Stack M d)

def atDeg (p : α → Fin d) : FullRegister M α := lineup fun i => S.x (p i)

theorem band (p : α → Fin d) : LimitState.Band 0 1 (S.atDeg p) :=
  band_lineup.mpr ⟨zero_le_one, fun _ => S.cap _⟩

theorem arrow [DigitScale.Facts] {p : α → Fin d} {q : β → Fin d}
    {f : Matrix β α (UltraGerm M.U ℂ)} (hf : M.Small f)
    (support : ∀ i j, f i j ≠ 0 → q i ≤ p j) :
    Arrow f (S.atDeg p) (S.atDeg q) := by
  refine arrow_lineup_lineup.mpr fun i j => ?_
  by_cases z : f i j = 0
  · simp [z]
  exact (S.max _ _ (hf i j)).weaken le_rfl (S.anti (support i j z))

variable [NeZero d] (p : α → Fin d)

def slot : Slot M α := ⟨S.atDeg ⊤, S.atDeg ⊥, S.atDeg p⟩

theorem fits : (S.slot p).Fits (S.atDeg p) :=
  ⟨S.band p, lineup_mono (fun _ => S.anti le_top), lineup_mono (fun _ => S.anti bot_le), rfl⟩

theorem fits_push [DigitScale.Facts] [DecidableEq α] {f g} (fg : M.SmallGL f g) :
    (S.slot p).Fits (push f (S.atDeg p)) where
  band := band_push _ (S.band p)
  lower := (le_push fg (S.band p).lower).mpr (S.arrow fg.bwd fun _ _ _ => le_top)
  upper := (push_le (S.band ⊥).lower).mpr (S.arrow fg.fwd fun _ _ _ => bot_le)
  size := length_push fg (S.band p).lower

variable {S p}

theorem normal {a b : FullRegister M α} (ha : (S.slot p).Fits a) (hb : (S.slot p).Fits b) :
    LimitState.Normal a b :=
  have n : LimitState.Normal (S.slot p).lo (S.slot p).hi := normal_lineup.mpr fun _ => S.norm _ _
  (n.middle ha.lower ha.upper).symm.trans (n.middle hb.lower hb.upper)

-- Pairing is unambiguous within the normal interval.
theorem unique {a b : FullRegister M α} {v : M.Micro α} (ha : (S.slot p).Fits a)
    (hb : (S.slot p).Fits b) (pa : Pairs a v) (pb : Pairs b v) : a = b :=
  (normal ha hb).eq ((pa.sq_zero_iff pb).mpr (by simpa using M.negligible_zero))

/-! ## Marker bound -/

theorem marked [DigitScale.Facts] [Microstates.Ready] [Microstates.Paired] [DecidableEq α]
    {v} (hv : Pairs (S.atDeg p) v) :
    Marked v := by
  intro H h ε small
  have gl := closeGL (M := M) H (.of_forall h)
  obtain ⟨c, hc⟩ := (normal (S.fits_push p gl) (S.fits p)).toLocal.sq_finite
  let f i := dist (act H v i) (v i)
  have b : M.eval (fun i => (f i)^2) ≤ algebraMap ℝ _ c :=
    ((hv.push (S.band p) gl).sq_le_iff hv c).mp hc
  have a : algebraMap ℝ _ 0 ≤ M.eval (fun i => (f i)^2) :=
    (map_zero _).trans_le (M.eval_nonneg (.of_forall fun _ => sq_nonneg _))
  have t := (tendsto_trim_bounded a b).mul (small.pow 2)
  rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero] at t
  refine M.eval_eq_zero_iff.mpr (t.congr fun i => ?_)
  dsimp only [f]
  ring

/-! ## The Clip -/

def webDeg (p : α → Fin d) (i : Web p) := i.val.2

variable [DecidableEq α]

def clip (S : Stack M d) (p : α → Fin d) : Clip M (α × Fin d) (Web p) α where
  left := S.slot Prod.snd
  middle := S.slot (webDeg p)
  right := S.slot p
  j := (joined p).map (constGerm M.U)
  p := (viewed p).map (constGerm M.U)

section
omit [NeZero d]

def Graded (p : α → Fin d) (q : β → Fin d) (J : Matrix β α ℂ) :=
  ∀ i j, J i j ≠ 0 → p j = q i

omit [StateSpace.Facts] [Fintype α] in
theorem gradedJoin : Graded (webDeg p) Prod.snd (joined p) := by
  intro i j h
  simp [joined, Matrix.one_apply] at h
  subst i
  rfl

omit [StateSpace.Facts] [Fintype α] in
theorem gradedView : Graded (webDeg p) p (viewed p) := by
  intro i j h
  simp [viewed, Matrix.one_apply] at h
  subst j
  rfl

variable {q : β → Fin d} {J : Matrix β α ℂ}
omit [DecidableEq α]

omit [StateSpace.Facts] [Fintype α] [Fintype β] in
theorem Graded.transpose (h : Graded p q J) : Graded q p Jᵀ :=
  fun i j z => (h j i z).symm

variable [DigitScale.Facts] (S)

theorem thread (h : Graded p q J) :
    Arrow (J.map (constGerm M.U)) (S.atDeg p) (S.atDeg q) :=
  S.arrow (.constGerm _) fun i j z => (h i j (fun c => z (by simp [c]))).ge

theorem weave (h : Graded p q J)
    {F : ι → Matrix α α ℂ} {G : ι → Matrix β β ℂ}
    (hf : M.Small (matrixGerm M.U F)) (hg : M.Small (matrixGerm M.U G))
    (comm : ∀ i, G i * J = J * F i) :
    Arrow (J.map (constGerm M.U))
      (push (matrixGerm M.U F) (S.atDeg p))
      (push (matrixGerm M.U G) (S.atDeg q)) := by
  have e : matrixGerm M.U G * J.map (constGerm M.U) = J.map (constGerm M.U) * matrixGerm M.U F := by
    rw [← matrixGerm_const, ← matrixGerm_mul, ← matrixGerm_mul]
    exact matrixGerm_congr (.of_forall comm)
  rw [arrow_from_push hf (.constGerm _) (push_lower ..), ← e]
  exact (arrow_push ..).mul (S.thread h) hg (.constGerm _)

end

variable [DigitScale.Facts]

theorem roundTrip {a c : FullRegister M α} {b : FullRegister M β} {J : Matrix β α ℂ} {P : Matrix α β ℂ}
    (h : Arrow (J.map (constGerm M.U)) a b) (g : Arrow (P.map (constGerm M.U)) b c)
    (inv : P * J = 1) : a ≤ c := by
  have f := g.mul h (.constGerm _) (.constGerm _)
  rwa [← Matrix.map_mul, inv, Matrix.map_one _ (map_zero _) (map_one _), arrow_one] at f

-- A configuration with standard left point also has standard right point.
-- Recover the middle by composing the joining arrow with a transpose arrow;
-- then recover the right in a similar way.
theorem config_unique {b c}
    (h : (S.clip p).Config (S.atDeg Prod.snd) b c) :
    c = S.atDeg p := by
  have eb : b = S.atDeg (webDeg p) := by
    refine LimitState.eq_of_length_le ?_ h.middle.size.ge
    refine roundTrip (J := joined p) h.join (S.thread gradedJoin.transpose) ?_
    rw [joined, transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, submatrix_one _ Subtype.val_injective]
  subst b
  symm
  refine LimitState.eq_of_length_le ?_ h.right.size.le
  refine roundTrip (P := viewed p) (S.thread gradedView.transpose) h.view ?_
  rw [viewed, transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul, submatrix_one _ (spot_inj p)]

-- Test for pad criterion. This is the interface of slot fees/matching
-- with the kinetic barrier.
theorem test [Microstates.Ready] [Microstates.Paired] [Microstates.RepDistance] {e v}
    (he : Pairs (S.atDeg (α := α × Fin d) Prod.snd) e)
    (hv : Pairs (S.atDeg p) v) :
    Test p e v (S.clip p).cost where
  penalty := (S.clip p).cost_penalty
  linked U H hu hl := by
    choose V lace using (show ∀ i, ∃ V, Laced p (U i) V (H i) from hl)
    have u := closeGL (M := M) U (.of_forall hu)
    have w := closeGL (M := M) V (.of_forall fun i => (lace i).smaller.trans (hu i))
    have t := closeGL (M := M) H (.of_forall fun i => (hl i).close (hu i))
    rw [Clip.cost_faint_iff]
    exact ⟨_, _, _,
      ⟨S.fits_push Prod.snd u, S.fits_push (webDeg p) w, S.fits_push p t,
        S.weave gradedJoin w.fwd u.fwd (fun i => (lace i).join),
        S.weave gradedView w.fwd t.fwd (fun i => (lace i).view)⟩,
      he.push (S.band _) u, hv.push (S.band _) t⟩
  recognize y h := by
    rw [Clip.cost_faint_iff] at h
    obtain ⟨a, b, c, h, ha, hc⟩ := h
    have ea := unique (S.fits Prod.snd) h.left he ha
    subst a
    rw [config_unique h] at hc
    exact (hv.sq_zero_iff hc).mp (LimitState.sq_self _)

/-! ## Seeding -/

variable [Microstates.RepDistance]

omit [DecidableEq α] [NeZero d] [DigitScale.Facts] in
theorem pairs_copies {x : M.Micro (Fin d)} (hx : Pairs (lineup S.x) x) :
    Pairs (S.atDeg Prod.snd) (copies α x) := by
  have h : Pairs (lineup (fun i : Σ _ : α, Fin d => S.x i.2))
      (fun t => (M.microstates t).tensorFamily (fun _ => x t)) := by
    rw [lineup_sigma]
    exact Pairs.deck (fun _ => hx)
  have r := h.reindex (Equiv.sigmaEquivProd ..)
  rw [reindex_lineup] at r
  exact r

variable [Microstates.Ready] [Microstates.GLAction] [Microstates.Paired]

omit [NeZero d] [DigitScale.Facts] in
theorem seeds (hl : ∀ i, Liftable (S.x i)) (hd : VeroneseDisk S.x) :
    ∃ x, Pairs (lineup S.x) x ∧ Seeds x := by
  obtain ⟨x, hx, max⟩ := Liftable.lineup hl
  refine ⟨x, hx, max, fun r pos small => ?_⟩
  obtain ⟨u, hu, h⟩ := exists_pairs_disc (hd r pos small)
  let V (i) (z : ClosedUnitDisc) := vine d (r i * (z:ℂ))
  let f (i) (z : ClosedUnitDisc) := dist ((M.microstates i).gl (V i z) (x i)) (u i z)
  have hf (z : ι → ClosedUnitDisc) : M.Negligible fun i => f i (z i) := by
    have tn : Tendsto (fun i => V i (z i)) M.U (𝓝 1) := by
      rw [← vine_zero d]
      refine ((vine_continuous d).tendsto 0).comp (squeeze_zero_norm (fun i => ?_) small)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pos i).le]
      exact mul_le_of_le_one_right (pos i).le (by rw [← dist_zero_right]; exact (z i).property)
    exact ((hx.push (S.band id) (nearGL tn)).sq_zero_iff (h z)).mp (LimitState.sq_self _)
  have : Nonempty ClosedUnitDisc := ⟨0, by simp⟩
  obtain ⟨η, hη, bd⟩ := Scale.negligible_uniform (.of_forall M.weight_pos) f hf
  exact ⟨η, hη, bd.mono fun i hi => ⟨u i, hu i, fun z hz =>
    (le_abs_self (f i ⟨z, hz⟩)).trans (hi _)⟩⟩

omit [DigitScale.Facts] [Microstates.Ready] [Microstates.GLAction] [Microstates.Paired] [DecidableEq α] in
theorem disc {x : (ι → ClosedUnitDisc) → FullRegister M α} (hx : HasContinuousRep x)
    (fit : ∀ z, (S.slot p).Fits (x z)) {u : ∀ i, ℂ → (M.microstates i).Pad α}
    (hu : ∀ i, CAT.WHolo (u i) (Metric.closedBall 0 1))
    (pair : ∀ z, Pairs (x z) (fun i => u i (z i))) : Disc x := by
  obtain ⟨y, hy, eq⟩ := hx.on_rim.extend
  refine hy.congr fun z => ?_
  have hr ζ : (S.slot p).Fits (y (rim ζ)) := by rw [eq]; exact fit _
  have fy : (S.slot p).Fits (y z) :=
    ⟨hy.band z,
      (Disc.const (S.band ⊤)).le_of_rim hy (fun ζ => (hr ζ).lower) z,
      hy.le_of_rim (.const (S.band ⊥)) (fun ζ => (hr ζ).upper) z,
      hy.length_of_rim (fun ζ => (hr ζ).size) z⟩
  exact unique fy (fit z) (pairs_disc hy hu (fun ζ => by rw [eq]; exact pair _) z) (pair z)

-- HorizontalExtension on a ShrinkingDisk disk. The pad argument EMERGE gives a WHolo family

-- and uses uniqueness via slots.
set_option maxHeartbeats 800000 in
theorem flow (hl : ∀ i, Liftable (S.x i)) (hd : VeroneseDisk S.x)
    {g} (hg : ShrinkingDisk M.U (weight p) g) :
    Disc (fun z => push (matrixGerm M.U fun i => g i (z i)) (S.atDeg p)) := by
  obtain ⟨x, hx, hseed⟩ := seeds hl hd
  obtain ⟨v, hv⟩ := exists_pairs (S.band p)
  obtain ⟨u, hu, near⟩ := emerge hseed (marked hv) (test (pairs_copies hx) hv) hg
  have gl z := nearGL (hg.tendsto z)
  have cont : ∀ᶠ i in M.U, Continuous (fun z : ClosedUnitDisc => g i z) :=
    hg.horiz.mono fun _ h => h.continuousOn.domRestrict
  exact disc ((HasContinuousRep.const (S.band p)).push_vary (g := fun i (z : ClosedUnitDisc) => g i z) cont)
    (fun z => S.fits_push p (gl z)) hu
    (fun z => (hv.push (S.band p) (gl z)).of_negligible (near z))

end Stack
end

open FullRegister

theorem HorizontalExtension.of_estimates [DigitScale.Facts] [Microstates.RepDistance] [Microstates.GLAction] [Microstates.Paired] :
    HorizontalExtension := by
  intro _ _ ι M d x hd ha ht hm hl hn hs
  let : NeZero d := ⟨hd⟩
  let S : Stack M d := ⟨x, ha, fun i => (ht i).band, hm, hn⟩
  intro α _ _ p g hg
  exact S.flow (p := p) hl hs hg

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
