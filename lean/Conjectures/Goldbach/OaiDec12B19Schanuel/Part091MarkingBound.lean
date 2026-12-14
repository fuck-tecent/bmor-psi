import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Matrix.Composition
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Calibration
section

/-!
# Calibration for meromorphic frames

Geometry-to-analysis contract for meromorphic frames on an affine
punctured line (assembly node `DiskCalibration`).

To apply, work with one thermal scale, at fixed height parameter H, over one
finite cover A trivializing label monodromy. Specify marked endpoints p,q
in a compact core (tiny neighborhoods of P,Q). To control a jet between
the two points via `Leakage.AnalyticData`, it will suffice to supply
return disks satisfying a boundary-annulus condition, with a test (e.g. a
thermal disk witness) on the corresponding masks. Geometry here means
ordinary holomorphic disks and local flat markings; no disk tree or PDEs.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

open Curves
open Meromorphic (Point)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {A : Cover L}

/-- Specifying a lifted disk for Cauchy return. One cloud index. -/
structure Following {Z : Type} (p r : Point A Z) (u : ℂ → ℂ)
    (good : Set Circle) (perm : Circle → Equiv.Perm Z)
    (lift : ℂ → Point A Z) : Prop where
  coord : ∀ t ∈ closedBall (0:ℂ) 1, (lift t).z = u t
  flat : ∀ t ∈ closedBall (0:ℂ) 1, ∀ᶠ t' in 𝓝 t, lift t' = (lift t).move (u t')
  start : lift 0 = r.move (u 0)
  exit : ∀ t ∈ good, lift t = (p.move (u t)).shift (perm t)

variable {ι : Type} {w : ThermalScale ι}

abbrev EndpointFamily (A : Cover L) (V : ThermalReg w) := ∀ i, Point A (V i)

/-- Cauchy return disk, centered at a nominal z near one
endpoint (r = p or q) and with a hole around P. Marking consistency
is checked eventually; exit equations on `m.good` are exact. -/
structure MarkedDisk {V : ThermalReg w} (H : ℝ) (P : ℂ) (p r : EndpointFamily A V)
    (z : ℂ) (m : Mask V) (u : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ u (closedBall 0 1)
  start : u 0 = z
  base : MapsTo u (closedBall 0 1) (Meromorphic.Base L)
  away : ∀ t ∈ closedBall (0:ℂ) 1, exp (-5 * H) ≤ dist (u t) P
  close : ∀ t ∈ m.good, dist (u t) P ≤ exp (-4 * H)
  lifted : ∀ᶠ i in w.U, ∃ l, Following (p i) (r i) u m.good (fun t => m.perm t i) l

/-- Actual cloud endpoints in fixed tight neighborhoods. -/
def NearMarking {V : ThermalReg w} (H : ℝ) (P : ℂ) (p : EndpointFamily A V) : Prop :=
  ∀ᶠ i in w.U, dist (p i).z P ≤ exp (-6 * H)

/-- Endpoint variation. -/
def Drift {V : ThermalReg w} (H : ℝ) (P : ℂ) (p p' : EndpointFamily A V) : Prop :=
  NearMarking H P p' ∧ ∀ᶠ i in w.U, (p i).move (p' i).z = p' i

/-- Geometry-and-test input. Both sources of return disks are
needed; for each, a slim compact family of queried centers suffices.
The mask records boundary label transformations, so thermal tests can
mention it alone and needn't track the lift explicitly. -/
structure Ports {V : ThermalReg w} (H : ℝ) (P Q : ℂ) (p q : EndpointFamily A V)
    (test : Bool → Mask V → Prop) : Prop where
  height : 4 ≤ H
  coreX : Meromorphic.Core L H P
  coreY : Meromorphic.Core L H Q
  nearX : NearMarking H P p
  nearY : NearMarking H Q q
  fromX (z : ℂ) : dist z P ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
    ∃ m u, test false m ∧ MarkedDisk H P p p z m u
  fromY (z : ℂ) : dist z Q ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
    ∃ m u, test true m ∧ MarkedDisk H P p q z m u

/-- Band allowance at endpoints. -/
def BandOK {V : ThermalReg w} (p q : EndpointFamily A V) (band : ∀ i, Band (V i)) : Prop :=
  ∀ᶠ i in w.U, 1 ∈ band i ∧ Meromorphic.Band (p i) (p i) ≤ band i ∧ Meromorphic.Band (p i) (q i) ≤ band i

lemma NearMarking.drift {V : ThermalReg w} {H : ℝ} {P : ℂ} {p : EndpointFamily A V} (h : NearMarking H P p) :
    Drift H P p p :=
  ⟨h, .of_forall fun i => (p i).move_self⟩

/-- Calibration interface constructor. The finite menu is uniform in
mode count, band, and tight endpoint motions. -/
structure DiskCalibration : Prop where
  deck {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}
      {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {A : Cover L} (hA : 0 < A.deg)
      {H : ℝ} {P Q : ℂ} {p q : EndpointFamily A V} {test : Bool → Mask V → Prop}
      (ports : Ports H P Q p q test) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      ∀ (D : ι → ℕ) (band : ∀ i, Band (V i)) (η : ℝ) (p' q' : EndpointFamily A V),
        BandOK p q band → 0 < η → (∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) →
        Drift H P p p' → Drift H Q q q' →
        Nonempty (AnalyticData V D band η H menu
          (fun i => Meromorphic.exactTransport (p' i) (q' i) (D i)))

variable {V : ThermalReg w} {H : ℝ} {P Q : ℂ} {p q : EndpointFamily A V}

lemma nearMarking_of_tendsto (H : ℝ) (h : Tendsto (fun i => (p i).z) w.U (𝓝 P)) :
    NearMarking H P p :=
  (Metric.tendsto_nhds.mp h _ (Real.exp_pos _)).mono fun _ hi => hi.le

lemma bandOK_top (p q : EndpointFamily A V) : BandOK p q (fun _ => ⊤) :=
  .of_forall fun _ => ⟨Submodule.mem_top, le_top, le_top⟩

/-- Specialization without motion. -/
lemma DiskCalibration.deck_fixed (diskCalibration : DiskCalibration) (hA : 0 < A.deg)
    {test : Bool → Mask V → Prop} (ports : Ports H P Q p q test)
    (D : ι → ℕ) (band : ∀ i, Band (V i)) (η : ℝ) (hband : BandOK p q band) (hη : 0 < η)
    (hD : ∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      Nonempty (AnalyticData V D band η H menu (fun i => Meromorphic.exactTransport (p i) (q i) (D i))) := by
  obtain ⟨menu, ok, go⟩ := diskCalibration.deck hA ports
  exact ⟨menu, ok, go D band η p q hband hη hD ports.nearX.drift ports.nearY.drift⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Radial
section

/-!
# Disk operations on stacked evaluations

Two finite-dimensional analytic moves for Leakage calibration.
The hypotheses require just a calm row (analytic and sup norm at most one).
Each constructs a disk whose boundary consists of simultaneous evaluations on
the outer circle, up to unitary transformations.

* `Calm.extract`: extract a jet at disk center.
* `Calm.compress`: reach simultaneous evaluations on the inner disk
  at disk center, gaining a Schwarz factor on the high rows.

Start with radial samples f(tzⱼ). Mix by unitary U, rowwise divide
by powers of t. For extraction U is Fourier, z are roots of unity.
For compression z arbitrary, chosen so r zⱼ are the desired evaluation
points (r = exp(-H)). Gram–Schmidt on vectors of powers yields a
triangular moment rule; divide out powers J on high rows i ≥ J.

Compression also bends each radial line in high jets so that boundary
values depend only on unit-circle samples. Replace zⱼ by
`sandwich zⱼ (u t)`, where u is a Blaschke product vanishing
to very high order at zero and also at r. Then the sifted matrix changes by
a removable correction (`analytic_bend`). Finally recenter at r.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

variable {d : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

structure Lens (f : ℂ → ModeRow Z d) (B : ℂ → ModeMat Z d) : Prop where
  analytic : AnalyticOnNhd ℂ B (closedBall 0 1)
  norm_le : ∀ w, ‖w‖ ≤ 1 → ‖B w‖ ≤ Real.sqrt d
  boundary : ∀ w, ‖w‖ = 1 → ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) ∧
    ∃ U ∈ unitaryGroup (Fin d) ℂ, B w = (U ⊗ₖ 1) * rows (fun j => f (z j))

variable {f : ℂ → ModeRow Z d}

lemma analytic_disk_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℂ → E} (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    {b : ℝ} (h : ∀ w, ‖w‖ = 1 → ‖u w‖ ≤ b) :
    ∀ w, ‖w‖ ≤ 1 → ‖u w‖ ≤ b := by
  intro w hw
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := 1)) (DifferentiableOn.diffContOnCl ?_) ?_ ?_
  · rw [isClosed_closedBall.closure_eq]
    exact hu.differentiableOn
  · rw [frontier_closedBall _ one_ne_zero]
    exact fun w hw => h _ (mem_sphere_zero_iff_norm.mp hw)
  · simpa [isClosed_closedBall.closure_eq] using hw

private lemma Lens.of_rim (hf : Calm f) {B : ℂ → ModeMat Z d}
    (ha : AnalyticOnNhd ℂ B (closedBall 0 1))
    (rim : ∀ w, ‖w‖ = 1 → ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) ∧
      ∃ U ∈ unitaryGroup (Fin d) ℂ, B w = (U ⊗ₖ 1) * rows (fun j => f (z j))) :
    Lens f B := by
  refine ⟨ha, analytic_disk_bound ha ?_, rim⟩
  intro w hw
  obtain ⟨z, hz, U, hU, h⟩ := rim w hw
  have hu : ‖U‖ ≤ 1 := by
    rw [← Matrix.one_mul U, CStarRing.norm_mul_mem_unitary 1 hU]
    exact l2_opNorm_one_le
  have hm : ‖U ⊗ₖ (1 : Matrix Z Z ℂ)‖ ≤ 1 := by
    rw [l2_opNorm_kronecker]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      l2_opNorm_one_le
  rw [h]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans
    (by simpa using norm_rows zero_le_one fun j => hf.norm_le _ (hz j).le))

private lemma diag_unitary {c : Fin d → ℂ} (h : ∀ i, ‖c i‖ = 1) :
    diagonal c ∈ unitaryGroup (Fin d) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [diagonal_mul, Matrix.star_apply, diagonal_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hne
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  · simp [hne, Ne.symm hne]

private lemma Lens.of_powers (hf : Calm f) {B : ℂ → ModeMat Z d}
    (ha : AnalyticOnNhd ℂ B (closedBall 0 1))
    {U : Matrix (Fin d) (Fin d) ℂ} (hu : U ∈ unitaryGroup (Fin d) ℂ) (ord : Fin d → ℕ)
    (rim : ∀ w, ‖w‖ = 1 → ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ = 1) ∧
      B w = (diagonal (fun i => (w ^ ord i)⁻¹) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (z j)))) :
    Lens f B := by
  apply Lens.of_rim hf ha
  intro w hw
  obtain ⟨z, hz, h⟩ := rim w hw
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul] at h
  exact ⟨z, hz, _, mul_mem (diag_unitary (by intro; simp [hw])) hu, h⟩

open Window in
private lemma dft_moment (i k : Fin d) :
    (∑ j, dft d i j * (sample j : ℂ) ^ k.val) = if i = k then (Real.sqrt d : ℂ) else 0 := by
  have hd := i.pos
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt d ≠ 0 by positivity)
  have h := congrArg (fun M => M i k) (dft_mul_conjTranspose d)
  simp only [Matrix.mul_apply, dft_conjTranspose_apply, ← mul_div_assoc, ← Finset.sum_div,
    Matrix.one_apply] at h
  rw [(div_eq_iff hs).mp h]
  simp

open Window in
theorem Calm.extract (hf : Calm f) :
    ∃ B, Lens f B ∧ B 0 = (Real.sqrt d : ℂ) • jet d f := by
  let z : Fin d → ℂ := fun j => ↑(sample j)
  refine ⟨sift f z (dft d) Fin.val, ?_, ?_⟩
  · apply Lens.of_powers hf _ (mem_unitaryGroup_iff.mpr (dft_mul_conjTranspose d)) Fin.val
    · intro w hw
      have hw0 := norm_ne_zero_iff.mp (hw.symm ▸ one_ne_zero)
      exact ⟨fun j => w * z j, by simp [z, hw], sift_ne hw0 ..⟩
    · apply analytic_sift zero_le_one hf.analytic (by simp [z])
      intro i k hk
      have hk' := hk.trans i.isLt
      have hne : i ≠ (⟨k, hk'⟩ : Fin d) := Fin.ne_of_val_ne (Ne.symm hk.ne)
      simpa only [ite_eq_right hne] using dft_moment i ⟨k, hk'⟩
  · ext ⟨i,a⟩ b
    rw [sift_zero (hf.analytic 0 (by simp))]
    simp [z, dft_moment, jet_apply]

open InnerProductSpace in
private lemma triangular (z : Fin d → ℂ) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ,
      ∀ i (k : ℕ), k < i.val → (∑ j, U i j * z j ^ k) = 0 := by
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by simp
  let v : Fin d → EuclideanSpace ℂ (Fin d) :=
    fun k => WithLp.toLp 2 fun j => z j ^ k.val
  let b := gramSchmidtOrthonormalBasis h v
  refine ⟨Matrix.of (fun i j => star (b i j)), mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i k
    simp only [Matrix.mul_apply, of_apply, Matrix.star_apply, star_star, Matrix.one_apply]
    simpa [PiLp.inner_apply, mul_comm] using (orthonormal_iff_ite.mp b.orthonormal i k)
  · intro i k hk
    have hk' : (⟨k, hk.trans i.isLt⟩ : Fin d) < i := hk
    have : inner ℂ (b i) (v ⟨k, hk.trans i.isLt⟩) = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular h v hk'
    simpa [PiLp.inner_apply, mul_comm, v] using this

/-- Removable correction when bending the radial path in a high jet. -/
private lemma analytic_bend {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ × ℂ → E} (hg : AnalyticOnNhd ℂ g ((closedBall (0:ℂ) 1) ×ˢ (closedBall (0:ℂ) 1))) {k : ℕ}
    {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (closedBall (0:ℂ) 1))
    (ub : ∀ t ∈ (closedBall (0:ℂ) 1), ‖u t‖ ≤ ‖t‖ ^ (k+1)) :
    AnalyticOnNhd ℂ (fun t => (t ^ k)⁻¹ • (g (t, u t) - g (t, 0))) (closedBall (0:ℂ) 1) := by
  have h0 : 0 ∈ (closedBall (0:ℂ) 1) := by simp
  have u0 : u 0 = 0 := by simpa using ub 0 h0
  have uD : MapsTo u (closedBall (0:ℂ) 1) (closedBall (0:ℂ) 1) := by
    intro t ht
    exact mem_closedBall_zero_iff.mpr
      ((ub t ht).trans (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp ht)))
  have he : ∀ z ∈ (closedBall (0:ℂ) 1), z ≠ 0 →
      AnalyticAt ℂ (fun t => (t ^ k)⁻¹ • (g (t, u t) - g (t, 0))) z := by
    intro z hz hn
    apply ((analyticAt_id.pow k).inv (pow_ne_zero k hn)).smul
    apply AnalyticAt.sub
    · exact AnalyticAt.comp (g := g) (f := fun t => (t,u t)) (x := z) (hg (z,u z) ⟨hz,uD hz⟩) (analyticAt_id.prod (hu z hz))
    · exact AnalyticAt.comp (g := g) (f := fun t => (t,0)) (x := z) (hg (z,0) ⟨hz,h0⟩) (analyticAt_id.prod analyticAt_const)
  intro z hz
  rcases ne_or_eq z 0 with h | rfl
  · exact he _ hz h
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 one_pos),
      self_mem_nhdsWithin] with z hz hn
    exact (he z hz hn).differentiableAt
  rw [ContinuousAt, u0, sub_self, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨K, s, hs, hK⟩ := (hg (0,0) ⟨h0,h0⟩).contDiffAt.exists_lipschitzOnWith
  have hlim : Tendsto (fun t => (t,u t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds (by simpa [ContinuousAt, u0] using (hu 0 h0).continuousAt)
  have hzlim : Tendsto (fun t : ℂ => (t, (0:ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hb : Tendsto (fun t : ℂ => K * ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds (x := (K : ℝ)) |>.mul (show Tendsto id (𝓝 0) (𝓝 (0:ℂ)) from tendsto_id).norm
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [closedBall_mem_nhds 0 one_pos, hlim hs, hzlim hs] with t ht h h'
  have hl := hK.dist_le_mul (t,u t) h (t,0) h'
  simp only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at hl
  rcases eq_or_ne t 0 with rfl | hn
  · simp [u0]
  rw [norm_smul, norm_inv, norm_pow, ← dist_eq_norm, inv_mul_le_iff₀ (by positivity)]
  refine hl.trans ?_
  rw [mul_left_comm, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (ub t ht) (by positivity)

private abbrev Out (Z : Type) (c : Fin d → ℂ) [DecidableEq Z] : ModeMat Z d :=
  diagonal c ⊗ₖ (1 : Matrix Z Z ℂ)

private lemma out_entry (c : Fin d → ℂ) (M : ModeMat Z d) (a b) :
    (Out Z c * M) a b = c a.1 * M a b := by
  rcases a with ⟨i,a⟩
  have hm : M = rows (fun j => M.submatrix (Prod.mk j) id) := rfl
  nth_rw 1 [hm]
  simp [Out, diag_rows, rows_apply]

/-- Start on any radii; map the boundary circles to unit, jointly. -/
private theorem lens_bend (hf : Calm f)
    {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1)
    {r : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0)
    {U : Matrix (Fin d) (Fin d) ℂ} (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (ord : Fin d → ℕ) (lo : ∀ i, ord i ≤ d)
    (mom : ∀ i (k : ℕ), k < ord i → (∑ j, U i j * z j ^ k) = 0) :
    ∃ B, Lens f B ∧
      (diagonal (fun i => r ^ ord i) ⊗ₖ (1 : Matrix Z Z ℂ)) * B r =
        (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (r * z j)) := by
  have hr' := mem_ball_zero_iff.mpr hr
  let u : ℂ → ℂ := fun t => t ^ (d+1) * discSwap r t
  have ua : AnalyticOnNhd ℂ u (closedBall (0:ℂ) 1) :=
    (analyticOnNhd_id.pow _).mul (discSwap.analytic hr')
  have ub (i) (t : ℂ) (ht : t ∈ (closedBall (0:ℂ) 1)) : ‖u t‖ ≤ ‖t‖ ^ (ord i + 1) := by
    unfold u
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (by positivity)
      (mem_closedBall_zero_iff.mp (discSwap.maps_closedBall hr' ht))).trans ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) (mem_closedBall_zero_iff.mp ht) (Nat.add_le_add_right (lo i) _)
  let g : ℂ × ℂ → ModeMat Z d := fun p =>
    (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (p.1 * sandwich (z j) p.2))
  have g0 (t : ℂ) :
      g (t, 0) = (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (t * z j)) := by
    simp [g, sandwich_zero]
  have ga : AnalyticOnNhd ℂ g ((closedBall (0:ℂ) 1) ×ˢ (closedBall (0:ℂ) 1)) := by
    apply analyticOnNhd_const.mul
    apply analytic_rows
    intro j
    apply hf.analytic.comp (f := fun p : ℂ × ℂ => p.1 * sandwich (z j) p.2)
    · exact fun p hp => analyticAt_fst.mul ((sandwich_analytic _ _ hp.2).comp analyticAt_snd)
    · intro p hp
      exact mem_closedBall_zero_iff.mpr (norm_rad
        (sandwich_le (hz j) (mem_closedBall_zero_iff.mp hp.2))
        (mem_closedBall_zero_iff.mp hp.1))
  let D (t : ℂ) := Out Z (fun i => (t ^ ord i)⁻¹)
  let B (t : ℂ) := sift f z U ord t + D t * (g (t, u t) - g (t, 0))
  have ba : AnalyticOnNhd ℂ B (closedBall (0:ℂ) 1) := by
    apply (analytic_sift zero_le_one hf.analytic hz mom).add
    refine analyticOnNhd_l2.mpr fun a b => ?_
    simp only [D, out_entry, Matrix.sub_apply]
    exact analytic_bend (analyticOnNhd_l2.mp ga a b) ua (ub a.1)
  have be (t : ℂ) (ht : t ≠ 0) : B t = D t * g (t, u t) := by
    have s : sift f z U ord t = D t * g (t, 0) := by rw [g0]; exact sift_ne ht ..
    unfold B
    rw [s, ← mul_add, add_sub_cancel]
  refine ⟨B, Lens.of_powers hf ba hu ord ?_, ?_⟩
  · intro t ht
    have hut : ‖u t‖ = 1 := by
      have hb := discSwap.maps_sphere hr' (mem_sphere_zero_iff_norm.mpr ht)
      simp [u, ht, mem_sphere_zero_iff_norm.mp hb]
    exact ⟨fun j => t * sandwich (z j) (u t), fun j => by
      rw [norm_mul, ht, sandwich_norm (hz j) hut, one_mul],
      be t (norm_ne_zero_iff.mp (ht.symm ▸ one_ne_zero))⟩
  · rw [be r hr0, show u r = 0 by simp [u], ← g0]
    ext a b
    change (Out (d := d) Z _ * (Out (d := d) Z _ * g (r, 0))) a b = _
    rw [out_entry, out_entry, mul_inv_cancel_left₀ (pow_ne_zero _ hr0)]

/-- Recenter at any interior point. -/
lemma Lens.recenter {B : ℂ → ModeMat Z d} (h : Lens f B)
    {r : ℂ} (hr : ‖r‖ < 1) :
    ∃ B', Lens f B' ∧ B' 0 = B r := by
  have hr' := mem_ball_zero_iff.mpr hr
  refine ⟨B ∘ discSwap r, ⟨h.analytic.comp (discSwap.analytic hr')
    (discSwap.maps_closedBall hr'), ?_, ?_⟩, by simp⟩
  · intro w hw
    exact h.norm_le _ (mem_closedBall_zero_iff.mp
      (discSwap.maps_closedBall hr' (mem_closedBall_zero_iff.mpr hw)))
  · intro w hw
    exact h.boundary _ (mem_sphere_zero_iff_norm.mp
      (discSwap.maps_sphere hr' (mem_sphere_zero_iff_norm.mpr hw)))

/-- Simultaneous Schwarz gain on all but a prescribed number of rows,
with unit-circle boundary data. -/
theorem Calm.compress (hf : Calm f) {H : ℝ} (hH : 0 < H) (J : ℕ)
    {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ ≤ exp (-H)) :
    ∃ B, Lens f B ∧ ∃ U ∈ unitaryGroup (Fin d) ℂ,
      (U ⊗ₖ (1 : Matrix Z Z ℂ)) * rows (fun j => f (z j)) =
        (diagonal (fun i : Fin d => if i.val < J then (1 : ℂ) else ↑(exp (-(J * H))))
          ⊗ₖ (1 : Matrix Z Z ℂ)) * B 0 := by
  let r : ℂ := ↑(exp (-H))
  have nr : ‖r‖ = exp (-H) := by simp only [r, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hr : ‖r‖ < 1 := by rwa [nr, Real.exp_lt_one_iff, neg_lt_zero]
  have hr0 : r ≠ 0 := by simp [r]
  let y := fun j => r⁻¹ * z j
  have hy : ∀ j, ‖y j‖ ≤ 1 := by
    intro j
    unfold y
    rw [norm_mul, norm_inv, nr, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hz j
  obtain ⟨U, hu, t⟩ := triangular y
  let ord (i : Fin d) := if i.val < J then 0 else J
  have lo (i) : ord i ≤ i.val := by unfold ord; split <;> omega
  obtain ⟨B, h, e⟩ := lens_bend hf hy hr hr0 hu ord
    (fun i => (lo i).trans i.isLt.le) (fun i k hk => t i k (hk.trans_le (lo i)))
  obtain ⟨B', h', e'⟩ := h.recenter hr
  refine ⟨B', h', U, hu, ?_⟩
  have er (i : Fin d) : r ^ ord i = if i.val < J then 1 else ↑(exp (-(J * H))) := by
    unfold ord
    split
    · exact pow_zero _
    · rw [← mul_neg, Real.exp_nat_mul, Complex.ofReal_pow]
  simp only [er, y, mul_inv_cancel_left₀ hr0] at e
  rw [e', e]

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.ModeLimit
section

/-!
# Leakage on a pointed ultralimit

Eventual vanishing at the moving basepoint lets the leakage function descend to the
ultralimit. Its Lipschitz, convexity and submean bounds persist.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps

open Circuit CAT Presentation Filter MeasureTheory
open scoped Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} (P : RowMaps E.cold)
    (M : ThermalReg w) {A : ThermalReg w} (f : PostMat ((GateSystem.pair M A)))

def modeLeak (x y : E A) : ℝ :=
  P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) y)) f

lemma modeLeak_nonneg (x y : E A) : 0 ≤ P.modeLeak M f x y :=
  dist_nonneg

section

/-- W submean for fixed matrices. -/
lemma modeLeak_wCenter (x y : C(Circle, E A)) :
    P.modeLeak M f (wCenter x) (wCenter y)
      ≤ ∫ z, P.modeLeak M f (x z) (y z) ∂circleMeasure := by
  let c := E.cold M
  let pack (u : C(Circle, E A)) : C(Circle, E ((GateSystem.pair M A))) :=
    ⟨_, (isometry_pack_left c).continuous.comp u.continuous⟩
  have hp (u : C(Circle, E A)) : (Wiring.pack c (wCenter u)) = wCenter (pack u) := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ c)
      u (pack u) fun _ => rfl
  let g := shear ((GateSystem.pair M A)) f
  let v : C(Circle, E ((GateSystem.pair (double w) (GateSystem.pair M A)))) := ⟨_,
    P.wMap_paste.continuous.comp ((pack x).continuous.prodMk (pack y).continuous)⟩
  let v' : C(Circle, E ((GateSystem.pair (double w) (GateSystem.pair M A)))) := ⟨_, (PreservesInterpolation.wMap_run g).continuous.comp v.continuous⟩
  change dist (P.paste ((Wiring.pack c (wCenter x))) ((Wiring.pack c (wCenter y)))) (run g _) ≤ _
  rw [hp, hp, P.wMap_paste.map (pack x) (pack y) v (fun _ => rfl),
    (PreservesInterpolation.wMap_run g).map v v' fun _ => rfl]
  exact dist_wCenter_le v v'

private lemma two_sided {X : Type*} [MetricSpace X] {d : X → X → ℝ}
    (h : ∀ x y x' y', d x y ≤ d x' y' + 2 * max (dist x x') (dist y y')) :
    LipschitzWith 2 (Function.uncurry d) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rw [Prod.dist_eq, Real.dist_eq, abs_sub_le_iff, NNReal.coe_ofNat]
  constructor
  · rw [sub_le_iff_le_add']
    exact h x y x' y'
  · rw [sub_le_iff_le_add', dist_comm x, dist_comm y]
    exact h x' y' x y

variable [ShearLaws]

lemma modeLeak_lip (x y x' y' : E A) :
    P.modeLeak M f x y ≤ P.modeLeak M f x' y' + 2 * max (dist x x') (dist y y') := by
  let c := E.cold M
  simpa only [modeLeak, dist_pack_left] using P.law.lip ((Wiring.pack c x)) ((Wiring.pack c y)) ((Wiring.pack c x')) ((Wiring.pack c y')) f

lemma modeLeak_lipschitz : LipschitzWith 2 (Function.uncurry (P.modeLeak M f)) :=
  two_sided (P.modeLeak_lip M f)

lemma modeLeak_chord (x y x' y' : E A) (t : unitInterval) :
    P.modeLeak M f (chord x x' t) (chord y y' t)
      ≤ (1 - (t : ℝ)) * P.modeLeak M f x y + t * P.modeLeak M f x' y' := by
  rw [modeLeak, (isometry_pack_left _).map_chord, (isometry_pack_left _).map_chord]
  exact P.law.chord ..

end

/-! ## Ultralimit -/

variable {α : Type*}

def EventuallyZeroLeakage (U : Ultrafilter α) (o : α → E A) : Prop :=
  ∀ᶠ n in (U : Filter α), P.modeLeak M f (o n) (o n) = 0

variable {U : Ultrafilter α} {o : α → E A}

/-- Use assuming `EventuallyZeroLeakage`. -/
def limitModeLeak (x y : UL U o) : ℝ :=
  limUnder U fun n => P.modeLeak M f (x.rep n) (y.rep n)

namespace EventuallyZeroLeakage

variable [ShearLaws] {P M f} (hf : P.EventuallyZeroLeakage M f U o)
include hf

-- As in Tail/Transfer.
lemma rep (x y : UL U o) :
    Tendsto (fun n => P.modeLeak M f (x.rep n) (y.rep n)) U
      (𝓝 (P.limitModeLeak M f x y)) := by
  obtain ⟨B, hB⟩ := x.lim_rep.bounded
  obtain ⟨C, hC⟩ := y.lim_rep.bounded
  let q n := P.modeLeak M f (x.rep n) (y.rep n)
  have h : ∀ᶠ n in (U : Filter α), q n ∈ Set.Icc 0 (2 * max B C) := by
    unfold EventuallyZeroLeakage at hf
    filter_upwards [hf, hB, hC] with n hn hB hC
    refine ⟨P.modeLeak_nonneg .., (P.modeLeak_lip M f _ _ (o n) (o n)).trans ?_⟩
    rw [hn, zero_add]
    gcongr
  obtain ⟨v, _, hv⟩ := (isCompact_Icc (a := 0) (b := 2 * max B C)).ultrafilter_le_nhds'
    (U.map q) h
  exact tendsto_nhds_limUnder ⟨v, hv⟩

lemma tendsto {x y : UL U o} {u v : α → E A} (hx : UL.Lim u x) (hy : UL.Lim v y) :
    Tendsto (fun n => P.modeLeak M f (u n) (v n)) U (𝓝 (P.limitModeLeak M f x y)) := by
  apply (hf.rep x y).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => (P.modeLeak_lipschitz M f).dist_le_mul (x.rep n, y.rep n) (u n, v n)) ?_
  simpa [Prod.dist_eq] using ((x.lim_rep.dist hx).max (y.lim_rep.dist hy)).const_mul 2

lemma nonneg (x y : UL U o) : 0 ≤ P.limitModeLeak M f x y :=
  ge_of_tendsto' (hf.rep x y) fun _ => P.modeLeak_nonneg ..

lemma base : P.limitModeLeak M f (UL.base U o) (UL.base U o) = 0 := by
  refine tendsto_nhds_unique (hf.tendsto UL.lim_base UL.lim_base) (tendsto_const_nhds.congr' ?_)
  exact EventuallyEq.symm hf

lemma lip (x y x' y' : UL U o) :
    P.limitModeLeak M f x y ≤ P.limitModeLeak M f x' y' + 2 * max (dist x x') (dist y y') :=
  le_of_tendsto_of_tendsto' (hf.rep x y) ((hf.rep x' y').add
    (((x.lim_rep.dist x'.lim_rep).max (y.lim_rep.dist y'.lim_rep)).const_mul 2))
    fun _ => P.modeLeak_lip ..

lemma lipschitz :
    LipschitzWith 2 (Function.uncurry (P.limitModeLeak M f (U := U) (o := o))) :=
  two_sided hf.lip

lemma chord (x y x' y' : UL U o) (t : unitInterval) :
    P.limitModeLeak M f (CAT.chord x x' t) (CAT.chord y y' t)
      ≤ (1 - (t : ℝ)) * P.limitModeLeak M f x y + t * P.limitModeLeak M f x' y' :=
  le_of_tendsto_of_tendsto'
    (hf.tendsto (x.lim_rep.chord x'.lim_rep tendsto_const_nhds)
      (y.lim_rep.chord y'.lim_rep tendsto_const_nhds))
    (((hf.rep x y).const_mul _).add ((hf.rep x' y').const_mul _))
    fun _ => P.modeLeak_chord ..

open UL

omit hf [ShearLaws] in
private theorem passage {p : α → Circle → ℝ} {g : Circle → ℝ}
    (hp : ∀ n, Continuous (p n)) (hg : Continuous g)
    (h : ∀ {z : α → Circle} {z₀}, Tendsto z U (𝓝 z₀) →
      Tendsto (fun n => p n (z n)) U (𝓝 (g z₀))) :
    Tendsto (fun n => ∫ z, p n z ∂circleMeasure) U (𝓝 (∫ z, g z ∂circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ n in (U : Filter α), ∀ z, dist (p n z) (g z) ≤ ε / 2 := by
    refine compact_test fun z z₀ hz => ?_
    have ht : Tendsto (fun n => p n (z n)) U (𝓝 (g z₀)) :=
      h hz
    exact (ht.dist ((hg.tendsto z₀).comp hz)).eventually
      (ge_mem_nhds (by simpa using half_pos hε))
  filter_upwards [h] with n hn
  rw [dist_eq_norm_sub, ← integral_sub (loop_integrable (hp n)) (loop_integrable hg)]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z => ?_)).trans_lt ?_
  · simpa only [← dist_eq_norm_sub] using hn z
  · simpa using half_lt_self hε

omit hf [ShearLaws] in
private theorem pass₂ [Free U]
    {X : α → Type*} [∀ n, MetricSpace (X n)] [∀ n, Space (X n)] [∀ n, WSpace (X n)]
    {b : ∀ n, X n}
    (k : ∀ n, X n → X n → ℝ) (K : UL U b → UL U b → ℝ)
    (cont : ∀ n, Continuous (Function.uncurry (k n)))
    (cont' : Continuous (Function.uncurry K))
    (map : ∀ n (u v : C(Circle, X n)),
      k n (wCenter u) (wCenter v) ≤ ∫ z, k n (u z) (v z) ∂circleMeasure)
    (lim : ∀ {x y : UL U b} {u v}, Lim u x → Lim v y →
      Tendsto (fun n => k n (u n) (v n)) U (𝓝 (K x y)))
    (x y : C(Circle, UL U b)) :
    K (wCenter x) (wCenter y) ≤ ∫ z, K (x z) (y z) ∂circleMeasure := by
  obtain ⟨u, hu⟩ := exists_limC x
  obtain ⟨v, hv⟩ := exists_limC y
  refine le_of_tendsto_of_tendsto' (lim hu.wCenter hv.wCenter) ?_
    (fun n => map n (u n) (v n))
  let g (z : Circle) := K (x z) (y z)
  let p n (z : Circle) := k n (u n z) (v n z)
  have hg : Continuous g := cont'.comp (x.continuous.prodMk y.continuous)
  have hp (n) : Continuous (p n) :=
    (cont n).comp ((u n).continuous.prodMk (v n).continuous)
  change Tendsto (fun n => ∫ z, p n z ∂circleMeasure) _ (𝓝 (∫ z, g z ∂circleMeasure))
  exact passage hp hg fun hz => lim (hu hz) (hv hz)

-- Same integral argument as Tail/Transfer.
lemma wCenter [Free U] (x y : C(Circle, UL U o)) :
    P.limitModeLeak M f (wCenter x) (wCenter y)
      ≤ ∫ z, P.limitModeLeak M f (x z) (y z) ∂circleMeasure :=
  pass₂ (fun _ => P.modeLeak M f) (P.limitModeLeak M f)
    (fun _ => (P.modeLeak_lipschitz M f).continuous) hf.lipschitz.continuous
    (fun _ => P.modeLeak_wCenter M f) hf.tendsto x y

end EventuallyZeroLeakage

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Lift
section

/-!
# Geometry of lifted disks

Robust finite menus of disks, and choice of the two circle radii.
Auxiliary to the assembly proof of `DiskCalibration`.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {A : Cover L}
variable {H J : ℝ}

lemma e_two : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]

lemma gap (hH : 4 ≤ H) (r s : ℝ) (h : r + H ≤ s) :
    16 * exp r ≤ exp s := by
  have h16 : 16 ≤ exp H := calc
    _ = (2:ℝ)^4 := by norm_num
    _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) e_two _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; simpa using hH
  calc
    _ ≤ exp H * exp r := by gcongr
    _ ≤ _ := by rw [mul_comm, ← Real.exp_add]; exact Real.exp_le_exp.mpr h

def radius (H : ℝ) := exp (-2 * H) / 2

def RadiusOK (H b : ℝ) : Prop := radius H / 2 ≤ b ∧ b ≤ radius H

lemma radius_pos (H : ℝ) : 0 < radius H := half_pos (Real.exp_pos _)

lemma RadiusOK.pos {b : ℝ} (h : RadiusOK H b) : 0 < b :=
  (half_pos (radius_pos H)).trans_le h.1

lemma RadiusOK.upper {b : ℝ} (h : RadiusOK H b) : b ≤ exp (-2 * H) :=
  h.2.trans (half_le_self (Real.exp_pos _).le)

lemma radius_lower (hH : 4 ≤ H) :
    8 * exp (-3 * H) ≤ radius H := by
  unfold radius
  linarith [gap hH (-3*H) (-2*H) (by linarith)]

lemma RadiusOK.lower {b : ℝ} (h : RadiusOK H b) (hH : 4 ≤ H) : exp (-3 * H) ≤ b := by
  linarith [radius_lower hH, Real.exp_pos (-3*H), h.1]

def queried (H : ℝ) (P R : ℂ) : Set ℂ :=
  { z | dist z R ≤ exp (-2 * H) ∧ exp (-3 * H) ≤ dist z P }

lemma compact_queried (H : ℝ) (P R : ℂ) : IsCompact (queried H P R) :=
  (isCompact_closedBall R (exp (-2 * H))).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))

variable {P R : ℂ}

lemma circle (hH : 4 ≤ H) (P : ℂ) {r : ℂ} (hr : dist r R ≤ exp (-6 * H)) :
    ∃ b : ℝ, RadiusOK H b ∧ ∀ z : ℂ, dist z r = b → z ∈ queried H P R := by
  have low := radius_lower hH
  have pos := radius_pos H
  have aux (z : ℂ) (hz : dist z r ≤ radius H) : dist z R ≤ exp (-2 * H) := by
    unfold radius at hz
    linarith [gap hH (-6*H) (-2*H) (by linarith), Real.exp_pos (-6*H), dist_triangle z r R]
  by_cases h : dist r P ≤ radius H * 3 / 4
  · refine ⟨radius H, ⟨half_le_self pos.le, le_rfl⟩, fun z hz => ⟨aux z hz.le, ?_⟩⟩
    linarith [dist_triangle_right z r P]
  · have h2 := half_le_self pos.le
    refine ⟨radius H/2, ⟨le_rfl, h2⟩, fun z hz => ⟨aux z (hz.trans_le h2), ?_⟩⟩
    linarith [dist_triangle_left r P z]

lemma loose (hH : 4 ≤ H) {z : ℂ} (h : dist z P ≤ exp (-6 * H)) :
    z ∈ ball P (exp (-H)) :=
  h.trans_lt (Real.exp_lt_exp.mpr (by linarith))

lemma near_core (hH : 4 ≤ H) {z : ℂ} (core : Core L H P) (h : dist z P ≤ exp (-6 * H)) :
    Core L (H+1) z :=
  core.near (by linarith) (h.trans (Real.exp_le_exp.mpr (by linarith)))

lemma compact_core {s : Set ℂ} (hs : IsCompact s) (h : s ⊆ Meromorphic.Base L) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ z ∈ s, Core L J z := by
  have ev : ∀ᶠ J in atTop, ∀ x ∈ Meromorphic.poles L, ∀ z ∈ s, exp (-J) ≤ dist z x := by
    rw [Finset.eventually_all]
    intro x hx
    have hx' : x ∉ s := fun hxs => h hxs hx
    obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx'
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hd)] with J hJ
    exact fun z hz => le_of_not_gt fun hlt => hb (hlt.trans hJ) hz
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨J, ⟨h0, h1⟩, he⟩ := (((eventually_ge_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C))).and ev).exists
  exact ⟨J, h0, fun z hz => ⟨(hC z hz).trans h1, fun x hx => he x hx z hz⟩⟩

section

variable {Z : Type} {p p' r r' : Point A Z}

/-- Actual endpoints are obtained by flat motion in the tiny ball. -/
structure NearbyMarkings (H : ℝ) (P : ℂ) (p p' : Point A Z) : Prop where
  near : dist p.z P ≤ exp (-6 * H)
  near' : dist p'.z P ≤ exp (-6 * H)
  move : p.move p'.z = p'

lemma NearbyMarkings.via (h : NearbyMarkings H P p p') (hH : 4 ≤ H) (core : Core L H P) {z z' : ℂ}
    (hz : z ∈ ball P (exp (-H))) (hz' : z' ∈ ball P (exp (-H))) :
    (p.move z).move z' = p'.move z' :=
  calc
    _ = p.move z' :=
      p.move_move (convex_ball ..) core.ball (loose hH h.near) hz hz'
    _ = (p.move p'.z).move z' :=
      (p.move_move (convex_ball ..) core.ball (loose hH h.near) (loose hH h.near') hz').symm
    _ = _ := by rw [h.move]

variable {u u' : ℂ → ℂ} {good : Set Circle} {perm : Circle → Equiv.Perm Z}
    {l : ℂ → Point A Z}

lemma refollow (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    (hp : NearbyMarkings H P p p') (hr : NearbyMarkings H R r r')
    (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    (hu' : AnalyticOnNhd ℂ u' (closedBall 0 1))
    (hc : ∀ t ∈ closedBall (0:ℂ) 1, Core L J (u t))
    (hd : ∀ t ∈ closedBall (0:ℂ) 1, u' t ∈ ball (u t) (exp (-J)))
    (h0 : u 0 ∈ ball R (exp (-H))) (h0' : u' 0 ∈ ball R (exp (-H)))
    (hb : ∀ t ∈ good, u t ∈ ball P (exp (-H)))
    (hb' : ∀ t ∈ good, u' t ∈ ball P (exp (-H)))
    (f : Following p r u good perm l) :
    Following p' r' u' good perm (fun t => (l t).move (u' t)) where
  coord t ht := (l t).move_z ((hc t ht).ball (hd t ht))
  flat t ht := by
    have hx : u t ∈ ball (u t) (exp (-J)) := mem_ball_self (Real.exp_pos _)
    have hl : (l t).z ∈ ball (u t) (exp (-J)) := by rwa [f.coord t ht]
    filter_upwards [f.flat t ht,
      (hu t ht).continuousAt.eventually (isOpen_ball.mem_nhds hx),
      (hu' t ht).continuousAt.eventually (isOpen_ball.mem_nhds (hd t ht))] with t' ht' h h'
    rw [ht', (l t).move_move (convex_ball ..) (hc t ht).ball hl h h',
      (l t).move_move (convex_ball ..) (hc t ht).ball hl (hd t ht) h']
  start := by rw [f.start, hr.via hH coreR h0 h0']
  exit t ht := by
    rw [f.exit t ht, Point.shift_move, hp.via hH core (hb t ht) (hb' t ht)]

end

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}

/-- Actual voyage, at one cloud index. -/
structure Leg (i : ι) (H K : ℝ) (p r : Point A (V i)) (z : ℂ) (m : Mask V)
    (u : ℂ → ℂ) (l : ℂ → Point A (V i)) : Prop
    extends Following p r u m.good (fun t => m.perm t i) l where
  center : u 0 = z
  analytic : AnalyticOnNhd ℂ u (closedBall 0 1)
  core : ∀ t ∈ closedBall (0:ℂ) 1, Core L K (u t)
  away : ∀ t ∈ closedBall (0:ℂ) 1, exp (-6 * H) ≤ dist (u t) p.z
  close : ∀ t ∈ m.good, dist (u t) p.z ≤ exp (-3 * H) / 4

lemma robust (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    {z : ℂ} (hz : z ∈ queried H P R) {p r : EndpointFamily A V}
    {m : Mask V} {u : ℂ → ℂ} (v : MarkedDisk H P p r z m u) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℝ, ∀ᶠ i in w.U, ∀ p' r' z' (K : ℝ),
      NearbyMarkings H P (p i) p' → NearbyMarkings H R (r i) r' →
      z' ∈ queried H P R → z' ∈ ball z δ → J ≤ K →
      ∃ u' l', Leg i H K p' r' z' m u' l' := by
  obtain ⟨J, hJ, hc⟩ := compact_core
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn v.analytic.continuousOn)
    v.base.image_subset
  refine ⟨min (exp (-6 * H)) (exp (-(J+1))), lt_min (Real.exp_pos _) (Real.exp_pos _),
    J+1, ?_⟩
  filter_upwards [v.lifted] with i hi
  obtain ⟨l, hl⟩ := hi
  intro p' r' z' K hp hr hz' hd hK
  let u' (t : ℂ) := u t + (z' - z)
  have ha : AnalyticOnNhd ℂ u' (closedBall 0 1) := v.analytic.add analyticOnNhd_const
  have h0 : u' 0 = z' := by simp [u', v.start]
  rw [mem_ball, lt_min_iff] at hd
  have d (t) : dist (u' t) (u t) = dist z' z := by simp [u', dist_eq_norm]
  have close (t : Circle) (ht : t ∈ m.good) : dist (u' t) P ≤ 2 * exp (-4 * H) := by
    have h1 : exp (-6 * H) ≤ exp (-4 * H) := Real.exp_le_exp.mpr (by linarith)
    linarith only [dist_triangle (u' t) (u t) P, v.close t ht, d t, hd.1, h1]
  refine ⟨u', fun t => (l t).move (u' t), ⟨?_, h0, ha, ?_, ?_, ?_⟩⟩
  · apply refollow hH core coreR hp hr v.analytic ha
      (fun t ht => hc _ (mem_image_of_mem _ ht)) _ _ _ _ _ hl
    · intro t ht
      rw [mem_ball, d]
      exact hd.2.trans (Real.exp_lt_exp.mpr (by linarith))
    · rw [v.start]
      exact hz.1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · rw [h0]
      exact hz'.1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · intro t ht
      exact (v.close t ht).trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · intro t ht
      rw [mem_ball]
      linarith only [close t ht, gap hH (-4*H) (-H) (by linarith), Real.exp_pos (-4*H)]
  · intro t ht
    exact ((hc _ (mem_image_of_mem _ ht)).near hJ ((d t).trans_le hd.2.le)).mono hK
  · intro t ht
    linarith only [v.away t ht, gap hH (-6*H) (-5*H) (by linarith),
      Real.exp_pos (-6*H), hd.1, d t, hp.near',
      dist_triangle (u t) (u' t) P, dist_comm (u' t) (u t),
      dist_triangle (u' t) p'.z P]
  · intro t ht
    linarith only [close t ht, gap hH (-6*H) (-3*H) (by linarith),
      gap hH (-4*H) (-3*H) (by linarith), Real.exp_pos (-3*H),
      dist_triangle_right (u' t) p'.z P, hp.near']

def ready (i : ι) (H K : ℝ) (p r : Point A (V i)) (b : ℝ) (menu : Finset (Mask V)) : Prop :=
  RadiusOK H b ∧ ∀ z : ℂ, dist z r.z = b → ∃ m ∈ menu, ∃ u l, Leg i H K p r z m u l

lemma side (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    {test : Mask V → Prop} {p r : EndpointFamily A V}
    (go : ∀ z : ℂ, dist z R ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
      ∃ m u, test m ∧ MarkedDisk H P p r z m u) :
    ∃ menu : Finset (Mask V), (∀ m ∈ menu, test m) ∧
      ∃ J : ℝ, ∀ᶠ i in w.U, ∀ p' r' (K : ℝ),
        NearbyMarkings H P (p i) p' → NearbyMarkings H R (r i) r' → J ≤ K →
        ∃ b, ready i H K p' r' b menu := by
  classical
  choose m u v using fun z : queried H P R => go z z.property.1 z.property.2
  choose δ hd J hj using fun z => robust hH core coreR z.property (v z).2
  obtain ⟨t, ht⟩ := (compact_queried H P R).elim_finite_subcover
    (fun z : queried H P R => ball (z:ℂ) (δ z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, mem_ball_self (hd ⟨z,hz⟩)⟩)
  obtain ⟨M, hM⟩ := (t.image J).exists_le
  refine ⟨t.image m, ?_, M, ?_⟩
  · intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
    exact (v z).1
  · filter_upwards [t.eventually_all.mpr (fun z _ => hj z)] with i hi
    intro p' r' K hp hr hk
    obtain ⟨b, hb, hq⟩ := circle hH P hr.near'
    refine ⟨b, hb, fun z' hz' => ?_⟩
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (ht (hq z' hz'))
    exact ⟨m z, Finset.mem_image_of_mem _ hz,
      hi z hz p' r' z' K hp hr (hq _ hz') h ((hM _ (Finset.mem_image_of_mem _ hz)).trans hk)⟩

section
variable {Z : Type} {p p' r r' : Point A Z}

lemma range_move (p : Point A Z) (x : ℂ) : range (p.move x).mark = range p.mark :=
  (A.monodromy (direct p.base (toU _ x))).symm.surjective.range_comp p.mark

lemma NearbyMarkings.range_eq (h : NearbyMarkings H P p p') : range p'.mark = range p.mark := by
  rw [← h.move, range_move]

lemma band_le [DecidableEq Z]
    (hp : range p'.mark = range p.mark) (hr : range r'.mark = range r.mark) :
    Meromorphic.Band p' r' ≤ Meromorphic.Band p r := by
  apply Submodule.span_mono
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨x', hx⟩ := hp.subset (mem_range_self x)
  obtain ⟨y', hy⟩ := hr.subset (mem_range_self y)
  exact ⟨x', y', by rw [hx, hy]⟩

lemma range_following {u : ℂ → ℂ} {l : ℂ → Point A Z}
    {good : Set Circle} {perm : Circle → Equiv.Perm Z}
    (h : Following p r u good perm l)
    {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 1) : range (l t).mark = range r.mark := by
  trans range (l 0).mark
  · refine (convex_closedBall ..).isPreconnected.induction₂
      (fun x y => range (l x).mark = range (l y).mark)
      ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht (by simp)
    intro x hx
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [h.flat x hx] with y hy
    rw [hy, range_move]
  · rw [h.start, range_move]
end

/-- Fixed-index geometric data, minus the return disks. -/
structure Setup {Z : Type} [DecidableEq Z] (H K : ℝ)
    (p q : Point A Z) (band : Band Z) (a b : ℝ) : Prop where
  height : 4 ≤ H
  depth : H+2 ≤ K
  xCore : Core L (H+1) p.z
  yCore : Core L (H+1) q.z
  one : 1 ∈ band
  xBand : Meromorphic.Band p p ≤ band
  yBand : Meromorphic.Band p q ≤ band
  aOK : RadiusOK H a
  bOK : RadiusOK H b

/-- Compactness and robustness give a robust finite menu,
and hence a *fixed* depth bound `K` for Cauchy arguments. -/
lemma geometry {Q : ℂ} {p q : EndpointFamily A V} {test : Bool → Mask V → Prop}
    (ports : Ports H P Q p q test) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      ∃ K : ℝ, ∀ (p' q' : EndpointFamily A V) (band : ∀ i, Band (V i)),
        Drift H P p p' → Drift H Q q q' → BandOK p q band →
        ∀ᶠ i in w.U, ∃ a b, Setup H K (p' i) (q' i) (band i) a b ∧
          ready i H K (p' i) (p' i) a (menu false) ∧
          ready i H K (p' i) (q' i) b (menu true) := by
  obtain ⟨mx, okx, Jx, ex⟩ := side ports.height ports.coreX ports.coreX ports.fromX
  obtain ⟨my, oky, Jy, ey⟩ := side ports.height ports.coreX ports.coreY ports.fromY
  let K := max (H+2) (max Jx Jy)
  refine ⟨fun b => if b then my else mx, ?_, K, ?_⟩
  · rintro (_|_)
    · exact okx
    · exact oky
  intro p' q' band dp dq hb
  filter_upwards [ports.nearX, ports.nearY, dp.1, dq.1, dp.2, dq.2, hb, ex, ey] with
    i nx ny nx' ny' sx sy hb ex ey
  have hp : NearbyMarkings H P (p i) (p' i) := ⟨nx,nx',sx⟩
  have hq : NearbyMarkings H Q (q i) (q' i) := ⟨ny,ny',sy⟩
  obtain ⟨a, ha⟩ := ex _ _ K hp hp (le_max_of_le_right (le_max_left ..))
  obtain ⟨b, h⟩ := ey _ _ K hp hq (le_max_of_le_right (le_max_right ..))
  refine ⟨a, b, ?_, ha, h⟩
  exact ⟨ports.height, le_max_left ..,
    near_core ports.height ports.coreX nx', near_core ports.height ports.coreY ny',
    hb.1, (band_le hp.range_eq hp.range_eq).trans hb.2.1,
    (band_le hp.range_eq hq.range_eq).trans hb.2.2, ha.1, h.1⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.PermutationSpan
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
namespace Leakage
open Equiv Matrix
open scoped Kronecker

variable {G : Type*} [Monoid G] {Z m : Type} [DecidableEq Z]

/-- Band spanned by permutation matrices. -/
def imageBand (ρ : G →* Perm Z) : Band Z :=
  Submodule.span ℂ (Set.range fun g => (ρ g).pmat ℂ)

namespace imageBand

variable (ρ : G →* Perm Z)

lemma pmat (g : G) : (ρ g).pmat ℂ ∈ imageBand ρ :=
  Submodule.subset_span ⟨g, rfl⟩

lemma one : 1 ∈ imageBand ρ := by simpa using pmat ρ 1

lemma mono {H : Type*} [Monoid H] {ρ : G →* Perm Z} {σ : H →* Perm Z}
    (h : Set.range ρ ⊆ Set.range σ) :
    imageBand ρ ≤ imageBand σ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨t, ht⟩ := h ⟨g, rfl⟩
  exact ⟨t, congrArg (Equiv.pmat ℂ) ht⟩

variable [Fintype Z] {ρ}

lemma mul {a b : Matrix Z Z ℂ}
    (ha : a ∈ imageBand ρ) (hb : b ∈ imageBand ρ) :
    a * b ∈ imageBand ρ := by
  suffices h : imageBand ρ * imageBand ρ ≤ imageBand ρ from
    h (Submodule.mul_mem_mul ha hb)
  rw [imageBand, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  exact ⟨g*h, by simp only [map_mul, pmat_mul_perm]⟩

lemma commute {a : Matrix Z Z ℂ} (ha : a ∈ imageBand ρ) {e : Perm Z}
    (he : ∀ g, Commute e (ρ g)) :
    Commute (e.pmat ℂ) a := by
  refine (Commute.span_left ?_ a ha).symm
  rintro _ ⟨g, rfl⟩
  rw [commute_iff_eq, ← pmat_mul_perm, ← pmat_mul_perm, (he g).eq]

end imageBand

namespace InBand

variable {ρ : G →* Perm Z}

lemma image_kron (u : Matrix m m ℂ) {a : Matrix Z Z ℂ} (ha : a ∈ imageBand ρ) :
    InBand (imageBand ρ) (u ⊗ₖ a) :=
  fun i j => (imageBand ρ).smul_mem (u i j) ha

lemma image_one [DecidableEq m] (ρ : G →* Perm Z) :
    InBand (imageBand ρ) (1 : Matrix (m × Z) (m × Z) ℂ) := by
  rw [← one_kronecker_one]
  exact image_kron 1 (imageBand.one _)

variable [Fintype Z] [Fintype m] {a b : Matrix (m × Z) (m × Z) ℂ}

lemma image_mul (ha : InBand (imageBand ρ) a) (hb : InBand (imageBand ρ) b) :
    InBand (imageBand ρ) (a * b) := by
  intro i j
  change (compRingEquiv m Z ℂ).symm (a * b) i j ∈ _
  rw [map_mul, Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => imageBand.mul (ha i k) (hb k j)

lemma commute_kron [DecidableEq m] (ha : InBand (imageBand ρ) a) {e : Perm Z}
    (he : ∀ g, Commute e (ρ g)) :
    Commute ((1 : Matrix m m ℂ) ⊗ₖ e.pmat ℂ) a := by
  have aux : (compRingEquiv m Z ℂ).symm ((1 : Matrix m m ℂ) ⊗ₖ e.pmat ℂ) =
      Matrix.scalar m (e.pmat ℂ) := by
    ext i j k l
    by_cases hij : i = j <;> simp [Matrix.scalar, hij]
  rw [commute_iff_eq, ← (compRingEquiv m Z ℂ).symm.injective.eq_iff, map_mul, map_mul,
    aux, ← commute_iff_eq, Matrix.scalar_commute_iff]
  ext i j : 1
  exact imageBand.commute (ha i j) he

end InBand

end Leakage

namespace Pattern

open Presentation Leakage Circuit Equiv
open scoped Alphabet

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
variable (X : Type) [Alphabet X]

/-- Lifted permutation on a site-replicated register. -/
def liftPerm (i : ι) : Perm X →* Perm (P.block X i) where
  toFun e := P.embedEquiv e i
  map_one' := rfl
  map_mul' _ _ := rfl

lemma liftPerm_apply (i : ι) (e : Perm X) :
    P.liftPerm X i e = P.embedEquiv e i := rfl

variable {G : Type*} [Monoid G]

/-- Lift a permutation representation. -/
def rep (ψ : G →* Perm X) (i : ι) : G →* Perm (P.block X i) :=
  (P.liftPerm X i).comp ψ

lemma rep_apply (ψ : G →* Perm X) (i : ι) (g : G) :
    P.rep X ψ i g = P.liftPerm X i (ψ g) := rfl

section
variable [CauchyBound] {E : ThermalSystem w} [TightFix E]

lemma ghz_safe_liftPerm (pal : RowMaps E.cold) (X : Type) [Alphabet X] {a b : ℝ} (h : a ≤ b) :
    pal.BandInvariant (fun i => imageBand (P.liftPerm X i)) (P.ghz E X a b) :=
  RowMaps.BandInvariant.of_span pal (P.embedEquiv (X := X) (Y := X))
    (.of_forall fun _ => le_refl _) _ fun e => P.run_embed_ghz E e h

lemma ghz_safe (pal : RowMaps E.cold) (X : Type) [Alphabet X] (ψ : G →* Perm X)
    {a b : ℝ} (h : a ≤ b) :
    pal.BandInvariant (fun i => imageBand (P.rep X ψ i)) (P.ghz E X a b) :=
  (P.ghz_safe_liftPerm pal X h).mono (.of_forall fun _ =>
    imageBand.mono (by rintro _ ⟨g, rfl⟩; exact ⟨ψ g, rfl⟩))

end

variable {X} (M : ThermalReg w)
open scoped Matrix.Norms.L2Operator Kronecker

/-- A relabeling with spectator mode register. -/
def modeEmbed (e : Perm X) : (GateSystem.Gate (GateSystem.pair M (P.block X)) (GateSystem.pair M (P.block X))) :=
  (GateSystem.par idG (P.embed e))

lemma modeEmbed_mat (e : Perm X) (i : ι) :
    (P.modeEmbed M e).mat i = (1 : Matrix (M i) (M i) ℂ) ⊗ₖ (P.liftPerm X i e).pmat ℂ := rfl

lemma modeEmbed_inv (e : Perm X) : P.modeEmbed M e⁻¹ = invG (P.modeEmbed M e) := rfl

lemma run_modeEmbed {E : ThermalSystem w} (e : Perm X) (x : E M) (y : E (P.block X)) :
    run (P.modeEmbed M e) ((Wiring.pack x y)) = (Wiring.pack x (run (P.embed e) y)) := by
  rw [modeEmbed, run_par, run_id]

lemma modeEmbed_bound (e : Perm X) : Bound w (P.modeEmbed M e).mat 0 :=
  ((bound_one w (N := M.idx)).kronecker (bound_pmat w (fun i => P.liftPerm X i e))).mono
    (by simp)

lemma modeEmbed_image (ψ : G →* Perm X) (g : G) (i : ι) :
    InBand (imageBand (P.rep X ψ i)) ((P.modeEmbed M (ψ g)).mat i) :=
  InBand.image_kron 1 (imageBand.pmat (P.rep X ψ i) g)

lemma modeEmbed_commute (ψ : G →* Perm X) (e : Perm X)
    (he : ∀ g, Commute e (ψ g)) (i : ι)
    {a : Matrix (((GateSystem.pair M (P.block X))) i) (((GateSystem.pair M (P.block X))) i) ℂ}
    (ha : InBand (imageBand (P.rep X ψ i)) a) :
    Commute ((P.modeEmbed M e).mat i) a :=
  ha.commute_kron (fun g => (he g).map (P.liftPerm X i))

end Pattern
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Ultralimit
section

/-!
# The Cauchy estimate lifted to ultralimits

The mask return tests restrict to finitely many masks, each involving only
finitely many different permutations. If the tests hold at an ultralimit point,
they hold with slightly larger allowances on representatives, so
`CauchyBound` bounds leakage. In particular:

* No tightness assumption on the representatives; tail fees at the ultralimit
  suffice.
* No need for a full door action on the pointed component; we only require that
  the specified visits to good arcs lie there.
* We keep the conclusion *uniform over targets* satisfying `AnalyticData`, as
  would be useful e.g. if matrices vary along the ultrafilter.
* There is no need to define leakage on the ultralimit.

See `RowMaps.eventually_estimate`.
-/
section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Set
open scoped Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {V : ThermalReg w}
  {ν : Type*} {U : Ultrafilter ν} [UL.Free U] {base : ν → E V}

namespace Mask

def LiftSuccess (m : Mask V) (x y : UL U base) (B τ ω : ℝ) : Prop :=
  ∃ visit : Circle → UL U base, m.Success x y visit B τ ω ∧
    ∀ z ∈ m.good, UL.Lim (fun n => run (MatrixIso.perm (m.perm z)) (x.rep n)) (visit z)

variable {m : Mask V} {x y : UL U base} {B τ ω : ℝ} {xx yy : ν → E V}

/-- Build `LiftSuccess` using any representatives. -/
lemma Success.liftSuccess (hx : UL.Lim xx x) {visit : Circle → UL U base}
    (hs : m.Success x y visit B τ ω)
    (hv : ∀ z ∈ m.good, UL.Lim (fun n => run (MatrixIso.perm (m.perm z)) (xx n)) (visit z)) :
    m.LiftSuccess x y B τ ω :=
  ⟨_, hs, fun z hz => (hv z hz).congr_dist (by simpa using hx.dist x.lim_rep)⟩

lemma LiftSuccess.eventually_success (h : m.LiftSuccess x y B τ ω)
    (hx : UL.Lim xx x) (hy : UL.Lim yy y)
    {B' τ' : ℝ} (hB : B < B') (hτ : τ < τ') :
    ∀ᶠ n in (U : Filter ν), m.Success (xx n) (yy n)
      (fun z => run (MatrixIso.perm (m.perm z)) (xx n)) B' τ' ω := by
  obtain ⟨v, ⟨hω, f, hf, hs, hv⟩, hl⟩ := h
  obtain ⟨ff, hff⟩ := UL.exists_limC f
  have he : ∀ᶠ n in (U : Filter ν), ∀ p ∈ m.perm '' m.good, ∀ z ∈ m.good,
      m.perm z = p → dist (ff n z) (run (MatrixIso.perm p) (xx n)) ≤ τ' := by
    apply (eventually_all_finite m.finite).2
    rintro _ ⟨a, ha, rfl⟩
    have l : UL.Lim (fun n => run (MatrixIso.perm (m.perm a)) (xx n)) (v a) :=
      (hl a ha).congr_dist (by simpa using x.lim_rep.dist hx)
    have d := hff.tendstoUniformly_dist l.limC_const f.continuous continuous_const
    filter_upwards [Metric.tendstoUniformly_iff.mp d _ (sub_pos.mpr hτ)] with n hn z hz eq
    have : v z = v a := (eq ▸ hl z hz : UL.Lim _ _).unique (hl a ha)
    specialize hv z hz
    rw [this] at hv
    specialize hn z
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  filter_upwards [he, (hff.wCenter.dist hy).eventually_lt_const (hf.trans_lt hτ),
    hff.eventually_lt hx.limC_const (fun z => (hs z).trans_lt hB)] with n he hc hb
  exact ⟨hω, ff n, hc.le, fun z => (hb z).le, fun z hz => he _ ⟨z,hz,rfl⟩ z hz rfl⟩

end Mask

theorem RowMaps.eventually_estimate [CauchyBound] [TightFix E] [HasHol E]
    [∀ A, Tail (E A)] (P : RowMaps E.cold) (tail : P.Tailed tailNorm)
    {η t T B ζ τ ω : ℝ} (q : ErrorBudget η t T B ζ τ ω)
    {menu : Bool → Finset (Mask V)}
    {o x y : UL U base}
    (short : tailNorm x o t ≤ η/2)
    (deep : tailNorm x o T ≤ ζ/2)
    (liftSuccess : ∀ b, ∀ m ∈ menu b, m.LiftSuccess x (if b then y else x) (B/2) (τ/2) ω)
    {oo xx yy : ν → E V}
    (ho : UL.Lim oo o) (hx : UL.Lim xx x) (hy : UL.Lim yy y) :
    ∀ᶠ n in (U : Filter ν), ∀ {D : ι → ℕ} [∀ i, NeZero (D i)]
      {band : ∀ i, Band (V i)} {H : ℝ} {target : ∀ i, ModeMat (V i) (D i)},
      AnalyticData V D band η H menu target → Tuned w D η H → P.BandInvariant band (oo n) →
      P.leak ((Wiring.pack (E.cold (mode w D)) (xx n))) ((Wiring.pack (E.cold (mode w D)) (yy n))) target ≤ 10^6 * η := by
  have h : ∀ᶠ n in (U : Filter ν), ∀ b, ∀ m ∈ menu b,
      m.Success (xx n) (if b then yy n else xx n)
        (fun z => run (MatrixIso.perm (m.perm z)) (xx n)) B τ ω := by
    refine eventually_all.mpr fun b => (eventually_all_finite (menu b).finite_toSet).mpr ?_
    intro m hm
    apply (liftSuccess b m hm).eventually_success hx _ (half_lt_self q.B_pos)
      (half_lt_self q.tau_pos)
    cases b
    · exact hx
    · exact hy
  filter_upwards [h,
    (hx.tailNorm ho t).eventually_lt_const (short.trans_lt (half_lt_self q.eta_pos)),
    (hx.tailNorm ho T).eventually_lt_const (deep.trans_lt (half_lt_self q.zeta_pos))]
    with n success h₁ h₂ D _ band H target blue tune safe
  apply CauchyBound.estimate P tail blue tune q (oo n) (xx n) (yy n) safe _ _ success
  · exact max_le h₁.le ((tailNorm_comm ..).trans_le h₁.le)
  · exact max_le h₂.le ((tailNorm_comm ..).trans_le h₂.le)

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Meromorphic
section

/-!
# Meromorphic estimates for disk calibration

Build a damped meromorphic section and the two chart functions
(`Chart.psi`, `Chart.g`, `Chart.F`); analytic and size estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {A : Cover L}
variable {H J : ℝ}

variable {Z : Type} [Fintype Z] [DecidableEq Z]

structure Chart (H K : ℝ) (p q : Point A Z) (band : Band Z)
    (a b B : ℝ) (D : ℕ) : Prop extends Setup H K p q band a b where
  laws : Meromorphic.TransportLaws A Z
  hB : 0 ≤ B
  bounds : Meromorphic.TransportBounds A (H+1) K B Z

namespace Chart

variable {K : ℝ} {p q : Point A Z} {band : Band Z} {a b B : ℝ} {D : ℕ}
    (c : Chart H K p q band a b B D)

-- Explicit dummy chart argument on basic definitions for shorter form.
def damp (_c : Chart H K p q band a b B D) : ℂ := (exp (-(B + 1300*H*D + 1)) : ℝ)

def reduce (_c : Chart H K p q band a b B D) : ℂ := (exp (-10*H*D) : ℝ)
def weight (t : ℂ) := c.damp * ((t - p.z)^(2*D))⁻¹

/-- Damped meromorphic section. Use when `w.z = t` away from the pole. -/
def psi (t : ℂ) (w : Point A Z) : ModeRow Z D :=
  c.weight t • Meromorphic.sheetTransport p q.z D w

def corr (t : ℂ) (j : Fin D) : ℂ := c.weight t * (t - q.z)^j.val

/-- Source: subtract model at p before dividing by the pole power. -/
def g (z : ℂ) : ModeRow Z D :=
  c.damp • strip (2*D)
    (fun t => Meromorphic.sheetTransport p q.z D (p.move (p.z + t)) -
      ribbon Z (fun j => (p.z + t - q.z)^j.val)) (z * a)

/-- Target: keep the undivided sheet transport for a clean jet. -/
def F (z : ℂ) : ModeRow Z D :=
  (c.damp * c.reduce) • Meromorphic.sheetTransport p q.z D (q.move (q.z + z*b))

/-- Row scaling recovering the target jet. -/
def diag (j : Fin D) : ℂ := (c.damp * c.reduce * (b:ℂ)^j.val)⁻¹

def cut (t : ℂ) := c.reduce * (t - p.z)^(2*D)

lemma norm_damp : ‖c.damp‖ = exp (-(B + 1300*H*D + 1)) := by
  rw [damp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma norm_reduce : ‖c.reduce‖ = exp (-10*H*D) := by
  rw [reduce, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma half_bound {s : ℝ} (h : s ≤ -1) : exp s ≤ 1 / 2 := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) e_two

lemma pow_bound {t r : ℝ} (ht : 0 ≤ t) (h : t ≤ exp r) (n : ℕ) :
    t^n ≤ exp (n*r) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ ht h n

lemma inv_pow_bound {t r : ℝ} (h : exp r ≤ t) (n : ℕ) :
    (t^n)⁻¹ ≤ exp (-(n*r)) := by
  rw [Real.exp_neg, Real.exp_nat_mul]
  exact inv_anti₀ (pow_pos (Real.exp_pos _) _) (pow_le_pow_left₀ (Real.exp_pos _).le h n)

variable {t : ℂ}
lemma dist_bound (hH : 4 ≤ H) {x y : ℂ} (hx : Core L (H+1) x) (hy : Core L (H+1) y)
    (ht : dist t x ≤ 1) : dist t y ≤ exp (3 * H) := by
  have h1 := gap hH (H+1) (3*H) (by linarith)
  have h2 : 1 ≤ exp (H+1) := Real.one_le_exp (by linarith)
  linarith only [dist_triangle t x y, dist_le_norm_add_norm x y, ht, hx.1, hy.1, h1, h2]

lemma norm_weight (away : exp (-6*H) ≤ dist t p.z) :
    ‖c.weight t‖ * max 1 (dist t p.z ^ (2*D)) ≤ exp (-(B + 1288*H*D + 1)) := by
  rw [weight, norm_mul, c.norm_damp, norm_inv, norm_pow, ← dist_eq_norm, mul_assoc]
  have h : (dist t p.z ^ (2*D))⁻¹ * max 1 (dist t p.z ^ (2*D)) ≤
      exp (-(((2*D : ℕ) : ℝ) * (-6*H))) := by
    rcases max_choice 1 (dist t p.z ^ (2*D)) with e|e
    · rw [e, mul_one]
      exact inv_pow_bound away _
    · rw [e, inv_mul_cancel₀ (pow_ne_zero _ ((Real.exp_pos _).trans_le away).ne')]
      exact Real.one_le_exp (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [c.height])))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_of_eq
  push_cast
  congr 1
  ring

lemma norm_psi (away : exp (-6*H) ≤ dist t p.z)
    (w : Point A Z) (hw : w.z = t) (core : Core L K t) :
    ‖c.psi t w‖ ≤ 1 / 2 := by
  subst t
  rw [psi, norm_smul]
  have h := c.bounds.norm_sheetTransport p q.z D w c.xCore c.yCore.1 core
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (c.norm_weight away) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply half_bound
  have hH : 1000*(H+1) ≤ 1288*H := by linarith [c.height]
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) D)]

lemma corr_small (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) (j : Fin D) :
    ‖c.corr t j‖ ≤ exp (-D - 1 : ℝ) := by
  rw [corr, norm_mul, norm_pow, ← dist_eq_norm]
  have hw := (le_mul_of_one_le_right (norm_nonneg _) (le_max_left ..)).trans (c.norm_weight away)
  apply (mul_le_mul hw
    (pow_bound dist_nonneg (dist_bound c.height c.xCore c.yCore near) j.val)
    (pow_nonneg dist_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hj : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
  have h1 := mul_le_mul_of_nonneg_right hj (show 0 ≤ H by linarith [c.height])
  have h2 := mul_le_mul_of_nonneg_right c.height (Nat.cast_nonneg (α := ℝ) D)
  linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) D, c.hB]

lemma corr_one (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) (j : Fin D) :
    ‖c.corr t j‖ ≤ 1 :=
  (c.corr_small away near j).trans (Real.exp_le_one_iff.mpr (by linarith))

lemma ribbon_half (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) :
    ‖ribbon Z (c.corr t)‖ ≤ 1 / 2 := by
  apply (norm_ribbon (Real.exp_pos _).le (c.corr_small away near)).trans
  rw [Fintype.card_fin]
  have hD : Real.sqrt D ≤ exp D := by
    apply le_trans _ (Real.add_one_le_exp D)
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  apply (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact half_bound (by linarith)

lemma cut_one (near : dist t q.z ≤ 1) : ‖c.cut t‖ ≤ 1 := by
  rw [cut, norm_mul, norm_pow, ← dist_eq_norm, c.norm_reduce]
  apply (mul_le_mul_of_nonneg_left
    (pow_bound dist_nonneg (dist_bound c.height c.yCore c.xCore near) (2*D))
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  have hH : 0 ≤ H := by linarith [c.height]
  linarith only [mul_nonneg hH (Nat.cast_nonneg (α := ℝ) D)]

lemma norm_diag (j : Fin D) : ‖c.diag j‖ ≤ exp (B + 1313*H*D + 1) := by
  rw [diag, norm_inv, norm_mul, norm_mul, c.norm_reduce, c.norm_damp, norm_pow,
    Complex.norm_of_nonneg c.bOK.pos.le, ← Real.exp_add, mul_inv, ← Real.exp_neg]
  apply (mul_le_mul_of_nonneg_left (inv_pow_bound (c.bOK.lower c.height) j.val)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hj : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ H by linarith [c.height])]

variable {z : ℂ}

omit [Fintype Z] [DecidableEq Z] in
lemma nz (away : exp (-6*H) ≤ dist t p.z) : t - p.z ≠ 0 :=
  sub_ne_zero.mpr (dist_pos.mp ((Real.exp_pos _).trans_le away))

lemma psi_source (away : exp (-6*H) ≤ dist t p.z) (ht : t = p.z + z*a) :
    c.psi t (p.move t) = c.g z + ribbon Z (c.corr t) := by
  have h : z * (a:ℂ) = t - p.z := by rw [ht]; abel
  have hr : ribbon Z (c.corr t) =
      c.weight t • ribbon Z (fun j : Fin D => (t - q.z)^j.val) :=
    (smul_ribbon _ _).symm
  rw [hr, g, h, strip_ne (nz away), add_sub_cancel .., smul_smul, ← weight,
    smul_sub, sub_add_cancel, psi]

lemma cut_psi (away : exp (-6*H) ≤ dist t p.z) (ht : t = q.z + z*b) :
    c.F z = c.cut t • c.psi t (q.move t) := by
  have eq : c.cut t * c.weight t = c.damp * c.reduce := by
    rw [cut, weight, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ (nz away)),
      mul_one, mul_comm]
  rw [F, ← ht, psi, smul_smul, eq]

lemma psi_shift (w : Point A Z) (e : Equiv.Perm Z) :
    c.psi t (w.shift e) = e.pmat ℂ * c.psi t w := by
  rw [psi, c.laws.sheetTransport_shift, psi, Matrix.mul_smul]

lemma psi_band {w : Point A Z} (hw : Meromorphic.Band p w ≤ band) : InRow band (c.psi t w) :=
  InRow.smul (fun j => hw (c.laws.sheetTransport_band p q.z D w j)) _

include c in
lemma sheetTransport_chart (r : Point A Z) {s : ℝ} (hs : RadiusOK H s)
    (hr : Core L (H+1) r.z) :
    AnalyticOnNhd ℂ (fun t => Meromorphic.sheetTransport p q.z D (r.move (r.z+t))) (closedBall 0 s) := by
  intro t ht
  have ht' : r.z + t ∈ ball r.z (exp (-(H+1))) := by
    rw [mem_ball, add_comm r.z, dist_add_self_left]
    exact ((mem_closedBall_zero_iff.mp ht).trans hs.upper).trans_lt
      (Real.exp_lt_exp.mpr (by linarith [c.height]))
  have seg := ((convex_ball ..).segment_subset (mem_ball_self (Real.exp_pos _)) ht').trans hr.ball
  exact (c.laws.analytic_sheetTransport p q.z D r seg).comp (f := fun t => r.z + t)
    (analyticAt_const.add analyticAt_id)

lemma maps_scale {s : ℝ} (hs : 0 < s) :
    MapsTo (fun z : ℂ => z * s) (closedBall 0 1) (closedBall 0 s) :=
  fun _ hz => mem_closedBall_zero_iff.mpr
    (norm_rad (Complex.norm_of_nonneg hs.le).le (mem_closedBall_zero_iff.mp hz))

lemma analytic_F : AnalyticOnNhd ℂ c.F (closedBall 0 1) :=
  analyticOnNhd_const.smul ((c.sheetTransport_chart q c.bOK c.yCore).comp
    (analyticOnNhd_id.mul analyticOnNhd_const) (maps_scale c.bOK.pos))

lemma analytic_g : AnalyticOnNhd ℂ c.g (closedBall 0 1) := by
  unfold g
  refine analyticOnNhd_const.smul (AnalyticOnNhd.comp (g := strip _ _) ?_
    (analyticOnNhd_id.mul analyticOnNhd_const) (maps_scale c.aOK.pos))
  apply analytic_strip
  · refine (c.sheetTransport_chart p c.aOK c.xCore).sub (analyticOnNhd_l2.mpr ?_)
    intro i j t _
    exact ((((analyticAt_const.add analyticAt_id).sub analyticAt_const).pow j.1.val).mul
      analyticAt_const)
  · intro i j k hk
    simp only [Matrix.sub_apply, ribbon, of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    exact c.laws.principal p q.z D i j k hk

omit [DecidableEq Z] in
lemma isClosed_row (band : Band Z) (D : ℕ) :
    IsClosed {M : ModeRow Z D | InRow band M} := by
  let S : Submodule ℂ (ModeRow Z D) :=
    { carrier := {M | InRow band M}
      zero_mem' := fun _ => band.zero_mem
      , add_mem' := fun h k j => band.add_mem (h j) (k j)
      smul_mem' := fun r _ h => InRow.smul h r }
  exact S.closed_of_finiteDimensional

lemma g_band (z : ℂ) : InRow band (c.g z) := by
  have aux (z : ℂ) (hz : z ≠ 0) : InRow band (c.g z) := by
    rw [g, strip_ne (mul_ne_zero hz (Complex.ofReal_ne_zero.mpr c.aOK.pos.ne'))]
    refine ((InRow.sub (fun j => ?_) (inRow_ribbon c.one _)).smul _).smul _
    exact c.xBand (band_le rfl (range_move p _) (c.laws.sheetTransport_band p q.z D _ j))
  rcases ne_or_eq z 0 with hz|rfl
  · exact aux z hz
  · have cont := (c.analytic_g 0 (by simp)).continuousAt
    exact (isClosed_row band D).mem_of_tendsto
      (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (eventually_mem_nhdsWithin.mono (fun z hz => aux z hz))

lemma diag_jet :
    Meromorphic.exactTransport p q D = (diagonal c.diag ⊗ₖ 1) * jet D c.F := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext i j
  have ha := analyticAt_l2.mp
    (c.sheetTransport_chart q c.bOK c.yCore 0 (mem_closedBall_self c.bOK.pos.le)) i.2 j
  rw [diagonal_mul, mul_one, jet_apply]
  simp only [F, Matrix.smul_apply, smul_eq_mul]
  rw [taylorSeries_const_mul, PowerSeries.coeff_C_mul,
    coeff_taylor_scale ha, c.laws.jet p q D i j, ← mul_assoc (c.damp * _), diag,
    inv_mul_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero
    (norm_pos_iff.mp (c.norm_damp.symm ▸ Real.exp_pos _))
    (norm_pos_iff.mp (c.norm_reduce.symm ▸ Real.exp_pos _)))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr c.bOK.pos.ne'))

lemma analytic_psi {u : ℂ → ℂ} {l : ℂ → Point A Z}
    (hu : AnalyticAt ℂ u t) (hc : (l t).z = u t)
    (hl : ∀ᶠ s in 𝓝 t, l s = (l t).move (u s))
    (away : exp (-6*H) ≤ dist (u t) p.z) :
    AnalyticAt ℂ (fun s => c.psi (u s) (l s)) t := by
  have seg : segment ℝ (l t).z (u t) ⊆ Meromorphic.Base L := by
    rw [← hc, segment_same, singleton_subset_iff]
    exact (l t).base.property
  have sheetTransport := (c.laws.analytic_sheetTransport p q.z D (l t) seg).comp hu
  unfold psi weight
  refine AnalyticAt.smul (analyticAt_const.mul (((hu.sub analyticAt_const).pow (2*D)).inv
    (pow_ne_zero _ (nz away)))) (sheetTransport.congr ?_)
  filter_upwards [hl] with s hs
  rw [Function.comp_apply, hs]

end Chart

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Markings
section

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage
open Presentation Circuit Equiv Curves Filter CAT

variable {ι : Type} {w : ThermalScale ι}
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {F : Cover L}
variable {A : StateSpace} {X : Type} [Alphabet X]

def MarkedPair.test (P : Pattern w) (x y : A X) (B τ ω : ℝ)
    (b : Bool) (m : Mask (P.block X)) : Prop :=
  ∃ e : Circle → Perm X, (∀ z ∈ m.good, m.perm z = P.embedEquiv (e z)) ∧
    m.Success x (if b then y else x) (fun z => run (e z) x)
      (B * √(Real.log P.k)) (τ * √(Real.log P.k)) ω

structure MarkedPair (P : Pattern w) (H : ℝ) (a b : ℂ) (p q : EndpointFamily F (P.block X))
    (x y : A X) (B τ ω : ℝ) : Prop
    extends Ports H a b p q (MarkedPair.test P x y B τ ω) where
  start : ∀ᶠ i in w.U, Set.range (p i).mark ⊆ Set.range (P.liftPerm X i)
  stop  : ∀ᶠ i in w.U, Set.range (q i).mark ⊆ Set.range (P.liftPerm X i)

namespace imageBand

variable {Z : Type} [DecidableEq Z] {G : Type*} [Group G]
  {ρ : G →* Perm Z} {p q : Meromorphic.Point F Z}

lemma aer_le (hp : Set.range p.mark ⊆ Set.range ρ) (hq : Set.range q.mark ⊆ Set.range ρ) :
    Meromorphic.Band p q ≤ imageBand ρ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨g, hg⟩ := hp ⟨s, rfl⟩
  obtain ⟨h, hh⟩ := hq ⟨t, rfl⟩
  exact ⟨h * g⁻¹, by simp only [map_mul, map_inv, hg, hh]⟩

lemma exactTransport [Fintype Z] (sheetTransport : Meromorphic.TransportEstimates.{0}) (hF : 0 < F.deg)
    (hp : Set.range p.mark ⊆ Set.range ρ) (hq : Set.range q.mark ⊆ Set.range ρ)
    (d : ℕ) :
    InBand (imageBand ρ) (Meromorphic.exactTransport p q d) :=
  fun i j => aer_le hp hq ((sheetTransport.laws hF).exactTransport_band p q d i j)

end imageBand

namespace MarkedPair

variable {P : Pattern w} {H : ℝ} {a b : ℂ} {p q : EndpointFamily F (P.block X)}
  {x y : A X} {B τ ω : ℝ}

lemma bandOK (wf : MarkedPair P H a b p q x y B τ ω) :
    BandOK p q (fun i => imageBand (P.liftPerm X i)) := by
  filter_upwards [wf.start, wf.stop] with i hp hq
  exact ⟨imageBand.one _, imageBand.aer_le hp hp, imageBand.aer_le hp hq⟩

end MarkedPair

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.TangentTails
section

/-!
# Tails in tangent wire spaces
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Filter
open scoped Topology

section

variable {ι : Type*} (U : Ultrafilter ι) {R : Type*} [GateSystem R]
    (X : ι → R → Type*) [∀ i A, MetricSpace (X i A)] [∀ i, Wires (X i)]
    [∀ i, IsometricGates (X i)] [∀ i A, Space (X i A)] [∀ i A, Tail (X i A)]
    [∀ i, MassTail (X i)]
    (o : ∀ A i, X i A) [Pointed U X o]

instance : MassTail (Tangent U X o) where
  tailNorm_run g a b s := tendsto_nhds_unique
    ((a.lim_rep.run g).tailNorm (b.lim_rep.run g) s)
    (by simpa only [tailNorm_run] using a.lim_rep.tailNorm b.lim_rep s)
  tailNorm_pack_right a b c s := tendsto_nhds_unique
    ((a.lim_rep.pack c.lim_rep).tailNorm (b.lim_rep.pack c.lim_rep) s)
    (by simpa only [tailNorm_pack_right] using a.lim_rep.tailNorm b.lim_rep s)

end

namespace StateLimit
open Presentation
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) [E.Buffered] {A : ThermalReg w}

@[simp] lemma tailNorm_pure (x y : E A) (s : ℝ) : tailNorm (pure E x) (pure E y) s = tailNorm x y s :=
  tendsto_nhds_unique ((lim_pure E x).tailNorm (lim_pure E y) s) tendsto_const_nhds

lemma dist_run_close (d : (GateSystem.Gate A A)) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-3 * s / w.temp i)) (x : StateLimit E A) :
    dist (run d x) x ≤ 2 * tailNorm (cold E A) x s :=
  le_of_tendsto_of_tendsto' ((x.lim_rep.run d).dist x.lim_rep)
    (((lim_pure E (E.cold A)).tailNorm x.lim_rep s).const_mul 2)
    (fun _ => ThermalSystem.Buffered.dist_run_close d hs h _)

end StateLimit

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts
section

/-!
# Meromorphic calibration: landing the return disks

Assembly of the analytic input to Leakage (`AnalyticData`) from
the geometric input (`Ports`). See `DiskCalibration`.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {A : Cover L}
variable {H J : ℝ}

lemma RadiusOK.le_one {a : ℝ} (h : RadiusOK H a) (hH : 4 ≤ H) : a ≤ 1 :=
  h.upper.trans (Real.exp_le_one_iff.mpr (by linarith))

lemma RadiusOK.dist {a : ℝ} (h : RadiusOK H a) (x : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    dist (x + z * a) x = a := by
  rw [add_comm x, dist_add_self_left, norm_mul, hz, Complex.norm_of_nonneg h.pos.le, one_mul]

lemma landing {a : ℝ} (h : RadiusOK H a) {t x : ℂ} (ht : dist t x ≤ exp (-3 * H) / 4) :
    ∃ z : ℂ, ‖z‖ ≤ exp (-H) ∧ t = x + z * a := by
  refine ⟨(t - x) / a, ?_, ?_⟩
  · rw [norm_div, ← dist_eq_norm, Complex.norm_of_nonneg h.pos.le, div_le_iff₀ h.pos]
    calc
      _ ≤ exp (-H) * (radius H / 2) := by
        rw [show -3 * H = -H + -2*H by ring, Real.exp_add] at ht
        unfold radius
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le
  · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')]
    abel

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}

namespace Chart

variable {i : ι} {K : ℝ} {p q r : Point A (V i)} {band : Band (V i)}
    {a b B : ℝ} {D : ℕ} (c : Chart H K p q band a b B D)

section

variable {m : Mask V} {u : ℂ → ℂ} {l : ℂ → Point A (V i)} {s : ℂ}
    (leg : Leg i H K p r s m u l)
include leg

lemma disk_norm {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 1) :
    ‖c.psi (u t) (l t)‖ ≤ 1 / 2 :=
  c.norm_psi (leg.away t ht) _ (leg.coord t ht) (leg.core t ht)

lemma disk_calm : Calm (fun t => c.psi (u t) (l t)) where
  analytic t ht := c.analytic_psi (leg.analytic t ht) (leg.coord t ht) (leg.flat t ht)
    (leg.away t ht)
  norm_le _ ht := (c.disk_norm leg (mem_closedBall_zero_iff.mpr ht)).trans (by norm_num)

lemma disk_band (hr : Meromorphic.Band p r ≤ band) (t : Circle) :
    InRow band (c.psi (u t) (l t)) := by
  have ht : (t : ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  exact c.psi_band ((band_le rfl (range_following leg.toFollowing ht)).trans hr)

lemma disk_good (t : Circle) (ht : t ∈ m.good) :
    ∃ (z : ℂ) (d : Fin D → ℂ), ‖z‖ ≤ exp (-H) ∧ (∀ j, ‖d j‖ ≤ 1) ∧
      c.psi (u t) (l t) = (m.perm t i).pmat ℂ * (c.g z + ribbon (V i) d) := by
  have away := leg.away t (by simp)
  have close := leg.close t ht
  have near : dist (u t) p.z ≤ 1 := by
    have : exp (-3 * H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c.height])
    linarith only [close, this]
  obtain ⟨z, hz, eq⟩ := landing c.aOK close
  refine ⟨z, c.corr (u t), hz, c.corr_one away near, ?_⟩
  rw [leg.exit t ht, c.psi_shift, c.psi_source away eq]

end

lemma source {menu : Finset (Mask V)} (h : ready i H K p p a menu) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.g z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ f, Return i band H c.g c.F false z m f := by
  have dist_eq := c.aOK.dist p.z hz
  obtain ⟨m, hm, u, l, leg⟩ := h.2 _ dist_eq
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  have away := leg.away _ h0
  have near : dist (u 0) p.z ≤ 1 := by
    rw [leg.center, dist_eq]
    exact c.aOK.le_one c.height
  have eq : c.psi (u 0) (l 0) = c.g z + ribbon (V i) (c.corr (u 0)) := by
    rw [leg.start, c.psi_source away leg.center]
  constructor
  · rw [eq_sub_iff_add_eq.mpr eq.symm]
    exact (norm_sub_le ..).trans ((add_le_add
      (c.disk_norm leg h0) (c.ribbon_half away near)).trans (by norm_num))
  · exact ⟨m, hm, _, c.disk_calm leg,
      fun _ => ⟨_, c.corr_one away near, eq⟩, by simp, c.disk_band leg c.xBand, c.disk_good leg⟩

lemma target {menu : Finset (Mask V)} (h : ready i H K p q b menu) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.F z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ f, Return i band H c.g c.F true z m f := by
  have dist_eq := c.bOK.dist q.z hz
  obtain ⟨m, hm, u, l, leg⟩ := h.2 _ dist_eq
  have away := leg.away 0 (by simp)
  have near : dist (u 0) q.z ≤ 1 := by
    rw [leg.center, dist_eq]
    exact c.bOK.le_one c.height
  have eq : c.F z = c.cut (u 0) • c.psi (u 0) (l 0) := by
    rw [leg.start, c.cut_psi away leg.center]
  constructor
  · rw [eq, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c.cut_one near)).trans
      ((c.disk_calm leg).norm_le 0 (by simp))
  · exact ⟨m, hm, _, c.disk_calm leg, by simp, fun _ => ⟨_, c.cut_one near, eq⟩,
      c.disk_band leg c.yBand, c.disk_good leg⟩

lemma sheet {menu : Bool → Finset (Mask V)}
    (x : ready i H K p p a (menu false)) (y : ready i H K p q b (menu true))
    {η : ℝ} (cost : B + 1313*H*D + 1 ≤ 10000 * η / w.temp i) :
    Sheet V i D band η H menu (Meromorphic.exactTransport p q D) c.g c.F where
  source_calm := ⟨c.analytic_g, analytic_disk_bound c.analytic_g fun z h => (c.source x z h).1⟩
  target_calm := ⟨c.analytic_F, analytic_disk_bound c.analytic_F fun z h => (c.target y z h).1⟩
  band z _ := c.g_band z
  returns := by
    rintro (_|_) z hz
    · exact (c.source x z hz).2
    · exact (c.target y z hz).2
  target_jet := ⟨_, fun j => (c.norm_diag j).trans (Real.exp_le_exp.mpr cost), c.diag_jet⟩

end Chart

lemma cost (B : ℝ) {η : ℝ} {D : ι → ℕ}
    (hη : 0 < η) (hD : ∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) :
    ∀ᶠ i in w.U, B + 1313*H*D i + 1 ≤ 10000 * η / w.temp i := by
  have temp : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  have h := temp.const_mul (B+1)
  rw [mul_zero] at h
  filter_upwards [hD, h.eventually (ge_mem_nhds hη)] with i hi hi'
  rw [le_div_iff₀ (w.temp_pos i)]
  change (B+1) * w.temp i ≤ η at hi'
  linarith

lemma analyticData_of_eventually {η : ℝ} {D : ι → ℕ} {band : ∀ i, Band (V i)}
    {menu : Bool → Finset (Mask V)} {target : ∀ i, ModeMat (V i) (D i)}
    (h : ∀ᶠ i in w.U, ∃ g F, Sheet V i (D i) (band i) η H menu (target i) g F) :
    Nonempty (AnalyticData V D band η H menu target) := by
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp h
  choose! g F spec using h
  exact ⟨g, F, eventually_of_mem hs spec⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open DiskCharts

theorem DiskCalibration.of_estimates (sheetTransport : Meromorphic.TransportEstimates.{0}) : DiskCalibration where
  deck hA H _ _ _ _ _ ports := by
    obtain ⟨menu, ok, K, geom⟩ := geometry ports
    refine ⟨menu, ok, ?_⟩
    intro D band η p q hb hη hD dp dq
    have h := ports.height
    obtain ⟨B, hB, bounds⟩ := sheetTransport.bounds hA (H+1) K (by linarith)
    apply analyticData_of_eventually
    filter_upwards [geom p q band dp dq hb, cost B hη hD] with i hi limit
    obtain ⟨a, b, setup, x, y⟩ := hi
    have c : Chart _ K (p i) (q i) (band i) a b B (D i) :=
      ⟨setup, sheetTransport.laws hA, hB, bounds _⟩
    exact ⟨_, _, c.sheet x y limit⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Stream
section

/-!
# Early link in the ancient limit

At any basepoint near the given register origin sequence, `stream`
embeds a Late space into the pointed engine ultralimit; it scales
distances and respects W interpolation. Two specializations:

* `glow` for young registers is valued in `StateLimit`, and preserves
  packing, gates and GHZ.
* `stone` for old registers allows us to represent the classical arena
  as well, basing the ultralimit at any `crust` (replicated GHZ with
  bottom tending into the past).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Circuit Filter Broadcast
open scoped Topology

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
  {B : Broadcast} {A : StateSpace}

namespace Broadcast.Link

variable (L : Link E P B)

section
variable {r : B.Reg} {o : ℕ → E (P.block r.X)}

variable (h : UL.Near (hyperfilter ℕ) (fun n => L.early (r.base n)) o)

private theorem dist_early_div (x y : B r.X) :
    dist (L.early x) (L.early y) = dist x y / √(Real.log P.k) :=
  (eq_div_iff (Real.sqrt_pos.mpr P.log_pos).ne').mpr (L.dist_early x y)

lemma stream_near (a : B.Late r)
    (h : UL.Near (hyperfilter ℕ) (fun n => L.early (r.base n)) o) :
    UL.Near (hyperfilter ℕ) (fun n => L.early (a.rep n)) o := by
  obtain ⟨C,hC⟩ := a.lim_rep.bounded
  refine UL.Near.trans ⟨C / √(Real.log P.k), ?_⟩ h
  refine hC.mono fun _ hn => ?_
  rw [dist_early_div]
  exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)

def stream (h : UL.Near (hyperfilter ℕ) (fun n => L.early (r.base n)) o)
    (a : B.Late r) : UL (hyperfilter ℕ) o :=
  (L.stream_near a h).pt

private lemma lim_stream_rep (a : B.Late r) :
    UL.Lim (fun n => L.early (a.rep n)) (L.stream h a) :=
  UL.Near.lim_pt _

lemma dist_stream (a b : B.Late r) :
    dist (L.stream h a) (L.stream h b) * √(Real.log P.k) = dist a b :=
  tendsto_nhds_unique
    (((L.lim_stream_rep h a).dist (L.lim_stream_rep h b)).mul_const _
      |>.congr fun _ => L.dist_early _ _)
    (a.lim_rep.dist b.lim_rep)

lemma lim_stream {x : ℕ → B r.X} {a : B.Late r} (hx : Late.Lim x a) :
    UL.Lim (fun n => L.early (x n)) (L.stream h a) := by
  refine (L.lim_stream_rep h a).congr_dist ?_
  have hh := ((a.lim_rep.eq_iff hx).mp rfl).div_const (√(Real.log P.k))
  simpa only [L.dist_early_div, zero_div] using hh

lemma lim_stream_iff {x : ℕ → E (P.block r.X)} {a : B.Late r} :
    UL.Lim x (L.stream h a) ↔ Late.Lim (fun n => L.early.symm (x n)) a := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine a.lim_rep.congr_dist ?_
    have hh := (((L.lim_stream_rep h a).eq_iff hx).mp rfl).mul_const (√(Real.log P.k))
    rw [zero_mul] at hh
    refine hh.congr fun n => ?_
    rw [← L.dist_early, Equiv.apply_symm_apply]
  · exact (L.lim_stream h hx).congr (Eventually.of_forall fun _ => Equiv.apply_symm_apply ..)

lemma wMap_stream : WMap (L.stream h) := by
  have c : LipschitzWith ⟨(√(Real.log P.k))⁻¹,
      inv_nonneg.mpr (Real.sqrt_nonneg _)⟩ (L.stream h) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change _ ≤ (√(Real.log P.k))⁻¹ * _
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr P.log_pos), dist_stream]
  exact UL.wMap (fun _ => L.wMap_early) c.continuous (fun _ _ hx => L.lim_stream h hx)

lemma stream_chord (a b : B.Late r) (t : unitInterval) :
    L.stream h (chord a b t) = chord (L.stream h a) (L.stream h b) t := by
  have ht := Real.sqrt_pos.mpr P.log_pos
  apply eq_chord
  · rw [← mul_le_mul_iff_left₀ ht, mul_assoc, dist_stream, dist_stream, dist_chord_left]
  · rw [← mul_le_mul_iff_left₀ ht, mul_assoc, dist_stream, dist_stream, dist_chord_right]

end

variable {X Y : Type} [Alphabet X] [Alphabet Y]

lemma near_young (X : Type) [Alphabet X] :
    UL.Near (hyperfilter ℕ) (fun n => L.early ((B.young X).base n))
      (fun _ => E.cold (P.block X)) := by
  refine ⟨0, Eventually.of_forall fun n => ?_⟩
  change dist (L.early (B.ghz X 0 0)) (E.cold (P.block X)) ≤ 0
  rw [L.early_ghz X le_rfl, Pattern.ghz, mul_zero, E.ghz_zero, dist_self]

/-- Bridge from young late register to StateLimit. -/
def glow (a : B.Late (B.young X)) : StateLimit E (P.block X) :=
  L.stream (L.near_young X) a

lemma dist_glow (a b : B.Late (B.young X)) :
    dist (L.glow a) (L.glow b) * √(Real.log P.k) = dist a b :=
  L.dist_stream (L.near_young X) a b

lemma wMap_glow : WMap (L.glow (X := X)) :=
  L.wMap_stream (L.near_young X)

lemma glow_chord (a b : B.Late (B.young X)) (t : unitInterval) :
    L.glow (chord a b t) = chord (L.glow a) (L.glow b) t :=
  L.stream_chord (L.near_young X) a b t

lemma lim_glow {x : ℕ → B X} {a : B.Late (B.young X)} (hx : Late.Lim x a) :
    UL.Lim (fun n => L.early (x n)) (L.glow a) :=
  L.lim_stream (L.near_young X) hx

lemma lim_glow_iff {x : ℕ → E (P.block X)} {a : B.Late (B.young X)} :
    UL.Lim x (L.glow a) ↔ Late.Lim (fun n => L.early.symm (x n)) a :=
  L.lim_stream_iff (L.near_young X)

lemma glow_still (x : B X) :
    L.glow (B.still x) = StateLimit.pure E (L.early x) :=
  (L.lim_glow (B.lim_still x)).unique (StateLimit.lim_pure ..)

lemma glow_still_ghz {s t : ℝ} (h : s ≤ t) :
    L.glow (B.still (B.ghz X s t)) = StateLimit.pure E (P.ghz E X s t) := by
  rw [glow_still, L.early_ghz X h]

lemma glow_run (e : X ≃ Y) (a : B.Late (B.young X)) :
    L.glow (run (B.youngPerm e) a) = run (P.embed e) (L.glow a) := by
  refine (L.lim_glow (a.lim_rep.run (B.youngPerm e))).unique ?_
  exact ((L.lim_glow a.lim_rep).run (P.embed e)).congr
    (Eventually.of_forall fun _ => (L.early_run e _).symm)

lemma glow_pack (a : B.Late (B.young X)) (b : B.Late (B.young Y)) :
    L.glow (run (B.youngZip X Y) ((Wiring.pack a b))) =
      run (P.zip X Y) ((Wiring.pack (L.glow a) (L.glow b))) := by
  refine (L.lim_glow ((a.lim_rep.pack b.lim_rep).run (B.youngZip X Y))).unique ?_
  refine (((L.lim_glow a.lim_rep).pack (L.lim_glow b.lim_rep)).run (P.zip X Y)).congr ?_
  refine Eventually.of_forall fun n => ?_
  change _ = L.early (run (idG (A := X × Y)) _)
  rw [run_id]
  exact (L.early_pack _ _).symm

end Broadcast.Link

/-- An engine anchor sequence for the old register X at temperature t. -/
def Pattern.crust (P : Pattern w) (E : ThermalSystem w) (X : Type) [Alphabet X] (t : ℝ) (n : ℕ) :
    E (P.block X) :=
  P.ghz E X (-n) t

lemma Broadcast.Link.near_crust (L : Link E P B) (X : Type) [Alphabet X] (t : ℝ) :
    UL.Near (hyperfilter ℕ) (fun n => L.early ((B.old X).base n)) (P.crust E X t) := by
  refine ⟨dist 0 t * √(width X) / √(Real.log P.k), ?_⟩
  filter_upwards [eventually_bottom t, B.eventually_dist_before X 0 t] with n hn h
  change dist (L.early (B.ghz X (-n) 0)) (P.ghz E X (-n) t) ≤ _
  rw [← L.early_ghz X hn, le_div_iff₀ (Real.sqrt_pos.mpr P.log_pos), L.dist_early, h]

namespace Transmission

variable (T : Transmission E P B A)
variable {X Y : Type} [Alphabet X] [Alphabet Y]

/-- ThermalSystem ultralimit representation of the classical arena. -/
def stone (t : ℝ) (x : A X) : UL (hyperfilter ℕ) (P.crust E X t) :=
  T.toLink.stream (T.toLink.near_crust X t) (T.put x)

lemma dist_stone (t : ℝ) (x y : A X) :
    dist (T.stone t x) (T.stone t y) * √(Real.log P.k) = dist x y := by
  rw [stone, stone, T.toLink.dist_stream, T.toLimitEmbedding.dist_put]

lemma wMap_stone (t : ℝ) : WMap (T.stone (X := X) t) :=
  (T.toLink.wMap_stream _).comp T.wMap_put

lemma stone_chord (t : ℝ) (x y : A X) (s : unitInterval) :
    T.stone t (chord x y s) = chord (T.stone t x) (T.stone t y) s := by
  rw [stone, stone, stone, T.isometry_put.map_chord, T.toLink.stream_chord]

lemma lim_stone_of_lim (t : ℝ) {x : ℕ → B X} {a : A X} (hx : Late.Lim x (T.put a)) :
    UL.Lim (fun n => T.early (x n)) (T.stone t a) :=
  T.toLink.lim_stream _ hx

lemma lim_stone_iff {t : ℝ} {x : ℕ → E (P.block X)} {a : A X} :
    UL.Lim x (T.stone t a) ↔ Late.Lim (fun n => T.early.symm (x n)) (T.put a) :=
  T.toLink.lim_stream_iff (T.toLink.near_crust X t)

lemma lim_stone_anchor (t s : ℝ) :
    UL.Lim (P.crust E X s) (T.stone t (A.anchor X s)) := by
  have h : Late.Lim (fun n => B.ghz X (-n) s) (T.put (A.anchor X s)) := by
    rw [T.put_anchor]
    exact B.lim_anc X s
  exact (T.lim_stone_of_lim t h).congr ((eventually_bottom s).mono fun _ => T.early_ghz X)

lemma stone_anchor (X : Type) [Alphabet X] (t : ℝ) :
    T.stone t (A.anchor X t) = UL.base _ _ :=
  (T.lim_stone_anchor t t).unique UL.lim_base

lemma lim_stone_run {t : ℝ} {a : A X} {x : ℕ → E (P.block X)}
    (hx : UL.Lim x (T.stone t a)) (e : X ≃ Y) :
    UL.Lim (fun n => run (P.embed e) (x n)) (T.stone t (run e a)) := by
  rw [lim_stone_iff, T.put_run]
  refine ((T.lim_stone_iff.mp hx).run (B.oldPerm e)).congr (Eventually.of_forall fun n => ?_)
  apply T.early.injective
  change T.early (run e _) = _
  rw [T.early_run, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma lim_stone_pack {t : ℝ}
    {a : A X} {x : ℕ → E (P.block X)} (hx : UL.Lim x (T.stone t a))
    {b : A Y} {y : ℕ → E (P.block Y)} (hy : UL.Lim y (T.stone t b)) :
    UL.Lim (fun n => run (P.zip X Y) ((Wiring.pack (x n) (y n)))) (T.stone t ((Wiring.pack a b))) := by
  rw [lim_stone_iff, T.put_pack]
  refine (((T.lim_stone_iff.mp hx).pack (T.lim_stone_iff.mp hy)).run (B.oldZip X Y)).congr
    (Eventually.of_forall fun n => ?_)
  apply T.early.injective
  change T.early (run (idG (A := X × Y)) _) = _
  rw [run_id, T.early_pack, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

end Transmission

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailTransport
section

/-!
# Transport of buffers by a transmission

A transmission relates a thermal engine, a broadcast and a classical
arena. Here a buffer on the engine induces a buffer on each, with
compatibility laws packaged as `Transmission.Buffered`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Filter Broadcast
open scoped Topology

namespace Broadcast

variable {B : Broadcast} [B.Buffered] {r : B.Reg}

instance : Tail (B.Early r) := inferInstanceAs (Tail (B r.X))
instance : WTail (B.Early r) := inferInstanceAs (WTail (B r.X))

instance : MassTail B.Early where
  tailNorm_run g x y s := tailNorm_run (X := B.S) g.e x y s
  tailNorm_pack_right x y z s := tailNorm_pack_right (X := B.S) x y z s

instance : Tail (B.Late r) := inferInstanceAs (Tail (UL _ _))
instance : WTail (B.Late r) := inferInstanceAs (WTail (UL _ _))

instance : MassTail B.Late :=
  inferInstanceAs (MassTail (Tangent (hyperfilter ℕ) (fun _ => Early B) Late.origins))

lemma Late.Lim.tailNorm {x y : ℕ → B r.X} {a b : B.Late r} (hx : Late.Lim x a) (hy : Late.Lim y b)
    (s : ℝ) :
    Tendsto (fun i => tailNorm (x i) (y i) s) (hyperfilter ℕ) (𝓝 (tailNorm a b s)) :=
  UL.Lim.tailNorm hx hy s

variable (B)

@[simp] lemma tailNorm_still {X : Type} [Alphabet X] (x y : B X) (s : ℝ) :
    tailNorm (B.still x) (B.still y) s = tailNorm x y s :=
  tendsto_nhds_unique ((B.lim_still x).tailNorm (B.lim_still y) s) tendsto_const_nhds

lemma tailNorm_anc (X : Type) [Alphabet X] (b t s : ℝ) :
    s * tailNorm (B.anc X b) (B.anc X t) s ≤ 100 * dist (B.anc X b) (B.anc X t) ^ 2 := by
  have hb := B.lim_anc X b
  have ht := B.lim_anc X t
  refine le_of_tendsto_of_tendsto ((hb.tailNorm ht s).const_mul s)
    (((hb.dist ht).pow 2).const_mul 100) ?_
  filter_upwards [eventually_bottom b, eventually_bottom t] with i hb ht
  exact Buffered.tailNorm_ghz X hb ht s

end Broadcast

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace}

/-- Compatibility predicate for any choice of buffers on all three sides. -/
class Transmission.Buffered (T : Transmission E P B A)
    [E.Buffered] [B.Buffered] [A.Buffered] : Prop where
  tailNorm_early {X : Type} [Alphabet X] (x y : B X) (s : ℝ) :
    tailNorm (T.early x) (T.early y) s * √(Real.log P.k) = tailNorm x y (s * √(Real.log P.k))
  tailNorm_put {X : Type} [Alphabet X] (x y : A X) (s : ℝ) :
    tailNorm (T.put x) (T.put y) s = tailNorm x y s

namespace CAT

variable {X : Type*} [MetricSpace X] [Space X] {Q : Prop}

/-- For spaces inhabited only under a condition. -/
abbrev Tail.glue (h : X → Q) (t : Q → Tail X) : Tail X where
  tailNorm x y := (t (h x)).tailNorm x y
  tailNorm_nonneg x := (t (h x)).tailNorm_nonneg x
  tailNorm_comm x := (t (h x)).tailNorm_comm x
  tailNorm_antitone x := (t (h x)).tailNorm_antitone x
  tailNorm_of_nonpos x := (t (h x)).tailNorm_of_nonpos x
  tailNorm_lip x := (t (h x)).tailNorm_lip x
  tailNorm_triangle x := (t (h x)).tailNorm_triangle x
  tailNorm_chord_le x := (t (h x)).tailNorm_chord_le x

lemma WTail.glue [WSpace X] (h : X → Q) (t : Q → Tail X)
    (wt : ∀ p, letI := t p; WTail X) :
    letI := Tail.glue h t
    WTail X := by
  let := Tail.glue h t
  constructor
  intro x
  exact (wt (h (x 1))).tailNorm_wCenter_le x

end CAT

namespace Broadcast.LimitEmbedding

variable (m : B.LimitEmbedding A) [B.Buffered]

abbrev tail (X : Type) : Tail (A X) :=
  Tail.glue A.alphabet fun _ => Tail.ofIsometry m.put m.isometry_put

lemma wTail (X : Type) :
    letI := m.tail X
    WTail (A X) :=
  WTail.glue _ _ fun _ => WTail.ofIsometry _ m.isometry_put m.wMap_put

lemma tailNorm_eq {X : Type} [Alphabet X] (x y : A X) (s : ℝ) :
    letI := m.tail X
    tailNorm x y s = tailNorm (m.put x) (m.put y) s := rfl

lemma massTail :
    letI := m.tail
    MassTail A.S := by
  let := m.tail
  constructor
  · intro X Y e x y s
    let := A.alphabet x
    let := A.alphabet (run e x)
    rw [m.tailNorm_eq, m.tailNorm_eq, m.put_run, m.put_run, tailNorm_run]
  · intro X Y x y z s
    let := A.alphabet x
    let := A.alphabet z
    let := A.alphabet (pack x z)
    rw [m.tailNorm_eq, m.tailNorm_eq, m.put_pack, m.put_pack, tailNorm_run, tailNorm_pack_right]

abbrev bufferedEmbedding : A.Buffered where
  tail := m.tail
  wTail := m.wTail
  massTail := m.massTail
  tailNorm_anchor X _ b t s := by
    let := m.tail
    rw [m.tailNorm_eq, ← m.dist_put, m.put_anchor, m.put_anchor]
    exact B.tailNorm_anc X b t s

end Broadcast.LimitEmbedding

namespace Broadcast.Link

variable (L : Link E P B) [E.Buffered]

abbrev tail (X : Type) : Tail (B X) :=
  Tail.glue B.alphabet fun _ =>
    Tail.ofScale L.early (Real.sqrt_pos.mpr P.log_pos)
      fun x y => (mul_comm ..).trans (L.dist_early x y)

lemma wTail (X : Type) :
    letI := L.tail X
    WTail (B X) :=
  WTail.glue _ _ fun _ => WTail.ofScale _ _ _ L.wMap_early

lemma tailNorm_eq {X : Type} [Alphabet X] (x y : B X) (s : ℝ) :
    letI := L.tail X
    tailNorm x y s = (√(Real.log P.k)) * tailNorm (L.early x) (L.early y) (s / (√(Real.log P.k))) := rfl

lemma massTail :
    letI := L.tail
    MassTail B.S := by
  let := L.tail
  constructor
  · intro X Y e x y s
    let := B.alphabet x
    let := B.alphabet (run e x)
    rw [L.tailNorm_eq, L.tailNorm_eq, L.early_run, L.early_run, tailNorm_run]
  · intro X Y x y z s
    let := B.alphabet x
    let := B.alphabet z
    let := B.alphabet (pack x z)
    rw [L.tailNorm_eq, L.tailNorm_eq, L.early_pack, L.early_pack, tailNorm_run, tailNorm_pack_right]

private lemma rescale {c d f s : ℝ} (hc : 0 < c)
    (h : s/c * f ≤ 100 * d^2) :
    s * (c * f) ≤ 100 * (d * c)^2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
  linear_combination c * h

abbrev buffered : B.Buffered where
  tail := L.tail
  wTail := L.wTail
  massTail := L.massTail
  tailNorm_ghz X _ _ _ _ _ h h' s := by
    let := L.tail
    rw [L.tailNorm_eq, ← L.dist_early, L.early_ghz X h, L.early_ghz X h']
    exact rescale (Real.sqrt_pos.mpr P.log_pos)
      (ThermalSystem.Buffered.tailNorm_ghz (P.warm_block X) (P.kmul h) (P.kmul h') _)

end Broadcast.Link

namespace Transmission

variable (T : Transmission E P B A) [E.Buffered]

abbrev bufferedB : B.Buffered := T.toLink.buffered

abbrev bufferedA : A.Buffered :=
  letI := T.bufferedB
  T.toLimitEmbedding.bufferedEmbedding

lemma buffered_tr :
    letI := T.bufferedB
    letI := T.bufferedA
    T.Buffered := by
  let := T.bufferedB
  let := T.bufferedA
  constructor
  · intro X _ x y s
    rw [T.toLink.tailNorm_eq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr P.log_pos).ne', mul_comm]
  · intros; rfl

end Transmission

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailBounds
section

/-!
# Transmission of tail bounds
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Transmission
open CAT
open scoped unitInterval

open Filter Broadcast

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace} (T : Transmission E P B A)
    [E.Buffered] [B.Buffered] [A.Buffered] [T.Buffered]
    {X : Type} [Alphabet X]

lemma tailNorm_stream {r : B.Reg} {o : ℕ → E (P.block r.X)}
    (h : UL.Near (hyperfilter ℕ) (fun n => T.early (r.base n)) o)
    (a b : B.Late r) (s : ℝ) :
    tailNorm (T.stream h a) (T.stream h b) s * (√(Real.log P.k)) = tailNorm a b (s * (√(Real.log P.k))) :=
  tendsto_nhds_unique
    ((((T.lim_stream h a.lim_rep).tailNorm (T.lim_stream h b.lim_rep) s).mul_const (√(Real.log P.k))).congr
      fun _ => Buffered.tailNorm_early (T := T) _ _ _)
    (a.lim_rep.tailNorm b.lim_rep _)

lemma tailNorm_glow (a b : B.Late (B.young X)) (s : ℝ) :
    tailNorm (T.glow a) (T.glow b) s * (√(Real.log P.k)) = tailNorm a b (s * (√(Real.log P.k))) :=
  T.tailNorm_stream (T.near_young X) a b s

lemma tailNorm_stone (t : ℝ) (x y : A X) (s : ℝ) :
    tailNorm (T.stone t x) (T.stone t y) s * (√(Real.log P.k)) = tailNorm x y (s * (√(Real.log P.k))) := by
  rw [stone, stone, T.tailNorm_stream, Buffered.tailNorm_put (T := T)]

end OAI.NumberTheory.Transcendence.Schanuel.Transmission

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.MarkingBound
section

/-!
# Leakage between marked endpoints

An estimate at the target of a transmission bounds leakage between
representatives in its source system. The thresholds satisfy the hypotheses
of `CauchyBound`. For the order of the parameters, see
`Leakage.exists_errorBudget` in `Leakage.ErrorBounds`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage
open Presentation CAT Circuit Curves Filter Equiv
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
variable {B : Broadcast} {A : StateSpace} {X : Type} [Alphabet X]
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {F : Cover L}

namespace MarkedPair

variable {x y : A X} {B₀ τ ω : ℝ}

private lemma liftSuccess {b : Bool} {m : Mask (P.block X)} (T : Transmission E P B A) (r : ℝ)
    (hs : test P x y B₀ τ ω b m) :
    m.LiftSuccess (T.stone r x) (if b then T.stone r y else T.stone r x) B₀ τ ω := by
  obtain ⟨e, he, hω, f, center, bounded, boundary⟩ := hs
  rw [← apply_ite]
  have wmap := T.wMap_stone (X := X) r
  have step (u v : A X) (t : ℝ) (h : dist u v ≤ t * √(Real.log P.k)) :
      dist (T.stone r u) (T.stone r v) ≤ t :=
    (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr P.log_pos)).mp ((T.dist_stone ..).trans_le h)
  refine ⟨fun z => T.stone r (run (e z) x), ⟨hω, ⟨_, wmap.continuous.comp f.continuous⟩,
    ?_, fun z => step _ _ _ (bounded z), fun z hz => step _ _ _ (boundary z hz)⟩, ?_⟩
  · rw [← wmap.map f _ (fun _ => rfl)]
    exact step _ _ _ center
  · intro z hz
    rw [he z hz]
    exact T.lim_stone_run (UL.lim_rep _) _

variable {H : ℝ} {a b : ℂ} {p q : EndpointFamily F (P.block X)}

theorem bound [CauchyBound] [TightFix E] [HasHol E] [E.Buffered] [B.Buffered] [A.Buffered]
    (wf : MarkedPair P H a b p q x y (B₀/2) (τ/2) ω) (diskCalibration : DiskCalibration) (hF : 0 < F.deg)
    (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
    {η t s ζ : ℝ} (fee : ErrorBudget η t s B₀ ζ τ ω)
    {r : ℝ}
    (short : tailNorm x (A.anchor X r) (t * √(Real.log P.k)) ≤ η/2 * √(Real.log P.k))
    (deep : tailNorm x (A.anchor X r) (s * √(Real.log P.k)) ≤ ζ/2 * √(Real.log P.k))
    {xx yy : ℕ → E (P.block X)} (hx : UL.Lim xx (T.stone r x)) (hy : UL.Lim yy (T.stone r y)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ {D : ι → ℕ} [∀ i, NeZero (D i)], Tuned w D η H →
      ∀ {p' q' : EndpointFamily F (P.block X)}, Drift H a p p' → Drift H b q q' →
        pal.modeLeak (mode w D) (fun i => Meromorphic.exactTransport (p' i) (q' i) (D i)) (xx n) (yy n) ≤
          10^6 * η := by
  obtain ⟨menu, ok, ports⟩ := diskCalibration.deck hF wf.toPorts
  rw [← T.tailNorm_stone r, mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr P.log_pos),
    T.stone_anchor] at short deep
  filter_upwards [pal.eventually_estimate tail fee short deep
    (fun u m hm => liftSuccess T r (ok u m hm)) UL.lim_base hx hy, Broadcast.eventually_bottom r]
    with n h hn D _ tune p' q' hp hq
  obtain ⟨blue⟩ := ports D _ η p' q' wf.bandOK tune.1 (tune.2.2.mono fun _ hi => hi.2) hp hq
  exact h blue tune (P.ghz_safe_liftPerm pal X hn)

end MarkedPair

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end
