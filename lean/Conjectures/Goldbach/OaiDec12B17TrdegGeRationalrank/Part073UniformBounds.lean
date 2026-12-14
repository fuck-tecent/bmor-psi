import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part086UniformLimit
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part023ShearDiskBound
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part034ColumnCosts
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part048VolumeBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part061VolumeComparison

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.ComplementaryMatrices
section

/-!
# Tensor bounds for complementary outputs

The output matrix is integral for the nonarchimedean norm. The tensor bound
uses a rescaling at a single site.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.Cross

open ThermalPrice Tensor
open scoped Classical
variable {X A : Type}

/-- Two modes: transmit to the hub or prepare a tensor. -/
def shuttleₚ (M : Matrix X A ℂ) (v : A) : Matrix (X × A) (Bool × A) ℂ :=
  Matrix.of fun x b =>
    if b.1 then (if b.2 = v then M x.1 x.2 else 0)
    else if x.2 = v then M x.1 b.2 else 0

lemma shuttle_opₚ [UltrametricAbsoluteValue ℂ] {M : Matrix X A ℂ} (h : EntrywiseNormBound M 1) (v : A) :
    EntrywiseNormBound (shuttleₚ M v) 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [shuttleₚ, Matrix.of_apply]
  split_ifs <;> simp [h.2]

lemma shuttle_tpₚ [Fintype X] [Nonempty X] (m : PortLayout) (p : Plane)
    {M : Matrix X m.port ℂ} {a : ℝ} (h : TP (m.scene p X) (vec M) a) (v : m.port) :
    TP ((m.scene p X).prod (control m)) (vec (shuttleₚ M v)) (a + 2 * m.rad) := by
  let f (b : Bool) : ℂ := if b then (atten X : ℂ)⁻¹ else 1
  have loc : ((m.scene p X).prod (control m)).At (wall 0) (fun i => f i.2.1) :=
    fun _ _ r => congrArg f (r.2.1 rfl)
  have t := loc.tp.mul (shuttle_tp m p h v)
  rw [zero_add] at t
  refine t.congr ?_
  rintro ⟨i, b, j⟩
  cases b
  · simp [vec, shuttle, shuttleₚ, f]
  · have he : (atten X : ℂ) ≠ 0 := by exact_mod_cast (atten_pos X).ne'
    by_cases e : j = v <;> simp [vec, shuttle, shuttleₚ, f, e, he]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.Cross

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.Uniformity
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Uniform volume approximation

The approximation is uniform at fixed port layout under bounds on the log
singular values and the smallness certificate.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Uniformity`.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

/-- Uniform estimate for the approach to the volume.

The finite-hub expression is at most the volume plus a small error,
uniformly for generators with the same portLayout, bounded log singular values,
and a smallness certificate. The error is on the scale of the smallness
error, portLayout radius, and temperature, times the size allowance.

Cf. MH §B4: the complementary bound, here applied in particular
asymmetrically between two different hub distances. -/
def UniformVolumeBound : Prop :=
  ∀ (m : PortLayout) (X : Type) [Fintype X] [DecidableEq X] (t K : ℝ), 0 < t →
    ∀ᶠ h : ℝ in atTop,
      ∀ (b : ValuedVolumeData), b.t = t →
        ∀ (g : Gen X), g.portLayout = m →
          ∀ s : Spectrum.ValuedSVD g.mat, (∀ i, |s.pitch i| ≤ K) →
            ∀ a d : ℝ, g.Small a d →
              (Fintype.card X : ℝ) * g.feeₚ b h ≤ g.totalₚ b + 100 * d * (a + m.rad + b.t)

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Assembly node. -/
class UniformVolumeTheory : Prop where
  uniform [HasFullValueGroup] : OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.UniformVolumeBound

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.DualFrames
section

/-!
# Dual frames over a nonarchimedean valued field

The two matrices of a dual frame multiply to the identity after transposing
the second matrix. Reindexing and changes of basis with nonexpanding matrices
and inverses preserve the frame conditions.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound

open ThermalPrice Spectrum Tensor
open Matrix hiding vec
open scoped Classical
variable [HasFullValueGroup]

structure ValuedFrame (m : PortLayout) (X : Type) [Fintype X] (a : ℝ) where
  mat : Matrix X m.port ℂ
  op : EntrywiseNormBound mat 1
  tp (s : Side) {h : ℝ} (h_pos : 0 < h) :
    TP (m.scene (s.hub h) X) (vec mat)
      (far m h * bits X + a / Real.log 2)

structure ValuedDualFrame (m : PortLayout) (X : Type) [Fintype X] (a : ℝ) where
  nonneg : 0 ≤ a
  warp : ValuedFrame m X a
  weft : ValuedFrame m X a
  eq_one : warp.mat * weft.matᵀ = 1

variable {m : PortLayout} {X Y : Type} [Fintype X] [Fintype Y] {a : ℝ}

namespace ValuedFrame

variable (x : ValuedFrame m X a)

def turn (U : Matrix X X ℂ) (hu : EntrywiseNormBound U 1) : ValuedFrame m X a where
  mat := U * x.mat
  op := hu.mul₁ x.op
  tp s _ h_pos := (tp_mul (tp_site _ U) (x.tp s h_pos)).mono (zero_add _).le

abbrev reindex (e : Y ≃ X) : ValuedFrame m Y a where
  mat := x.mat.submatrix e id
  op := x.op.submatrix _ _
  tp s h h_pos := by
    rw [bits_eq, Fintype.card_congr e, ← bits_eq]
    exact (x.tp s h_pos).pull (M := m.scene (s.hub h) Y) (f := fun p => (e p.1, p.2))
      (fun _ _ _ r => ⟨fun he => congrArg e (r.1 he), r.2⟩)

end ValuedFrame
namespace ValuedDualFrame

variable (x : ValuedDualFrame m X a)

lemma eq [DecidableEq X] : x.warp.mat * x.weft.matᵀ = 1 := by convert x.eq_one

lemma fresh : ValuedOrthonormalRows x.warp.mat :=
  ⟨x.warp.op, _, x.weft.op.transpose, x.eq_one⟩

abbrev flip : ValuedDualFrame m X a where
  nonneg := x.nonneg
  warp := x.weft
  weft := x.warp
  eq_one := by simpa using congrArg transpose x.eq_one

abbrev gen : Gen X := ⟨m, x.warp.mat, x.fresh.surj⟩

lemma turn (U : Matrix X X ℂ) (hu : ValuedOrthonormalRows U) :
    ∃ y : ValuedDualFrame m X a, y.warp.mat = U * x.warp.mat := by
  obtain ⟨V, k, e⟩ := hu.retract
  refine ⟨⟨x.nonneg, x.warp.turn U hu.op, x.weft.turn Vᵀ k.transpose, ?_⟩, rfl⟩
  change U * _ * (Vᵀ * _)ᵀ = _
  rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc U,
    x.eq_one, Matrix.mul_one, e]

abbrev reindex (e : Y ≃ X) : ValuedDualFrame m Y a where
  nonneg := x.nonneg
  warp := x.warp.reindex e
  weft := x.weft.reindex e
  eq_one := by
    change (x.warp.mat * x.weft.matᵀ).submatrix e e = _
    ext
    simp [x.eq_one, Matrix.one_apply]

end ValuedDualFrame
end OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.BinaryExpansion
section

/-!
# Expansion into a pair of frames

The expansion from a smallness certificate uses a zero-one coefficient matrix.
A nonarchimedean singular value decomposition identifies the normalized rows
of the original generator among the rows of a larger frame, up to isometry.
-/

section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open TensorBound ThermalPrice Spectrum
open Matrix
open scoped Classical Kronecker
variable {X Y : Type} {a d : ℝ}

private def onOff (M : Matrix X Y ℂ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

private def BinaryShade (g : Gen X) (a d : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Matrix Y g.portLayout.port ℂ) (h : Surj M),
    (Gen.mk g.portLayout M h).Thread a ∧ Fintype.card Y ≤ d ∧ onOff M ∧ ContainsRows M g.mat

private lemma pulse_binary [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Tensor.Layout ℝ X) : BinaryShade (pulse net) 0 (Fintype.card X) :=
  ⟨X, inferInstance, _, _, thread_pulse net, le_rfl, fun i j =>
    by by_cases e : i = j <;> simp [Matrix.one_apply, e], ContainsRows.refl _⟩

private lemma binary_shade {g : Gen X} (h : g.Small a d) : BinaryShade g a d := by
  induction h with
  | mono _ e f ih =>
    obtain ⟨Y, _, M, hm, t, c, b, q⟩ := ih
    exact ⟨Y, inferInstance, M, hm, t.mono e, c.trans f, b, q⟩
  | wire y X =>
    rw [wire_pulse]; exact pulse_binary _
  | pulse => exact pulse_binary _
  | @void X _ g =>
    let : Fintype X := Fintype.ofIsEmpty
    exact ⟨X, inferInstance, _, _, thread_empty g, by simp, isEmptyElim, ContainsRows.refl _⟩
  | push _ A _ ih =>
    obtain ⟨Y, _, M, hm, t, c, b, q⟩ := ih
    exact ⟨Y, inferInstance, M, hm, t, c, b, q.mul A⟩
  | rows _ f _ ih =>
    obtain ⟨Y, _, M, hm, t, c, b, q⟩ := ih
    exact ⟨Y, inferInstance, M, hm, t, c, b, q.rows f⟩
  | prod h k i j =>
    obtain ⟨X, _, M, hm, t, c, b, q⟩ := i
    obtain ⟨Y, _, N, hn, u, d, b', p⟩ := j
    refine ⟨X × Y, inferInstance, M ⊗ₖ N, hm.kron hn, t.prod u, ?_, ?_, q.kron p t.fresh u.fresh⟩
    · rw [Fintype.card_prod, Nat.cast_mul]
      exact mul_le_mul c d (by positivity) h.size_nonneg
    · rintro ⟨i, j⟩ ⟨r, s⟩
      rcases b i r with e | e <;> rcases b' j s with f | f <;> simp [e, f]
  | @sigma I _ _ X g _ _ _ r hr ih =>
    choose Y f M hm t c b q using ih
    let k := fun i => Gen.mk (g i).portLayout (M i) (hm i)
    refine ⟨Sigma Y, inferInstance, (Gen.sigma k).mat, (Gen.sigma k).surj,
      Thread.spun_sigma k t r hr, ?_, ?_,
      ContainsRows.stack M hm (fun i => (g i).mat) (fun i => (g i).surj) q⟩
    · rw [Fintype.card_sigma, Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => c i
    · rintro ⟨i, x⟩ p
      by_cases hp : p ∈ Set.range (PortLayout.tag (fun j => (k j).portLayout) i)
      · obtain ⟨z, rfl⟩ := hp
        rw [sigma_mat_tag]; exact b i x z
      · exact Or.inl (sigma_mat_eq_zero k i x p hp)

variable [HasFullValueGroup]

private lemma envelope {g : Gen X} (h : g.Small a d) :
    ∃ (Y : Type) (_ : Fintype Y) (l : ValuedDualFrame g.portLayout Y a),
      Fintype.card Y ≤ d ∧ ∃ A : Matrix X Y ℂ, g.mat = A * l.warp.mat := by
  obtain ⟨Y, _, M, hm, t, c, b, q⟩ := binary_shade h
  have hop : EntrywiseNormBound M 1 := by
    refine ⟨zero_le_one, fun i j => ?_⟩
    rcases b i j with e | e <;> simp [e]
  let r : ValuedFrame g.portLayout Y a := ⟨M, hop, t.tp⟩
  have e : Mᵀ = Mᴴ := by ext i j; rcases b j i with p | p <;> simp [p]
  refine ⟨Y, inferInstance, ⟨t.nonneg, r, r, ?_⟩, c, _, (q.factor t.fresh).symm⟩
  change M * Mᵀ = _
  rw [e]
  exact t.fresh.eq

lemma Small.expandₚ [Fintype X] [DecidableEq X] {g : Gen X} (h : g.Small a d) (s : ValuedSVD g.mat) :
    ∃ (Z : Type) (_ : Fintype Z) (l : ValuedDualFrame g.portLayout (X ⊕ Z) a),
      Fintype.card (X ⊕ Z) ≤ d ∧ ∃ R : Matrix X X ℂ, ValuedOrthonormalRows R ∧
        s.right = R * (l.warp.mat.submatrix Sum.inl id) := by
  obtain ⟨Y, _, x, c, A, eA⟩ := envelope h
  have ha : Surj A := by
    intro v
    obtain ⟨w, hw⟩ := g.surj v
    rw [eA, ← mulVec_mulVec] at hw
    exact ⟨_, hw⟩
  obtain ⟨t, f, V, hf, hV, e⟩ := ValuedSVD.exists_picked ha
  let b : ValuedSVD g.mat :=
    ⟨t.pitch, t.left, t.right * x.warp.mat, t.left_mul, t.right_mul.mul x.fresh,
      by rw [← Matrix.mul_assoc, ← t.eq_mul, ← eA]⟩
  obtain ⟨R, hR, eR⟩ := b.right_change s (Matrix.one_mul _).symm
  obtain ⟨y, ey⟩ := x.turn V hV
  let Z := {j : Y // j ∉ Set.range f}
  let p : X ⊕ Z ≃ Y :=
    ((Equiv.ofInjective f hf).sumCongr (.refl Z)).trans (Equiv.sumCompl (· ∈ Set.range f))
  refine ⟨Z, inferInstance, y.reindex p, by rwa [Fintype.card_congr p], R, hR, ?_⟩
  change s.right = R * y.warp.mat.submatrix f id
  change s.right = R * (t.right * _) at eR
  rwa [e, Matrix.mul_assoc, ← ey, probe_mul] at eR

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.Pinching
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Norm and cost bounds at complementary outputs

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Pinching`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
namespace TensorBound.Cross

variable {X Y : Type}

/-- The old `remote` writes the conjugate resource to its output;
here we want to write any given resource. -/
abbrev remoteₚ (g : Gen (X ⊕ Y)) (z : ℂ) : Dst g := remote g.shadow z

variable [HasFullValueGroup] {m : PortLayout} {a : ℝ} [Fintype X] [Fintype Y]
variable (x : ValuedDualFrame m (X ⊕ Y) a) (v : m.port)

lemma route_rawₚ (z : ℂ) :
    raw (x.gen) * (shuttleₚ (((@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))) z) v)ᵀ = z • signal (x.gen) v := by
  have h' (i j) :
      ∑ k, x.warp.mat i k * x.weft.mat j k = if j = i then 1 else 0 := by

    simpa [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ i] using!
      congr_fun (congr_fun x.eq i) j
  ext ⟨i, t⟩ ⟨j, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases i with
  | none => simp [raw, signal]
  | some i =>
    by_cases ht : t = fun _ => false
    swap
    · simp [raw, signal, ht]
    by_cases hw : w = v
    swap
    · simp [raw, shuttleₚ, signal, ht, hw]
    simp [raw, shuttleₚ, signal, ht, hw, bar]
    simp_rw [mul_left_comm _ (phase _ _), ← Finset.mul_sum]
    rw [h']
    split
    · subst j; simp [phase]
    · simp

lemma route_vacₚ (z : ℂ) :
    vac (x.gen) v * (shuttleₚ (((@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))) z) v)ᵀ = ((@id (ℂ → Dst x.gen) (remoteₚ x.flip.gen))) z := by
  change vac x.flip.gen.shadow v * (shuttleₚ (bar x.flip.gen.shadow z) v)ᵀ =
    remote x.flip.gen.shadow z
  ext u w
  by_cases hu : u = (none, fun _ => true) <;>
    simp [vac, hu, Matrix.mul_apply, remote]
  simp [shuttleₚ]

variable [Nonempty (X ⊕ Y)]

lemma bar_okₚ {k : ℝ} {z : ℂ} (hz : ν z = 1)
    (s : Side) (hk : 0 < k) :
    TP ((m.scene (s.hub k) (X ⊕ Y)).prod (control m))
      (vec (shuttleₚ (((@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))) z) v)) (price (x.gen) a k) ∧
    EntrywiseNormBound (shuttleₚ (((@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))) z) v) 1 := by
  let D : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := diagonal (phase z)
  have d : EntrywiseNormBound D 1 :=
    .diagonal _ zero_le_one (by rintro (i | i) <;> simp [phase, hz])
  have eq : ((@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))) z = D * ((x.flip.gen)).mat := by
    ext; simp [D, bar, Gen.shadow]
  rw [eq]
  let r := x.weft.turn D d
  exact ⟨shuttle_tpₚ _ _ (r.tp s hk) v, shuttle_opₚ r.op v⟩

variable (b : ValuedVolumeData)

/-- Choose amplitudes so the input price ≤ 1 uniformly under relative phase.
Then after transmission and deletion of the overlapping sector,
the output costs only the kernel price with no additional cost. -/
lemma exchangeₚ {k : ℝ} (p : Plane) (hk : 0 < k) (c d : ℂ)
    (low : ∀ u : ℂ, ν u = ν c →
      b.price.ρ (input (x.gen) p) (u • vec (raw (x.gen)) + d • vec (vac (x.gen) v)) ≤ 1) :
    b.price.ρ (output (x.gen) p (b.flip.hub k))
      (c • vec (signal (x.gen) v) + d • vec (((@id (ℂ → Dst x.gen) (remoteₚ x.flip.gen))) 0)) ≤
      2 ^ price (x.gen) a k := by
  let f z := c • vec (signal (x.gen) v) + d • vec (((@id (ℂ → Dst x.gen) (remoteₚ x.flip.gen))) z)
  refine b.price.disk _ (f := f) ?_ ?_
  · intro i
    refine ⟨f 0 i, f 1 i - f 0 i, fun z => ?_⟩
    obtain ⟨u, i, w⟩ := i
    cases i <;> simp [f, vec, remoteₚ, remote, bar, phase, mul_left_comm]
  · intro z hz
    let M := (c/z) • raw (x.gen) + d • vac (x.gen) v
    have eq : f z = vec (M * (shuttleₚ (((@id (ℂ → Matrix (X ⊕ Y) x.gen.portLayout.port ℂ) (bar x.flip.gen.shadow))) z) v)ᵀ) := by
      unfold M
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, route_rawₚ,
        route_vacₚ, smul_smul, div_mul_cancel₀ _ (by intro h; simp [h] at hz)]
      rfl
    obtain ⟨tp, op⟩ := bar_okₚ x v hz b.side.flip hk
    rw [eq]
    refine (b.price.kernel_right (tp_transpose tp) op.transpose _ M).trans ?_
    rw [Real.one_rpow, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (low (c/z) (by simp [hz])))

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.SectorCosts
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Thermal prices of the sectors

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.SectorCost`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross

variable {X Y : Type}

variable (g : Gen (X ⊕ Y)) (v : g.portLayout.port) (b : ValuedVolumeData)

lemma raw_priceₚ [Fintype X] [Nonempty X] (h : ℝ) :
    b.price.ρ (input g (b.hub h)) (vec (raw g)) = (led g).faceₚ b h := by
  let f (x : X × g.portLayout.port) : Seat g.portLayout X × Bool × g.portLayout.port :=
    ((some x.1, fun _ => false), false, x.2)
  rw [Gen.face_eqₚ]
  have e : vec (led g).mat = vec (raw g) ∘ f := by
    ext; simp [vec, raw, f]
  rw [e]
  symm
  apply b.price.pull_eq
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h), fun _ _ => rfl⟩, fun _ => rfl, r.2⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩
    simp [f]
  · rintro ⟨⟨x, t⟩, c, i⟩ h
    cases x with
    | none => rfl
    | some x =>
      apply ite_eq_right
      rintro ⟨rfl, rfl⟩
      exact h ⟨(x, i), rfl⟩

variable [Fintype X]

lemma vac_priceₚ (p : Plane) : b.price.ρ (input g p) (vec (vac g v)) = 1 := by
  rw [show vec (vac g v) = Pi.single ((none, fun _ => true), true, v) 1 by
    ext ⟨u, w⟩; simp [vec, vac, Pi.single_apply]]
  simp [NonarchimedeanPrice.single]

variable [Fintype Y] [Nonempty (X ⊕ Y)]

lemma remote_priceₚ [Nonempty Y] (p : Plane) (k : ℝ) :
    (trail g.shadow).faceₚ b k ≤ b.price.ρ (output g p (b.hub k)) (vec (remote g 0)) := by
  let f (y : Y × g.portLayout.port) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((none, fun _ => true), .inr y.1, y.2)
  have e : vec (trail g.shadow).mat = vec (remote g 0) ∘ f := by
    ext; simp [vec, remote, f, bar, phase]
  rw [Gen.face_eqₚ, e]
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨(seatL ..).refl s _, fun h => congrArg Sum.inr (r.1 h), r.2⟩

lemma signal_priceₚ [Nonempty X] {p q : Plane} (hpq : 0 < dist p q) :
    (Fintype.card X : ℝ) ^ (dist p q) ≤
    b.price.ρ (output g p q) (vec (signal g v)) := by
  let f (x : X × X) : Seat g.portLayout X × (X ⊕ Y) × g.portLayout.port :=
    ((some x.1, fun _ => false), .inl x.2, v)

  have w := b.price.diag_pair hpq (fun _ : X => 1)
  have e : vec (diagonal (fun _ : X => (1 : ℂ))) = vec (signal g v) ∘ f := by
    ext; simp [vec, f, diagonal_apply, signal, eq_comm]
  rw [e] at w
  simp at w
  rw [← w, Real.rpow_inv_rpow (b.price.nonneg ..) hpq.ne']
  apply b.price.pull_le
  · intro s _ _ r
    exact ⟨⟨fun h => congrArg some (r.1 h), fun _ _ => rfl⟩,
      fun h => congrArg Sum.inl (r.2 h), g.portLayout.bank.refl s _⟩

open Tensor.Flat

lemma direct2ₚ {t : ℝ} (P : NonarchimedeanPrice ℂ t) {Z : Type} [Finite Z] [Nonempty Z]
    (L : Layout Plane Z) {s : Finset Plane} (hs : s.Nonempty) (hl : L.supp ⊆ s)
    (hw : 0 < Tensor.Flat.width s) (x y : Z → ℂ)
    (h : ∀ p ∈ s, ∀ i j, x i ≠ 0 → y j ≠ 0 → ¬ L.rel p i j) :
    P.ρ L (x+y) ^ (Tensor.Flat.width s)⁻¹ =
      P.ρ L x ^ (Tensor.Flat.width s)⁻¹ + P.ρ L y ^ (Tensor.Flat.width s)⁻¹ := by
  have k : Profile.Block s L (fun b => bif b then x else y) := by
    intro p hp a b i j r hi hj
    cases a <;> cases b
    · rfl
    · exact (h p hp j i hj hi (L.symm r)).elim
    · exact (h p hp i j hi hj r).elim
    · rfl
  simpa using P.direct k hs hl hw

lemma split_priceₚ (p q : Plane) (hw : 0 < Tensor.Flat.width (hall g.portLayout p q)) (c d : ℂ) :
    let w := (Tensor.Flat.width (hall g.portLayout p q))⁻¹
    let pay := b.price.ρ (output g p q)
    pay (c • vec (signal g v) + d • vec (remote g 0)) ^ w =
      pay (c • vec (signal g v)) ^ w + pay (d • vec (remote g 0)) ^ w := by
  apply direct2ₚ _ _ (Finset.insert_nonempty ..) (output_supp ..) hw
  rintro s hs ⟨⟨x, t⟩, i, w⟩ ⟨u, j, v'⟩ hx hy r

  cases x <;> simp [vec, signal] at hx
  obtain ⟨rfl, rfl, rfl, _⟩ := hx
  cases j <;> simp [vec, remote, bar, phase] at hy
  obtain ⟨rfl, _⟩ := hy
  simp [lobby] at hs
  rcases hs with rfl|rfl|⟨y, hy, rfl⟩
  · cases r.2.1 rfl
  · cases r.1.1 rfl
  · cases r.1.2 ⟨y, hy⟩ rfl

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.EntropyBounds
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Entropy bounds for complementary sectors

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Entropy`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross

lemma Reward.amplitudeₚ {w v p x y d t : ℝ} (h : Reward w v p x y d)
    (hw : 0 < w) (hv : 0 < v) (hp : 0 ≤ p) (ht : 0 < t) (M : ℝ) :
    ∃ c : ℂ, (ν c ^ t * x) ^ w⁻¹ = p ∧
      p * (v + d - M) ≤
        (ν c ^ t * y) ^ v⁻¹ * (v / Real.exp (M/v)) := by
  obtain ⟨c, hc⟩ := h.amplitude hw hv hp ht M
  by_cases hz : c = 0
  · subst c
    exact ⟨0, by simpa using hc⟩
  · exact ⟨HasFullValueGroup.exp (Real.log ‖c‖), by simpa [Real.exp_log (norm_pos_iff.mpr hz)]⟩

variable {X Y : Type} {a : ℝ} {m : PortLayout}
variable [Fintype X] [Fintype Y] [Nonempty (X ⊕ Y)]
variable (x : ValuedDualFrame m (X ⊕ Y) a) (v : m.port) (b : ValuedVolumeData)

open Tensor.Flat

lemma rewardsₚ (r : Plane) {k p q w : ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p+q = 1) {d e : ℝ} :
    let s := b.flip.hub k
    let u := Tensor.Flat.width (hall m r s)
    let pay := b.price.ρ (input (x.gen) r)
    let get := b.price.ρ (output (x.gen) r s)
    0 < w → Tensor.Flat.width (lobby m r) ≤ w → 0 < u →
    Reward w u p (pay (vec (raw (x.gen)))) (get (vec (signal (x.gen) v))) d →
    Reward w u q (pay (vec (vac (x.gen) v)))
      (get (vec (@id (ℂ → Dst (x.gen)) (remoteₚ (x.flip.gen)) 0))) e →
    p * d + q * e ≤ price (x.gen) a k * Real.log 2 := by
  intro s u pay get hw hw' hu hx hy
  let M := price (x.gen) a k * Real.log 2
  obtain ⟨α, hα, oα⟩ := hx.amplitudeₚ hw hu hp b.tpos M
  obtain ⟨β, hβ, oβ⟩ := hy.amplitudeₚ hw hu hq b.tpos M
  have low (z : ℂ) (hz : ν z = ν α) :
      pay (z • vec (raw (x.gen)) + β • vec (vac (x.gen) v)) ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (b.price.nonneg ..) zero_le_one (inv_pos.mpr hw)).mp
    refine (b.price.add _ (Finset.insert_nonempty ..) (input_supp (x.gen) r) hw hw' _ _).trans ?_
    rw [NonarchimedeanPrice.smul, NonarchimedeanPrice.smul, hz, hα, hβ, hone, Real.one_rpow]
  have out := Real.rpow_le_rpow (b.price.nonneg ..)
    (exchangeₚ x v b r hk α β low) (inv_nonneg.mpr hu.le)
  have E : 2 ^ price (x.gen) a k = Real.exp M := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm]
  have split :
      get (α • vec (signal (x.gen) v) + β • vec (@id (ℂ → Dst (x.gen)) (remoteₚ (x.flip.gen)) 0)) ^ u⁻¹ =
      get (α • vec (signal (x.gen) v)) ^ u⁻¹ + get (β • vec (@id (ℂ → Dst (x.gen)) (remoteₚ (x.flip.gen)) 0)) ^ u⁻¹ :=
    split_priceₚ ((x.flip.gen)).shadow v b _ _ hu α β
  unfold get at split
  rw [split, NonarchimedeanPrice.smul, NonarchimedeanPrice.smul,
    E, ← Real.exp_mul, ← div_eq_mul_inv] at out
  have H := add_le_add oα oβ
  rw [← add_mul] at H
  have J := H.trans (mul_le_mul_of_nonneg_right out (by positivity))
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at J
  change _ ≤ M
  linarith only [J, show (p+q)*(u-M) = u-M by rw [hone, one_mul]]

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.ComplementaryBounds
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Cost bounds for complementary sectors

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.DualBound`.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
namespace TensorBound.Cross

variable {X Y : Type}

open Tensor.Flat

lemma dist_oppositeₚ (b : ValuedVolumeData) {h k : ℝ} (h_pos : 0 < h) (hk : 0 < k) :
    dist (b.hub h) (b.flip.hub k) = h+k := by
  unfold ValuedVolumeData.hub
  rw [ValuedVolumeData.flip_side, Side.flip_hub, Side.dist_hub, sub_neg_eq_add, abs_of_pos (by positivity)]

variable [Fintype X] [Fintype Y] {m : PortLayout} {a : ℝ}
variable (x : ValuedDualFrame m (X ⊕ Y) a) (b : ValuedVolumeData)

section

variable [Nonempty (X ⊕ Y)]

lemma raw_rewardₚ (v : m.port) {h k L p w u E : ℝ} (h_pos : 0 < h) (hk : 0 < k)
    (hL : 0 < L) (hp : p ≤ 1) (hx : (Fintype.card X : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input (x.gen) (b.hub h)) (vec (raw (x.gen))))
      (b.price.ρ (output (x.gen) (b.hub h) (b.flip.hub k)) (vec (signal (x.gen) v)))
      (k * Real.log L - (led (x.gen)).feeₚ b h + E * Real.log p) := by
  intro pos
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card X by rw [hx]; positivity))

  rw [raw_priceₚ]
  have d := signal_priceₚ (x.gen) v b (show 0 < dist (b.hub h) (b.flip.hub k) by
    rw [dist_oppositeₚ _ h_pos hk]; positivity)
  refine ⟨Gen.face_posₚ .., lt_of_lt_of_le (by positivity) d, ?_⟩
  have l := Real.log_le_log (by positivity) d
  rw [dist_oppositeₚ _ h_pos hk, Real.log_rpow (by positivity),
    hx, Real.log_mul pos.ne' hL.ne'] at l
  rw [Gen.feeₚ, hx, Real.log_mul pos.ne' hL.ne']
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma vac_rewardₚ (v : m.port) (h : ℝ) {k L p w u E : ℝ}
    (hL : 0 < L)
    (hp : p ≤ 1) (hy : (Fintype.card Y : ℝ) = p * L)
    (hw : w-u+k ≤ E) :
    Reward w u p (b.price.ρ (input (x.gen) (b.hub h)) (vec (vac (x.gen) v)))
      (b.price.ρ (output (x.gen) (b.hub h) (b.flip.hub k))
        (vec (remoteₚ (x.flip.gen) 0)))
      (k * Real.log L + (trail (x.flip.gen)).feeₚ b.flip k + E * Real.log p) := by
  intro pos
  have : Nonempty Y := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card Y by rw [hy]; positivity))
  have d : (trail (x.flip.gen)).faceₚ b.flip k ≤
      b.price.ρ (output (x.gen) (b.hub h) (b.flip.hub k)) (vec (remoteₚ (x.flip.gen) 0)) := by
    have he := remote_priceₚ ((x.flip.gen)).shadow b.flip (b.hub h) k
    rw [Gen.shadow_shadow] at he
    exact he
  have l := Real.log_le_log (Gen.face_posₚ ..) d

  have dpos := lt_of_lt_of_le (Gen.face_posₚ ..) d
  rw [vac_priceₚ]
  refine ⟨zero_lt_one, dpos, ?_⟩
  rw [Gen.feeₚ, hy, Real.log_mul pos.ne' hL.ne', Real.log_one]
  linarith only [l, mul_le_mul_of_nonpos_right hw (Real.log_nonpos pos.le hp)]

lemma split_leₚ {h k L p q : ℝ} (h_pos : 0 < h) (hk : 0 < k)
    (hL : 0 < L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hone : p + q = 1)
    (hx : (Fintype.card X : ℝ) = p * L) (hy : (Fintype.card Y : ℝ) = q * L) :
    let E := 2 * m.rad
    p * (k * Real.log L - (led (x.gen)).feeₚ b h + E * Real.log p) +
      q * (k * Real.log L + (trail (x.flip.gen)).feeₚ b.flip k + E * Real.log q) ≤
      price (x.gen) a k * Real.log 2 := by
  intro E
  let r := b.hub h
  let s := b.flip.hub k
  have inw : Tensor.Flat.width (lobby m r) ≤ h + 2 * m.rad := by
    simpa [abs_of_pos h_pos, lobby, r, ValuedVolumeData.hub] using b.side.width_hub_le h m.sites_nonempty
      (fun _ => m.le_rad)

  have outw : h+k ≤ Tensor.Flat.width (hall m r s) := by
    rw [← dist_oppositeₚ b h_pos hk, ← Cap.width_pair]
    apply OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [hall, lobby, r, s]
  have := m.rad_nonneg
  refine rewardsₚ x (Classical.arbitrary _) b r hk hp hq hone
    (by positivity) inw (lt_of_lt_of_le (by positivity) outw) ?_ ?_
  · apply raw_rewardₚ x b _ h_pos hk hL (by linarith) hx
    unfold E
    linarith
  · apply vac_rewardₚ x b _ _ hL (by linarith) hy
    unfold E
    linarith

end

/-- Inequality of complementary sectors. The hubs are opposite, at
independently chosen distances. -/
theorem complementaryₚ {h k : ℝ} (h_pos : 0 < h) (hk : 0 < k) :
    (Fintype.card Y : ℝ) * (trail x.flip.gen).feeₚ b.flip k ≤
      Fintype.card X * (led x.gen).feeₚ b h +
      Fintype.card (X ⊕ Y) * (4 * (a + m.rad) +
        (far m k - k) * Real.log (Fintype.card (X ⊕ Y))) := by
  rcases isEmpty_or_nonempty (X ⊕ Y) with e|_
  · have : IsEmpty X := ⟨fun x => e.false (.inl x)⟩
    have : IsEmpty Y := ⟨fun y => e.false (.inr y)⟩
    simp
  let L : ℝ := Fintype.card (X ⊕ Y)
  have hL : 0 < L := by unfold L; positivity
  let p := Fintype.card X / L
  let q := Fintype.card Y / L
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hone : p + q = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL.ne']
    simp [L]
  have hx : (Fintype.card X : ℝ) = p*L := (div_mul_cancel₀ _ hL.ne').symm

  have hy : (Fintype.card Y : ℝ) = q*L := (div_mul_cancel₀ _ hL.ne').symm
  rw [hx, hy, mul_comm p, mul_comm q, mul_assoc, mul_assoc, ← mul_add]
  have t := split_leₚ x b h_pos hk hL hp hq hone hx hy
  let E := 2 * m.rad
  have ep : price x.gen a k * Real.log 2 = far m k * Real.log L + a + E * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [price, bits_eq, Real.logb, show x.gen.portLayout = m from rfl]
    unfold L E
    field_simp
  have he : 0 ≤ E := mul_nonneg (by norm_num) m.rad_nonneg
  have pen : -E ≤ E * (p * Real.log p + q * Real.log q) := by
    rw [← mul_neg_one]
    apply mul_le_mul_of_nonneg_left _ he
    linarith [log_penalty hp, log_penalty hq]
  rw [ep] at t
  apply mul_le_mul_of_nonneg_left _ hL.le
  linarith only [t, pen, show E * Real.log 2 ≤ E by
      exact mul_le_of_le_one_right he (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]),
    show (p+q)*(k * Real.log L) = k * Real.log L by rw [hone, one_mul],
    x.nonneg]

end TensorBound.Cross
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.UniformBounds
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Uniform convergence of generator volumes

We combine the bounds for complementary sectors with the nonarchimedean
diagonalization to obtain an estimate uniform in the choice of generators.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformLimit`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Complement`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformEstimate`.
-/

section

open Filter

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

open Cross
variable [HasFullValueGroup]

private lemma rowCount_mul_logCost_le_total_add {m : PortLayout} {X Y : Type} [Fintype X] [Fintype Y] {a d h : ℝ}
    (x : ValuedDualFrame m (X ⊕ Y) a) (hd : Fintype.card (X ⊕ Y) ≤ d) (b : ValuedVolumeData)
    (hp : 0 < h) (hc : breeze m h ≤ b.t) :
    (Fintype.card X : ℝ) * (led x.gen).feeₚ b h ≤
      (led x.gen).totalₚ b + 8 * d * (a + m.rad + b.t) := by
  let D : ℝ := Fintype.card (X ⊕ Y)
  let extra := (far m h - h) * Real.log D
  let back := (Fintype.card Y : ℝ) * (trail x.flip.gen).feeₚ b.flip h
  -- Use complementary bound with both hubs at h, applied to the flipped pair of frames.
  have rev : (Fintype.card X : ℝ) * (led x.gen).feeₚ b h ≤
      back + D * (4 * (a + m.rad) + extra) := by
    have j := complementaryₚ (x.flip.reindex (Equiv.sumComm Y X)) b.flip hp hp
    rw [ValuedVolumeData.flip_flip, Fintype.card_congr (Equiv.sumComm Y X)] at j
    exact j
  -- And with the first hub sent out to infinity.
  have fwd : back ≤
      (led x.gen).totalₚ b + D * (4 * (a + m.rad) + extra) :=
    ge_of_tendsto ((Gen.tends_totalₚ ..).add_const _)
      ((eventually_gt_atTop 0).mono (fun _ h_pos => complementaryₚ x b h_pos hp))
  have c : extra ≤ b.t := by
    unfold extra D
    rcases isEmpty_or_nonempty (X ⊕ Y) with _|_
    · rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]; exact b.tpos.le
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr x.gen.surj.dim_bound))
      (sub_nonneg.mpr (le_far ..))).trans hc
  have e : extra ≤ 4 * b.t := c.trans (by linarith [b.tpos])
  have nn := add_nonneg (add_nonneg x.nonneg m.rad_nonneg) b.tpos.le
  change D ≤ d at hd
  linarith only [rev, fwd, mul_le_mul_of_nonneg_right hd nn,
    mul_le_mul_of_nonneg_left e (by unfold D; positivity : 0 ≤ D)]

theorem uniformVolumeBound : UniformVolumeBound := by
  intro m X _ _ t K ht
  filter_upwards [Gen.uniform_normalization_bound X m (t*K) ht, eventually_gt_atTop 0,
    (tends_breeze m).eventually (gt_mem_nhds ht)] with h hu hp hc b et g em s hs a d hg
  subst m
  subst t
  obtain ⟨Y, _, x, hd, R, hR, e⟩ := hg.expandₚ s
  have h_normalized : (Fintype.card X : ℝ) * (g.dryₚ s).feeₚ b h ≤
      Fintype.card X * (g.dryₚ s).volₚ b + 8 * d * (a + g.portLayout.rad + b.t) := by
    have ef : (g.dryₚ s).feeₚ b h = (led x.gen).feeₚ b h :=
      Gen.fee_of_unitaryₚ _ _ _ hR e b h
    have ev : (g.dryₚ s).volₚ b = (led x.gen).volₚ b :=
      Gen.vol_of_unitaryₚ _ _ _ hR e b
    rw [ef, ev]
    exact rowCount_mul_logCost_le_total_add x hd b hp (le_of_lt hc)
  have h_normalization_error := mul_le_mul_of_nonneg_left (abs_le.mp (hu b g rfl s (by
    intro i
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hs i) ht.le))).2 (Nat.cast_nonneg (Fintype.card X))
  rw [Gen.totalₚ, g.vol_dryₚ s]
  linarith only [h_normalized, h_normalization_error, mul_le_mul_of_nonneg_right hg.card ht.le,
    mul_nonneg hg.size_nonneg ht.le,
    mul_nonneg hg.size_nonneg (add_nonneg hg.err_nonneg g.portLayout.rad_nonneg)]

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

theorem UniformVolumeTheory.holds : UniformVolumeTheory where
  uniform := TensorBound.uniformVolumeBound

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
