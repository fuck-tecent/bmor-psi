import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part022Barrier
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part061Interpolation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Basic
section

/-!
# Cylinder rule

Interface to calibration in a single cylindrical variable, for deriving
joint disk interpolation from axial disk interpolation.
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Circuit CAT

/-- Analytic disk staying in the radius-`L` region in log-coordinate. -/
structure Sail (L : ℝ) (u : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ u (Metric.closedBall 0 1)
  bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖u z‖ ≤ L

section
variable {A : StateSpace} {X : Type} [AddCommGroup X]

/-- `x` capped loop within `d` of the data. -/
structure Models (d : ℝ) (u : Circle → A X) (x : C(Circle, A X)) : Prop where
  caps : ∀ z, StateSpace.Caps 0 1 (x z)
  close : ∀ z, dist (x z) (u z) ≤ d

/-- Approximately cylindrical field, near-vertical on analytic disks.
The error budget `d` is in physical StateSpace distance units; `L` is the allowed
radius in log-coordinate, `exp(-H)` the perturbation scale. -/
structure Cylindrical (d L H : ℝ) (g : Equiv.Perm X) (f : ℂ → A X) : Prop where
  caps : ∀ w, StateSpace.Caps 0 1 (f w)
  shift (w w' : ℂ) (n : ℤ) (hw : ‖w‖ ≤ L) (hw' : ‖w'‖ ≤ L)
      (hs : ‖w - w' - n * (2 * Real.pi * Complex.I)‖ ≤ Real.exp (-H)) :
      dist (f w) (run (g ^ n) (f w')) ≤ d
  vertical (u : ℂ → ℂ) (hu : Sail L u) :
    ∃ x : C(Circle, A X), Models d (fun z ↦ f (u z)) x ∧
      dist (wCenter x) (f (u 0)) ≤ d

end

/-- Cylinder estimate for a population of equipped arenas.

Informally: take a barrel at each circle point, with common generator;
sample at disk points for one disk, then again for another, with same center;
if loops model both samples, their W centers are close.
The barrels need not vary continuously on the circle. -/
def Rule (p : StateSpace → ℝ → Prop) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
  ∃ τ : ℝ, 0 < τ ∧ ∃ M : ℝ, 1 ≤ M ∧ ∃ H₀ : ℝ,
    ∀ H : ℝ, H₀ ≤ H →
    ∀ (A : StateSpace) (k : ℝ), 2 ≤ k → p A k →
    ∀ (X : Type) [AddCommGroup X] [Alphabet X], width X ≤ C * Real.log k →
    ∀ (g : Equiv.Perm X) (f : Circle → ℂ → A X),
      (∀ z, Cylindrical (τ * √(Real.log k)) (M * H) H g (f z)) →
    ∀ (u v : ℂ → ℂ), Sail (H / 2) u → Sail (H / 2) v → u 0 = v 0 →
    ∀ (x y : C(Circle, A X)),
      Models (τ * √(Real.log k)) (fun z ↦ f z (u z)) x →
      Models (τ * √(Real.log k)) (fun z ↦ f z (v z)) y →
      dist (wCenter x) (wCenter y) ≤ ε * √(Real.log k)

/-- ScaledFamily population supports the cylinder rule. -/
def Sturdy {ι : Type} (B : Growth.ScaledFamily ι) (k : ι → ℝ) : Prop :=
  ∃ p, Rule p ∧ ∀ i, p (B.arena i) (k i)

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Maxwell
section

noncomputable section
open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Microstates

open OAI.Analysis.MatrixNorm

open Matrix CAT
open scoped Kronecker unitInterval

variable (d : Microstates) [StateSpace.Facts] [Ready] [GLAction]

variable {ι κ α β : Type}

section Actions
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Finite α] [Finite β]

/-- Square with reindexing; easy to test by entries. -/
lemma gl_reindex_of_entries {M : Matrix ι κ ℂ} {N} (h : InversePair M N)
    (e : ι ≃ α) (f : κ ≃ β) (A : Matrix α β ℂ)
    (hA : ∀ i j, A (e i) (f j) = M i j) (x : d.Pad κ) :
    d.gl A (d.reindex f x) = d.reindex e (d.gl M x) := by
  have ha : A = Matrix.reindex e f M := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    simp [hA]
  rw [ha, d.gl_reindex h, d.reindex_symm]

end Actions

/-- Independent action on each item of a tensorFamily. -/
lemma gl_tensorFamily [s : Fintype α] [dac : DecidableEq α] {ι κ : α → Type}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) ℂ} {B : ∀ i, Matrix (κ i) (ι i) ℂ}
    (h : ∀ i, InversePair (A i) (B i)) (x : ∀ i, d.Pad (κ i)) :
    d.gl (Matrix.blockDiagonal' A) (d.tensorFamily x) = d.tensorFamily fun i => d.gl (A i) (x i) := by
  revert α
  apply @Circuit.nary_induction
  · intros
    exact Subsingleton.elim _ _
  · intro α s dac' i ih dac ι κ _ _ _ _ A B h x
    obtain rfl : dac' = dac := Subsingleton.elim ..
    have rest := InversePair.blockDiagonal' (fun j : {j // j ≠ i} => h j)
    rw [d.tensorFamily_splitAt x i, d.tensorFamily_splitAt (fun i => d.gl (A i) (x i)) i,
      d.gl_reindex_of_entries ((h i).fromBlocks rest) (unpeel i _)]
    · rw [d.gl_tensor (h i) rest, ih]
      exact fun _ => h _
    · rintro (p | ⟨j, p⟩) (q | ⟨k, q⟩)
      · exact Matrix.blockDiagonal'_apply_eq ..
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm k.property)
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ j.property
      · change (blockDiagonal' A) ⟨j.val, p⟩ ⟨k.val, q⟩ =
          (blockDiagonal' (fun j : {j // j ≠ i} => A j)) ⟨j, p⟩ ⟨k, q⟩
        by_cases hj : j = k
        · subst hj; rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
        · rw [blockDiagonal'_apply_ne _ _ _ (Subtype.coe_injective.ne hj),
            blockDiagonal'_apply_ne _ _ _ hj]

lemma gl_tensorRows [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : α → Matrix ι κ ℂ} {B : α → Matrix κ ι ℂ}
    (h : ∀ i, InversePair (A i) (B i)) (x : α → d.Pad κ) :
    d.gl (rowBlockDiagonal A) (d.tensorRows x) = d.tensorRows fun i => d.gl (A i) (x i) := by
  rw [tensorRows, tensorRows, d.gl_reindex_of_entries (InversePair.blockDiagonal' h)
    (Equiv.sigmaEquivProd α ι)]
  · rw [d.gl_tensorFamily h]
  · rintro ⟨i, p⟩ ⟨j, q⟩
    change rowBlockDiagonal A (i, p) (j, q) = _
    by_cases e : i = j
    · subst j; rw [blockDiagonal'_apply_eq, rowBlockDiagonal_same]
    · rw [blockDiagonal'_apply_ne _ _ _ e, rowBlockDiagonal_apply, ite_eq_right e]

lemma gl_one_kron_tensorRows [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι κ ℂ} {B} (h : InversePair A B) (x : α → d.Pad κ) :
    d.gl (1 ⊗ₖ A) (d.tensorRows x) = d.tensorRows fun i => d.gl A (x i) := by
  rw [← rowBlockDiagonal_const]
  exact d.gl_tensorRows (fun _ => h) x

omit [Ready] [GLAction] in
lemma single_prod [Finite α] (x : α → d.Pad Unit) :
    d.tensorScalars x = d.reindex (Equiv.prodPUnit ..) (d.tensorRows x) := d.reindex_trans ..

/-- Independent scalars on singletons. -/
lemma gl_tensorScalars [Fintype α] [DecidableEq α] {f : α → ℂ}
    (hf : ∀ i, f i ≠ 0) (x : α → d.Pad Unit) :
    d.gl (diagonal f) (d.tensorScalars x) =
      d.tensorScalars fun i => d.gl (f i • 1) (x i) := by
  have h (i : α) : InversePair (f i • (1 : Matrix Unit Unit ℂ)) ((f i)⁻¹ • 1) :=
    InversePair.one.smul (mul_inv_cancel₀ (hf i))
  rw [single_prod, single_prod, d.gl_reindex_of_entries (InversePair.rowBlockDiagonal h) (Equiv.prodPUnit ..)]
  · rw [d.gl_tensorRows h]
  · rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    change diagonal f i j = _
    simp [diagonal_apply, rowBlockDiagonal_apply]

variable {d}

/-- Exact Maxwell symmetry: unitary remixing any number of copies fixes the copy tensor power. -/
structure Maxwell [Finite ι] (x : d.Pad ι) : Prop where
  fixed [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]
      {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
      d.gl (U ⊗ₖ 1) (d.tensorRows fun _ => x) = d.tensorRows fun _ => x

omit [GLAction] in
lemma maxwell_of_fixed [Finite ι] [di : DecidableEq ι] (x : d.Pad ι)
    (hx : ∀ {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ),
      InversePair U Uᴴ → d.gl (U ⊗ₖ 1) (d.tensorRows fun _ => x) = d.tensorRows fun _ => x) :
    Maxwell x := by
  constructor
  intro de
  have : de = di := Subsingleton.elim ..
  subst de
  intro α _ _ U h
  exact hx U h

omit [GLAction] in
lemma Maxwell.of_empty [Finite ι] [IsEmpty ι] (x : d.Pad ι) : Maxwell x := by
  constructor
  intros _ _ _ _ _ _
  exact Subsingleton.elim _ _

lemma Maxwell.gl [Fintype ι] [Fintype κ] [dκ : DecidableEq κ] [DecidableEq ι]
    {x : d.Pad κ} (hx : Maxwell x) {M : Matrix ι κ ℂ} {N} (h : InversePair M N) :
    Maxwell (d.gl M x) := by
  apply maxwell_of_fixed
  intro α _ _ U hU
  rw [← d.gl_one_kron_tensorRows h (fun _ => x)]
  have sq :
      (U ⊗ₖ (1 : Matrix ι ι ℂ)) * (1 ⊗ₖ M) = (1 ⊗ₖ M) * (U ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have h' := InversePair.kronecker (InversePair.one (ι := α)) h
  rw [← d.gl_mul (hU.kronecker InversePair.one) h', sq,
    d.gl_mul h' (hU.kronecker InversePair.one), hx.fixed hU]

lemma Maxwell.reindex [Finite ι] [Finite κ] {x : d.Pad ι} (hx : Maxwell x) (e : ι ≃ κ) :
    Maxwell (d.reindex e x) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [← d.gl_pmat]
  exact hx.gl (InversePair.pmat e)

private lemma fixed_sum_iff [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype α] [DecidableEq α] (x : d.Pad (α × (ι ⊕ κ))) {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
    d.gl (U ⊗ₖ 1) x = x ↔
      d.gl (fromBlocks (U ⊗ₖ 1) 0 0 (U ⊗ₖ 1)) (d.reindex (Equiv.prodSumDistrib ..) x) =
      d.reindex (Equiv.prodSumDistrib ..) x := by
  rw [d.gl_reindex_of_entries (h.kronecker InversePair.one) (Equiv.prodSumDistrib ..)]
  · exact (d.isometry_reindex _).injective.eq_iff.symm
  · rintro ⟨i, p|p⟩ ⟨j, q|q⟩ <;> simp [kroneckerMap_apply, Matrix.one_apply]

/-- Projections via the grading preserve exact Maxwell symmetry. -/
lemma Maxwell.splitGrade [Finite ι] [Finite κ] {x : d.Pad (ι ⊕ κ)} (hx : Maxwell x) :
    Maxwell (d.splitGrade x).1 ∧ Maxwell (d.splitGrade x).2 := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  constructor <;> apply maxwell_of_fixed <;> intro α _ _ U h
  all_goals
    have e := congrArg d.splitGrade ((fixed_sum_iff _ h).mp (hx.fixed h))
    rw [d.splitGrade_gl (h.kronecker InversePair.one) (h.kronecker InversePair.one), d.splitGrade_tensorRows] at e
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

lemma Maxwell.tensor [Finite ι] [Finite κ] {x : d.Pad ι} {y : d.Pad κ}
    (hx : Maxwell x) (hy : Maxwell y) : Maxwell (d.tensor x y) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply maxwell_of_fixed
  intro α _ _ U h
  apply (fixed_sum_iff _ h).mpr
  have e : d.reindex (Equiv.prodSumDistrib α ι κ) (d.tensorRows fun _ => d.tensor x y) =
      d.tensor (d.tensorRows fun _ => x) (d.tensorRows fun _ => y) := by
    apply d.address_injective
    simp [Finset.prod_mul_distrib]
  rw [e, d.gl_tensor (h.kronecker InversePair.one) (h.kronecker InversePair.one),
    hx.fixed h, hy.fixed h]

lemma maxwell_tensor_iff [Finite ι] [Finite κ] {x : d.Pad ι} {y : d.Pad κ} :
    Maxwell (d.tensor x y) ↔ Maxwell x ∧ Maxwell y :=
  ⟨fun h => by simpa only [d.splitGrade_tensor] using h.splitGrade, fun ⟨hx, hy⟩ => hx.tensor hy⟩

lemma maxwell_reindex_iff [Finite ι] [Finite κ] (x : d.Pad ι) (e : ι ≃ κ) :
    Maxwell (d.reindex e x) ↔ Maxwell x :=
  ⟨fun h => by simpa only [d.reindex_symm] using h.reindex e.symm, fun h => h.reindex e⟩

lemma maxwell_tensorFamily_iff [Finite α] {ι : α → Type} [∀ i, Finite (ι i)] (x : ∀ i, d.Pad (ι i)) :
    Maxwell (d.tensorFamily x) ↔ ∀ i, Maxwell (x i) := by
  constructor
  · intro h i
    rw [d.tensorFamily_splitAt x i, maxwell_reindex_iff, maxwell_tensor_iff] at h
    exact h.1
  revert α
  apply @Circuit.nary_induction_fin
  · intros
    exact Maxwell.of_empty _
  intro α _ _ i ih ι _ x hx
  rw [d.tensorFamily_splitAt x i, maxwell_reindex_iff, maxwell_tensor_iff]
  exact ⟨hx i, ih _ fun j => hx j⟩

lemma maxwell_tensorRows_iff [Finite α] [Finite ι] (x : α → d.Pad ι) :
    Maxwell (d.tensorRows x) ↔ ∀ i, Maxwell (x i) := by
  rw [tensorRows, maxwell_reindex_iff, maxwell_tensorFamily_iff]

lemma maxwell_tensorScalars_iff [Finite α] (x : α → d.Pad Unit) :
    Maxwell (d.tensorScalars x) ↔ ∀ i, Maxwell (x i) := by
  rw [tensorScalars, maxwell_reindex_iff, maxwell_tensorFamily_iff]

lemma Maxwell.chord [Finite ι] {x y : d.Pad ι} (hx : Maxwell x) (hy : Maxwell y) (t : I) :
    Maxwell (CAT.chord x y t) := by
  let := Fintype.ofFinite ι
  constructor
  intro _ α _ _ U h
  rw [d.tensorRows_chord (fun _ => x) (fun _ => y),
    (d.isometry_gl (h.kronecker InversePair.one)).map_chord, hx.fixed h, hy.fixed h]

omit [GLAction] [Ready] in
lemma dist_sq_power (d : Microstates) [Finite ι] (x y : d.Pad ι) (α : Type) [Fintype α] :
    dist (d.tensorRows fun _ : α => x) (d.tensorRows fun _ => y) ^ 2 =
    Fintype.card α * dist x y ^ 2 := by simp [d.sq_tensorRows]

lemma Maxwell.wCenter [Finite ι] {f : C(Circle, d.Pad ι)} (h : ∀ z, Maxwell (f z)) :
    Maxwell (CAT.wCenter f) := by
  let := Fintype.ofFinite ι
  constructor
  intro _ α _ _ U hh
  let g : C(Circle, d.Pad (α × ι)) := ⟨_, d.continuous_tensorRows (fun _ => f.continuous)⟩
  rw [d.tensorRows_wCenter (fun _ => f) g (fun _ => rfl)]
  exact (d.wMap_gl (hh.kronecker InversePair.one)).map g g fun z => (h z).fixed hh

lemma isClosed_maxwell (d : Microstates) [Finite ι] :
    IsClosed {x : d.Pad ι | Maxwell x} := by
  let := Fintype.ofFinite ι
  rw [isClosed_iff_frequently]
  intro x hx
  constructor
  intro _ α _ _ U h
  have g : Continuous fun x : d.Pad ι => d.tensorRows fun _ : α => x :=
    d.continuous_tensorRows fun _ => continuous_id
  exact isClosed_iff_frequently.mp
    (isClosed_eq ((d.isometry_gl (h.kronecker InversePair.one)).continuous.comp g) g) x
    (hx.mono fun y (hy : Maxwell y) => hy.fixed h)

/-- Every Maxwell state is invariant under rotation by a scalar phase. -/
lemma Maxwell.phase [Finite ι] [DecidableEq ι] {x : d.Pad ι}
    (hx : Maxwell x) (z : Circle) :
    d.gl ((z : ℂ) • 1) x = x := by
  let := Fintype.ofFinite ι
  let U := (z : ℂ) • (1 : Matrix Unit Unit ℂ)
  have h : InversePair U Uᴴ := by
    dsimp [U]
    rw [conjTranspose_smul, conjTranspose_one]
    exact InversePair.one.smul (by simp [← Circle.coe_inv_eq_conj])
  let e := Equiv.punitProd ι
  have eq : d.reindex e (d.tensorRows fun _ : Unit => x) = x := by
    apply d.address_injective
    simp [e]; rfl
  rw [← eq, d.gl_reindex_of_entries (h.kronecker InversePair.one) e, hx.fixed h]
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  simp [U, e, kroneckerMap_apply]

lemma Maxwell.fill [Finite ι] {f : C(Circle, d.Pad ι)} (h : ∀ z, Maxwell (f z))
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    Maxwell (CAT.fill f z) := by
  rcases disk_cases hz with hin | ⟨w, rfl⟩
  · rw [fill_eq hin]; exact Maxwell.wCenter fun _ => h _
  · rw [fill_circle]; exact h _

/-- Continuous nearest-Maxwell-point projection, for use in lifting disks. -/
lemma exists_continuous_project_maxwell (d : Microstates) [Finite ι]
    (hne : ∃ x : d.Pad ι, Maxwell x) :
    ∃ p : d.Ambient ι → d.Pad ι, Continuous p ∧ (∀ z, Maxwell (p z)) ∧
      ∀ z x, Maxwell x → dist (p z).val z ≤ dist x.val z := by
  let s := Pad.val '' {x : d.Pad ι | Maxwell x}
  have hg : Geoconvex s := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t
    exact ⟨_, Maxwell.chord hx hy t, Pad.val_chord ..⟩
  have hc : IsComplete s :=
    (Pad.isometry_val.isClosedEmbedding.isClosedMap _ (d.isClosed_maxwell)).isComplete
  have h := hg.projects hc (Set.Nonempty.image Pad.val (show Set.Nonempty _ from hne))
  choose p hp hq using fun z => (h z).mem
  refine ⟨p, LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_), hp, ?_⟩
  · intro a b
    rw [← Pad.dist_val, hq, hq, NNReal.coe_one, one_mul]
    exact (h a).contract (h b)
  intro z x hx
  rw [hq, dist_comm, dist_comm x.val]
  exact (h z).dist_le ⟨_, hx, rfl⟩

/-! ### Single-wire test -/

lemma single_fixed_iff [Fintype α] [DecidableEq α]
    (x : d.Pad Unit) {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
    d.gl U (d.tensorScalars fun _ => x) = (d.tensorScalars fun _ => x) ↔
      d.gl (U ⊗ₖ 1) (d.tensorRows fun _ => x) = d.tensorRows fun _ => x := by
  let e := (Equiv.prodPUnit α : α × Unit ≃ α)
  rw [d.single_prod, d.gl_reindex_of_entries (h.kronecker InversePair.one) e,
    (d.isometry_reindex e).injective.eq_iff]
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp [e, kroneckerMap_apply]

lemma Maxwell.fixed_single [Fintype α] [DecidableEq α]
    {x : d.Pad Unit} (hx : Maxwell x) {U : Matrix α α ℂ} (h : InversePair U Uᴴ) :
    d.gl U (d.tensorScalars fun _ => x) = d.tensorScalars fun _ => x :=
  (single_fixed_iff x h).mpr (hx.fixed h)

lemma maxwell_unit_iff (x : d.Pad Unit) :
    Maxwell x ↔ ∀ (α : Type) [Fintype α] [DecidableEq α]
      (U : Matrix α α ℂ), InversePair U Uᴴ →
        d.gl U (d.tensorScalars fun _ => x) = d.tensorScalars fun _ => x :=
  ⟨fun hx _ _ _ _ h => hx.fixed_single h, fun hx =>
    maxwell_of_fixed _ fun _ h => (single_fixed_iff _ h).mp (hx _ _ h)⟩

/-! ## Producing Maxwell points by minimax

Each single-wire candidate `x` is tested against rotations of a reference
`w` on any number of wires. Minimize the squared worst-case distance per
wire (exists by completeness and the CAT inequality).

Suppose a power `x^α` of the minimizer is moved by some rotation of its
`α` wires. The midpoint array then passes *all* tests by a uniform strict
margin, in a natural sense: to test against a rotation on `β` wires, measure
distance-squared per wire on the rectangle `β × α`, with rows vs columns.
The margin follows from CAT and consideration of power `x^(β × α)`.

Retract this array to a single wire that does just as well on all tests
at once — a contradiction. Retraction just uses the 1-Lipschitz grading
map back to product states (peeling off one wire at a time), which
commutes with replication. No claim here that the retraction is canonical.
-/

namespace Minimax

section
omit [Ready] [GLAction]

private def copy (α : Type) [Finite α] (x : d.Pad Unit) : d.Pad α :=
  d.tensorScalars fun _ => x

private lemma dist_copy [Fintype α] (x y : d.Pad Unit) :
    dist (copy α x) (copy α y) ^ 2 = Fintype.card α * dist x y ^ 2 := by simp [copy, d.sq_tensorScalars]

private lemma continuous_copy [Finite α] : Continuous (copy α (d := d)) :=
  d.continuous_tensorScalars (fun _ => continuous_id)

private lemma copy_chord [Finite α] (x y : d.Pad Unit) (t : I) :
    copy α (chord x y t) = chord (copy α x) (copy α y) t :=
  d.tensorScalars_chord _ _ _

/-- Columns repeat `z`. -/
private def cols (α : Type) [Finite α] [Finite β] (z : d.Pad β) : d.Pad (β × α) :=
  d.reindex (Equiv.prodComm ..) (d.tensorRows fun _ => z)

/-- Squared distance on the rectangle `β × α`: in one state each column
is `z`, in the other each row is `x`. -/
private def gap [Finite α] [Finite β] (x : d.Pad α) (z : d.Pad β) : ℝ :=
  dist (cols α z) (d.tensorRows fun _ => x) ^ 2

private lemma gap_unit [Finite β] (x : d.Pad Unit) (z : d.Pad β) :
    gap x z = dist z (copy β x) ^ 2 := by
  have : d.reindex (Equiv.prodPUnit ..) (cols Unit z) = z := by
    apply d.address_injective
    simp [cols]; rfl
  rw [gap, ← d.dist_reindex (Equiv.prodPUnit ..), this, copy, d.single_prod]

private lemma gap_reindex [Fintype α] [Fintype β] [Fintype ι]
    (e : α ≃ ι) (x : d.Pad α) (z : d.Pad β) :
    gap (d.reindex e x) z = gap x z := by
  let e' := Equiv.prodCongr (.refl β) e
  have h : d.reindex e' (cols α z) = cols ι z := by
    apply d.address_injective
    simp [cols]
    rw [← e.prod_comp]
    rfl
  have g : d.reindex e' (d.tensorRows fun _ => x) = d.tensorRows fun _ => d.reindex e x := by
    apply d.address_injective
    simp [e']
  rw [gap, gap, ← h, ← g, d.dist_reindex]

private lemma gap_splitGrade [Fintype α] [Fintype β] [Fintype ι]
    (x : d.Pad (α ⊕ ι)) (z : d.Pad β) :
    gap (d.splitGrade x).1 z + gap (d.splitGrade x).2 z ≤ gap x z := by
  let e := Equiv.prodSumDistrib β α ι
  have he : d.reindex e (cols (α ⊕ ι) z) = d.tensor (cols α z) (cols ι z) := by
    apply d.address_injective
    simp [cols, Fintype.prod_sum_type]
    rfl
  conv_rhs => rw [gap, ← d.dist_reindex e]
  refine le_trans ?_ (d.sq_splitGrade _ _)
  rw [he, d.splitGrade_tensor, d.splitGrade_tensorRows]
  exact le_rfl

private lemma retract [Fintype α] (dummy : d.Pad Unit) (y : d.Pad α) :
    ∃ x : d.Pad Unit, ∀ {β : Type} [Fintype β] (z : d.Pad β),
      Fintype.card α * dist z (copy β x) ^ 2 ≤ gap y z := by
  revert α
  apply @Circuit.nary_induction
  · intro α _ _ y
    refine ⟨dummy, ?_⟩
    intros; simp [gap]
  intro α _ _ i ih y
  let ι := {j // j ≠ i}
  let e : α ≃ ι ⊕ Unit := (Equiv.optionSubtypeNe i).symm.trans (.optionEquivSumPUnit _)
  let p := d.splitGrade (d.reindex e y)
  obtain ⟨x, hx⟩ := ih p.1
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn' : 0 < n+1 := by positivity
  let t : I := ⟨1 / (n+1), by positivity, (div_le_one hn').mpr (by linarith only [hn])⟩
  have ht : (n+1)*(t : ℝ) = 1 := mul_one_div_cancel hn'.ne'
  have ht' : (n+1)*(1-(t : ℝ)) = n := by rw [mul_sub, ht]; ring
  refine ⟨chord x p.2 t, ?_⟩
  intro β _ z
  rw [copy_chord, Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit, Nat.cast_add,
    Nat.cast_one, ← gap_reindex e y z]
  refine le_trans ?_ (gap_splitGrade _ _)
  change (n+1)*_ ≤ gap p.1 z + gap p.2 z
  refine le_trans (mul_le_mul_of_nonneg_left (cn _ _ _ _) hn'.le) ?_
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.property.2
  rw [mul_sub, mul_add, ← mul_assoc (n+1), ← mul_assoc (n+1) (t : ℝ), ht', ht, one_mul,
    gap_unit]
  exact (sub_le_self _ (by positivity)).trans (add_le_add (hx _) le_rfl)

end

/-- Joint target: beat `R` on all tests against `w`. -/
private def Strong (w x : d.Pad Unit) (R : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ},
    InversePair U Uᴴ →
    dist (d.gl U (copy α w)) (copy α x) ^ 2 ≤ Fintype.card α * R

private lemma Strong.self {w x : d.Pad Unit} {R : ℝ}
    (h : Strong w x R) : dist w x ^ 2 ≤ R := by
  have h1 : InversePair (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ)ᴴ := by
    rw [conjTranspose_one]; exact InversePair.one
  simpa [d.gl_one, dist_copy] using h h1

omit [GLAction] in
private lemma Strong.mono {w x : d.Pad Unit} {R R' : ℝ} (h : Strong w x R)
    (le : R ≤ R') : Strong w x R' :=
  fun g => (h g).trans (mul_le_mul_of_nonneg_left le (by positivity))

omit [GLAction] in
private lemma Strong.transfer {w x : d.Pad Unit} {R : ℝ} (h : Strong w x R) (y : d.Pad Unit) :
    Strong w y (2*R + 2*dist x y ^ 2) := by
  intro α _ _ U g
  calc
   _ ≤ 2 * dist (d.gl U (copy α w)) (copy α x) ^ 2 + 2 * dist (copy α x) (copy α y) ^ 2 := by
        refine (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (copy α x) _) _).trans ?_
        linear_combination sq_nonneg (dist (d.gl U (copy α w)) (copy α x) -
          dist (copy α x) (copy α y))
   _ ≤ _ := by rw [dist_copy]; linear_combination 2 * h g

omit [GLAction] in
private lemma closed_strong (w : d.Pad Unit) :
    IsClosed {p : d.Pad Unit × ℝ | Strong w p.1 p.2} := by
  rw [isClosed_iff_frequently]
  intro p hp α _ _ U g
  have htest : IsClosed {q : d.Pad Unit × ℝ |
      dist (d.gl U (copy α w)) (copy α q.1) ^ 2 ≤ Fintype.card α * q.2} :=
    isClosed_le ((continuous_const.dist (continuous_copy.comp continuous_fst)).pow _)
      (continuous_const.mul continuous_snd)
  exact isClosed_iff_frequently.mp htest p (hp.mono fun _ h => h g)

private lemma Strong.minimum {w : d.Pad Unit} {R : ℝ} (hw : Strong w w R) :
    ∃ x r, Strong w x r ∧ ∀ x' r', Strong w x' r' → r ≤ r' := by
  let f (x : d.Pad Unit) := sInf {r : ℝ | Strong w x r}
  have iff (x : d.Pad Unit) (r : ℝ) : Strong w x r ↔ f x ≤ r := by
    have hc : IsClosed {s : ℝ | Strong w x s} :=
      (closed_strong w).preimage (continuous_const.prodMk continuous_id)
    have hb : BddBelow {s : ℝ | Strong w x s} :=
      ⟨_, fun _ h => Strong.self h⟩
    exact ⟨fun h => csInf_le hb h,
      Strong.mono (hc.csInf_mem ⟨_, hw.transfer x⟩ hb)⟩
  have hf (x : d.Pad Unit) : Strong w x (f x) := (iff x _).mpr le_rfl
  have hq : Quad Set.univ f := by
    intro a _ b _ t
    rw [← iff]
    intro α _ _ U g
    rw [copy_chord]
    refine (cn _ _ _ _).trans ?_
    rw [dist_copy a b]
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.property.2
    linear_combination (1-(t : ℝ)) * hf a g + (t : ℝ) * hf b g
  have hb : BddBelow (f '' Set.univ) := by
    use 0
    rintro _ ⟨x, _, rfl⟩
    exact (sq_nonneg _).trans (Strong.self (hf x))
  have hc (r : ℝ) : IsClosed {x ∈ Set.univ | f x ≤ r} := by
    simp only [Set.mem_univ, true_and, ← iff]
    exact (closed_strong w).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨x, _, hm⟩ :=
    hq.exists_min (by intro _ _ _ _ _; trivial) isClosed_univ.isComplete ⟨w, trivial⟩ hb hc
  exact ⟨x, _, hf x, fun y s h => (hm (Set.mem_univ y)).trans ((iff _ _).mp h)⟩

private lemma Strong.both [Fintype α] [DecidableEq α]
    {w x : d.Pad Unit} {r : ℝ} (h : Strong w x r)
    {V U : Matrix α α ℂ} (hv : InversePair V Vᴴ) (hu : InversePair U Uᴴ) :
    dist (d.gl V (copy α w)) (d.gl U (copy α x)) ^ 2 ≤ Fintype.card α * r := by
  rw [← (d.isometry_gl hu.symm).dist_eq, ← d.gl_mul hu.symm hu, hu.left, d.gl_one,
    ← d.gl_mul hu.symm hv]
  apply h
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact hu.symm.mul hv

private lemma Strong.gap [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w x : d.Pad Unit} {r : ℝ} (h : Strong w x r)
    {V : Matrix β β ℂ} {U : Matrix α α ℂ} (hv : InversePair V Vᴴ) (hu : InversePair U Uᴴ) :
    gap (d.gl U (copy α x)) (d.gl V (copy β w)) ≤ (Fintype.card β * Fintype.card α : ℝ) * r := by
  have row : d.tensorRows (fun _ : β => d.gl U (copy α x)) =
      d.gl (1 ⊗ₖ U) (copy (β × α) x) := by
    rw [← d.gl_one_kron_tensorRows hu (fun _ => copy α x)]
    congr 1
    apply d.address_injective
    simp [copy, Fintype.prod_prod_type]
  have col : cols α (d.gl V (copy β w)) = d.gl (V ⊗ₖ 1) (copy (β × α) w) := by
    let e := Equiv.prodComm α β
    have e1 : copy (β × α) w = d.reindex e (d.tensorRows fun _ => copy β w) := by
      apply d.address_injective
      simp [copy, Fintype.prod_prod_type]
      rw [Finset.prod_comm]
      rfl
    rw [e1, d.gl_reindex_of_entries (InversePair.one.kronecker hv) e]
    · rw [d.gl_one_kron_tensorRows hv]
      rfl
    · rintro ⟨a, b⟩ ⟨a', b'⟩
      simp [e, kroneckerMap_apply, mul_comm]
  rw [Minimax.gap, row, col, ← Nat.cast_mul, ← Fintype.card_prod]
  apply Strong.both h
  · rw [conjTranspose_kronecker, conjTranspose_one]; exact hv.kronecker InversePair.one
  · rw [conjTranspose_kronecker, conjTranspose_one]; exact InversePair.one.kronecker hu

private lemma maxwell_of_minimum {w x : d.Pad Unit} {r : ℝ}
    (h : Strong w x r) (hm : ∀ y s, Strong w y s → r ≤ s) :
    Maxwell x := by
  rw [maxwell_unit_iff]
  intro α _ _ U hu
  rcases isEmpty_or_nonempty α with hem | hne
  · exact Subsingleton.elim _ _
  let a := d.gl U (copy α x)
  let b := copy α x
  let n : ℝ := Fintype.card α
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let δ := dist a b ^ 2 / (4 * n)
  have hd : δ * (4 * n) = dist a b ^ 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨y, hy⟩ := retract x (chord a b halfTime)
  suffices s : Strong w y (r-δ) by
    change a = b
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← hd]
    have : δ = 0 := le_antisymm (by linarith only [hm _ _ s]) (by unfold δ; positivity)
    rw [this, zero_mul]
  intro β _ _ V hv
  apply le_of_mul_le_mul_left _ hn
  refine (hy (d.gl V (copy β w))).trans ?_
  have h1 : InversePair (1 : Matrix α α ℂ) (1 : Matrix α α ℂ)ᴴ := by
    rw [conjTranspose_one]; exact InversePair.one
  let z := d.gl V (copy β w)
  have ha : gap a z ≤ (Fintype.card β * n) * r := h.gap hv hu
  have hb : gap b z ≤ (Fintype.card β * n) * r := by
    rw [← d.gl_one b]; exact h.gap hv h1
  rw [gap, d.tensorRows_chord (fun _ => a) (fun _ => b)]
  refine (cn _ _ _ _).trans ?_
  rw [d.dist_sq_power, coe_halfTime]
  change (1-1/2)*gap a z + 1/2*gap b z - _ ≤ _
  linear_combination ha / 2 + hb / 2 + (Fintype.card β : ℝ) * hd / 4

end Minimax

/-- Maxwell approximation from a mean-square displacement bound per wire on
all tensor powers. -/
lemma exists_maxwell (d : Microstates) (x : d.Pad Unit) (R : ℝ)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (U : Matrix α α ℂ), InversePair U Uᴴ →
      dist (d.gl U (d.tensorScalars fun _ => x)) (d.tensorScalars fun _ => x) ^ 2 ≤ Fintype.card α * R) :
    ∃ y, Maxwell y ∧ dist x y ^ 2 ≤ R := by
  have hs : Minimax.Strong x x R := fun g => h _ _ g
  obtain ⟨y, s, hy, hm⟩ := hs.minimum
  exact ⟨y, Minimax.maxwell_of_minimum hy hm, hy.self.trans (hm _ _ hs)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Microstates

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing
section

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Topology

variable {ι α : Type} [Finite α]

/-- The micro pad context at a mantle index. -/
def DigitScale.microstates (M : DigitScale ι) (i : ι) : Microstates :=
  ⟨M.arena i, 0, 1, zero_le_one⟩

/-- Sequence of micro states. -/
abbrev DigitScale.Micro (M : DigitScale ι) (α : Type) [Finite α] :=
  ∀ i : ι, (M.microstates i).Pad α

namespace DigitScale

open CAT
variable (M : DigitScale ι) (i : ι)

def inset : M.arena i (ComplexDigits (M.width i) α) → (M.microstates i).Ambient α :=
  (M.microstates i).embed

theorem isometry_inset : Isometry (M.inset i (α := α)) := (M.microstates i).isometry_embed

theorem dist_inset (x y : M.arena i (ComplexDigits (M.width i) α)) :
    dist (M.inset i x) (M.inset i y) = dist x y :=
  (M.isometry_inset i).dist_eq ..

theorem wMap_inset : WMap (M.inset i (α := α)) := (M.microstates i).wMap_embed

end DigitScale

namespace FullRegister

variable [StateSpace.Facts] {M : DigitScale ι}

def Pairs (x : FullRegister M α) (z : M.Micro α) : Prop :=
  M.Negligible fun i => dist (z i).val (M.inset i (x.rep i))

namespace Pairs

variable {x y : FullRegister M α} {z w : M.Micro α}

theorem negligible (hx : Pairs x z) :
    M.Negligible (fun i => dist (z i).val (M.inset i (x.rep i))) := hx

theorem dist_sub (hx : Pairs x z) (hy : Pairs y w) :
    M.Negligible (fun i => dist (z i) (w i) - dist (x.rep i) (y.rep i)) :=
  (hx.negligible.dist_sub_dist hy.negligible).congr (.of_forall fun i => by rw [DigitScale.dist_inset]; rfl)

/-- Transfer a metric approximation of a pair to get another pair. -/
theorem of_negligible (hx : Pairs x z)
    (h : M.Negligible fun i => dist (z i) (w i)) : Pairs x w := by
  change M.Negligible (fun i => dist (z i).val (w i).val) at h
  exact h.symm.trans hx.negligible

theorem congr (hx : Pairs x z) (h : ∀ᶠ i in M.U, z i = w i) : Pairs x w :=
  hx.of_negligible (M.negligible_zero.congr (h.mono fun i hi => by rw [hi, dist_self]))

theorem sq_eq_iff (hx : Pairs x z) (hy : Pairs y w) (c : ℝ) :
    x.sq y = algebraMap ℝ _ c ↔
      M.eval (fun i => dist (z i) (w i) ^ 2) = algebraMap ℝ _ c :=
  ((hx.dist_sub hy).sub_eval_iff c).symm

theorem sq_le_iff (hx : Pairs x z) (hy : Pairs y w) (c : ℝ) :
    x.sq y ≤ algebraMap ℝ _ c ↔
      M.eval (fun i => dist (z i) (w i) ^ 2) ≤ algebraMap ℝ _ c :=
  ((hx.dist_sub hy).sub_le_iff c).symm

theorem sq_zero_iff (hx : Pairs x z) (hy : Pairs y w) :
    x.sq y = 0 ↔ M.Negligible fun i => dist (z i) (w i) := by
  rw [Scale.Negligible, ← map_zero (algebraMap ℝ _), hx.sq_eq_iff hy]

end Pairs

/-- Test pairing using any sequence close enough to standard representatives. -/
theorem pairs_iff_of_sq {x : FullRegister M α} {z : M.Micro α}
    {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : StateFamily.sq x.rep a = 0) :
    Pairs x z ↔ M.Negligible fun i => dist (z i).val (M.inset i (a i)) := by
  have h : M.Negligible fun i => dist (M.inset i (x.rep i)) (M.inset i (a i)) := by
    simp_rw [DigitScale.dist_inset]
    exact ha
  exact ⟨fun hz => hz.negligible.trans h, fun hz => hz.trans h.symm⟩

theorem Pairs.of_sq {x y : FullRegister M α} {z : M.Micro α}
    (hx : Pairs x z) (h : x.sq y = 0) : Pairs y z :=
  (pairs_iff_of_sq h).mp hx

end FullRegister

/-- Seam with the metric descent theorem of the Growth library. -/
class Microstates.RepDistance : Prop where
  close [StateSpace.Facts] {ι α : Type} [Finite α] {M : DigitScale ι} {x : FullRegister M α}
    {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : a.Represents x) :
    StateFamily.sq x.rep a = 0

namespace FullRegister

variable [StateSpace.Facts] [Microstates.RepDistance] {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}

/-- Pairing is independent of representatives. -/
theorem pairs_iff {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : a.Represents x) :
    Pairs x z ↔ M.Negligible fun i => dist (z i).val (M.inset i (a i)) :=
  pairs_iff_of_sq (Microstates.RepDistance.close ha)

theorem Pairs.tracks (hx : Pairs x z)
    {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α} (ha : a.Represents x) :
    M.Negligible fun i => dist (z i).val (M.inset i (a i)) :=
  (pairs_iff ha).mp hx

end FullRegister

namespace Microstates

open CAT

variable (d : Microstates) [StateSpace.Facts] [Ready]

theorem projects_tightSet (x : d.Ambient α) :
    Projects (d.tightSet α) x (project (d.tightSet α) x) :=
  d.geoconvex_tightSet.projects d.isClosed_tightSet.isComplete
    (Set.nonempty_coe_sort.mp (inferInstance : Nonempty (d.Pad α))) x

end Microstates

namespace DigitScale

variable [StateSpace.Facts] [Microstates.Ready] (M : DigitScale ι) (i : ι)

/-- A 1-Lipschitz landing on the pad, obtained
by embedding then projecting. No equivariance is assumed. -/
def land (x : M.arena i (ComplexDigits (M.width i) α)) : (M.microstates i).Pad α :=
  ⟨_, ((M.microstates i).projects_tightSet (M.inset i x)).mem⟩

theorem dist_land_inset (x : M.arena i (ComplexDigits (M.width i) α)) (y : (M.microstates i).Pad α) :
    dist (M.land i x).val (M.inset i x) ≤ dist (M.inset i x) y.val := by
  rw [dist_comm]
  exact ((M.microstates i).projects_tightSet _).dist_le y.2

theorem dist_land (x y : M.arena i (ComplexDigits (M.width i) α)) :
    dist (M.land i x) (M.land i y) ≤ dist x y :=
  (((M.microstates i).projects_tightSet _).contract
    ((M.microstates i).projects_tightSet _)).trans_eq (M.dist_inset i x y)

theorem continuous_land : Continuous (M.land i (α := α)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using M.dist_land i x y)).continuous

end DigitScale

namespace FullRegister

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.RepDistance]
    {M : DigitScale ι} {x : FullRegister M α} {a : StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α}

theorem pairs_land (ha : a.Represents x) (hc : StateFamily.Caps 0 1 a) :
    Pairs x (fun i => M.land i (a i)) := by
  obtain ⟨C, _, cover⟩ := Microstates.Ready.cover
  rw [pairs_iff ha]
  refine (Scale.negligible_const M.weight_tendsto
    (C * (1 - 0) * √(Nat.card α))).bound_dist ?_
  filter_upwards [hc] with i hi
  obtain ⟨y, hy⟩ := cover (M.microstates i) (a i) hi
  exact (M.dist_land_inset i _ y).trans hy

theorem exists_pairs (hb : LimitState.Band 0 1 x) : ∃ z, Pairs x z := by
  obtain ⟨a, ha, hc⟩ := hb.exists_rep
  exact ⟨_, pairs_land ha hc⟩

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Polydisk
section

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open CAT Circuit Metric
open scoped Real

variable {A : StateSpace} {X J : Type}

section
variable [AddCommGroup X]

/-- Continuous-field version of barrel data, on the normalized cylinder
where the period is `1/P`. -/
structure Column (d L P : ℝ) (g : Equiv.Perm X) (f : ℂ → A X) : Prop where
  caps : ∀ w, StateSpace.Caps 0 1 (f w)
  cont : Continuous f
  shift (w w' : ℂ) (n : ℤ) (hw : ‖w‖ ≤ L) (hw' : ‖w'‖ ≤ L)
      (hs : ‖w - w' - n / P‖ ≤ Real.exp (-P)) :
      dist (f w) (run (g ^ n) (f w')) ≤ d
  vertical (u : ℂ → ℂ) (hu : Sail L u)
      (x : C(Circle, A X)) (hx : ∀ z : Circle, x z = f (u z)) :
      dist (wCenter x) (f (u 0)) ≤ d

end

section
variable {L : ℝ} {u : ℂ → ℂ}

private theorem Sail.const {c : ℂ} (h : ‖c‖ ≤ L) : Sail L (fun _ => c) :=
  ⟨analyticOnNhd_const, fun _ _ => h⟩

private theorem Sail.zero_bound (hu : Sail L u) : ‖u 0‖ ≤ L :=
  hu.bound _ (mem_closedBall_self zero_le_one)

private theorem Sail.circle (hu : Sail L u) :
    Continuous (fun z : Circle => u z) :=
  hu.analytic.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)

private theorem Sail.scale (hu : Sail L u) (a : ℂ) :
    Sail (L * ‖a‖) (fun z => u z * a) where
  analytic := hu.analytic.mul analyticOnNhd_const
  bound z hz := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hu.bound z hz) (norm_nonneg _)

end

private def factor (P : ℝ) : ℂ :=
  P * (2 * Real.pi * Complex.I)

private theorem factor_bound {P : ℝ} (hp : 1 ≤ P) :
    P ≤ ‖factor P‖ := by
  have h : 0 ≤ P := zero_le_one.trans hp
  simp only [factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg h,
    Complex.norm_I, mul_one, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact le_mul_of_one_le_right h (by linarith [Real.two_le_pi])

private theorem column_to_barrel [AddCommGroup X]
    {d P H L : ℝ} {g : Equiv.Perm X} {f : ℂ → A X}
    (hc : Column d L P g f) (hd : 0 ≤ d) (hp : 1 ≤ P) (hh : P ≤ H) :
    Cylindrical d (L * ‖factor P‖) H g (fun w => f (w * (factor P)⁻¹)) := by
  let a := factor P
  have ha : 1 ≤ ‖a‖ := hp.trans (factor_bound hp)
  have ha0 : ‖a‖ ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have bound {w : ℂ} (hw : ‖w‖ ≤ L * ‖a‖) :
      ‖w * a⁻¹‖ ≤ L := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_le_iff₀ (zero_lt_one.trans_le ha)).mpr hw
  refine ⟨fun _ => hc.caps _, ?_, ?_⟩
  · intro w w' n hw hw' hs
    apply hc.shift _ _ n (bound hw) (bound hw')
    have e :
        w * a⁻¹ - w' * a⁻¹ - n / P =
        (w - w' - n * (2 * Real.pi * Complex.I)) * a⁻¹ := by
      have hp0 : (P : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans_le hp).ne'
      rw [sub_mul, sub_mul]
      congr 1
      apply (mul_left_inj' (norm_ne_zero_iff.mp ha0)).mp
      rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp ha0)]
      unfold a factor
      rw [← mul_assoc, div_mul_cancel₀ _ hp0, mul_one]
    rw [e, norm_mul, norm_inv]
    calc
      _ ≤ Real.exp (-H) * ‖a‖⁻¹ :=
        mul_le_mul_of_nonneg_right hs (inv_nonneg_of_nonneg (norm_nonneg _))
      _ ≤ Real.exp (-H) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ ha)
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hh)
  · intro u hu
    have hu' := hu.scale a⁻¹
    rw [norm_inv, mul_inv_cancel_right₀ ha0] at hu'
    let x : C(Circle, A X) := ⟨_, hc.cont.comp hu'.circle⟩
    refine ⟨x, ⟨fun _ => hc.caps _, ?_⟩, hc.vertical _ hu' x (fun _ => rfl)⟩
    intro z
    exact (dist_self _).trans_le hd

private theorem telescope [DecidableEq J] {Y : Type*} [PseudoMetricSpace Y]
    {φ : Finset J → Y} {d : ℝ}
    (h : ∀ (s : Finset J) (j : J), j ∉ s → dist (φ (insert j s)) (φ s) ≤ d)
    (s : Finset J) :
    dist (φ s) (φ ∅) ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), add_mul, one_mul]

    exact (dist_triangle _ _ _).trans (add_le_add (h s j hj) ih)

/-- Axis columns imply disk comparison. Compare analytic disks in several
variables, with each coordinate of `u` analytic and bounded. -/
theorem Rule.polydisk {p : StateSpace → ℝ → Prop} (rule : Rule p)
    (J : Type) [Fintype J] [DecidableEq J] {C : ℝ} (hc : 0 < C)
    {L : ℝ} (hl : 1 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ R : ℝ, L ≤ R ∧ ∃ P₀ : ℝ,
    ∀ (A : StateSpace) (k : ℝ), 2 ≤ k → p A k →
    ∀ (X : Type) [AddCommGroup X] [Alphabet X], width X ≤ C * Real.log k →
    ∀ P : ℝ, P₀ ≤ P →
    ∀ F : (J → ℂ) → A X, Continuous F →
    (∀ j : J, ∃ g, ∀ v : J → ℂ, (∀ j', ‖v j'‖ ≤ R) →
      Column (τ * √(Real.log k)) R P g (fun w => F (Function.update v j w))) →
    ∀ u : ℂ → J → ℂ, (∀ j, Sail L (fun z => u z j)) →
    ∀ x : C(Circle, A X), (∀ z : Circle, x z = F (u z)) →
    dist (wCenter x) (F (u 0)) ≤ ε * √(Real.log k) := by
  let η := ε / (Fintype.card J + 1)
  have hη : 0 < η := div_pos he (by positivity)
  obtain ⟨τ, hτ, M, hm, H₀, h⟩ := rule C hc η hη
  let R := M * (2 * L)
  have h2 : 1 ≤ 2 * L := by linarith
  have hr : L ≤ R := (show L ≤ 2 * L by linarith).trans
    (le_mul_of_one_le_left (zero_le_one.trans h2) hm)
  refine ⟨τ, hτ, R, hr, max 1 H₀, ?_⟩
  intro A k hk hp X _ _ hx P hP F hF columns u hu x hh
  let a := factor P
  let H := 2 * L * ‖a‖
  obtain ⟨hp₁, hp₂⟩ := max_le_iff.mp hP
  have hpa : P ≤ ‖a‖ := factor_bound hp₁
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hp₁.trans hpa)).ne'
  have hpH : P ≤ H := hpa.trans (le_mul_of_one_le_left (norm_nonneg _) h2)
  specialize h H (hp₂.trans hpH) A k hk hp X hx

  -- Circle samples with only axes in s varying.
  let v (s : Finset J) (z : Circle) (j : J) :=
    if j ∈ s then u z j else u 0 j
  let y (s : Finset J) : C(Circle, A X) :=
    ⟨fun z => F (v s z), hF.comp (continuous_pi fun j => by
      by_cases hj : j ∈ s
      · simpa only [v, ite_eq_left hj] using (hu j).circle
      · simp only [v, ite_eq_right hj]
        exact continuous_const)⟩
  have xe : x = y Finset.univ := ContinuousMap.ext fun z =>
    (hh z).trans (congrArg F (funext fun j => (ite_eq_left (Finset.mem_univ j)).symm))
  have ye : y ∅ = ContinuousMap.const _ (F (u 0)) :=
    ContinuousMap.ext fun _ => congrArg F (funext fun j => ite_eq_right (Finset.notMem_empty j))
  rw [xe, ← wCenter_const (F (u 0)), ← ye]
  refine (telescope (φ := fun s => wCenter (y s)) (d := η * √(Real.log k)) ?_ _).trans ?_
  case refine_2 =>
    rw [Finset.card_univ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [show η = ε / (Fintype.card J + 1) from rfl, ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le

  -- One cylinder estimate, with other coordinates held on their circle samples.
  intro s j hj
  obtain ⟨g, hg⟩ := columns j
  let f z w := F (Function.update (v s z) j (w * a⁻¹))
  have hd : 0 ≤ τ * √(Real.log k) := by positivity
  have hf (z) : Cylindrical (τ * √(Real.log k)) (M * H) H g (f z) := by
    rw [show M * H = R * ‖a‖ by unfold R H; ring]
    refine column_to_barrel (hg _ ?_) hd hp₁ hpH
    intro i
    unfold v
    split
    · exact ((hu i).bound _ (sphere_subset_closedBall z.property)).trans hr
    · exact (hu i).zero_bound.trans hr
  specialize h g f hf
  rw [show H / 2 = L * ‖a‖ by unfold H; ring] at h
  have model (u' : ℂ → ℂ) (t : Finset J)
      (e : ∀ z : Circle, Function.update (v s z) j (u' z) = v t z) :
      Models (τ * √(Real.log k)) (fun z => f z (u' z * a)) (y t) :=
    have e' (z : Circle) : f z (u' z * a) = y t z := by
      unfold f
      rw [mul_inv_cancel_right₀ ha, e]
      rfl
    ⟨fun z => e' z ▸ (hf z).caps _, fun z => by rw [e', dist_self]; exact hd⟩
  have hz := (hu j).scale a
  apply h _ _ hz (Sail.const hz.zero_bound) rfl
  · exact model (fun z => u z j) _ fun _ => funext fun i => by
      by_cases hi : i = j <;> simp [v, hi]
  · exact model (fun _ => u 0 j) _ fun _ => funext fun i => by
      by_cases hi : i = j <;> simp [v, hi, hj]

/-! ## From centers to disks -/

open Growth Filter
open scoped Alphabet

section Recenter
variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts] {X : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

omit [StateSpace.Facts] in
private theorem inner_at (z : ClosedUnitDisc) :
    ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v (closedBall 0 1) ∧
      Set.MapsTo v (closedBall 0 1) (closedBall 0 1) ∧
      Set.MapsTo v (sphere 0 1) (sphere 0 1) ∧ v 0 = z := by
  rcases disk_cases z.property with h | ⟨w, h⟩
  · exact ⟨_, discMove.analytic h, discMove.maps_closedBall h,
      discMove.maps_sphere h, discMove.at_zero _⟩
  · exact ⟨fun _ => z, analyticOnNhd_const, fun _ _ => z.property,
      fun _ _ => h.symm ▸ w.property, rfl⟩

/-- Test interpolation at center also after holomorphic reparametrizations. -/
theorem disc_of_center {x : (ι → ClosedUnitDisc) → LimitState B X} (hc : HasContinuousRep x)
    (test : ∀ (v : ι → ℂ → ℂ), (∀ i, AnalyticOnNhd ℂ (v i) (closedBall 0 1)) →
      ∀ h : ∀ i, Set.MapsTo (v i) (closedBall 0 1) (closedBall 0 1),
        let y := fun z : ι → ClosedUnitDisc => x (fun i => ⟨v i (z i), h i (z i).property⟩)
        discExtension y 0 = y 0) : Disc x := by
  refine hc.disc_discExtension.congr fun z => ?_
  choose v hv h hs hv0 using fun i => inner_at (z i)
  let V (w : ι → ClosedUnitDisc) : ι → ClosedUnitDisc := fun i => ⟨v i (w i), h i (w i).property⟩
  have hV : V 0 = z := funext fun i => Subtype.ext (hv0 i)
  have d : Disc (discExtension x ∘ V) :=
    hc.disc_discExtension.comp (fun i => (hv i).continuousOn)
      (fun i => (hv i).differentiableOn.mono ball_subset_closedBall) h
  rw [← hV]
  refine Eq.trans ?_ (test v hv h)
  exact d.eq_extendBoundary (loop := fun ζ => x (V (rim ζ)))
    (fun ζ => hc.discExtension_rim (fun i => ⟨_, hs i (ζ i).property⟩)) 0

end Recenter

/-! ## Macroscopic tube principle -/

section Tube
variable {ι : Type} [StateSpace.Facts]

section

/-- Conditions packaging finite-volume compatibility of object equality and
distance at signal scale. -/
structure SmallStage (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)]
    [∀ i, Alphabet (X i)] (k : ι → ℝ) : Prop where
  sturdy : Sturdy B k
  size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in B.U,
    2 ≤ k i ∧ width (X i) ≤ C * Real.log (k i)
  equal {f g : StateFamily B X} {x y : LimitState B X} (hf : f.Represents x) (hg : g.Represents y) :
    x = y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in B.U,
      dist (f i) (g i) ≤ ε * √(Real.log (k i))

end

variable [DecidableEq J] {B : ScaledFamily ι} {X : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

section

/-- Input to the tube principle. Cylinder frequency `P`. -/
structure Tubular (P : ι → ℝ) (F : (ι → J → ℂ) → LimitState B X) : Prop where
  grows : Tendsto P B.U atTop
  present : ∃ f : ∀ i, (J → ℂ) → B.arena i (X i),
    (∀ i, Continuous (f i)) ∧ (∀ i v, StateSpace.Caps 0 1 (f i v)) ∧
    ∀ (v : ι → J → ℂ) (R : ℝ), (∀ i j, ‖v i j‖ ≤ R) →
      StateFamily.Represents (fun i => f i (v i)) (F v)
  vertical (j : J) (v : ι → J → ℂ) (R : ℝ) (hv : ∀ i j, ‖v i j‖ ≤ R)
      (u : ι → ℂ → ℂ) (hu : ∀ i, Sail R (u i)) :
    Disc (fun z => F (fun i => Function.update (v i) j (u i (z i))))
  shift (j : J) : ∃ g : ∀ i, Equiv.Perm (X i),
    ∀ (v : ι → J → ℂ) (R : ℝ), (∀ i j, ‖v i j‖ ≤ R) →
    ∀ (w w' : ι → ℂ) (n : ι → ℤ),
      (∀ i, ‖w i‖ ≤ R) → (∀ i, ‖w' i‖ ≤ R) →
      (∀ i, ‖w i - w' i - n i / P i‖ ≤ Real.exp (-P i)) →
      ∃ e : ∀ i, X i ≃+ X i,
        (∀ i, (e i).toEquiv = (g i) ^ n i) ∧
        F (fun i => Function.update (v i) j (w i)) =
          LimitState.relabel (fun i => (e i).toEquiv)
            (F (fun i => Function.update (v i) j (w' i)))

end

omit [StateSpace.Facts] in
private theorem uniform {l : Filter ι} {Y : ι → Type*} {a b : ∀ i, Y i → Prop}
    (hn : ∀ i, ∃ y, a i y)
    (h : ∀ y : ∀ i, Y i, (∀ i, a i (y i)) → ∀ᶠ i in l, b i (y i)) :
    ∀ᶠ i in l, ∀ y, a i y → b i y := by
  have step (i) : ∃ y, a i y ∧ (b i y → ∀ z, a i z → b i z) := by
    by_cases s : ∀ z, a i z → b i z
    · exact (hn i).imp fun _ ha => ⟨ha, fun _ => s⟩
    · push Not at s
      exact s.imp fun _ ⟨ha, hb⟩ => ⟨ha, fun h => (hb h).elim⟩
  choose y hy he using step
  exact (h y hy).mono he

variable {k P : ι → ℝ} {F : (ι → J → ℂ) → LimitState B X}

private theorem columns (stage : SmallStage B X k) (tube : Tubular P F)
    (f : ∀ i, (J → ℂ) → B.arena i (X i))
    (fc : ∀ i, Continuous (f i)) (fa : ∀ i v, StateSpace.Caps 0 1 (f i v))
    (fs : ∀ (v : ι → J → ℂ) (R : ℝ), (∀ i j, ‖v i j‖ ≤ R) →
      StateFamily.Represents (fun i => f i (v i)) (F v))
    {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (j : J) :
    ∀ᶠ i in B.U, ∃ g, ∀ v : J → ℂ, (∀ j', ‖v j'‖ ≤ R) →
      Column (τ * √(Real.log (k i))) R (P i) g
        (fun w => f i (Function.update v j w)) := by
  obtain ⟨g, hg⟩ := tube.shift j
  let d i := τ * √(Real.log (k i))
  suffices hh : ∀ᶠ i in B.U, ∀ v : J → ℂ, (∀ j', ‖v j'‖ ≤ R) →
      Column (d i) R (P i) (g i) (fun w => f i (Function.update v j w)) from
    hh.mono fun i hi => ⟨_, hi⟩
  refine uniform (fun _ => ⟨fun _ => 0, fun _ => (norm_zero.trans_le hR)⟩) ?_
  intro v hv
  let G i w := f i (Function.update (v i) j w)
  have gc i : Continuous (G i) :=
    (fc i).comp ((continuous_update (A := fun _ => ℂ) j).comp
      ((continuous_const (y := v i)).prodMk continuous_id))
  have represents (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ R) :
      StateFamily.Represents (fun i => G i (w i)) (F (fun i => Function.update (v i) j (w i))) := by
    apply fs _ R
    intro i j'
    by_cases h : j' = j
    · simpa [h] using hw i
    · simpa [h] using hv i j'

  have shift : ∀ᶠ i in B.U, ∀ t : ℂ × ℂ × ℤ,
      ‖t.1‖ ≤ R ∧ ‖t.2.1‖ ≤ R ∧
        ‖t.1 - t.2.1 - t.2.2 / P i‖ ≤ Real.exp (-P i) →
      dist (G i t.1) (run ((g i) ^ t.2.2) (G i t.2.1)) ≤ d i := by
    refine uniform (fun _ => ⟨(0, 0, 0), by simp [hR, Real.exp_nonneg]⟩) ?_
    intro t ht
    obtain ⟨e, he, heq⟩ := hg v R hv _ _ _ (fun i => (ht i).1)
      (fun i => (ht i).2.1) (fun i => (ht i).2.2)
    have close := (stage.equal (represents _ (fun i => (ht i).1))
      ((represents _ (fun i => (ht i).2.1)).run e)).mp heq τ hτ
    filter_upwards [close] with i hi
    rw [← he i]
    exact hi

  have vert : ∀ᶠ i in B.U,
      ∀ u : ℂ → ℂ, Sail R u →
        ∀ x : C(Circle, B.arena i (X i)), (∀ z, x z = G i (u z)) →
          dist (wCenter x) (G i (u 0)) ≤ d i := by
    refine uniform (fun _ => ⟨_, Sail.const (norm_zero.trans_le hR)⟩) ?_
    intro u hu
    refine uniform (fun i => ⟨⟨_, (gc i).comp (hu i).circle⟩, fun _ => rfl⟩) ?_
    intro x hx
    let D := fun z : ι → ClosedUnitDisc => F (fun i => Function.update (v i) j (u i (z i)))
    have hd : Disc D := tube.vertical j v R hv u hu
    have h1 : StateFamily.Represents (fun i => wCenter (x i)) (discExtension D 0) := by
      apply StateFamily.represents_extendBoundary_zero
      · intro i z; rw [hx]; exact fa i _
      · intro ζ
        simp only [hx]
        exact represents _ (fun i => (hu i).bound _ ((rim ζ i).property))
    have h2 : StateFamily.Represents (fun i => G i (u i 0)) (D 0) :=
      represents _ (fun i => (hu i).zero_bound)
    exact (stage.equal h1 h2).mp (hd.discExtension_eq 0) τ hτ
  filter_upwards [shift, vert] with i si vi
  exact ⟨fun _ => fa i _, gc i, fun w w' n h h' hs => si (w, w', n) ⟨h, h', hs⟩, vi⟩

private theorem center [Fintype J] (stage : SmallStage B X k)
    (tube : Tubular P F) {L : ℝ} (hL : 1 ≤ L)
    (u : ι → ℂ → J → ℂ) (hu : ∀ i j, Sail L (fun z => u i z j)) :
    discExtension (fun z => F (fun i => u i (z i))) 0 = F (fun i => u i 0) := by
  obtain ⟨f, fc, fa, fs⟩ := tube.present
  let x (i) : C(Circle, B.arena i (X i)) :=
    ⟨fun z => f i (u i z), (fc i).comp (continuous_pi fun j => (hu i j).circle)⟩
  have h1 : StateFamily.Represents (fun i => wCenter (x i)) (discExtension (fun z => F (fun i => u i (z i))) 0) :=
    StateFamily.represents_extendBoundary_zero _ (fun i _ => fa i _) fun ζ =>
      fs _ L (fun i j => (hu i j).bound _ ((rim ζ i).property))
  apply (stage.equal h1 (fs _ L (fun i j => (hu i j).zero_bound))).mpr
  intro ε he
  obtain ⟨p, rule, hp⟩ := stage.sturdy
  obtain ⟨C, hc, hb⟩ := stage.size
  obtain ⟨τ, hτ, R, hR, P₀, test⟩ := rule.polydisk J hc hL he
  have ax := eventually_all.mpr
    (columns stage tube f fc fa fs (zero_le_one.trans (hL.trans hR)) hτ)
  filter_upwards [hb, tube.grows.eventually (eventually_ge_atTop P₀), ax]
    with i hi hl hh
  exact test _ _ hi.1 (hp i) _ hi.2 _ hl _ (fc i) hh _ (hu i) _ (fun _ => rfl)

/-- **Tube principle:** for a cylindrical field in a small-volume batch,
axis disk interpolation implies general disk interpolation. -/
theorem Tubular.disc [Finite J] (tube : Tubular P F)
    (stage : SmallStage B X k) {L : ℝ}
    (u : ι → ℂ → J → ℂ) (hu : ∀ i j, Sail L (fun z => u i z j)) :
    Disc (fun z => F (fun i => u i (z i))) := by
  let := Fintype.ofFinite J
  apply disc_of_center
  · obtain ⟨f, fc, fa, fs⟩ := tube.present
    exact ⟨fun i z => f i (u i z),
      fun i => (fc i).comp (continuous_pi fun j =>
        continuousOn_iff_continuous_domRestrict.mp (hu i j).analytic.continuousOn),
      fun i _ => fa i _, fun z => fs _ L (fun i j => (hu i j).bound _ (z i).property)⟩
  · intro v hv h
    exact center stage tube (le_max_left 1 L) (fun i z => u i (v i z)) fun i j =>
      ⟨(hu i j).analytic.comp (hv i) (h i), fun z hz =>
        ((hu i j).bound _ (h i hz)).trans (le_max_right _ _)⟩

end Tube

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
section

/-!
# Cylinder-rule population

Assembly interface.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

open Circuit CAT Presentation Leakage

/-- Cylinder rule, uniform on arenas furnished with sufficiently compatible
RowMaps, Transmission and ThermalSystem. -/
def ExistsRule : Prop :=
  ∃ p, Rule p ∧
    ∀ {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
      {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
      [HasHol E] [TightFix E] (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold),
      pal.Tailed tailNorm → p A P.k

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Liftable
section

section

namespace OAI.NumberTheory.Transcendence.Schanuel.FullRegister

def Liftable [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α]
    (x : FullRegister M α) : Prop :=
  ∃ z : M.Micro α, Pairs x z ∧ ∀ i, Microstates.Maxwell (z i)

end OAI.NumberTheory.Transcendence.Schanuel.FullRegister

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Action
section

/-!
# GL actions on pairs

Compatibility across layers, including unbounded (Wide) actions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags

namespace Microstates

open FullRegister

class Paired : Prop where
  push
    [StateSpace.Facts] [Ready] {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}
    {g : ι → Matrix β α ℂ} {h : Matrix α β (UltraGerm M.U ℂ)}
    (hx : Pairs x z) (hb : LimitState.Band 0 1 x)
    (he : M.SmallGL (matrixGerm M.U g) h) :
    Pairs (Register.push (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i))
  turn
    [StateSpace.Facts] [Ready] {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}
    {g : ι → Matrix β α ℂ} {h : Matrix α β (UltraGerm M.U ℂ)}
    (hx : Pairs x z) (hb : Padded x)
    (he : M.WideGL (matrixGerm M.U g) h) :
    Pairs (turn (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i))

end Microstates

namespace FullRegister.Pairs

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.Paired]
variable {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}
variable {g : ι → Matrix β α ℂ} {h : Matrix α β (UltraGerm M.U ℂ)}

theorem push (hx : Pairs x z) (hb : LimitState.Band 0 1 x)
    (he : M.SmallGL (matrixGerm M.U g) h) :
    Pairs (Register.push (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i)) :=
  Microstates.Paired.push hx hb he

theorem turn (hx : Pairs x z) (hb : Padded x)
    (he : M.WideGL (matrixGerm M.U g) h) :
    Pairs (turn (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i)) :=
  Microstates.Paired.turn hx hb he

end FullRegister.Pairs

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Disk
section

/-!
# Disk interpolation conditions for a descending chain
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Growth MovingFlags Filter Topology
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {d : ℕ}

/-- Veronese interpolation on the string register. -/
def VeroneseDisk (x : Fin d → FullRegister M Unit) : Prop :=
  ∀ r : ι → ℝ, (∀ i, 0 < r i) → Tendsto r M.U (𝓝 0) →
    Disc (fun z => Register.push
      (matrixGerm M.U fun i => vine d (r i * (z i : ℂ)))
      (Register.lineup x))

/-- Horizontal disk interpolation. -/
def Flow (x : Fin d → FullRegister M Unit) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (deg : α → Fin d)
    {g : ι → ℂ → Matrix α α ℂ},
    ShrinkingDisk M.U (fun j => ((deg j).val : ℤ)) g →
    Disc (fun z => Register.push
      (matrixGerm M.U fun i => g i (z i))
      (Register.lineup fun j => x (deg j)))

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Basic
section

/-!
# Weight cut from plates to finite-volume trays

Assembly interfaces `WeightCut.Contract` (cut API) and `Cylinder.VeroneseInterpolation` (Veronese interpolation,
downstream of weight cut).

An outer finite band (measured in bits) slides with integral weight. Results:

* For sufficiently large fixed radius, on any lineup interval already
  resolved at finite scale, the shifted trays preserve relative lengths.
* The full marker cuts to shifted marker steps; this determines the
  absolute length as well.
* While cutting, arrows descend along change-of-weights. More strongly,
  certain pull and push equalities descend.

See `Contract` below (assembly node; proofs in other files).
Used both in cube interpolation and finale constructions of our Schanuel
proof.

Notation:

* `M` digit scale.
* `R` radius, measured naturally (bit count times log 2 divided by log k).
* `w` (`v`): weights of source (target), unsigned convention.
* `dial` from `WeightCut.Shift`. Its turn renormalizes matrix entries for the cut.
* `wcut` is literally strip; for its standard properties, just use
  the strip versions.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.WeightCut

open Growth Register FullRegister MovingFlags Filter
open scoped Alphabet

variable {ι α : Type}

/-- Width of outer tray. -/
abbrev outer (M : DigitScale ι) (R : ℕ) (i : ι) : ℕ := band R (M.k i)

/-- Middle index. -/
abbrev mid (M : DigitScale ι) (R : ℕ) (i : ι) : ℕ := radius R (M.k i)

/-- Shifted tray offset. -/
def offset (M : DigitScale ι) (R : ℕ) (w : α → ℕ) (a : α) (i : ι) : ℕ :=
  start R (w a) (M.k i) (M.N i)

section
variable [StateSpace.Facts]

/-- Weight cut on trays (right adjoint on wires). -/
abbrev wcut (M : DigitScale ι) (R : ℕ) [Finite α] (w : α → ℕ) (x : FullRegister M α) :
    Register M.toScaledFamily (outer M R) α :=
  strip (offset M R w) _ x

/-- Exact gap on all such lineup intervals.
See DiscContraction (for strip) to deduce exactness on subintervals/Disc transport. -/
def Exact (M : DigitScale ι) (R : ℕ) (lo : FullRegister M Unit) : Prop :=
  ∀ (α : Type) [Finite α] (w : α → ℕ), (∀ a, w a ≤ R) →
    (wcut M R w (marker M α)).length -
      (wcut M R w (lineup (fun _ => lo))).length =
    (marker M α).length - (lineup (fun _ : α => lo)).length

end

section
variable (M : DigitScale ι) (R : ℕ)

lemma outer_le : ∀ᶠ i in M.U, outer M R i ≤ M.N i := by
  filter_upwards [M.K.grows.eventually (band_upper R), M.deep 1] with i hi hm
  rw [one_mul] at hm
  exact_mod_cast hi.trans hm

lemma offset_le {w : α → ℕ} (hw : ∀ a, w a ≤ R) :
    ∀ᶠ i in M.U, ∀ a, offset M R w a i ≤ M.N i :=
  (outer_le M R).mono fun _ hi a => start_le (hw a) hi

lemma fits {w : α → ℕ} (hw : ∀ a, w a ≤ R) :
    ∀ᶠ i in M.U, ∀ a, offset M R w a i + outer M R i ≤ M.width i :=
  (outer_le M R).mono fun _ hi a => end_le (hw a) hi

lemma eval_mid :
    M.eval (fun i => mid M R i * Real.log 2) = (R : RealGerm M.U) := by
  rw [← map_natCast (algebraMap ℝ (RealGerm M.U)), Scale.eval_tendsto_iff]
  refine ((radius_tendsto R).comp M.K.grows).congr fun i => ?_
  rw [M.weight_eq, ← div_eq_inv_mul]
  rfl

lemma mass_mid (α : Type) [Finite α] :
    M.mass (fun i => ComplexDigits (mid M R i) α) = Nat.card α * (2 * (R : RealGerm M.U)) := by
  have :
      M.mass (fun i => ComplexDigits (mid M R i) α) =
        algebraMap ℝ (RealGerm M.U) (Nat.card α * (2 * (R : ℝ))) := by
    rw [ScaledFamily.mass, Scale.eval_tendsto_iff]
    refine ((((radius_tendsto R).const_mul (2 : ℝ)).const_mul (Nat.card α : ℝ)).comp
      M.K.grows).congr fun i => ?_
    rw [M.weight_eq, ComplexDigits.width_eq]
    simp only [Function.comp_apply, mid, DigitScale.k, MovingFlags.LogScale.log]
    ring
  simpa [map_ofNat] using this

lemma mass_outer (α : Type) [Finite α] :
    M.mass (fun i => ComplexDigits (outer M R i) α) = Nat.card α * (4 * (R : RealGerm M.U)) := by
  have e : outer M R = mid M (R + R) := funext fun _ => (radius_add ..).symm
  rw [e, mass_mid, Nat.cast_add]
  ring

end

open Specialization

/-- Weight cut API. -/
class Contract : Prop where
  wcut_marker {ι : Type} [StateSpace.Facts] (M : DigitScale ι) (R : ℕ) (α : Type) [Finite α] :
    wcut M R 0 (marker M α) = step _ _ α (mid M R)
  length_wcut_marker {ι : Type} [StateSpace.Facts] (M : DigitScale ι) (R : ℕ)
      {α : Type} [Fintype α] {w : α → ℕ} (hw : ∀ i, w i ≤ R) :
    (wcut M R w (marker M α)).length = 2 * ∑ i, (R + (w i : RealGerm M.U))
  exact_eventually {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {lo : FullRegister M Unit}
      (hl : LimitState.Band 0 1 lo) (hl' : lo ≤ marker M Unit)
      (hr : Signs.Resolved lo (marker M Unit)) :
    ∀ᶠ R in atTop, Exact M R lo
  /-- Arrows for integral entries downstairs which upstairs are
  subpower after turning by weight shifts. (Integral entries themselves
  needn't be subpower.) -/
  arrow_wcut {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {R : ℕ}
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {w : α → ℕ} {v : β → ℕ} (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
      {x : FullRegister M α} {y : FullRegister M β}
      (hx : LimitState.Band 0 1 x) (hy : LimitState.Band 0 1 y)
      (hx' : x ≤ marker M α) (hy' : y ≤ marker M β)
      {m : Matrix β α (UltraGerm M.U ℤ)}
      (hm : M.Small ((dial M.K).turn w v (m.map (glow M.U))))
      (h : Arrow ((dial M.K).turn w v (m.map (glow M.U))) x y) :
    Arrow (m.map (glow M.U)) (wcut M R w x) (wcut M R v y)

  /-- Pull commutes with cut for small integral entries. -/
  pull_wcut {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {R : ℕ}
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {w : α → ℕ} {v : β → ℕ} (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
      {m : Matrix β α (UltraGerm M.U ℤ)} (hm : M.Small m)
      {y : FullRegister M β} (hy : LimitState.Band 0 1 y) :
    pull (m.map (glow M.U)) (wcut M R v y) =
      wcut M R w (pull ((dial M.K).turn w v (m.map (glow M.U))) y)
  /-- Push commutes with cut for small integral quotients on the exact interval.
  The map should be split compatibly with weights, in both directions with
  small integral entries (up to scalar). -/
  push_wcut {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {R : ℕ}
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {w : α → ℕ} {v : β → ℕ} (hw : ∀ i, w i ≤ R) (hv : ∀ i, v i ≤ R)
      {m : Matrix β α (UltraGerm M.U ℤ)} (hm : M.Small m) (hwt : PreservesWeights w v m)
      (hsec : ∃ c : UltraGerm M.U ℤ, M.K.log.Sub c ∧ c ≠ 0 ∧
        ∃ n : Matrix α β (UltraGerm M.U ℤ), m * n = c • 1 ∧ M.Small n ∧ PreservesWeights v w n)
      {lo : FullRegister M Unit} (hl : LimitState.Band 0 1 lo) (hmx : Maxwell M lo)
      (he : Exact M R lo)
      {x : FullRegister M α} (hx : x ∈ Set.Icc (lineup (fun _ => lo)) (marker M α)) :
    push (m.map (glow M.U)) (wcut M R w x) =
      wcut M R v (push ((dial M.K).turn w v (m.map (glow M.U))) x)

export Contract (wcut_marker length_wcut_marker exact_eventually arrow_wcut pull_wcut push_wcut)

end OAI.NumberTheory.Transcendence.Schanuel.WeightCut

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder
open Register FullRegister
open scoped Alphabet

/-- Veronese interpolation from the cylinder rule and positive edges. -/
def VeroneseInterpolation : Prop :=
  ∀ [StateSpace.Facts] {ι : Type} {M : DigitScale ι} {d : ℕ} (x : Fin (d+1) → FullRegister M Unit),
    Sturdy M.toScaledFamily M.k →
    Antitone x →
    x 0 ≤ marker M Unit →
    (∀ i, Tight (x i)) →
    (∀ i, Maxwell M (x i)) →
    (∀ i : Fin d, Signs.Pos (x i.succ) (x i.castSucc)) →
    Signs.Resolved (x (Fin.last d)) (marker M Unit) →
    Interpolation.VeroneseDisk x

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Horizontal
section

/-!
# Horizontal disk interpolation

For a descending chain satisfying normality and symmetry hypotheses, interpolation on Veronese
disks implies interpolation on horizontal disks with uniformly shrinking frame variations.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open FullRegister Register Growth
open scoped Alphabet

/-- Veronese-to-horizontal upgrade. -/
def HorizontalExtension : Prop :=
  ∀ [StateSpace.Facts] [Microstates.Ready] {ι : Type} {M : DigitScale ι} {d : ℕ}
    (x : Fin d → FullRegister M Unit), d ≠ 0 →
    Antitone x →
    (∀ i, Tight (x i)) →
    (∀ i, Maxwell M (x i)) →
    (∀ i, Liftable (x i)) →
    (∀ i j, LimitState.Normal (x i) (x j)) →
    VeroneseDisk x → Flow x

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
