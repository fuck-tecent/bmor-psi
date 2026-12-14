import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part065Final
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Mathlib.Data.Int.AbsoluteValue
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part033Scale
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part034ColumnCosts

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedDiagonalization
section

/-!
# Singular value decomposition for the nonarchimedean sup norm

A full-row-rank matrix factors into an isometry, a diagonal matrix and a
matrix with a nonexpanding right inverse. The norm section allows us to
choose the diagonal from the logarithms of its norms. The proof maximizes
the number of isolated nonzero entries under integral changes of basis.
A remaining nonzero block admits a further pivot at an entry of maximal norm.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence

open Matrix Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Schanuel.Presentation

variable [HasFullValueGroup] {X Y Z : Type}

namespace PadicSchanuel.LocalWeights.EntrywiseNormBound

lemma mul₁ [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    (h : EntrywiseNormBound M 1) (g : EntrywiseNormBound N 1) : EntrywiseNormBound (M * N) 1 := by simpa using h.mul g

lemma ν_det_le_one [Fintype X] [DecidableEq X] {M : Matrix X X ℂ}
    (h : EntrywiseNormBound M 1) : ν M.det ≤ 1 := by
  rw [det_apply]
  refine UltrametricAbsoluteValue.sum_le _ zero_le_one (fun σ _ => ?_)
  rw [ν.map_units_int_smul, map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => ν.nonneg _) (fun _ _ => h.2 ..)

end PadicSchanuel.LocalWeights.EntrywiseNormBound

namespace Schanuel.Spectrum

variable [Fintype X] [Fintype Y] [Fintype Z]

open scoped Classical

structure ValuedOrthonormalRows (M : Matrix X Y ℂ) : Prop where
  op : EntrywiseNormBound M 1
  retract : ∃ N : Matrix Y X ℂ, EntrywiseNormBound N 1 ∧ M * N = 1

namespace ValuedOrthonormalRows

variable {M : Matrix X Y ℂ} {A : Matrix X X ℂ}

omit [Fintype X] in
lemma mk' [DecidableEq X] (op : EntrywiseNormBound M 1)
    (r : ∃ N : Matrix Y X ℂ, EntrywiseNormBound N 1 ∧ M * N = 1) : ValuedOrthonormalRows M :=
  ⟨op, by convert r⟩

omit [Fintype X] in
lemma retract' [DecidableEq X] (h : ValuedOrthonormalRows M) :
    ∃ N : Matrix Y X ℂ, EntrywiseNormBound N 1 ∧ M * N = 1 := by
  convert h.retract

lemma surj (h : ValuedOrthonormalRows M) : Surj M := by
  obtain ⟨N, _, e⟩ := h.retract
  exact mulVec_surjective_iff_exists_right_inverse.mpr ⟨N, e⟩

omit [Fintype X] in
lemma probe {f : X → Y} (hf : Function.Injective f) : ValuedOrthonormalRows (probe f) := by
  refine ⟨probe_opₚ _, _, (probe_opₚ f).transpose, ?_⟩
  rw [probe_mul]
  ext
  simp [probe_apply, hf.eq_iff, Matrix.one_apply, eq_comm]

omit [Fintype X] in
lemma mul {N : Matrix Y Z ℂ} (h : ValuedOrthonormalRows M) (k : ValuedOrthonormalRows N) : ValuedOrthonormalRows (M * N) := by
  obtain ⟨R, hr, er⟩ := h.retract
  obtain ⟨S, hs, es⟩ := k.retract
  refine ⟨h.op.mul₁ k.op, _, hs.mul₁ hr, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc M, es, Matrix.mul_one, er]

lemma one [DecidableEq X] : ValuedOrthonormalRows (1 : Matrix X X ℂ) :=
  .mk' EntrywiseNormBound.one ⟨_, EntrywiseNormBound.one, Matrix.one_mul _⟩

lemma diag [DecidableEq X] {f : X → ℂ} (h : ∀ i, ν (f i) = 1) : ValuedOrthonormalRows (diagonal f) := by
  refine .mk' (EntrywiseNormBound.diagonal _ zero_le_one (fun i => (h i).le))
    ⟨diagonal (fun i => (f i)⁻¹), EntrywiseNormBound.diagonal _ zero_le_one (fun i => by simp [h]), ?_⟩
  have hn (i) : f i ≠ 0 := fun e => by simpa [e] using h i
  simp [diagonal_mul_diagonal, hn]

lemma inverse [DecidableEq X] (h : ValuedOrthonormalRows A) :
    ∃ B, ValuedOrthonormalRows B ∧ A * B = 1 ∧ B * A = 1 := by
  obtain ⟨B, op, e⟩ := h.retract'
  have e' := mul_eq_one_comm.mp e
  exact ⟨B, .mk' op ⟨_, h.op, e'⟩, e, e'⟩

lemma transpose (h : ValuedOrthonormalRows A) : ValuedOrthonormalRows Aᵀ := by
  obtain ⟨B, k, _, e⟩ := h.inverse
  exact ⟨h.op.transpose, _, k.op.transpose, by rw [← transpose_mul, e, transpose_one]⟩

lemma det [DecidableEq X] (h : ValuedOrthonormalRows A) : ν A.det = 1 := by
  obtain ⟨B, op, e⟩ := h.retract'
  apply le_antisymm h.op.ν_det_le_one
  calc
    (1 : ℝ) = ν A.det * ν B.det := by rw [← map_mul, ← det_mul, e, det_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right (ν.nonneg _) op.ν_det_le_one

end ValuedOrthonormalRows

variable [DecidableEq X]

def keysₚ (v : X → ℝ) : Matrix X X ℂ := diagonal fun i => HasFullValueGroup.exp (v i)

/-- ScoreSystem LogSVD. -/
structure ValuedSVD (M : Matrix X Y ℂ) where
  pitch : X → ℝ
  left : Matrix X X ℂ
  right : Matrix X Y ℂ
  left_mul : ValuedOrthonormalRows left
  right_mul : ValuedOrthonormalRows right
  eq_mul : M = left * keysₚ pitch * right

section keys
variable (v w : X → ℝ)

omit [Fintype X] in
@[simp] lemma keys_zeroₚ : keysₚ (0 : X → ℝ) = 1 := by simp [keysₚ]

lemma keys_addₚ : keysₚ (v + w) = keysₚ v * keysₚ w := by
  simp [keysₚ, diagonal_mul_diagonal, HasFullValueGroup.exp_add]

@[simp] lemma keys_neg_mulₚ : keysₚ (-v) * keysₚ v = 1 := by
  rw [← keys_addₚ, neg_add_cancel, keys_zeroₚ]

@[simp] lemma keys_mul_negₚ : keysₚ v * keysₚ (-v) = 1 := by
  rw [← keys_addₚ, add_neg_cancel, keys_zeroₚ]

lemma ν_det_keys : ν (keysₚ v).det = Real.exp (∑ i, v i) := by
  simp [keysₚ, Real.exp_sum, map_prod]

lemma keys_surjₚ : Surj (keysₚ v) :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, keys_mul_negₚ _⟩

end keys

/-! ### Pivot lemma -/
section

private lemma exists_shear (i : X) (a : X → ℂ) (ha : a i = 0) (h : ∀ k, ν (a k) ≤ 1) :
    ∃ U : Matrix X X ℂ, ValuedOrthonormalRows U ∧
      ∀ {Z : Type} (M : Matrix X Z ℂ) k l,
        (U * M) k l = M k l - a k * M i l := by
  let A := vecMulVec a (Pi.single i 1)
  have hm {Z : Type} (M : Matrix X Z ℂ) k l :
      (A * M) k l = a k * M i l := by simp [A, vecMulVec_apply, Matrix.mul_apply, Pi.single_apply]
  have hop : EntrywiseNormBound A 1 := by
    refine ⟨zero_le_one, fun k l => ?_⟩
    by_cases e : l = i <;> simp [A, vecMulVec_apply, e, h]
  have hz : A * A = 0 := by
    ext k l
    rw [hm]
    simp [A, vecMulVec_apply, ha]
  refine ⟨1 - A, ValuedOrthonormalRows.mk' (by simpa [sub_eq_add_neg] using EntrywiseNormBound.one.add_same hop.neg)
    ⟨_, EntrywiseNormBound.one.add_same hop, ?_⟩, ?_⟩
  · simp [sub_mul, mul_add, hz]
  · intros
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hm]

private def dots (M : Matrix X Y ℂ) : Set (X × Y) := {p |
  M p.1 p.2 ≠ 0 ∧ (∀ k, k ≠ p.1 → M k p.2 = 0) ∧ (∀ l, l ≠ p.2 → M p.1 l = 0)}

variable [DecidableEq Y]

private lemma add_dot (M : Matrix X Y ℂ) {x : X} {y : Y}
    (h : M x y ≠ 0) (hbad : (x,y) ∉ dots M) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧ dots M ⊂ dots (U * M * V) := by
  obtain ⟨⟨i,j⟩, hn, max⟩ := ((dots M)ᶜ).exists_max_image
    (fun p => ν (M p.1 p.2)) (Set.toFinite _) ⟨_, hbad⟩
  change (i,j) ∉ dots M at hn
  have hp : 0 < ν (M i j) := lt_of_lt_of_le (ν.pos h) (max _ hbad)
  have nz : M i j ≠ 0 := fun e => by simp [e] at hp
  have away {k l} (ht : (k,l) ∈ dots M) : i ≠ k ∧ j ≠ l := by
    constructor
    · rintro rfl
      apply nz
      exact ht.2.2 _ (by rintro rfl; exact hn ht)
    · rintro rfl
      apply nz
      exact ht.2.1 _ (by rintro rfl; exact hn ht)
  let a k := if k = i then 0 else M k j / M i j
  let b l := if l = j then 0 else M i l / M i j
  obtain ⟨U, hU, eU⟩ := exists_shear i a (by simp [a]) (fun k => by
    by_cases e : k = i
    · simp [a, e]
    · simp only [a, ite_eq_right e, map_div₀]
      exact (div_le_one hp).mpr (max (k,j) (fun h => (away h).2 rfl)))
  obtain ⟨V, hV, eV⟩ := exists_shear j b (by simp [b]) (fun l => by
    by_cases e : l = j
    · simp [b, e]
    · simp only [b, ite_eq_right e, map_div₀]
      exact (div_le_one hp).mpr (max (i,l) (fun h => (away h).1 rfl)))
  let N := U * M * Vᵀ
  refine ⟨U, Vᵀ, hU, hV.transpose, ?_⟩
  have form (k l) :
      N k l = M k l - a k * M i l - b l * (M k j - a k * M i j) := by
    change (U * M * Vᵀ)ᵀ l k = _
    rw [transpose_mul, transpose_transpose, eV, transpose_apply, transpose_apply, eU, eU]
  have gain : (i, j) ∈ dots N := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [form, a, b]
    · change ∀ k, k ≠ i → N k j = 0
      intro k e
      simp [form, a, b, e, div_mul_cancel₀ _ nz]
    · change ∀ l, l ≠ j → N i l = 0
      intro l e
      simp [form, a, b, e, div_mul_cancel₀ _ nz]
  refine ⟨?_, fun e => hn (e gain)⟩
  rintro ⟨k, l⟩ hkl
  obtain ⟨hi,hj⟩ := away hkl
  have ri : M i l = 0 := hkl.2.1 _ hi
  have cj : M k j = 0 := hkl.2.2 _ hj
  have row (l) : N k l = M k l := by simp [form, a, cj]
  have col (k) : N k l = M k l := by simp [form, b, ri]
  change (k,l) ∈ dots N
  simpa only [dots, Set.mem_ofPred_eq, row, col] using hkl

private lemma dots_diag (M : Matrix X Y ℂ) :
    ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧
      ∀ i j, (U * M * V) i j ≠ 0 → (i,j) ∈ dots (U*M*V) := by
  let D : Set (Set (X × Y)) := {d | ∃ (U : Matrix X X ℂ) (V : Matrix Y Y ℂ),
    ValuedOrthonormalRows U ∧ ValuedOrthonormalRows V ∧ d = dots (U*M*V)}
  obtain ⟨d, ⟨U,V,hU,hV,rfl⟩, max⟩ := D.toFinite.exists_maximal
    ⟨_,1,1,.one,.one,rfl⟩
  refine ⟨U,V,hU,hV, fun i j h => ?_⟩
  by_contra he
  obtain ⟨A,B,hA,hB,g⟩ := add_dot _ h he
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_assoc _ V] at g
  exact g.2 (max ⟨_,_,hA.mul hU,hV.mul hB,rfl⟩ g.1)

end

namespace ValuedSVD

variable {M : Matrix X Y ℂ}

def iso (M : Matrix X Y ℂ) (h : ValuedOrthonormalRows M) : ValuedSVD M where
  pitch := 0
  left := 1
  right := M
  left_mul := .one
  right_mul := h
  eq_mul := by simp

/-- The slightly stronger output of elimination, useful also to
complete unit rows to a full isometry matrix. -/
theorem exists_picked (h : Surj M) :
    ∃ (s : ValuedSVD M) (f : X → Y) (V : Matrix Y Y ℂ),
      Function.Injective f ∧ ValuedOrthonormalRows V ∧ s.right = probe f * V := by
  obtain ⟨A,B,hA,hB,hd⟩ := dots_diag M
  let D := A * M * B
  have h_surj : Surj D := (hA.surj.mul h).mul hB.surj
  have (i : X) : ∃ j, D i j ≠ 0 := by
    obtain ⟨v,hv⟩ := h_surj (fun _ => 1)
    by_contra! hz
    simpa [mulVec, dotProduct, hz] using congrFun hv i
  choose f hf using this
  have hinj : Function.Injective f := by
    intro i k e
    by_contra ne
    apply hf i
    rw [e]
    exact (hd _ _ (hf k)).2.1 _ ne
  let a i := D i (f i)
  let v i := Real.log (ν (a i))
  let u i := a i / HasFullValueGroup.exp (v i)
  have hu : ValuedOrthonormalRows (diagonal u) := ValuedOrthonormalRows.diag (fun i => by
    have hp : 0 < ν (a i) := ν.pos (hf i)
    simp [u, v, Real.exp_log hp, hp.ne'])
  have e : A * M * B = diagonal u * keysₚ v * probe f := by
    ext i j
    rw [keysₚ, diagonal_mul_diagonal, diagonal_mul, probe_apply]
    unfold u
    rw [div_mul_cancel₀ _ (HasFullValueGroup.exp_ne_zero _)]
    split
    · subst j; rw [mul_one]
    · rw [mul_zero]
      exact (hd _ _ (hf i)).2.2 _ (Ne.symm ‹_›)
  obtain ⟨U,hU,_,eu⟩ := hA.inverse
  obtain ⟨V,hV,ev,_⟩ := hB.inverse
  have eq : M = U * diagonal u * keysₚ v * (probe f * V) := by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, ← Matrix.mul_assoc _ (probe f), ← e,
      Matrix.mul_assoc _ B, ev, Matrix.mul_one, ← Matrix.mul_assoc, eu, Matrix.one_mul]
  exact ⟨⟨v, _, _, hU.mul hu, (ValuedOrthonormalRows.probe hinj).mul hV, eq⟩,f,V,hinj,hV,rfl⟩

def choose (M : Matrix X Y ℂ) (h : Surj M) : ValuedSVD M :=
  (exists_picked h).choose

theorem surjective (s : ValuedSVD M) : Surj M := by
  rw [s.eq_mul]
  exact (s.left_mul.surj.mul (keys_surjₚ _)).mul s.right_mul.surj

/-- Bounds on pitch via matrix and right inverse. -/
theorem abs_pitch_le (s : ValuedSVD M) {a : ℝ} (hM : matrixMaxNorm M ≤ Real.exp a)
    {N : Matrix Y X ℂ} (e : M * N = 1) (hN : matrixMaxNorm N ≤ Real.exp a)
    (i : X) : |s.pitch i| ≤ a := by
  obtain ⟨U,hU,eu,eu'⟩ := s.left_mul.inverse
  obtain ⟨V,hV,ev⟩ := s.right_mul.retract'
  have side (v : X → ℝ) (h : EntrywiseNormBound (keysₚ v) (Real.exp a)) :
      v i ≤ a := by simpa [keysₚ] using h.2 i i
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    apply side (-s.pitch)
    have hU' : U = keysₚ s.pitch * s.right * N := by
      calc U
        _ = U * (M * N) := by rw [e, Matrix.mul_one]
        _ = _ := by
          conv_lhs => rw [s.eq_mul]
          simp only [← Matrix.mul_assoc, eu', Matrix.one_mul]
    have hinv : keysₚ (-s.pitch) = s.right * N * s.left := by
      calc _
        _ = keysₚ (-s.pitch) * (U * s.left) := by rw [eu', Matrix.mul_one]
        _ = _ := by rw [hU']; simp [← Matrix.mul_assoc]
    rw [hinv]
    simpa using (s.right_mul.op.mul ((entrywiseNormBound_iff ..).mpr hN)).mul s.left_mul.op
  · apply side s.pitch
    have h : keysₚ s.pitch = U * M * V := by
      conv_rhs => rw [s.eq_mul]
      simp only [← Matrix.mul_assoc, eu', Matrix.one_mul]
      rw [Matrix.mul_assoc, ev, Matrix.mul_one]
    rw [h]
    simpa using (hU.op.mul ((entrywiseNormBound_iff ..).mpr hM)).mul hV

end ValuedSVD

/-- Log-volume via max determinant after pairing with integral columns.
See `depth_split` for the attainment and formula. -/
def depthₚ (M : Matrix X Y ℂ) : ℝ :=
  Real.log (sSup {r : ℝ | ∃ V : Matrix Y X ℂ, EntrywiseNormBound V 1 ∧ r = ν (M * V).det})

lemma depth_split {A : Matrix X X ℂ} {U : Matrix X Y ℂ}
    (h : ValuedOrthonormalRows U) :
    depthₚ (A * U) = Real.log (ν A.det) := by
  apply congrArg Real.log
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨V,op,e⟩ := h.retract'
    exact ⟨V,op,by rw [Matrix.mul_assoc, e, Matrix.mul_one]⟩
  · rintro _ ⟨V,op,rfl⟩
    rw [Matrix.mul_assoc, det_mul, map_mul]
    exact mul_le_of_le_one_right (ν.nonneg _) (h.op.mul₁ op).ν_det_le_one

lemma depth_of_isoₚ (M : Matrix X Y ℂ) (h : ValuedOrthonormalRows M) : depthₚ M = 0 := by
  simpa using depth_split (A := 1) h

lemma depth_squareₚ (M : Matrix X X ℂ) : depthₚ M = Real.log (ν M.det) := by
  simpa using depth_split (A := M) .one

lemma ValuedSVD.depth_eq {M : Matrix X Y ℂ} (s : ValuedSVD M) :
    depthₚ M = ∑ i, s.pitch i := by
  conv_lhs => rw [s.eq_mul]
  rw [depth_split s.right_mul, det_mul, map_mul, s.left_mul.det, one_mul,
    ν_det_keys, Real.log_exp]

lemma depth_mulₚ {A : Matrix X X ℂ} {M : Matrix X Y ℂ}
    (h : Surj A) (g : Surj M) : depthₚ (A * M) = depthₚ A + depthₚ M := by
  let s := ValuedSVD.choose M g
  rw [s.eq_mul, ← Matrix.mul_assoc A, depth_split s.right_mul,
    depth_split s.right_mul, depth_squareₚ, det_mul, map_mul]
  apply Real.log_mul
  · rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det] at h
    exact (ν.pos h.ne_zero).ne'
  · rw [det_mul, map_mul, s.left_mul.det, ν_det_keys]
    positivity

omit [Fintype X] [DecidableEq X] in
lemma ValuedOrthonormalRows.of_mul {B : Matrix X Y ℂ} {M : Matrix Y Z ℂ}
    (h : ValuedOrthonormalRows M) (g : ValuedOrthonormalRows (B * M)) : ValuedOrthonormalRows B := by
  obtain ⟨N,op,e⟩ := h.retract
  have hB : EntrywiseNormBound B 1 := by simpa [Matrix.mul_assoc, e] using g.op.mul₁ op
  obtain ⟨N',op',e'⟩ := g.retract
  exact ⟨hB, _, h.op.mul₁ op', (Matrix.mul_assoc ..).symm.trans e'⟩

theorem ValuedSVD.right_change {A : Matrix X X ℂ} {M N : Matrix X Y ℂ}
    (s : ValuedSVD M) (t : ValuedSVD N) (h : N = A * M) :
    ∃ R : Matrix X X ℂ, ValuedOrthonormalRows R ∧ t.right = R * s.right := by
  obtain ⟨C,e⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (t.left_mul.surj.mul (keys_surjₚ t.pitch))
  have he : t.right = (C * (A * (s.left * keysₚ s.pitch))) * s.right := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc A, ← s.eq_mul, ← h]
    conv_rhs => rw [t.eq_mul]
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp e, Matrix.one_mul]
  exact ⟨_, s.right_mul.of_mul (he ▸ t.right_mul), he⟩

end Schanuel.Spectrum
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.TensorNormBounds
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Thermal price under matrix operations

We bound the cost of multiplying a priced matrix on either side, prove
invariance under split isometries at a site, and evaluate the cost at two
sites in terms of the logarithmic singular values.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary`.
-/

section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open scoped Matrix Kronecker Classical

variable {X Y Z W : Type} [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype W]
  {LX : Layout Plane X} {LY : Layout Plane Y} {LZ : Layout Plane Z}
  {LW : Layout Plane W}
  {a b t : ℝ}

namespace NonarchimedeanPrice

variable [UltrametricAbsoluteValue ℂ]
variable (P : NonarchimedeanPrice ℂ t) [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a) (hop : EntrywiseNormBound M b)
    (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ (LX.prod LZ) (vec (M * A)) ≤ 2 ^ a * b ^ t * P.ρ (LY.prod LZ) (vec A) := by
  have k := P.kernel (tp_kron h (tp_one LZ)) hop.kronecker_one (vec A)
  rw [add_zero] at k
  have e : vec (M * A) = (M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ vec A := by
    ext ⟨i,j⟩
    rw [kronecker_one_mulVec]; rfl
  rwa [e]

theorem transpose (LX : Layout Plane X) (LY : Layout Plane Y) (A : Matrix X Y ℂ) :
    P.ρ (LY.prod LX) (vec Aᵀ) = P.ρ (LX.prod LY) (vec A) :=
  P.equiv (e := Equiv.prodComm ..)
    (by rintro _ _ _ ⟨r,s⟩; exact ⟨s,r⟩) (vec A)

theorem kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a) (hop : EntrywiseNormBound M b)
    (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod LX) (vec (A * M)) ≤ 2 ^ a * b ^ t * P.ρ (LZ.prod LY) (vec A) := by
  rw [← transpose, Matrix.transpose_mul, ← P.transpose LZ LY]
  exact P.kernel_left (tp_transpose h) hop.transpose LZ Aᵀ

theorem diag_pair [DecidableEq X] {p q : Plane} (hpq : 0 < dist p q) (x : X → ℂ) :
    P.ρ ((Layout.atom p X).prod (.atom q X)) (vec (Matrix.diagonal x)) ^
      (dist p q)⁻¹ =
      ∑ i, (ν (x i) ^ t) ^ (dist p q)⁻¹ := by
  let L := (Layout.atom p X).prod (.atom q X)
  let δ (i : X) : X × X → ℂ := Pi.single (i,i) (x i)
  have hd : vec (Matrix.diagonal x) = ∑ i, δ i := by
    ext ⟨j,k⟩
    simp [vec, Matrix.diagonal_apply, δ, Pi.single_apply, ite_and, eq_comm]
  have hn {i z} (h : δ i z ≠ 0) : z = (i,i) := by
    by_contra he
    simp [δ, he] at h
  have hb : Flat.Profile.Block {p,q} L δ := by
    intro r hr i j z z' h hz hz'
    obtain rfl := hn hz
    obtain rfl := hn hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  have hL : L.supp ⊆ (↑({p,q} : Finset Plane) : Set Plane) := by
    push_cast
    intro r hr
    rcases Layout.supp_prod _ _ hr with h | h
    · exact .inl (Layout.supp_atom _ _ h)
    · exact .inr (Layout.supp_atom _ _ h)
  rw [hd, ← Flat.Cap.width_pair]
  simpa only [δ, single] using P.direct hb (by simp) hL (by rwa [Flat.Cap.width_pair])

theorem log_kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Y Z ℂ}
    (hne : vec (M * A) ≠ 0) :
    P.log (LX.prod LZ) (vec (M * A)) ≤
      P.log (LY.prod LZ) (vec A) + (a * Real.log 2 + t * b) := by
  have hp := P.pos (LX.prod LZ) hne
  have hk := P.kernel_left h hop LZ A
  have hn := (hp.trans_le hk).ne'
  apply (Real.log_le_log hp hk).trans
  rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_exp, add_comm (_ + _)]
  exact le_rfl

theorem log_kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Z Y ℂ}
    (hne : vec (A * M) ≠ 0) :
    P.log (LZ.prod LX) (vec (A * M)) ≤
      P.log (LZ.prod LY) (vec A) + (a * Real.log 2 + t * b) := by
  unfold log
  rw [← transpose, ← P.transpose LZ LY, Matrix.transpose_mul]
  apply P.log_kernel_left (tp_transpose h) hop.transpose LZ
  rw [← Matrix.transpose_mul]
  intro he
  exact hne (funext fun z => congrFun he z.swap)

theorem log_shift_left [DecidableEq X] {L K : Layout Plane X}
    (h : TP (L.prod K) (vec (1 : Matrix X X ℂ)) a)
    (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log (L.prod LZ) (vec A) - P.log (K.prod LZ) (vec A)| ≤ a * Real.log 2 := by
  have hop : EntrywiseNormBound (1 : Matrix X X ℂ) (Real.exp 0) := Real.exp_zero.symm ▸ EntrywiseNormBound.one
  have hn : vec ((1 : Matrix X X ℂ) * A) ≠ 0 := by rwa [Matrix.one_mul]
  have hk := tp_transpose h
  rw [Matrix.transpose_one] at hk
  have h₁ := P.log_kernel_left h hop LZ hn
  have h₂ := P.log_kernel_left hk hop LZ hn
  rw [Matrix.one_mul] at h₁ h₂
  rw [abs_le]; constructor <;> linarith

theorem log_shift_right [DecidableEq X] {L K : Layout Plane X}
    (h : TP (L.prod K) (vec (1 : Matrix X X ℂ)) a)
    (LZ : Layout Plane Z) {A : Matrix Z X ℂ} (hne : vec A ≠ 0) :
    |P.log (LZ.prod L) (vec A) - P.log (LZ.prod K) (vec A)| ≤ a * Real.log 2 := by
  unfold log
  rw [← transpose, ← P.transpose LZ K]
  exact P.log_shift_left h LZ (fun he => hne (funext fun z => congrFun he z.swap))

end NonarchimedeanPrice

theorem NonarchimedeanPrice.log_hub [UltrametricAbsoluteValue ℂ] [Nonempty X] [Nonempty Z]
    (P : NonarchimedeanPrice ℂ t) (p q : Plane) (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log ((Layout.atom p X).prod LZ) (vec A) -
      P.log ((Layout.atom q X).prod LZ) (vec A)| ≤ dist p q * Real.log (Fintype.card X) := by
  have h := P.log_shift_left (tp_move p q X) LZ hne
  rw [bits_eq, Real.logb, mul_assoc, div_mul_cancel₀] at h
  · exact h
  · exact (Real.log_pos (by norm_num)).ne'

namespace NonarchimedeanPrice

variable [HasFullValueGroup]
variable (P : NonarchimedeanPrice ℂ t) [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem iso_right {M : Matrix Y X ℂ} (h : ValuedOrthonormalRows M)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod (.atom p X)) (vec (A * M)) = P.ρ (LZ.prod (.atom p Y)) (vec A) := by
  obtain ⟨N,op,e⟩ := h.retract
  apply le_antisymm
  · simpa using P.kernel_right (tp_site p _) h.op LZ A
  · simpa [Matrix.mul_assoc, e] using
      P.kernel_right (tp_site p _) op LZ (A * M)

theorem iso_left {M : Matrix X Y ℂ} (h : ValuedOrthonormalRows Mᵀ)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ ((Layout.atom p X).prod LZ) (vec (M * A)) = P.ρ ((Layout.atom p Y).prod LZ) (vec A) := by
  rw [← transpose, ← P.transpose (Layout.atom p Y) LZ, Matrix.transpose_mul]
  exact P.iso_right h p LZ Aᵀ

theorem stave_pair [DecidableEq X] {p q : Plane} (hpq : 0 < dist p q) {M : Matrix X Y ℂ} (s : ValuedSVD M) :
    P.ρ ((Layout.atom p X).prod (.atom q Y)) (vec M) ^ (dist p q)⁻¹ =
      ∑ i, Real.exp ((t * s.pitch i) / (dist p q)) := by
  conv_lhs => rw [s.eq_mul]
  rw [P.iso_right s.right_mul, P.iso_left s.left_mul.transpose, keysₚ, diag_pair _ hpq]
  apply Finset.sum_congr rfl
  intro i _
  rw [HasFullValueGroup.ν_exp,
    ← Real.exp_mul, ← Real.exp_mul, mul_comm _ t]
  simp only [div_eq_mul_inv]

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
section

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Finiteness and estimates for generator volumes

With the thermal price and direction fixed, the evaluation point recedes
along a horizontal ray. Subtracting the natural slope makes its cost
monotone. For a lower bound, move the port layout to a single site and
evaluate the matrix price there.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Spectrum ThermalPrice Filter Topology
open scoped Matrix Kronecker Classical

variable {X Y Z : Type}

namespace Gen

variable [Fintype X] [Fintype Y] (g : Gen X) (b : ValuedVolumeData) (h : ℝ)

theorem fee_eqₚ [Nonempty X] :
    g.feeₚ b h =
      b.price.log ((Layout.atom (b.hub h) X).prod g.portLayout.bank) (vec g.mat) -
      h * Real.log (Fintype.card X) := by
  rw [feeₚ, face_eqₚ]; rfl

theorem fee_antiₚ : Antitone (g.feeₚ b) := by
  intro k h hle
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_emptyₚ, fee_emptyₚ]
  have h1 := (abs_le.mp
    (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  have ed : dist (b.hub h) (b.hub k) = h - k := by
    rw [ValuedVolumeData.hub, ValuedVolumeData.hub, Side.dist_hub, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [ed] at h1
  rw [fee_eqₚ, fee_eqₚ]
  linarith

section atom
variable [Nonempty X] [DecidableEq X] (s : ValuedSVD g.mat) (y : ℝ)
  (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port)
include ha

theorem mass_atomₚ (hh : 0 < h) :
    SumAsymptotics.mass (Fintype.card X) (g.feeₚ b h)
      (dist (b.hub h) (wall y)) h
      = ∑ i, Real.exp ((b.t * s.pitch i) / (dist (b.hub h) (wall y))) := by
  have hd : 0 < dist (b.hub h) (wall y) := by
    rw [ValuedVolumeData.hub, Side.dist_hub_wall]; positivity
  rw [fee_massₚ _ _ _ hd, face_eqₚ, PortLayout.scene, ha]
  exact b.price.stave_pair hd s

theorem tends_atomₚ :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.feeₚ b h) atTop (𝓝 (b.t * depthₚ g.mat)) := by
  let W (h : ℝ) := dist (b.hub h) (wall y)
  let B (h : ℝ) := h
  have ht : Tendsto (fun h => W h - B h) atTop (𝓝 0) := by
    exact b.side.tends_hub_wall y
  have hb : Tendsto B atTop atTop := tendsto_id
  have hw : Tendsto W atTop atTop := by
    simpa using ht.add_atTop hb
  let s := ValuedSVD.choose _ g.surj
  have t := SumAsymptotics.tends (d := fun _ : X => 1) (D := Fintype.card X) (g := g.feeₚ b)
    (x := fun i => b.t * s.pitch i)
    (fun _ => zero_le_one) (by simp) (fun _ => tendsto_const_nhds) ht hw
    ((eventually_gt_atTop 0).mono (fun h hh => by
      unfold W B
      rw [g.mass_atomₚ b h s y ha hh]
      simp [SumAsymptotics.mass]))
  rw [s.depth_eq, Finset.mul_sum]
  simpa only [one_mul, zero_mul, add_zero] using t

end atom

theorem fee_foldedₚ :
    |g.feeₚ b h - g.folded.feeₚ b h| ≤ g.portLayout.foldCost := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa only [fee_emptyₚ, sub_self, abs_zero] using g.portLayout.foldCost_nonneg
  rw [fee_eqₚ, fee_eqₚ, sub_sub_sub_cancel_right,
    show g.folded.portLayout.bank = Layout.atom (wall 0) g.portLayout.port from PortLayout.atom_bank ..]
  exact b.price.log_shift_right g.portLayout.foldBits_tp _ g.vec_ne

theorem depth_le_feeₚ [DecidableEq X] :
    b.t * depthₚ g.mat / Fintype.card X - g.portLayout.foldCost ≤ g.feeₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa [fee_emptyₚ] using g.portLayout.foldCost_nonneg
  have hlim : Tendsto (fun k => (Fintype.card X : ℝ) * g.folded.feeₚ b k)
      atTop (𝓝 (b.t * depthₚ g.mat)) :=
    g.folded.tends_atomₚ b 0 (PortLayout.atom_bank ..)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card X : ℝ)]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop h] with k hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [g.fee_antiₚ b hk, (abs_le.mp (g.fee_foldedₚ b k)).1]

theorem fee_le_depthₚ [DecidableEq X] (s : ValuedSVD g.mat)
    {M : ℝ} (hx : ∀ i, |b.t * s.pitch i| ≤ M)
    (hh : 0 < h) (hm : M ≤ h) :
    g.feeₚ b h ≤ b.t * depthₚ g.mat / Fintype.card X +
      M ^ 2 / h + g.portLayout.foldCost := by
  have := b.tpos
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_emptyₚ, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    have := g.portLayout.foldCost_nonneg
    positivity
  have hp := g.folded.mass_atomₚ b h s 0 (PortLayout.atom_bank ..) hh
  have ed : dist (b.hub h) (wall 0) = h := by
    rw [ValuedVolumeData.hub, Side.dist_hub_wall, zero_pow (by decide), add_zero,
      Real.sqrt_sq hh.le]
  rw [ed] at hp
  rw [s.depth_eq, Finset.mul_sum]
  have h1 := (SumAsymptotics.equal (by positivity) hx hm hp).2
  linarith [(abs_le.mp (g.fee_foldedₚ b h)).2]

theorem fee_bddₚ : BddBelow (Set.range (g.feeₚ b)) :=
  ⟨_, Set.forall_mem_range.mpr (fun h => g.depth_le_feeₚ b h)⟩

theorem vol_leₚ : g.volₚ b ≤ g.feeₚ b h := ciInf_le (g.fee_bddₚ b) h

theorem tends_feeₚ : Tendsto (g.feeₚ b) atTop (𝓝 (g.volₚ b)) :=
  tendsto_atTop_ciInf (g.fee_antiₚ b) (g.fee_bddₚ b)

theorem tends_totalₚ :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.feeₚ b h) atTop (𝓝 (g.totalₚ b)) :=
  tendsto_const_nhds.mul (g.tends_feeₚ b)

theorem total_atomₚ [DecidableEq X] (y : ℝ)
    (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port) :
    g.totalₚ b = b.t * depthₚ g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(ValuedSVD.choose _ g.surj).depth_eq]; simp [total_emptyₚ]
  · exact tendsto_nhds_unique (g.tends_totalₚ b) (g.tends_atomₚ b y ha)

theorem vol_eqₚ : g.volₚ b = g.totalₚ b / Fintype.card X := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [vol_emptyₚ]
  · rw [totalₚ, mul_div_cancel_left₀ _ (by positivity)]

theorem total_wireₚ [Nonempty X] (y : ℝ) : (wire y X).totalₚ b = 0 := by
  rw [total_atomₚ _ _ y (PortLayout.atom_bank ..), wire_mat,
    depth_of_isoₚ _ .one, mul_zero]

theorem vol_wireₚ [Nonempty X] (y : ℝ) : (wire y X).volₚ b = 0 := by
  rw [vol_eqₚ, total_wireₚ, zero_div]

theorem vol_near_depthₚ [DecidableEq X] :
    |g.volₚ b - b.t * depthₚ g.mat / Fintype.card X| ≤ g.portLayout.foldCost := by
  have e : g.folded.volₚ b = b.t * depthₚ g.mat / Fintype.card X := by
    rw [g.folded.vol_eqₚ, g.folded.total_atomₚ b 0 (PortLayout.atom_bank ..)]

  rw [← e]
  exact le_of_tendsto ((g.tends_feeₚ b).sub (g.folded.tends_feeₚ b)).abs
    (.of_forall (g.fee_foldedₚ b))

theorem face_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).faceₚ b h = g.faceₚ b h := by
  rcases isEmpty_or_nonempty Y with he | hn
  · have : IsEmpty X := ⟨fun x => isEmptyElim (e.symm x)⟩
    rw [face_emptyₚ, face_emptyₚ]
  have := hn.map e
  rw [face_eqₚ, face_eqₚ]
  refine b.price.equiv (e := e.prodCongr (Equiv.refl _)) ?_ (vec g.mat)
  rintro _ _ _ ⟨h,k⟩; exact ⟨fun r => congrArg e (h r),k⟩

theorem fee_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).feeₚ b h = g.feeₚ b h := by
  rw [feeₚ, feeₚ, face_reindexₚ, Fintype.card_congr e]

theorem vol_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).volₚ b = g.volₚ b := by
  simp only [volₚ, fee_reindexₚ]

theorem total_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).totalₚ b = g.totalₚ b := by
  rw [totalₚ, totalₚ, vol_reindexₚ, Fintype.card_congr e]

theorem face_prodₚ (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) (h : ℝ) :
    (g.prod g').faceₚ b h = g.faceₚ b h * g'.faceₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_emptyₚ]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [face_emptyₚ]
  rw [face_eqₚ, face_eqₚ, face_eqₚ, ← b.price.mul, PortLayout.scene,
    show (g.prod g').portLayout.bank = g.portLayout.bank.prod g'.portLayout.bank from PortLayout.prod_bank ..]
  refine b.price.equiv (e := Equiv.prodProdProdComm ..) ?_ (tmul (vec g.mat) (vec g'.mat))
  rintro _ _ _ ⟨h,⟨h1,h2⟩⟩
  exact ⟨⟨fun r => (congrArg (Prod.fst : X × Y → X) (h r)), h1⟩,
    ⟨fun r => (congrArg (Prod.snd : X × Y → Y) (h r)), h2⟩⟩

theorem fee_prodₚ [Nonempty X] [Nonempty Y]
    (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) (h : ℝ) :
    (g.prod g').feeₚ b h = g.feeₚ b h + g'.feeₚ b h := by
  rw [feeₚ, feeₚ, feeₚ, face_prodₚ, Real.log_mul (face_posₚ ..).ne' (face_posₚ ..).ne',
    Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

theorem vol_prodₚ [Nonempty X] [Nonempty Y] (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) :
    (g.prod g').volₚ b = g.volₚ b + g'.volₚ b := by
  apply tendsto_nhds_unique ((g.prod g').tends_feeₚ b)
  simpa only [Function.comp_def, funext (fee_prodₚ g g' b)] using
    (g.tends_feeₚ b).add (g'.tends_feeₚ b)

theorem total_prodₚ (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) :
    (g.prod g').totalₚ b =
      Fintype.card Y * g.totalₚ b + Fintype.card X * g'.totalₚ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_emptyₚ]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [total_emptyₚ]
  rw [totalₚ, totalₚ, totalₚ, vol_prodₚ, Fintype.card_prod, Nat.cast_mul]
  ring

theorem face_leₚ {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a) (hop : EntrywiseNormBound M c) :
    g.faceₚ b h ≤ 2 ^ a * c ^ b.t * g'.faceₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_emptyₚ]
  rw [face_eqₚ, face_eqₚ, eq]
  exact b.price.kernel_right ht hop _ _

theorem fee_leₚ [Nonempty X]
    {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp c)) :
    g.feeₚ b h ≤ g'.feeₚ b h + (a * Real.log 2 + b.t * c) := by
  rw [fee_eqₚ, fee_eqₚ, eq, sub_add_eq_add_sub]
  apply sub_le_sub_right
  exact b.price.log_kernel_right ht hop _ (by rw [← eq]; exact g.vec_ne)

theorem total_leₚ {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp c)) :
    g.totalₚ b ≤ g'.totalₚ b + Fintype.card X * (a * Real.log 2 + b.t * c) := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_emptyₚ]
  rw [totalₚ, totalₚ, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto'
    (g.tends_feeₚ b) ((g'.tends_feeₚ b).add_const _) (fun h => fee_leₚ b h eq ht hop)) (by positivity)

section Shift
variable [Nonempty X]

def offsetₚ (g : Gen X) (b : ValuedVolumeData) (h y : ℝ) : ℝ :=
  b.price.log (g.portLayout.scene (loc (b.side.sign * h) y) X) (vec g.mat) -
    h * Real.log (Fintype.card X)

theorem vol_le_offsetₚ (y : ℝ) :
    g.volₚ b ≤ g.offsetₚ b h y := by
  let q := loc (b.side.sign * h) y
  have ht : Tendsto (fun k => g.offsetₚ b h y +
      (dist (b.hub k) q - (k-h)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.offsetₚ b h y)) := by
    simpa only [zero_mul, add_zero, ValuedVolumeData.hub, q] using
      (b.side.tends_hub_loc h y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.offsetₚ b h y)
  apply le_of_tendsto_of_tendsto' (g.tends_feeₚ b) ht
  intro k
  have hle := (abs_le.mp (b.price.log_hub (b.hub k) q g.portLayout.bank g.vec_ne)).2
  rw [fee_eqₚ, offsetₚ, PortLayout.scene]
  unfold q at *
  linarith

theorem tends_offsetₚ (y : ℝ) :
    Tendsto (fun h => g.offsetₚ b h y) atTop (𝓝 (g.volₚ b)) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun h =>
    ha.trans_le (g.vol_le_offsetₚ b h y), ?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := ((g.tends_feeₚ b).eventually (gt_mem_nhds ha)).exists
  change g.feeₚ b k < a at hk
  have ht : Tendsto (fun h => g.feeₚ b k +
      (dist (loc (b.side.sign * h) y) (b.hub k) - (h-k)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.feeₚ b k)) := by
    have e (h : ℝ) : dist (loc (b.side.sign * h) y) (b.hub k) =
        dist (b.side.hub h) (loc (b.side.sign * k) y) := by
      rw [dist_comm, ValuedVolumeData.hub, Side.dist_hub_loc, Side.dist_hub_loc, sub_sq_comm]
    simpa only [e, zero_mul, add_zero] using
      (b.side.tends_hub_loc k y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.feeₚ b k)
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with h hh
  apply lt_of_le_of_lt _ (show _ < a from hh)
  rw [offsetₚ, fee_eqₚ, PortLayout.scene]
  have := (abs_le.mp (b.price.log_hub (loc (b.side.sign * h) y)
    (b.hub k) g.portLayout.bank g.vec_ne)).2
  linarith

end Shift
end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end
