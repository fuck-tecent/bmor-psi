import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part005RootGrid
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm
section

/-!
# Maximum-entry norms over a nonarchimedean field

The maximum-entry norm is the operator norm for the vector sup norm.
It is submultiplicative and behaves multiplicatively under Kronecker
products.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {I X Y Z W : Type}

section
variable {F : Type} [Field F] [UltrametricAbsoluteValue F]

lemma UltrametricAbsoluteValue.sum_le {ι : Type*} (s : Finset ι) {x : ι → F} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, ν (x i) ≤ b) :
    ν (∑ i ∈ s, x i) ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using hb
  exact (ultrametric.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ h)

section
variable [Fintype X] [Fintype Y]

lemma vectorSupNorm_nonneg (x : X → F) : 0 ≤ vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_nonneg x

@[simp] lemma vectorSupNorm_zero : vectorSupNorm (0 : X → F) = 0 := by
  let : NormedField F := ν.toNormedField
  exact norm_zero (E := X → F)

lemma vectorSupNorm_pos {x : X → F} (hx : x ≠ 0) : 0 < vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_pos_iff.mpr hx

lemma vectorSupNorm_le {b : ℝ} (hb : 0 ≤ b) {x : X → F} (h : ∀ i, ν (x i) ≤ b) :
    vectorSupNorm x ≤ b := by
  let : NormedField F := ν.toNormedField
  exact (pi_norm_le_iff_of_nonneg hb).mpr h

lemma norm_le_vectorSupNorm (x : X → F) (i : X) : ν (x i) ≤ vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_le_pi_norm x i

lemma exists_norm_eq_vectorSupNorm [Nonempty X] (x : X → F) : ∃ i, vectorSupNorm x = ν (x i) := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ν (x i))
  exact ⟨i, le_antisymm (vectorSupNorm_le (ν.nonneg _) hi) (norm_le_vectorSupNorm ..)⟩

lemma vectorSupNorm_add_le_max : IsNonarchimedean (vectorSupNorm : (X → F) → ℝ) :=
  fun _ _ => vectorSupNorm_le (le_sup_of_le_left (vectorSupNorm_nonneg _)) fun _ =>
    (ultrametric ..).trans (sup_le_sup (norm_le_vectorSupNorm ..) (norm_le_vectorSupNorm ..))

lemma vectorSupNorm_add_le (x y : X → F) : vectorSupNorm (x + y) ≤ vectorSupNorm x + vectorSupNorm y := by
  let : NormedField F := ν.toNormedField
  exact norm_add_le x y

@[simp] lemma vectorSupNorm_neg (x : X → F) : vectorSupNorm (-x) = vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_neg x

lemma vectorSupNorm_smul (c : F) (x : X → F) : vectorSupNorm (c • x) = ν c * vectorSupNorm x := by
  let : NormedField F := ν.toNormedField
  exact norm_smul c x

lemma vectorSupNorm_sum_le (s : Finset I) (x : I → X → F) :
    vectorSupNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, vectorSupNorm (x i) := by
  let : NormedField F := ν.toNormedField
  exact norm_sum_le s x

lemma vectorSupNorm_sum_le_of_le (s : Finset I) {x : I → X → F} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, vectorSupNorm (x i) ≤ b) :
    vectorSupNorm (∑ i ∈ s, x i) ≤ b := by
  apply vectorSupNorm_le hb
  intro j
  rw [Finset.sum_apply]
  exact UltrametricAbsoluteValue.sum_le _ hb (fun i hi => (norm_le_vectorSupNorm ..).trans (h i hi))

lemma vectorSupNorm_comp_le (x : X → F) (f : Y → X) : vectorSupNorm (x ∘ f) ≤ vectorSupNorm x :=
  vectorSupNorm_le (vectorSupNorm_nonneg _) (fun i => norm_le_vectorSupNorm x (f i))

lemma vectorSupNorm_comp_equiv (x : X → F) (e : Y ≃ X) : vectorSupNorm (x ∘ e) = vectorSupNorm x := by
  apply le_antisymm (vectorSupNorm_comp_le ..)
  simpa [Function.comp_assoc] using vectorSupNorm_comp_le (x ∘ e) e.symm

@[simp]
lemma vectorSupNorm_single [DecidableEq X] (i : X) (c : F) : vectorSupNorm (Pi.single i c : X → F) = ν c := by
  let : NormedField F := ν.toNormedField
  exact Pi.norm_single (G := fun _ => F) (i := i) c

lemma vectorSupNorm_tmul (x : X → F) (y : Y → F) :
    vectorSupNorm (tmul x y) = vectorSupNorm x * vectorSupNorm y := by
  apply le_antisymm
  · apply vectorSupNorm_le (mul_nonneg (vectorSupNorm_nonneg _) (vectorSupNorm_nonneg _))
    rintro ⟨i,j⟩
    rw [tmul_apply, map_mul]
    exact mul_le_mul (norm_le_vectorSupNorm ..) (norm_le_vectorSupNorm ..) (ν.nonneg _) (vectorSupNorm_nonneg _)
  rcases isEmpty_or_nonempty X with he|hne
  · rw [Subsingleton.elim x 0, vectorSupNorm_zero, zero_mul]
    exact vectorSupNorm_nonneg _
  rcases isEmpty_or_nonempty Y with he|hne'
  · rw [Subsingleton.elim y 0, vectorSupNorm_zero, mul_zero]
    exact vectorSupNorm_nonneg _
  obtain ⟨i,hi⟩ := exists_norm_eq_vectorSupNorm x
  obtain ⟨j,hj⟩ := exists_norm_eq_vectorSupNorm y
  rw [hi,hj, ← map_mul]
  exact norm_le_vectorSupNorm (tmul x y) (i,j)

lemma vectorSupNorm_tpi [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → F) : vectorSupNorm (tpi x) = ∏ i, vectorSupNorm (x i) := by
  apply le_antisymm
  · apply vectorSupNorm_le (Finset.prod_nonneg fun _ _ => vectorSupNorm_nonneg _)
    intro y
    rw [tpi_apply, map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => ν.nonneg _) (fun _ _ => norm_le_vectorSupNorm ..)
  by_cases h : ∃ i, IsEmpty (A i)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show vectorSupNorm (x i) = 0 by
      rw [Subsingleton.elim (x i) 0, vectorSupNorm_zero])]
    exact vectorSupNorm_nonneg _
  have : ∀ i, Nonempty (A i) := by simpa using h
  choose y hy using fun i => exists_norm_eq_vectorSupNorm (x i)
  simpa [hy] using norm_le_vectorSupNorm (tpi x) y

lemma vectorSupNorm_tpow (x : X → F) (n : ℕ) : vectorSupNorm (tpow x n) = vectorSupNorm x ^ n := by
  simp [tpow, vectorSupNorm_tpi]

lemma matrixMaxNorm_nonneg (M : Matrix X Y F) : 0 ≤ matrixMaxNorm M := vectorSupNorm_nonneg _

lemma norm_le_matrixMaxNorm (M : Matrix X Y F) (i : X) (j : Y) :
    ν (M i j) ≤ matrixMaxNorm M :=
  norm_le_vectorSupNorm (vec M) (i,j)

lemma entrywiseNormBound_iff (M : Matrix X Y F) (b : ℝ) : EntrywiseNormBound M b ↔ matrixMaxNorm M ≤ b :=
  ⟨fun h => vectorSupNorm_le h.1 fun _ => h.2 _ _,
   fun h => ⟨(matrixMaxNorm_nonneg _).trans h, fun i j => (norm_le_matrixMaxNorm M i j).trans h⟩⟩

lemma EntrywiseNormBound.norm (M : Matrix X Y F) : EntrywiseNormBound M (matrixMaxNorm M) := (entrywiseNormBound_iff ..).mpr le_rfl

end

open scoped Kronecker

namespace EntrywiseNormBound
variable {M : Matrix X Y F} {a b : ℝ}

lemma mono (h : EntrywiseNormBound M a) (hle : a ≤ b) : EntrywiseNormBound M b :=
  ⟨h.1.trans hle, fun i j => (h.2 i j).trans hle⟩

lemma submatrix (h : EntrywiseNormBound M a) (f : Z → X) (g : W → Y) :
    EntrywiseNormBound (M.submatrix f g) a := ⟨h.1, fun i j => h.2 (f i) (g j)⟩

lemma reindex (h : EntrywiseNormBound M a) (e : Z ≃ X) (f : W ≃ Y) :
    EntrywiseNormBound (M.submatrix e f) a := h.submatrix e f

lemma transpose (h : EntrywiseNormBound M a) : EntrywiseNormBound Mᵀ a :=
  ⟨h.1, fun i j => h.2 j i⟩

lemma zero : EntrywiseNormBound (0 : Matrix X Y F) 0 := by simp [EntrywiseNormBound]

lemma one [DecidableEq X] : EntrywiseNormBound (1 : Matrix X X F) 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [Matrix.one_apply]; split <;> simp

lemma diagonal [DecidableEq X] (x : X → F) (hb : 0 ≤ b) (hx : ∀ i, ν (x i) ≤ b) :
    EntrywiseNormBound (Matrix.diagonal x) b := by
  refine ⟨hb, fun i j => ?_⟩
  by_cases h : i = j
  · simpa [h] using hx j
  · simpa [h] using hb

lemma col [Fintype X] (x : X → F) :
    EntrywiseNormBound (Matrix.of fun i (_ : Y) => x i) (vectorSupNorm x) :=
  ⟨vectorSupNorm_nonneg _, fun i _ => norm_le_vectorSupNorm x i⟩

lemma add_same {N : Matrix X Y F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N a) :
    EntrywiseNormBound (M + N) a :=
  ⟨h.1, fun i j => (ultrametric ..).trans (sup_le (h.2 i j) (g.2 i j))⟩

lemma add {N : Matrix X Y F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N b) :
    EntrywiseNormBound (M + N) (a+b) :=
  (h.mono (le_add_of_nonneg_right g.1)).add_same (g.mono (le_add_of_nonneg_left h.1))

lemma sum_same (s : Finset I) {M : I → Matrix X Y F} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, EntrywiseNormBound (M i) b) :
    EntrywiseNormBound (∑ i ∈ s, M i) b := by
  refine ⟨hb, fun i j => ?_⟩
  rw [Matrix.sum_apply]
  exact UltrametricAbsoluteValue.sum_le _ hb fun _ hi => (h _ hi).2 _ _

lemma sum (s : Finset I) {M : I → Matrix X Y F} {a : I → ℝ} (h : ∀ i ∈ s, EntrywiseNormBound (M i) (a i)) :
    EntrywiseNormBound (∑ i ∈ s, M i) (∑ i ∈ s, a i) :=
  sum_same _ (Finset.sum_nonneg fun _ hi => (h _ hi).1) fun _ hi =>
    (h _ hi).mono (Finset.single_le_sum (fun _ hj => (h _ hj).1) hi)

lemma neg (h : EntrywiseNormBound M a) : EntrywiseNormBound (-M) a :=
  ⟨h.1, fun i j => by simpa using h.2 i j⟩

lemma smul (h : EntrywiseNormBound M a) (c : F) : EntrywiseNormBound (c • M) (ν c * a) := by
  refine ⟨mul_nonneg (ν.nonneg _) h.1, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul_of_nonneg_left (h.2 i j) (ν.nonneg _)

lemma mul [Fintype Y] {N : Matrix Y Z F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N b) :
    EntrywiseNormBound (M * N) (a*b) := by
  refine ⟨mul_nonneg h.1 g.1, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  refine UltrametricAbsoluteValue.sum_le _ (mul_nonneg h.1 g.1) fun k _ => ?_
  rw [map_mul]
  exact mul_le_mul (h.2 i k) (g.2 k j) (ν.nonneg _) h.1

lemma mulVec [Fintype X] [Fintype Y] (h : EntrywiseNormBound M a) (y : Y → F) :
    vectorSupNorm (M *ᵥ y) ≤ a * vectorSupNorm y := by
  have g := h.mul (col (Y := Unit) y)
  exact vectorSupNorm_le g.1 (fun i => g.2 i ())

lemma kronecker {N : Matrix Z W F} (h : EntrywiseNormBound M a) (g : EntrywiseNormBound N b) :
    EntrywiseNormBound (M ⊗ₖ N) (a*b) := by
  refine ⟨mul_nonneg h.1 g.1, ?_⟩
  rintro ⟨i,i'⟩ ⟨j,j'⟩
  rw [Matrix.kronecker_apply, map_mul]
  exact mul_le_mul (h.2 i j) (g.2 i' j') (ν.nonneg _) h.1

lemma kronecker_one [DecidableEq Z] (h : EntrywiseNormBound M a) :
    EntrywiseNormBound (M ⊗ₖ (1 : Matrix Z Z F)) a := by
  simpa only [mul_one] using h.kronecker (one (X := Z))

lemma one_kronecker [DecidableEq Z] (h : EntrywiseNormBound M a) :
    EntrywiseNormBound ((1 : Matrix Z Z F) ⊗ₖ M) a := by
  simpa only [one_mul] using (one (X := Z)).kronecker h

lemma pi [Fintype I] {A B : I → Type}
    {M : ∀ i, Matrix (A i) (B i) F} {a : I → ℝ} (h : ∀ i, EntrywiseNormBound (M i) (a i)) :
    EntrywiseNormBound (Matrix.of (fun (x : ∀ i, A i) (y : ∀ i, B i) => ∏ i, M i (x i) (y i))) (∏ i, a i) := by
  refine ⟨Finset.prod_nonneg (fun _ _ => (h _).1), fun x y => ?_⟩
  rw [Matrix.of_apply, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => ν.nonneg _) fun _ _ => (h _).2 _ _

end EntrywiseNormBound

lemma EntrywiseNormBound.le [Fintype X] [Fintype Y] {M : Matrix X Y F} {a}
    (h : EntrywiseNormBound M a) : matrixMaxNorm M ≤ a := (entrywiseNormBound_iff ..).mp h

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

@[simp] lemma matrixMaxNorm_zero : matrixMaxNorm (0 : Matrix X Y F) = 0 := vectorSupNorm_zero

lemma matrixMaxNorm_pos {M : Matrix X Y F} (h : M ≠ 0) : 0 < matrixMaxNorm M :=
  vectorSupNorm_pos fun h' => h (Matrix.ext fun i j => congrFun h' (i,j))

@[simp] lemma matrixMaxNorm_neg (M : Matrix X Y F) : matrixMaxNorm (-M) = matrixMaxNorm M :=
  vectorSupNorm_neg (vec M)

lemma matrixMaxNorm_smul (c : F) (M : Matrix X Y F) :
    matrixMaxNorm (c • M) = ν c * matrixMaxNorm M :=
  vectorSupNorm_smul c (vec M)

lemma matrixMaxNorm_one_le [DecidableEq X] : matrixMaxNorm (1 : Matrix X X F) ≤ 1 :=
  EntrywiseNormBound.one.le

@[simp] lemma matrixMaxNorm_one [Nonempty X] [DecidableEq X] :
    matrixMaxNorm (1 : Matrix X X F) = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact le_antisymm matrixMaxNorm_one_le (by simpa using norm_le_matrixMaxNorm (1 : Matrix X X F) x x)

lemma matrixMaxNorm_add_le_max : IsNonarchimedean (matrixMaxNorm : Matrix X Y F → ℝ) :=
  fun M N => vectorSupNorm_add_le_max (vec M) (vec N)

lemma matrixMaxNorm_add_le (M N : Matrix X Y F) :
    matrixMaxNorm (M + N) ≤ matrixMaxNorm M + matrixMaxNorm N :=
  vectorSupNorm_add_le (vec M) (vec N)

lemma matrixMaxNorm_sub_le (M N : Matrix X Y F) :
    matrixMaxNorm (M - N) ≤ matrixMaxNorm M + matrixMaxNorm N := by
  simpa [sub_eq_add_neg] using matrixMaxNorm_add_le M (-N)

lemma matrixMaxNorm_mul_le (M : Matrix X Y F) (N : Matrix Y Z F) :
    matrixMaxNorm (M * N) ≤ matrixMaxNorm M * matrixMaxNorm N :=
  ((EntrywiseNormBound.norm M).mul (.norm N)).le

@[simp]
lemma matrixMaxNorm_transpose (M : Matrix X Y F) :
    matrixMaxNorm Mᵀ = matrixMaxNorm M :=
  vectorSupNorm_comp_equiv (vec M) (Equiv.prodComm _ _)

lemma matrixMaxNorm_submatrix_le (M : Matrix X Y F) (f : Z → X) (g : W → Y) :
    matrixMaxNorm (M.submatrix f g) ≤ matrixMaxNorm M :=
  ((EntrywiseNormBound.norm M).submatrix f g).le

lemma matrixMaxNorm_submatrix_equiv (M : Matrix X Y F) (f : Z ≃ X) (g : W ≃ Y) :
    matrixMaxNorm (M.submatrix f g) = matrixMaxNorm M :=
  vectorSupNorm_comp_equiv (vec M) (Equiv.prodCongr f g)

@[simp] lemma matrixMaxNorm_reindex (f : X ≃ Z) (g : Y ≃ W) (M : Matrix X Y F) :
    matrixMaxNorm (M.reindex f g) = matrixMaxNorm M :=
  matrixMaxNorm_submatrix_equiv M f.symm g.symm

lemma matrixMaxNorm_kronecker (M : Matrix X Y F) (N : Matrix Z W F) :
    matrixMaxNorm (M ⊗ₖ N) = matrixMaxNorm M * matrixMaxNorm N :=
  (vectorSupNorm_comp_equiv (tmul (vec M) (vec N)) (Equiv.prodProdProdComm X Z Y W)).trans
    (vectorSupNorm_tmul _ _)

end

section Compatibility
variable {F : Type} [NormedField F] [UltrametricAbsoluteValue F] [UltrametricAbsoluteValue.IsNorm F]

lemma continuous_absoluteValue : Continuous (ν : F → ℝ) := by
  simpa [show ⇑ν = (norm : F → ℝ) from funext UltrametricAbsoluteValue.IsNorm.eq] using
    (continuous_norm : Continuous (norm : F → ℝ))

variable [Fintype X] [Fintype Y]

lemma vectorSupNorm_eq_norm (x : X → F) : vectorSupNorm x = ‖x‖ := by
  apply le_antisymm
  · exact vectorSupNorm_le (norm_nonneg _) (fun i => (IsNorm.eq _).trans_le (norm_le_pi_norm x i))
  · exact (pi_norm_le_iff_of_nonneg (vectorSupNorm_nonneg _)).mpr
      fun i => (IsNorm.eq _).symm.trans_le (norm_le_vectorSupNorm _ _)

lemma continuous_vectorSupNorm : Continuous (vectorSupNorm : (X → F) → ℝ) := by
  rw [funext vectorSupNorm_eq_norm]
  exact continuous_norm

lemma continuous_matrixMaxNorm : Continuous (matrixMaxNorm : Matrix X Y F → ℝ) := by
  unfold matrixMaxNorm vec
  apply continuous_vectorSupNorm.comp
  fun_prop

end Compatibility

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws
section

/-!
# Matrix contraction laws for local weights

Local maps act by contraction. General matrix kernels can be bounded
either by a finite tensor supply and an operator estimate, or by the
thermal price of the kernel itself.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {F : Type} [Field F] {X Y : Type}

lemma TensorSupplyBound.of_pure [Finite X] {L : Layout Plane X} {x : X → F}
    (h : L.Pure x) : TensorSupplyBound L x 0 := by
  -- As Tensor/Price/Basic: Layout.Pure.supply
  let W := Wires.empty Plane
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by simp [W,Wires.empty,Wires.cost]
  have he : W.tensor F a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  refine ⟨insert 0 L.finite_supp.toFinset, Finset.insert_nonempty ..,
    fun i hi => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hi),
    0, Unit, inferInstance, fun _ => x, fun _ => W, by simp [bits],
    by simp, fun _ => ⟨hc.le, ?_⟩⟩
  simpa only [he,one_mul] using
    Layout.res_pull_mul (W.tensor F) (L.local_const W.layout a) h

variable [UltrametricAbsoluteValue F]

lemma EntrywiseNormBound.policy [DecidableEq Y] (f : X → Y) :
    EntrywiseNormBound (policy F f) 1 :=
  ⟨zero_le_one, fun i j => by
    simp only [Schanuel.ThermalPrice.policy, Matrix.of_apply]
    split <;> simp⟩

namespace NonarchimedeanPrice
variable {t : ℝ} (P : NonarchimedeanPrice F t) [Nonempty X] [Nonempty Y]

lemma pure_kernel [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y F} {b : ℝ}
    (h : (LX.prod LY).Pure (vec M)) (hop : EntrywiseNormBound M b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y := by
  have bnd := P.batch (TensorSupplyBound.of_pure h) y
  rw [Real.rpow_zero, one_mul] at bnd
  exact bnd.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (matrixMaxNorm_nonneg _) hop.le P.tpos.le) (P.nonneg ..))

lemma pure_mono [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y F}
    (h : (LX.prod LY).Pure (vec M)) (hop : EntrywiseNormBound M 1) (y) :
    P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by
  simpa using P.pure_kernel h hop y

section
variable [Finite X] [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y}

lemma pull_le {f : X → Y} (hl : LX.Local LY f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  rw [← policy_apply]
  exact P.pure_mono (policy_pure hl) (EntrywiseNormBound.policy f) y

lemma pull_eq {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y : Y → F)
    (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  apply le_antisymm (P.pull_le hl y)
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_mono (policy_transpose_pure hl) (EntrywiseNormBound.policy f).transpose _

lemma equiv {e : X ≃ Y} (hl : LX.Local LY e) (y) :
    P.ρ LX (y ∘ e) = P.ρ LY y :=
  P.pull_eq hl e.injective y (fun j h => (h (e.surjective j)).elim)

lemma comap (L : Layout Plane Y) (e : X ≃ Y) (y) :
    P.ρ (L.comap e) (y ∘ e) = P.ρ L y :=
  P.equiv (L.local_comap e) y

@[simp] lemma pow (L : Layout Plane X) (x) (n : ℕ) :
    P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  simp [Layout.pow, tpow, P.prod]

-- As Profile.mul
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    P.ρ (L.prod M) (tmul T U) = P.ρ L T * P.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let a (i : Bool) : A i → F := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun b => (b true, b false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have he : (Layout.pi l).Local (L.prod M) e := fun _ _ _ h => ⟨h true, h false⟩
  have ta : tpi a = tmul T U ∘ e := by ext; rw [tpi_apply, Fintype.prod_bool]; rfl
  rw [← P.equiv he, ← ta, P.prod, Fintype.prod_bool]

end

lemma unit (L : Layout Plane Unit) : P.ρ L 1 = 1 := by
  let e : (Fin 0 → Unit) ≃ Unit :=
    ⟨fun _ => (), fun _ _ => (), fun _ => Subsingleton.elim .., fun _ => rfl⟩
  have he : (L.pow 0).Local L e := fun s _ _ _ => L.refl s ()
  rw [← P.equiv he, show (1 : Unit → F) ∘ e = tpow 1 0 by ext; simp [tpow], P.pow, pow_zero]

lemma smul_le [Finite X] (L : Layout Plane X) (x) (c : F) :
    P.ρ L (c • x) ≤ ν c ^ t * P.ρ L x := by
  cases nonempty_fintype X
  have h : (L.prod L).Pure (vec (c • policy F (id : X → X))) :=
    ((L.prod L).pure_const c).mul (policy_pure L.local_id)
  simpa [Matrix.smul_mulVec, policy_apply] using
    P.pure_kernel h ((EntrywiseNormBound.policy _).smul c) x

lemma zero [Finite X] (L : Layout Plane X) : P.ρ L 0 = 0 := by
  exact le_antisymm (by simpa [Real.zero_rpow P.tpos.ne'] using P.smul_le L 0 0)
    (P.nonneg ..)

lemma smul [Finite X] (L : Layout Plane X) (x) (c : F) :
    P.ρ L (c • x) = ν c ^ t * P.ρ L x := by
  by_cases hc : c = 0
  · simp [hc, P.zero, Real.zero_rpow P.tpos.ne']
  apply le_antisymm (P.smul_le ..)
  have h := P.smul_le L (c • x) c⁻¹
  rw [inv_smul_smul₀ hc, map_inv₀, Real.inv_rpow (ν.nonneg _)] at h
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (ν.pos hc) _)).mp h

lemma const (L : Layout Plane Unit) (c : F) : P.ρ L (fun _ => c) = (ν c) ^ t := by
  rw [show (fun _ => c) = c • (1 : Unit → F) by ext; simp, P.smul, P.unit, mul_one]

lemma lower [Finite X] (L : Layout Plane X) (x) (i : X) : (ν (x i)) ^ t ≤ P.ρ L x := by
  rw [← P.const (Layout.atom 0 _)]
  exact P.pull_le ((Layout.atom 0 Unit).local_const L i) x

lemma eu_le [Fintype X] (L : Layout Plane X) (x) : vectorSupNorm x ^ t ≤ P.ρ L x := by
  obtain ⟨i, hi⟩ := exists_norm_eq_vectorSupNorm x
  rw [hi]; exact P.lower L x i

lemma pos [Finite X] (L : Layout Plane X) {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  cases nonempty_fintype X
  exact (Real.rpow_pos_of_pos (vectorSupNorm_pos hx) _).trans_le (P.eu_le ..)

lemma pure [Fintype X] {L : Layout Plane X} {x} (hx : L.Pure x) :
    P.ρ L x = vectorSupNorm x ^ t := by
  refine le_antisymm ?_ (P.eu_le ..)
  let M : Matrix X Unit F := Matrix.of fun i _ => x i
  let R := Layout.atom (0 : Plane) Unit
  have k : (L.prod R).Pure (vec M) := hx.pull (L.local_fst R)
  simpa only [show M *ᵥ 1 = x by ext; simp [Matrix.mulVec, dotProduct, M], P.unit, mul_one]
    using P.pure_kernel k (EntrywiseNormBound.col _) 1

lemma single [Finite X] [DecidableEq X] (L : Layout Plane X) (i : X) (c : F) :
    P.ρ L (Pi.single i c) = (ν c) ^ t := by
  rw [← P.pull_eq ((Layout.atom 0 Unit).local_const L i) (fun _ _ _ => rfl)]
  · simpa [Function.comp_def] using P.const (Layout.atom 0 Unit) c
  · simp +contextual

section
variable [Finite X] (L : Layout Plane X)

lemma neg (x) : P.ρ L (-x) = P.ρ L x := by simpa using P.smul L x (-1)

lemma add {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {u : ℝ} (hu : 0 < u) (hu' : width s ≤ u)
    (x y) :
    P.ρ L (x+y) ^ u⁻¹ ≤
      P.ρ L x ^ u⁻¹ + P.ρ L y ^ u⁻¹ := by
  simpa [Fintype.sum_bool] using P.sum hs hL hu hu' (fun b => cond b x y)

lemma dist_le {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {u : ℝ} (hu : 0 < u) (hu' : width s ≤ u)
    (x y) :
    dist (P.ρ L x ^ u⁻¹) (P.ρ L y ^ u⁻¹) ≤
      P.ρ L (x-y) ^ u⁻¹ := by
  have a := P.add L hs hL hu hu' (x-y) y
  have b := P.add L hs hL hu hu' (-(x-y)) x
  rw [P.neg, neg_sub] at b
  rw [sub_add_cancel] at a b
  rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma log_pow (x) (n : ℕ) : P.log (L.pow n) (tpow x n) = n * P.log L x := by
  simp [log, Real.log_pow]

lemma log_mul [Finite Y] (LY : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod LY) (tmul x y) = P.log L x + P.log LY y := by
  unfold log; rw [P.mul, Real.log_mul (P.pos L hx).ne' (P.pos LY hy).ne']

lemma log_smul {c : F} {x} (hc : c ≠ 0) (hx : x ≠ 0) :
    P.log L (c • x) = t * Real.log (ν c) + P.log L x := by
  have hc' := ν.pos hc
  unfold log
  rw [P.smul, Real.log_mul (Real.rpow_pos_of_pos hc' t).ne' (P.pos L hx).ne', Real.log_rpow hc']

end

lemma log_prod {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) {x} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [P.prod, Real.log_prod (by exact fun i _ => (P.pos _ (hx i)).ne')]

variable [Fintype X] [Fintype Y]

lemma contract (LX : Layout Plane X) (LY : Layout Plane Y)
    (M : Matrix X Y F) (y) :
    P.ρ LX (M *ᵥ y) ≤ P.ρ (LX.prod LY) (vec M) * P.ρ LY y := by
  rw [← P.mul]
  let Z := (X × Y) × Y
  let LZ := (LX.prod LY).prod LY
  let f : X × Z → X × Y := fun (x, (_, y')) => (x, y')
  let g : X × Z → X × Y := fun (_, (t, _)) => t
  have hf : (LX.prod LZ).Local (LX.prod LY) f :=
    fun _ _ _ h => ⟨h.1,h.2.2⟩
  have hg : (LX.prod LZ).Local (LX.prod LY) g :=
    fun _ _ _ h => h.2.1
  let N : Matrix X Z F := Matrix.of fun x z => if f (x,z) = g (x,z) then 1 else 0
  have h : (LX.prod LZ).Pure (vec N) := Layout.pure_eq hf hg
  have op : EntrywiseNormBound N 1 := by
    refine ⟨zero_le_one, fun i j => ?_⟩
    simp only [N, Matrix.of_apply]
    split <;> simp
  have act : N *ᵥ tmul (vec M) y = M *ᵥ y := by
    ext x
    change ∑ i : (X × Y) × Y, _ = _
    rw [Fintype.sum_prod_type_right]
    simp [N, Matrix.mulVec, dotProduct, f, g, vec]
  rw [← act]
  exact P.pure_mono h op _

end NonarchimedeanPrice

lemma LocalProfileBound.kernel {t} {P : NonarchimedeanPrice F t} {v : Profile}
    {σ : ℂ → F} {K : Subfield ℂ} (hf : LocalProfileBound P v σ K)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : EntrywiseNormBound (M.map σ) b) (y : Y → F) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y :=
  (P.contract ..).trans <| mul_le_mul_of_nonneg_right
    ((hf.upper _ (x := vec M) (fun _ => h _ _)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vectorSupNorm_nonneg _) hop.le P.tpos.le)
        (v.nonneg ..)) (P.nonneg ..)

lemma LocalProfileBound.congr {t} {P : NonarchimedeanPrice F t} {v : Profile}
    {σ σ' : ℂ → F} {K : Subfield ℂ} (hf : LocalProfileBound P v σ K)
    (h : ∀ x ∈ K, σ x = σ' x) : LocalProfileBound P v σ' K where
  upper L x hx := by
    rw [← show σ ∘ x = σ' ∘ x from funext fun i => h _ (hx i)]
    exact hf.upper L hx

namespace NonarchimedeanPrice
variable {t : ℝ} (P : NonarchimedeanPrice F t) {I : Type}
variable [Nonempty X] [Fintype I]
variable {L : Layout Plane X} {s : Finset Plane}

section
variable [Finite X]

lemma sum_le [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → F} {b} (h : ∀ i, P.ρ L (x i) ≤ b) :
    P.ρ L (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ width s * b := by
  have hc : Continuous (fun u : ℝ => (Fintype.card I : ℝ) ^ u * b) := by
    fun_prop (disch := positivity)
  refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (width s))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hw : 0 < u := (PeriodRelations.TensorCost.width_nonneg s).trans_lt hu
  have hb := (P.nonneg ..).trans (h (Classical.arbitrary I))
  rw [← Real.rpow_le_rpow_iff (P.nonneg ..) (by positivity) (inv_pos.mpr hw),
      Real.mul_rpow (by positivity) hb, Real.rpow_rpow_inv (by positivity) hw.ne']
  refine (P.sum hs hL hw (le_of_lt hu) x).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.rpow_le_rpow (P.nonneg ..) (h i) (inv_pos.mpr hw).le)

lemma log_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → F} (hx : ∑ i, x i ≠ 0) {b} (h : ∀ i, x i ≠ 0 → P.log L (x i) ≤ b) :
    P.log L (∑ i, x i) ≤ width s * Real.log (Fintype.card I) + b := by
  rcases isEmpty_or_nonempty I with e|hne
  · simp at hx
  rw [← Real.exp_le_exp, P.exp_log L hx, Real.exp_add, mul_comm (width s),
      ← Real.rpow_def_of_pos (by positivity)]
  apply P.sum_le hs hL
  intro i
  by_cases hi : x i = 0
  · rw [hi, P.zero]; positivity
  · rw [← P.exp_log L hi, Real.exp_le_exp]
    exact h i hi

lemma mask_bound {m : X → F} {b} (hm : L.Pure m) (hb : ∀ i, ν (m i) ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ b ^ t * P.ρ L x := by
  cases nonempty_fintype X
  rw [show (fun i => m i * x i) = Matrix.diagonal m *ᵥ x by ext; simp [Matrix.mulVec_diagonal]]
  refine P.pure_kernel ?_ (EntrywiseNormBound.diagonal m ((ν.nonneg _).trans (hb (Classical.arbitrary X))) hb) x
  refine ((hm.pull (L.local_fst L)).mul
    (Layout.pure_eq (K := F) (L.local_fst L) (L.local_snd L))).congr ?_
  simp [vec, Matrix.diagonal_apply]

lemma mask {m : X → F} (hm : L.Pure m) (hb : ∀ i, ν (m i) ≤ 1) (x) :
    P.ρ L (fun i => m i * x i) ≤ P.ρ L x := by
  simpa using P.mask_bound hm hb x

end

lemma crude [Fintype X] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x) :
    P.ρ L x ≤ (Fintype.card X : ℝ) ^ width s * vectorSupNorm x ^ t := by
  conv_lhs => rw [show x = ∑ i, Pi.single i (x i) from by ext; simp [Pi.single_apply]]
  refine P.sum_le hs hL fun i => ?_
  rw [P.single]
  exact Real.rpow_le_rpow (ν.nonneg _) (norm_le_vectorSupNorm ..) P.tpos.le

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Polydisc
section

/-!
# A disk estimate by averaging on roots of unity

For an affine family, the thermal price at zero is bounded by the
prices on the unit circle. Fourier inversion extracts its constant
term from a number of samples growing only polynomially with the
tensor power, so the sampling cost disappears in the limit.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat UltrametricAbsoluteValue

variable [UltrametricAbsoluteValue ℂ] {A : Type}

-- Similar adjacent-orders trick to Laurent.Fourier.
private lemma grid (n : ℕ) : ∃ m : ℕ, n < m ∧ m ≤ (n+1)^2 ∧ 1 ≤ ν (m : ℂ) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by simp⟩
  have := ultrametric ((n+1+1 : ℕ) : ℂ) (-((n+1 : ℕ) : ℂ))
  rw [Nat.cast_add, Nat.cast_one, add_right_comm, add_neg_cancel, zero_add,
    map_one, AbsoluteValue.map_neg, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, le_max_iff] at this
  rcases this with h|h
  · exact ⟨_, by omega, by nlinarith only [Nat.pos_of_ne_zero hn], h⟩
  · exact ⟨_, by omega, by nlinarith, h⟩

omit [UltrametricAbsoluteValue ℂ] in
open Polynomial in
private lemma average {m n : ℕ} (hn : n < m) [NeZero m] [Fintype (rootsOfUnity m ℂ)]
    {f : ℂ → A → ℂ} (hf : ∀ i, ∃ a b, ∀ z, f z i = a + z*b) :
    (m : ℂ) • tpow (f 0) n = ∑ z : rootsOfUnity m ℂ, tpow (f z.val) n := by
  choose a b eq using hf
  ext w
  let g i := C (a i) + X * C (b i)
  let p := ∏ i, g (w i)
  have deg : p.natDegree < m := by
    refine lt_of_le_of_lt ((natDegree_prod_le ..).trans ?_) hn
    have one (i : Fin n) (_ : i ∈ Finset.univ) : (g (w i)).natDegree ≤ 1 := by
      unfold g; compute_degree!
    simpa using Finset.sum_le_sum one
  have e (z : ℂ) : p.eval z = tpow (f z) n w := by
    simp only [p, g, eval_prod, tpow_apply, eq, eval_add, eval_mul, eval_X, eval_C]
  have card := (Complex.isPrimitiveRoot_exp m NeZero.out).card_rootsOfUnity
  rw [Nat.card_eq_fintype_card] at card
  simpa only [pow_zero, inv_one, one_smul, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_zero_eq_eval_zero, e, card, Pi.smul_apply, Finset.sum_apply] using
    (sum_roots_extract deg (NeZero.pos m)).symm

/-- Disk rule at p for a line. -/
theorem disk [Finite A] [Nonempty A] {t : ℝ} (P : NonarchimedeanPrice ℂ t)
    (L : Layout Plane A) {f : ℂ → A → ℂ}
    (hf : ∀ i, ∃ a b, ∀ z, f z i = a + z*b)
    {c : ℝ} (h : ∀ z, ν z = 1 → P.ρ L (f z) ≤ c) :
    P.ρ L (f 0) ≤ c := by
  classical
  have hc : 0 ≤ c := (P.nonneg ..).trans (h 1 (map_one _))
  let s := insert 0 L.finite_supp.toFinset
  have hw := PeriodRelations.TensorCost.width_nonneg s
  refine Profile.le_of_slow Bool hc hw fun n => ?_
  obtain ⟨m,hn,hm,ha⟩ := grid n
  have : NeZero m := ⟨by omega⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  rw [← P.pow, mul_comm (width s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    rpow_bits, mul_comm]
  refine (le_mul_of_one_le_left (P.nonneg ..) (Real.one_le_rpow ha P.tpos.le)).trans ?_
  rw [← P.smul, average hn hf]
  refine (P.sum_le (s := s) (by simp [s]) ((L.supp_pow n).trans (by simp [s]))
    (b := c ^ n) ?_).trans ?_
  · intro z
    rw [P.pow]
    apply pow_le_pow_left₀ (P.nonneg ..)
    apply h
    rw [← pow_left_inj₀ (ν.nonneg _) zero_le_one (NeZero.ne m), ← map_pow,
      ← Units.val_pow_eq_pow_val, show z.val ^ m = 1 from z.property]
    simp
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr ?_) hw
    rw [← Nat.card_eq_fintype_card, (Complex.isPrimitiveRoot_exp m NeZero.out).card_rootsOfUnity]
    simpa using hm

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice

end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ShearDiskBound
section

/-!
# The disk estimate for sheared matrices

On the unit circle, the parameter can be absorbed into row and column
scalings of absolute value one. The affine-family disk estimate then
bounds the price at zero by the price at one.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat UltrametricAbsoluteValue OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sail

variable {X : Type} (p q : PP X)

private def sel (j : (portLayout p q).port) : Bool :=
  j.2 ⟨0, PortLayout.zero_mem_tagSites _⟩

private lemma off {I : Type} (b : Bool) (A : Matrix I (legs p q b).port ℂ)
    (i : I) (j : (portLayout p q).port) (hj : sel p q j ≠ b) :
    (A * PortLayout.tagOut (legs p q) b) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [PortLayout.tagOut, probe_apply, ite_eq_right, mul_zero]
  rintro rfl
  exact hj rfl

private lemma scale {I : Type} (b : Bool) (A : Matrix I (legs p q b).port ℂ)
    (i : I) (j : (portLayout p q).port) (z : ℂ) :
    cond (sel p q j) z 1 * (A * PortLayout.tagOut (legs p q) b) i j =
      cond b z 1 * (A * PortLayout.tagOut (legs p q) b) i j := by
  by_cases h : sel p q j = b
  · rw [h]
  · rw [off _ _ _ _ _ _ h, mul_zero, mul_zero]

/-- The local weight of the sheared family at zero is bounded by its value at one. -/
lemma shear_zero_le_one [UltrametricAbsoluteValue ℂ] {t : ℝ} (P : NonarchimedeanPrice ℂ t)
    [Finite X] [Nonempty (Rows p q)] (a : Plane) :
    P.ρ ((portLayout p q).scene a _) (vec (matrix p q 0)) ≤
      P.ρ ((portLayout p q).scene a _) (vec (matrix p q 1)) := by
  refine P.disk _ (f := fun z => vec (matrix p q z)) ?_ ?_
  · rintro ⟨i|i|i, j⟩
    · exact ⟨(condRows p * L p q) i j, 0, fun z => by simp [vec, matrix]⟩
    · exact ⟨(condRows q * R p q) i j, 0, fun z => by simp [vec, matrix]⟩
    · exact ⟨_, _, fun _ => rfl⟩
  intro z hz
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let s (i : Rows p q) := Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => z⁻¹) (fun _ => 1)) i
  let M (x : Rows p q × (portLayout p q).port) := s x.1 * cond (sel p q x.2) z 1
  have e : vec (matrix p q z) = fun x => M x * vec (matrix p q 1) x := by
    funext x
    rcases x with ⟨i|i|i, j⟩
    · change (condRows p * L p q) i j =
        (1 * cond (sel p q j) z 1) * (condRows p * L p q) i j
      rw [one_mul]
      simpa only [Bool.cond_false, one_mul] using (scale p q false (condRows p) i j z).symm
    · change (condRows q * R p q) i j =
        (z⁻¹ * cond (sel p q j) z 1) * (condRows q * R p q) i j
      rw [mul_assoc, scale p q true (condRows q), Bool.cond_true, inv_mul_cancel_left₀ hn]
    · change (out p * L p q) i j + z * (out q * R p q) i j =
        (1 * cond (sel p q j) z 1) * ((out p * L p q) i j + 1 * (out q * R p q) i j)
      simp only [one_mul, mul_add]
      rw [scale p q false (out p), scale p q true (out q), Bool.cond_false,
        Bool.cond_true, one_mul]
  rw [e]
  apply P.mask
  · refine Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := wall 0) ?_)
    · exact fun _ _ h => congrArg s (h.1 rfl)
    · intro _ _ h
      exact congrArg (fun b => cond b z 1)
        ((h.2 0 rfl).2 ⟨0, PortLayout.zero_mem_tagSites _⟩ rfl)
  · rintro ⟨i, j⟩
    have hs : ν (s i) = 1 := by rcases i with _ | _ | _ <;> simp [s, hz]
    simp only [M, map_mul, hs, one_mul]
    cases sel p q j <;> simp [hz]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice

end
