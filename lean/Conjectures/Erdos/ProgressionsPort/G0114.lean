import Conjectures.Erdos.ProgressionsPort.G0107
import Conjectures.Erdos.ProgressionsPort.G0108

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.ForecastJointScaleNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {X : Type*} [Fintype X]

noncomputable def forecastJointGridScale (R : Fin m → ℝ) (L : ℕ)
    (physicalN : X → ℕ) (τ : ℝ) : X ⊕ AllocatedActiveIntegerAxis U basis L → ℝ :=
  Sum.elim (fun i => τ * physicalN i / 8) (allocatedActiveIntegerGridScale U basis R L)

def forecastJointGridCenter (L : ℕ) (base : X → ℤ) :
    X ⊕ AllocatedActiveIntegerAxis U basis L → ℤ :=
  Sum.elim base (fun _ => 0)

omit [Fintype X] in
theorem forecastJointGridScale_pos {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) (physicalN : X → ℕ) (hN : ∀ i, 0 < physicalN i) {τ : ℝ} (hτ : 0 < τ) :
    ∀ j, 0 < forecastJointGridScale U basis R L physicalN τ j := by
  intro j
  cases j with
  | inl i =>
    have hi : 0 < (physicalN i : ℝ) := by exact_mod_cast hN i
    change 0 < τ * physicalN i / 8
    positivity
  | inr a => exact allocatedActiveIntegerGridScale_pos U basis hR L a

omit [Fintype X] in
theorem forecastJointGridScale_mesh {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    {L : ℕ} (hL : 0 < L) (physicalN : X → ℕ) (hN : ∀ i, 0 < physicalN i)
    {τ H q cutoff δ : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) (hcutoff : 0 ≤ cutoff)
    (hRinv : ∀ j, (R j)⁻¹ ≤ H)
    (hspatial : ∀ i, q * cutoff * 8 * τ⁻¹ / physicalN i ≤ δ)
    (hactive : q * cutoff * H / L ≤ δ) :
    ∀ j, q * cutoff / forecastJointGridScale U basis R L physicalN τ j ≤ δ := by
  intro j
  cases j with
  | inl i =>
    have hi : (physicalN i : ℝ) ≠ 0 := by exact_mod_cast (hN i).ne'
    have he : q * cutoff / (τ * physicalN i / 8) =
        q * cutoff * 8 * τ⁻¹ / physicalN i := by
      field_simp [hτ.ne', hi]
    exact he.trans_le (hspatial i)
  | inr a =>
    exact (allocatedActiveIntegerGridScale_mesh U basis hR hL
      (mul_nonneg hq hcutoff) hRinv a).trans hactive

theorem forecastJointGridScale_prod (R : Fin m → ℝ) (L : ℕ)
    (physicalN : X → ℕ) (τ : ℝ) :
    (∏ j, forecastJointGridScale U basis R L physicalN τ j) =
      (τ / 8) ^ Fintype.card X * (∏ i, (physicalN i : ℝ)) *
        ∏ a, allocatedActiveIntegerGridScale U basis R L a := by
  rw [Fintype.prod_sum_type]
  change (∏ i : X, τ * physicalN i / 8) * _ = _
  have hterm (i : X) : τ * physicalN i / 8 = (τ / 8) * physicalN i := by ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rfl

theorem forecastJointGridScale_prod_eq_card [DecidableEq X]
    (R : Fin m → ℝ) (L : ℕ) (physicalN : X → ℕ) (τ : ℝ) :
    (∏ j, forecastJointGridScale U basis R L physicalN τ j) =
      (τ / 8) ^ Fintype.card X * (integerBox physicalN).card *
        ∏ a, allocatedActiveIntegerGridScale U basis R L a := by
  rw [forecastJointGridScale_prod, card_integerBox, Nat.cast_prod]

theorem forecastJointGridScale_prod_div_card [DecidableEq X]
    (R : Fin m → ℝ) (L : ℕ) (physicalN : X → ℕ) (τ : ℝ)
    (hN : ∀ i, 0 < physicalN i) :
    (∏ j, forecastJointGridScale U basis R L physicalN τ j) / (integerBox physicalN).card =
      (τ / 8) ^ Fintype.card X * ∏ a, allocatedActiveIntegerGridScale U basis R L a := by
  have hc : ((integerBox physicalN).card : ℝ) ≠ 0 := by
    rw [card_integerBox, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hN i).ne')
  rw [forecastJointGridScale_prod_eq_card]
  field_simp

omit [Fintype X] in
theorem forecastJointGrid_normalized_join (R : Fin m → ℝ) (L : ℕ)
    (physicalN : X → ℕ) (τ : ℝ) (base u : X → ℤ)
    (v : AllocatedActiveIntegerAxis U basis L → ℤ) :
    (fun j => ((Sum.elim u v j : ℤ) - forecastJointGridCenter U basis L base j : ℝ) /
      forecastJointGridScale U basis R L physicalN τ j) =
    Sum.elim (fun i => ((u i : ℝ) - base i) / (τ * physicalN i / 8))
      (fun a => (v a : ℝ) / allocatedActiveIntegerGridScale U basis R L a) := by
  funext j
  cases j <;> simp [forecastJointGridScale, forecastJointGridCenter]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

noncomputable def forecastJointGridSamplerLog (d : ℕ) (P E Q PR : ℝ) : ℝ :=
  Q + (P + E + 5) + PR + forecastJointGridMeshLog d P E

noncomputable def forecastJointGridAmbientLog (d : ℕ) (P E Q Pτ : ℝ) : ℝ :=
  Q + (P + E + 5) + Pτ + forecastJointGridMeshLog d P E + 3

noncomputable def forecastJointGridSamplerFloor (d : ℕ) (P E Q PR : ℝ) : ℕ :=
  ⌈Real.exp (forecastJointGridSamplerLog d P E Q PR)⌉₊

theorem forecastJointGridSamplerFloor_lower (d : ℕ) (P E Q PR : ℝ) :
    Real.exp (forecastJointGridSamplerLog d P E Q PR) ≤
      (forecastJointGridSamplerFloor d P E Q PR : ℝ) := Nat.le_ceil _

theorem forecastJointGridSamplerFloor_pos (d : ℕ) (P E Q PR : ℝ) :
    0 < forecastJointGridSamplerFloor d P E Q PR := by
  exact_mod_cast (Real.exp_pos _).trans_le (forecastJointGridSamplerFloor_lower d P E Q PR)

theorem forecastJointGridSamplerFloor_le_exp (d : ℕ) {P E Q PR : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hPR : 0 ≤ PR) :
    (forecastJointGridSamplerFloor d P E Q PR : ℝ) ≤
      Real.exp (forecastJointGridSamplerLog d P E Q PR + 1) := by
  have hlog : 0 ≤ forecastJointGridSamplerLog d P E Q PR := by
    unfold forecastJointGridSamplerLog
    have hmesh := forecastJointGridMeshLog_nonneg d hP hE
    positivity
  calc
    _ ≤ Real.exp (forecastJointGridSamplerLog d P E Q PR) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
    _ = 1 + Real.exp (forecastJointGridSamplerLog d P E Q PR) := add_comm _ _
    _ ≤ _ := one_add_le_exp_succ hlog le_rfl

private theorem forecastGrid_exp_div_le {a B H : ℝ} {N : ℕ}
    (ha : a ≤ Real.exp B) (hN : Real.exp (B + H) ≤ (N : ℝ)) :
    a / N ≤ Real.exp (-H) := by
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  apply (div_le_iff₀ hNpos).mpr
  calc
    a ≤ Real.exp B := ha
    _ = Real.exp (-H) * Real.exp (B + H) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (Real.exp_nonneg _)

namespace VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {X : Type*} [Fintype X]

omit [Fintype X] in
theorem forecastJointGridScale_mesh_of_exp_bounds
    (d : ℕ) {P E Q Pτ PR : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) {τ : ℝ} (hτ : 0 < τ)
    (q L : ℕ) (physicalN : X → ℕ)
    (hq : (q : ℝ) ≤ Real.exp Q) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp PR)
    (hL : Real.exp (forecastJointGridSamplerLog d P E Q PR) ≤ (L : ℝ))
    (hN : ∀ i, Real.exp (forecastJointGridAmbientLog d P E Q Pτ) ≤ (physicalN i : ℝ)) :
    ∀ j, (((q * forecastJointGridCutoff P E : ℕ) : ℝ) /
      forecastJointGridScale U basis R L physicalN τ j) ≤ forecastJointGridMesh d P E := by
  have hLpos : 0 < L := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hL)
  have hNpos (i : X) : 0 < physicalN i :=
    Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hN i))
  have hT := forecastJointGridCutoff_le_exp hP hE
  have hqT : (q : ℝ) * forecastJointGridCutoff P E ≤ Real.exp (Q + (P + E + 5)) := by
    rw [Real.exp_add]
    exact mul_le_mul hq hT (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hactive : (q : ℝ) * forecastJointGridCutoff P E * Real.exp PR / L ≤
      forecastJointGridMesh d P E := by
    apply forecastGrid_exp_div_le (B := Q + (P + E + 5) + PR)
    · rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right hqT (Real.exp_nonneg _)
    · exact hL
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hspatial (i : X) : (q : ℝ) * forecastJointGridCutoff P E * 8 * τ⁻¹ / physicalN i ≤
      forecastJointGridMesh d P E := by
    apply forecastGrid_exp_div_le (B := Q + (P + E + 5) + 3 + Pτ)
    · have hnum := mul_le_mul
        (mul_le_mul hqT h8 (by norm_num) (Real.exp_nonneg _))
        hτinv (inv_nonneg.mpr hτ.le) (by positivity)
      exact hnum.trans_eq (by rw [← Real.exp_add, ← Real.exp_add])
    · convert hN i using 1
      congr 1
      unfold forecastJointGridAmbientLog
      ring
  have hm := forecastJointGridScale_mesh U basis hR hLpos physicalN hNpos hτ
    (Nat.cast_nonneg q) (Nat.cast_nonneg (forecastJointGridCutoff P E)) hRinv hspatial hactive
  intro j
  simpa only [Nat.cast_mul] using hm j

omit [Fintype X] in
theorem forecastJointGridScale_mesh_of_floor
    (d : ℕ) {P E Q Pτ PR : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) {τ : ℝ} (hτ : 0 < τ)
    (q L : ℕ) (physicalN : X → ℕ)
    (hq : (q : ℝ) ≤ Real.exp Q) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp PR)
    (hL : forecastJointGridSamplerFloor d P E Q PR ≤ L)
    (hN : ∀ i, Real.exp (forecastJointGridAmbientLog d P E Q Pτ) ≤ (physicalN i : ℝ)) :
    ∀ j, (((q * forecastJointGridCutoff P E : ℕ) : ℝ) /
      forecastJointGridScale U basis R L physicalN τ j) ≤ forecastJointGridMesh d P E := by
  apply forecastJointGridScale_mesh_of_exp_bounds U basis d hP hE hR hτ q L physicalN
    hq hτinv hRinv _ hN
  exact (forecastJointGridSamplerFloor_lower d P E Q PR).trans (by exact_mod_cast hL)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

private theorem forecastJacobian_product_le_exp {A : Type*} [Fintype A] {P : ℝ} (f : A → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hb : ∀ a, f a ≤ Real.exp P) :
    (∏ a, f a) ≤ Real.exp ((Fintype.card A : ℝ) * P) := by
  calc
    _ ≤ ∏ _a : A, Real.exp P := Finset.prod_le_prod₀ (fun a _ => hf a) (fun a _ => hb a)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]

variable {m : ℕ} {X : Type*} [Fintype X]
variable {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

noncomputable def forecastGeometricJacobian (R : Fin m → ℝ) (L : ℕ)
    (gridVolume τ : ℝ) : ℝ :=
  (coveredJetArrayScale (O := fun _ : Fin m => Unit) U * gridVolume *
    (τ / 8) ^ Fintype.card X * (∏ a : Σ j, I j, R a.1) *
    (∏ a, allocatedActiveIntegerGridScale U basis R L a))⁻¹

variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

 theorem forecastGeometricJacobian_pos {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) {gridVolume τ : ℝ} (hgrid : 0 < gridVolume) (hτ : 0 < τ) :
    0 < forecastGeometricJacobian (X := X) (I := I) U basis R L gridVolume τ := by
  unfold forecastGeometricJacobian
  apply inv_pos.mpr
  exact mul_pos (mul_pos (mul_pos (mul_pos (coveredJetArrayScale_pos U) hgrid)
    (pow_pos (div_pos hτ (by norm_num)) _))
    (Finset.prod_pos (fun a _ => hR a.1)))
    (Finset.prod_pos (fun a _ => allocatedActiveIntegerGridScale_pos U basis hR L a))

 theorem forecastGeometricJacobian_cancel {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) {gridVolume τ : ℝ} (hgrid : 0 < gridVolume) (hτ : 0 < τ) :
    forecastGeometricJacobian (X := X) (I := I) U basis R L gridVolume τ *
      (coveredJetArrayScale (O := fun _ : Fin m => Unit) U * gridVolume *
        (τ / 8) ^ Fintype.card X * (∏ a : Σ j, I j, R a.1) *
        (∏ a, allocatedActiveIntegerGridScale U basis R L a)) = 1 := by
  have hp := forecastGeometricJacobian_pos (X := X) (I := I) U basis hR L hgrid hτ
  unfold forecastGeometricJacobian at hp ⊢
  exact inv_mul_cancel₀ (inv_pos.mp hp).ne'

 theorem forecastGeometricJacobian_le_exp {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) {gridVolume τ P : ℝ} (hgrid : 1 ≤ gridVolume) (hτ : 0 < τ)
    (hτinv : τ⁻¹ ≤ Real.exp P) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hcovol : ∀ j, ZLattice.covolume
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))) ≤ Real.exp P) :
    forecastGeometricJacobian (X := X) (I := I) U basis R L gridVolume τ ≤
      Real.exp ((m : ℝ) * P + (Fintype.card X : ℝ) * (P + 3) +
        (Fintype.card (Σ j, I j) : ℝ) * P +
        (Fintype.card (AllocatedActiveIntegerAxis U basis L) : ℝ) * P) := by
  have hchart : (coveredJetArrayScale (O := fun _ : Fin m => Unit) U)⁻¹ ≤ Real.exp ((m : ℝ) * P) := by
    simpa only [coveredJetArrayScale, Fintype.card_unit, pow_one, ← Finset.prod_inv_distrib,
      inv_inv, Fintype.card_fin] using
      forecastJacobian_product_le_exp (fun j : Fin m => ZLattice.covolume
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))) volume)
        (fun j : Fin m => (ZLattice.covolume_pos
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))) volume).le) hcovol
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by convert Real.add_one_le_exp (1 : ℝ) using 1; norm_num
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hsp : ((τ / 8) ^ Fintype.card X)⁻¹ ≤
      Real.exp ((Fintype.card X : ℝ) * (P + 3)) := by
    rw [← inv_pow]
    have hi : (τ / 8)⁻¹ ≤ Real.exp (P + 3) := by
      calc
        _ = 8 * τ⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ Real.exp 3 * Real.exp P := mul_le_mul h8 hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (div_pos hτ (by norm_num)).le) hi _).trans_eq
      (Real.exp_nat_mul _ _).symm
  have hcontinuous : (∏ a : Σ j, I j, R a.1)⁻¹ ≤
      Real.exp ((Fintype.card (Σ j, I j) : ℝ) * P) := by
    simpa only [← Finset.prod_inv_distrib] using forecastJacobian_product_le_exp (fun a : Σ j, I j => (R a.1)⁻¹)
      (fun a => inv_nonneg.mpr (hR a.1).le) (fun a => hRinv a.1)
  have hactive : (∏ a, allocatedActiveIntegerGridScale U basis R L a)⁻¹ ≤
      Real.exp ((Fintype.card (AllocatedActiveIntegerAxis U basis L) : ℝ) * P) := by
    apply (show _ = ∏ a, (allocatedActiveIntegerGridScale U basis R L a)⁻¹ from by simp).trans_le
    apply forecastJacobian_product_le_exp (fun a : AllocatedActiveIntegerAxis U basis L =>
      (allocatedActiveIntegerGridScale U basis R L a)⁻¹) (fun a => inv_nonneg.mpr (allocatedActiveIntegerGridScale_pos U basis hR L a).le)
    intro a
    have hheight : (1 : ℝ) ≤ basisAxisScale (basis a.val.1) a.val.2 := by
      exact_mod_cast basisAxisScale_pos (basis a.val.1) a.val.2
    have hscale : R a.val.1 ≤ allocatedActiveIntegerGridScale U basis R L a := by
      simpa only [allocatedActiveIntegerGridScale, mul_one] using
        mul_le_mul_of_nonneg_left hheight (hR a.val.1).le
    exact (inv_anti₀ (hR a.val.1) hscale).trans (hRinv a.val.1)
  have hgridinv : gridVolume⁻¹ ≤ (1 : ℝ) := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hgrid
  have hcg := mul_le_mul hchart hgridinv
    (inv_nonneg.mpr (show 0 ≤ gridVolume by linarith)) (Real.exp_pos _).le
  have hcgs := mul_le_mul hcg hsp
    (inv_nonneg.mpr (pow_nonneg (div_pos hτ (by norm_num)).le _)) (by positivity)
  have hcgsc := mul_le_mul hcgs hcontinuous
    (inv_nonneg.mpr (Finset.prod_nonneg (fun a _ => (hR a.1).le))) (by positivity)
  have hfull := mul_le_mul hcgsc hactive
    (inv_nonneg.mpr (Finset.prod_nonneg
      (fun a _ => (allocatedActiveIntegerGridScale_pos U basis hR L a).le))) (by positivity)
  simpa only [forecastGeometricJacobian, mul_inv_rev, mul_one, ← Real.exp_add,
    one_mul, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hfull

theorem forecastGeometricJacobian_uniform_le_exp {R : Fin m → ℝ}
    (hR : ∀ j, 0 < R j) (L : ℕ) {gridVolume τ P : ℝ} (hP : 0 ≤ P)
    (hgrid : 1 ≤ gridVolume) (hτ : 0 < τ)
    (hτinv : τ⁻¹ ≤ Real.exp P) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hcovol : ∀ j, ZLattice.covolume
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))) ≤ Real.exp P) :
    forecastGeometricJacobian (X := X) (I := I) U basis R L gridVolume τ ≤
      Real.exp (((m : ℝ) + Fintype.card X + Fintype.card (Σ j, I j) +
        Fintype.card (Σ j : Fin m, Fin (n j))) * (P + 3)) := by
  apply (forecastGeometricJacobian_le_exp (X := X) (I := I) U basis hR L
    hgrid hτ hτinv hRinv hcovol).trans
  apply Real.exp_le_exp.mpr
  have hcard : (Fintype.card (AllocatedActiveIntegerAxis U basis L) : ℝ) ≤
      Fintype.card (Σ j : Fin m, Fin (n j)) := by
    exact_mod_cast (Fintype.card_subtype_le
      (fun a : Σ j : Fin m, Fin (n j) =>
        L ^ (a.1.val + 1) < basisAxisScale (basis a.1) a.2))
  have hmul := mul_le_mul_of_nonneg_right hcard hP
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ Fintype.card (Σ j, I j) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ Fintype.card (Σ j : Fin m, Fin (n j)) := Nat.cast_nonneg _
  nlinarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
variable {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem forecastJointScale_normalization {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) (physicalN : X → ℕ) (hN : ∀ x, 0 < physicalN x)
    {gridVolume τ : ℝ} (hgrid : 0 < gridVolume) (hτ : 0 < τ) :
    forecastGeometricJacobian (X := X) (I := I) U basis R L gridVolume τ *
      coveredJetArrayScale (O := fun _ : Fin m => Unit) U *
      (∏ a : Σ j, I j, R a.1) * gridVolume *
      (∏ j, forecastJointGridScale U basis R L physicalN τ j) /
      (integerBox physicalN).card = 1 := by
  rw [mul_div_assoc, forecastJointGridScale_prod_div_card U basis R L physicalN τ hN]
  convert forecastGeometricJacobian_cancel (X := X) (I := I) U basis hR L hgrid hτ using 1; ring

theorem forecastJointScale_complex_normalization {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) (physicalN : X → ℕ) (hN : ∀ x, 0 < physicalN x)
    {gridVolume τ : ℝ} (hgrid : 0 < gridVolume) (hτ : 0 < τ) :
    (forecastGeometricJacobian (X := X) (I := I) U basis R L gridVolume τ : ℂ) *
      (coveredJetArrayScale (O := fun _ : Fin m => Unit) U : ℂ) *
      ((∏ a : Σ j, I j, R a.1) : ℂ) * (gridVolume : ℂ) *
      ((∏ j, forecastJointGridScale U basis R L physicalN τ j) : ℂ) /
      ((integerBox physicalN).card : ℂ) = 1 := by
  exact_mod_cast forecastJointScale_normalization U basis hR L physicalN hN hgrid hτ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedMaskedCoefficientSampleAE
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
variable [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedMaskedCoefficientDensity_sample
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q]
    (test : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → ℝ)
    (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hx : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q) :
    allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q test)
      (canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) x r) =
      test (coefficientSamplerChartResidues q x r) *
        allocatedCoefficientDensity B U b hb o hR hσ S (canonicalCoefficientSample U b hb o x) := by
  classical
  choose w hw using fun j e => integerResidueMap_surjective (E j) q (r j e)
  have hr : (fun j e => integerResidueMap (E j) q (w j e)) = r := by
    funext j e
    exact hw j e
  rw [← hr]
  rw [allocatedMaskedCoefficientDensity_local B U b o S q (NeZero.pos q) _ _ _ hx _
    (canonicalCoefficientDeckSample_ambient_integer_chart U bW b hb o q (NeZero.pos q) x w),
    coefficientDeckResidueMask_integer_chart]
  congr 1
  rw [← allocatedCoefficientJointAmbientKernel_density B U b hb o S hR hσ hσ1
    Cinv hCinv hchart hsmall, coefficientAmbientTorus_canonicalSample]
  exact (smallBoxTorusKernel_local _ (allocatedCoefficientJointAmbientKernel_support B U b S o) _ hx).symm

theorem allocatedMaskedCoefficientDensity_sample_event
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop)
    [DecidablePred event]
    (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hx : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q) :
    allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q (fun a => if event a then 1 else 0))
      (canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) x r) =
      allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice U) q
          (canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) x r)) *
        (if event (coefficientSamplerChartResidues q x r) then 1 else 0) := by
  rw [canonicalCoefficientDeckSample_projection]
  rw [allocatedMaskedCoefficientDensity_sample B U bW b hb o S hR hσ hσ1 Cinv hCinv
    hchart hsmall q _ x hx r]
  exact mul_comm _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
variable [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)

include hσ1 Cinv hCinv hchart hsmall in
theorem allocatedMaskedCoefficientDensity_event_of_nonzero
    (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop)
    (y : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (hy : allocatedCoefficientDensity B U b hb o hR hσ S
      (quotientIntegerCover (coefficientIntegerLattice U) q y) ≠ 0) :
    allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q (fun a => if event a then 1 else 0)) y =
      allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice U) q y) *
        (if coefficientDeckChartEvent U bW b hb o q event y then 1 else 0) := by
  obtain ⟨z, hz, _⟩ := canonicalCoefficientDeckSample_recover_nonzero U bW b hb o
    (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (allocatedLayerIntegerPMFs B U b hR hσ S) q (NeZero.pos q) y hy
  have hx : ∀ a, |coefficientSamplerAmbientPoint U b o z.1 a| < 1/2 := by
    intro a
    exact (hz.2 a.1.1).1 a.1.2 a.2
  rw [← hz.1, allocatedMaskedCoefficientDensity_sample_event B U bW b hb o S hR hσ hσ1
    Cinv hCinv hchart hsmall q event z.1 hx z.2,
    coefficientDeckChartEvent_sample_iff U bW b hb o q event z.1 hx z.2]

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV hσ1 Cinv hCinv hchart hsmall in

theorem allocatedMaskedCoefficientDensity_event
    (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop)
    (y : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    allocatedCoefficientDensity B U b hb o hR hσ S
      (quotientIntegerCover (coefficientIntegerLattice U) q y) *
      (if coefficientDeckChartEvent U bW b hb o q event y then 1 else 0) =
    allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q (fun a => if event a then 1 else 0)) y := by
  by_cases hy : allocatedCoefficientDensity B U b hb o hR hσ S
      (quotientIntegerCover (coefficientIntegerLattice U) q y) = 0
  · have hmask : ∀ a, coefficientDeckResidueMask U bW b hb q
        (fun a => if event a then 1 else 0) a ∈ Set.Icc (0 : ℝ) 1 := by
      intro a
      simp only [coefficientDeckResidueMask]
      split_ifs <;> constructor <;> norm_num
    have hd := allocatedMaskedCoefficientDensity_le_density B U b o S C V hC hV hb
      hR hσ hσ1 Cinv hCinv hchart hsmall q _ hmask y
    rw [hy] at hd
    rw [hy, zero_mul]
    exact (le_antisymm hd.2 hd.1).symm
  · exact (allocatedMaskedCoefficientDensity_event_of_nonzero B U bW b hb o S hR hσ
      hσ1 Cinv hCinv hchart hsmall q event y hy).symm

include hC hV hσ1 Cinv hCinv hchart hsmall in

theorem allocatedMaskedCoefficientDensity_affine_event
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop)
    (a : Option (LayerSamplerVariables G I n B) → X → ℝ) :
    allocatedCoefficientDensity B U b hb o hR hσ S (affineSampleCoefficientTorus U p hm a) *
      (if coefficientDeckChartEvent U bW b hb o q event
        (affineCoefficientCoverSample U p hm q a) then 1 else 0) =
    allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q (fun r => if event r then 1 else 0))
      (affineCoefficientCoverSample U p hm q a) := by
  simpa only [affineCoefficientCoverSample_projection U p hm q (NeZero.pos q)] using
    allocatedMaskedCoefficientDensity_event B U bW b hb o S hR hσ hσ1 Cinv hCinv
      hchart hsmall C V hC hV q event (affineCoefficientCoverSample U p hm q a)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
variable [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedMaskedCoefficientDensity_sample_ae
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (q : ℕ) [NeZero q]
    (test : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → ℝ) :
    ∀ᵐ z ∂(allocatedCoefficientSource B U b hR hσ S).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues
        (K := LayerSamplerVariables G I n B) E q)).toMeasure,
      allocatedMaskedCoefficientDensity B U b o S q
          (coefficientDeckResidueMask U bW b hb q test)
          (canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) z.1 z.2) =
        test (coefficientSamplerChartResidues q z.1 z.2) *
          allocatedCoefficientDensity B U b hb o hR hσ S
            (quotientIntegerCover (coefficientIntegerLattice U) q
              (canonicalCoefficientDeckSample U bW b hb o q (NeZero.pos q) z.1 z.2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (allocatedCoefficientSource_ambient_small B U b o hR hσ S hσ1 Cinv hCinv
      hchart hsmall)] with z hz
  rw [canonicalCoefficientDeckSample_projection]
  exact allocatedMaskedCoefficientDensity_sample B U bW b hb o S hR hσ hσ1
    Cinv hCinv hchart hsmall q test z.1 hz z.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedMaskedCoefficientHaarLaw
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def allocatedUniformPMFCanonical (α : Type*) [Finite α] [Nonempty α] : PMF α :=
  @PMF.uniformOnFinite α (Fintype.ofFinite α) inferInstance

theorem allocatedUniformPMF_fintype_transport (α : Type*) [Fintype α] [Nonempty α] :
    PMF.uniformOnFinite α = allocatedUniformPMFCanonical α := by
  unfold allocatedUniformPMFCanonical
  congr 1
  exact Subsingleton.elim _ _

end Erdos3

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped NNReal Classical
attribute [local irreducible] coefficientDeckKernelEquiv canonicalCoefficientDeckSample
  coefficientSamplerAmbientPoint allocatedMaskedCoefficientDensity
  allocatedCoefficientSource allocatedCoefficientDensity

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
variable [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] in
include hC hV in
theorem allocatedMaskedCoefficientDensity_haar_data
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q]
    (test : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → ℝ)
    (htest : ∀ r, test r ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q test)) ∧
    ∀ y, 0 ≤ allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q test) y ∧
      allocatedMaskedCoefficientDensity B U b o S q
        (coefficientDeckResidueMask U bW b hb q test) y ≤
      allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice U) q y) := by
  let mask := coefficientDeckResidueMask U bW b hb q test
  have hm : ∀ r, mask r ∈ Set.Icc (0 : ℝ) 1 := fun r => htest _
  refine ⟨?_, ?_⟩
  · exact (allocatedMaskedCoefficientDensity_continuous B U b o S C V hC hV hR hσ q mask hm).measurable
  · exact allocatedMaskedCoefficientDensity_le_density B U b o S C V hC hV hb hR hσ hσ1
      Cinv hCinv hchart hsmall q mask hm

include hC hV ν in
theorem allocatedMaskedCoefficientDensity_haar_integral
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q]
    (test : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → ℝ)
    (htest : ∀ r, test r ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y, allocatedMaskedCoefficientDensity B U b o S q
      (coefficientDeckResidueMask U bW b hb q test) y ∂μ) =
    ∫ p : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
        CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q,
      test (coefficientSamplerChartResidues q p.1 p.2)
      ∂(allocatedCoefficientSource B U b hR hσ S).prod
        (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).toMeasure := by
  have hdata := allocatedMaskedCoefficientDensity_haar_data B U bW b hb o S C V hC hV
    hR hσ hσ1 Cinv hCinv hchart hsmall q test htest
  have hdm := (allocatedCoefficientDensity_spec B U b hb o hR hσ S hσ1
    Cinv hCinv hchart hsmall μ ν).1
  have hlaw := allocatedCoefficientDeckSample_density_law B U b hR hσ S E hb o bW q μ ν
    hσ1 Cinv hCinv hchart hsmall
  have hae := allocatedMaskedCoefficientDensity_sample_ae B U bW b hb o S hR hσ hσ1
    Cinv hCinv hchart hsmall q test
  have hresult := CoefficientDeckDensityLaw.masked_integral (K := LayerSamplerVariables G I n B)
    U bW b hb o μ (allocatedCoefficientSource B U b hR hσ S)
    (allocatedCoefficientDensity B U b hb o hR hσ S) q hlaw hdm
    (allocatedMaskedCoefficientDensity B U b o S q (coefficientDeckResidueMask U bW b hb q test))
    hdata.1 (fun y => (hdata.2 y).1) (fun y => (hdata.2 y).2)
    (fun p => test (coefficientSamplerChartResidues q p.1 p.2))
    (by simpa only [allocatedUniformPMF_fintype_transport] using hae)
  simpa only [allocatedUniformPMF_fintype_transport] using hresult

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastRawSpatialBoxReorder
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

noncomputable def mixedCoveredJetDeckReference {m : ℕ} (O E : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (E j)] (N : ℕ) [NeZero N] :
    Measure (∀ j, O j → E j → ZMod N) :=
  (PMF.uniformOnFinite (∀ j, O j → E j → ZMod N)).toMeasure

theorem mixedCoveredJetRawReference_prod {m : ℕ} {I O E : Fin m → Type*}
    [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (E j)]
    {n : Fin m → ℕ} (N : ℕ) [NeZero N] :
    mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) N =
      (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod
        (mixedCoveredJetDeckReference O E N) := rfl

variable {m : ℕ} (I E : Fin m → Type*) [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable (n : Fin m → ℕ) (N : ℕ) [NeZero N]

abbrev ForecastSingleDeckResidues (E : Fin m → Type*) (N : ℕ) :=
  ∀ j, Unit → E j → ZMod N

local notation "single" => (fun _ : Fin m => Unit)
local notation "RealAxis" => (Σ j, I j)
local notation "IntAxis" => (Σ j, Fin (n j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := E) (n := n) N

theorem forecastSingleMixedRawReference_eq :
    raw = (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) Unit)).prod (mixedCoveredJetDeckReference single E N) := by
  exact mixedCoveredJetRawReference_prod (I := I) (O := single) (E := E) (n := n) N

noncomputable def forecastSingleMixedRawEquiv :
    MixedCoveredJetSource I single E n N ≃ᵐ
      (((RealAxis → ℝ) × (IntAxis → ℤ)) × (∀ j, Unit → E j → ZMod N)) where
  toFun z := ((fun a => (z.1 a.1).1 a.2 (), fun a => (z.1 a.1).2 a.2 ()), z.2)
  invFun p := (fun j => (fun i _ => p.1.1 ⟨j, i⟩, fun i _ => p.1.2 ⟨j, i⟩), p.2)
  left_inv z := by
    apply Prod.ext
    · funext j
      apply Prod.ext <;> funext i t <;> cases t <;> rfl
    · rfl
  right_inv p := rfl
  measurable_toFun := by
    change Measurable (fun z : MixedCoveredJetSource I single E n N =>
      ((fun a : RealAxis => (z.1 a.1).1 a.2 (),
        fun a : IntAxis => (z.1 a.1).2 a.2 ()), z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ((RealAxis → ℝ) × (IntAxis → ℤ)) × (∀ j, Unit → E j → ZMod N) =>
      (fun j => (fun i (_ : Unit) => p.1.1 ⟨j, i⟩,
        fun i (_ : Unit) => p.1.2 ⟨j, i⟩), p.2))
    fun_prop

omit [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [NeZero N] in
theorem forecastSingleMixedRawEquiv_coe :
    (forecastSingleMixedRawEquiv I E n N : MixedCoveredJetSource I single E n N →
      (((RealAxis → ℝ) × (IntAxis → ℤ)) × (∀ j, Unit → E j → ZMod N))) =
    Prod.map (fun z : ∀ j, (I j → Unit → ℝ) × (Fin (n j) → Unit → ℤ) =>
      (fun a : RealAxis => (z a.1).1 a.2 (), fun a : IntAxis => (z a.1).2 a.2 ())) id := rfl

noncomputable def forecastSingleMixedRawPoint (v : RealAxis → ℝ) (k : IntAxis → ℤ)
    (deck : (∀ j, Unit → E j → ZMod N)) : MixedCoveredJetSource I single E n N :=
  (fun j => (fun i _ => v ⟨j, i⟩, fun i _ => k ⟨j, i⟩), deck)

omit [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [NeZero N] in
theorem forecastSingleMixedRawEquiv_symm_apply
    (p : ((RealAxis → ℝ) × (IntAxis → ℤ)) × (∀ j, Unit → E j → ZMod N)) :
    (forecastSingleMixedRawEquiv I E n N).symm p =
      forecastSingleMixedRawPoint I E n N p.1.1 p.1.2 p.2 := rfl

omit [∀ j, Fintype (E j)] [NeZero N] in
private theorem forecastSingleRawLayer_preserving (j : Fin m) : MeasurePreserving
    ((mixedArrayRegroup (I j) (Fin (n j)) Unit).trans
      (MeasurableEquiv.funUnique Unit ((I j → ℝ) × (Fin (n j) → ℤ))))
    (mixedArrayReference (I j) (Fin (n j)) Unit)
    ((volume : Measure (I j → ℝ)).prod (Measure.count : Measure (Fin (n j) → ℤ))) :=
  (measurePreserving_funUnique _ Unit).comp
    (mixedArrayRegroup_volume_count (I j) (Fin (n j)) Unit)

omit [∀ j, Fintype (E j)] [NeZero N] in
private theorem forecastSingleRawReal_flatten : MeasurePreserving
    (MeasurableEquiv.piCurry (fun j (_ : I j) => ℝ)).symm
    (Measure.pi (fun j => (volume : Measure (I j → ℝ))))
    (volume : Measure (RealAxis → ℝ)) := by
  refine ⟨(MeasurableEquiv.piCurry (fun j (_ : I j) => ℝ)).symm.measurable, ?_⟩
  exact sigmaFiniteProductMeasure_flatten (fun _ : RealAxis => (volume : Measure ℝ))

omit [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [NeZero N] in
private theorem forecastSingleRawInteger_flatten : MeasurePreserving
    (MeasurableEquiv.piCurry (fun j (_ : Fin (n j)) => ℤ)).symm
    (Measure.pi (fun j => (Measure.count : Measure (Fin (n j) → ℤ))))
    (Measure.count : Measure (IntAxis → ℤ)) := by
  refine ⟨(MeasurableEquiv.piCurry (fun j (_ : Fin (n j)) => ℤ)).symm.measurable, ?_⟩
  change Measure.map (fun (x : ∀ j, Fin (n j) → ℤ) (a : IntAxis) => x a.1 a.2) _ = _
  have h := sigmaFiniteProductMeasure_flatten (fun _ : IntAxis => (Measure.count : Measure ℤ))
  simpa only [pi_count_measure] using h

omit [∀ j, Fintype (E j)] [NeZero N] in
private theorem forecastSingleRawArray_preserving :
    MeasurePreserving
      (fun z : ∀ j, (I j → Unit → ℝ) × (Fin (n j) → Unit → ℤ) =>
        (fun a : RealAxis => (z a.1).1 a.2 (), fun a : IntAxis => (z a.1).2 a.2 ()))
      (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) Unit))
      ((volume : Measure (RealAxis → ℝ)).prod (Measure.count : Measure (IntAxis → ℤ))) := by
  have hlayers := measurePreserving_pi
    (fun j => mixedArrayReference (I j) (Fin (n j)) Unit)
    (fun j => (volume : Measure (I j → ℝ)).prod (Measure.count : Measure (Fin (n j) → ℤ)))
    (forecastSingleRawLayer_preserving I n)
  have hreal := forecastSingleRawReal_flatten I
  have hint := forecastSingleRawInteger_flatten n
  have h := (((hreal.prod hint).comp
    (dependentPiProd_measurePreserving
      (fun j => (volume : Measure (I j → ℝ)))
      (fun j => (Measure.count : Measure (Fin (n j) → ℤ))))).comp hlayers)
  convert h using 1
  rfl

theorem forecastSingleMixedRawEquiv_measurePreserving :
    MeasurePreserving (forecastSingleMixedRawEquiv I E n N) raw
      (((volume : Measure (RealAxis → ℝ)).prod
        (Measure.count : Measure (IntAxis → ℤ))).prod (mixedCoveredJetDeckReference single E N)) := by
  rw [forecastSingleMixedRawEquiv_coe, forecastSingleMixedRawReference_eq]
  have hid : MeasurePreserving (id : (∀ j, Unit → E j → ZMod N) → (∀ j, Unit → E j → ZMod N)) (mixedCoveredJetDeckReference single E N) (mixedCoveredJetDeckReference single E N) := MeasurePreserving.id _
  have hp := (forecastSingleRawArray_preserving I n).prod hid
  exact hp

theorem forecastSingleMixedRaw_integral (f : MixedCoveredJetSource I single E n N → ℂ) :
    (∫ z, f z ∂raw) =
      ∫ p : ((RealAxis → ℝ) × (IntAxis → ℤ)) × (∀ j, Unit → E j → ZMod N),
        f (forecastSingleMixedRawPoint I E n N p.1.1 p.1.2 p.2)
        ∂((volume : Measure (RealAxis → ℝ)).prod Measure.count).prod (mixedCoveredJetDeckReference single E N) := by
  have h := ((forecastSingleMixedRawEquiv_measurePreserving I E n N).symm
    (forecastSingleMixedRawEquiv I E n N)).integral_comp
      (forecastSingleMixedRawEquiv I E n N).symm.measurableEmbedding f
  simpa only [forecastSingleMixedRawEquiv_symm_apply] using h.symm

theorem forecastSingleMixedRaw_integrable_iff
    (f : MixedCoveredJetSource I single E n N → ℂ) :
    Integrable (fun p : ((RealAxis → ℝ) × (IntAxis → ℤ)) × (∀ j, Unit → E j → ZMod N) =>
      f (forecastSingleMixedRawPoint I E n N p.1.1 p.1.2 p.2))
      (((volume : Measure (RealAxis → ℝ)).prod Measure.count).prod (mixedCoveredJetDeckReference single E N)) ↔
        Integrable f raw := by
  have h := ((forecastSingleMixedRawEquiv_measurePreserving I E n N).symm
    (forecastSingleMixedRawEquiv I E n N)).integrable_comp_emb
      (forecastSingleMixedRawEquiv I E n N).symm.measurableEmbedding (g := f)
  simpa only [forecastSingleMixedRawEquiv_symm_apply, Function.comp_def] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

noncomputable local instance : DecidableEq Unit := Classical.decEq Unit

private theorem uniform_complex_integral {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℂ) :
    (∫ a, f a ∂(PMF.uniformOnFinite α).toMeasure) = 𝔼 a, f a := by
  rw [PMF.integral_eq_sum, Fintype.expect_eq_sum_div_card]
  simp only [PMF.uniformOnFinite_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

variable {m : ℕ} (E : Fin m → Type*) (N : ℕ)

def forecastSingleDeckEquiv :
    ForecastSingleDeckResidues E N ≃ ((Σ j, E j) → ZMod N) where
  toFun deck a := deck a.1 () a.2
  invFun r j _ e := r ⟨j, e⟩
  left_inv deck := by funext j u e; cases u; rfl
  right_inv r := rfl

theorem forecastSingleDeckAverage [∀ j, Fintype (E j)] [NeZero N]
    (f : ForecastSingleDeckResidues E N → ℂ) :
    (∫ deck, f deck ∂mixedCoveredJetDeckReference (fun _ : Fin m => Unit) E N) =
      𝔼 r : (Σ j, E j) → ZMod N, f (fun j _ e => r ⟨j, e⟩) := by
  rw [mixedCoveredJetDeckReference, uniform_complex_integral]
  exact Fintype.expect_equiv (forecastSingleDeckEquiv E N) f
    (fun r => f (fun j _ e => r ⟨j, e⟩)) (fun deck => by congr 1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} (I E : Fin m → Type*) [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (N : ℕ) [NeZero N]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ) (R : Fin m → ℝ) (hR : ∀ j, 0 < R j)

local notation "single" => (fun _ : Fin m => Unit)
local notation "RealAxis" => (Σ j, I j)
local notation "IntAxis" => (Σ j, Fin (n j))
local notation "Deck" => ForecastSingleDeckResidues E N
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := E) (n := n) N
local notation "deckLaw" => mixedCoveredJetDeckReference single E N
local notation "short" => AllocatedShortIntegerAxis U basis L
local notation "active" => AllocatedActiveIntegerAxis U basis L

include hR in
theorem forecastSingleMixedRaw_normalized_split_integral
    (f : MixedCoveredJetSource I single E n N → ℂ) (hf : Integrable f raw) :
    (∫ z, f z ∂raw) = ((∏ a : RealAxis, R a.1 : ℝ) : ℂ) *
      ∫ v : RealAxis → ℝ,
        ∫ k : (short → ℤ) × (active → ℤ),
          ∫ deck : Deck,
            f (forecastSingleMixedRawPoint I E n N
              (fun a => R a.1 * v a) (forecastIntegerAxisMerge U basis L k.1 k.2) deck)
            ∂deckLaw ∂Measure.count.prod Measure.count := by
  have hi := (forecastSingleMixedRaw_integrable_iff I E n N f).mpr hf
  rw [forecastSingleMixedRaw_integral I E n N f, integral_prod _ hi,
    integral_prod _ hi.integral_prod_left]
  rw [complex_integral_eq_positive_diagonal (fun a : RealAxis => R a.1)
    (fun a => hR a.1)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v =>
    forecastIntegerAxisSplit_integral U basis L
      (fun k : IntAxis → ℤ => ∫ deck : Deck,
        f (forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a) k deck) ∂deckLaw))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

private theorem productGridReorder_preserving
    {V S A D : Type*} [MeasurableSpace V] [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace D]
    (μV : Measure V) (μS : Measure S) (μA : Measure A) (μD : Measure D)
    [SFinite μV] [SFinite μS] [SFinite μA] [SFinite μD] :
    MeasurePreserving (fun p : (V × (S × A)) × D => ((p.1.2.1, p.2), (p.1.1, p.1.2.2)))
      ((μV.prod (μS.prod μA)).prod μD) ((μS.prod μD).prod (μV.prod μA)) := by
  have h₁ := (measurePreserving_prodAssoc μV μS μA).symm MeasurableEquiv.prodAssoc
  have h₂ := (Measure.measurePreserving_swap (μ := μV) (ν := μS)).prod (MeasurePreserving.id μA)
  have h₃ := measurePreserving_prodAssoc μS μV μA
  have hleft := (h₃.comp (h₂.comp h₁)).prod (MeasurePreserving.id μD)
  have h₄ := measurePreserving_prodAssoc μS (μV.prod μA) μD
  have h₅ := (MeasurePreserving.id μS).prod
    (Measure.measurePreserving_swap (μ := μV.prod μA) (ν := μD))
  have h₆ := (measurePreserving_prodAssoc μS μD (μV.prod μA)).symm MeasurableEquiv.prodAssoc
  convert h₆.comp (h₅.comp (h₄.comp hleft)) using 1
  rfl

variable {m : ℕ} (I E : Fin m → Type*) [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (N : ℕ) [NeZero N]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

local notation "single" => (fun _ : Fin m => Unit)
local notation "RealAxis" => (Σ j, I j)
local notation "IntAxis" => (Σ j, Fin (n j))
local notation "Deck" => ForecastSingleDeckResidues E N
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := E) (n := n) N
local notation "deckLaw" => mixedCoveredJetDeckReference single E N
local notation "short" => AllocatedShortIntegerAxis U basis L
local notation "active" => AllocatedActiveIntegerAxis U basis L
local notation "gridMeasure" => Measure.prod
  (Measure.prod (Measure.count : Measure (short → ℤ)) deckLaw)
  (Measure.prod (volume : Measure (RealAxis → ℝ)) (Measure.count : Measure (active → ℤ)))

noncomputable def forecastRawGridEquiv : MixedCoveredJetSource I single E n N ≃ᵐ
    (((short → ℤ) × Deck) × ((RealAxis → ℝ) × (active → ℤ))) where
  toFun z := (((fun a => (z.1 a.val.1).2 a.val.2 ()), z.2),
    ((fun a => (z.1 a.1).1 a.2 ()), fun a => (z.1 a.val.1).2 a.val.2 ()))
  invFun p := forecastSingleMixedRawPoint I E n N p.2.1
    (forecastIntegerAxisMerge U basis L p.1.1 p.2.2) p.1.2
  left_inv z := by
    apply Prod.ext
    · funext j
      apply Prod.ext
      · funext i t
        cases t
        rfl
      · funext i t
        cases t
        simp only [forecastSingleMixedRawPoint, forecastIntegerAxisMerge]
        split <;> rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext a
        exact forecastIntegerAxisMerge_short U basis L p.1.1 p.2.2 a
      · rfl
    · apply Prod.ext
      · rfl
      · funext a
        exact forecastIntegerAxisMerge_active U basis L p.1.1 p.2.2 a
  measurable_toFun := by
    change Measurable (fun z : MixedCoveredJetSource I single E n N =>
      (((fun a : short => (z.1 a.val.1).2 a.val.2 ()), z.2),
        ((fun a : RealAxis => (z.1 a.1).1 a.2 ()),
          fun a : active => (z.1 a.val.1).2 a.val.2 ())))
    fun_prop
  measurable_invFun := by
    unfold forecastSingleMixedRawPoint
    have hm := (forecastIntegerAxisSplit U basis L).symm.measurable
    change Measurable (fun p : ((short → ℤ) × Deck) × ((RealAxis → ℝ) × (active → ℤ)) => (fun j =>
      (fun i (_ : Unit) => p.2.1 ⟨j, i⟩,
        fun i (_ : Unit) => (forecastIntegerAxisSplit U basis L).symm (p.1.1, p.2.2) ⟨j, i⟩), p.1.2))
    fun_prop

theorem forecastRawGridEquiv_measurePreserving :
    MeasurePreserving (forecastRawGridEquiv I E N U basis L) raw gridMeasure := by
  let : IsProbabilityMeasure deckLaw := by unfold mixedCoveredJetDeckReference; infer_instance
  have hs := ((MeasurePreserving.id (volume : Measure (RealAxis → ℝ))).prod
    (forecastIntegerAxisSplit_measurePreserving U basis L)).prod (MeasurePreserving.id deckLaw)
  have hr := productGridReorder_preserving (volume : Measure (RealAxis → ℝ))
    (Measure.count : Measure (short → ℤ)) (Measure.count : Measure (active → ℤ)) deckLaw
  convert hr.comp (hs.comp (forecastSingleMixedRawEquiv_measurePreserving I E n N)) using 1
  rfl

theorem forecastRawGrid_integrable_iff
    (f : MixedCoveredJetSource I single E n N → ℂ) :
    Integrable (fun p : ((short → ℤ) × Deck) × ((RealAxis → ℝ) × (active → ℤ)) =>
      f (forecastSingleMixedRawPoint I E n N p.2.1
        (forecastIntegerAxisMerge U basis L p.1.1 p.2.2) p.1.2)) gridMeasure ↔
      Integrable f raw :=
  ((forecastRawGridEquiv_measurePreserving I E N U basis L).symm
    (forecastRawGridEquiv I E N U basis L)).integrable_comp_emb
      (forecastRawGridEquiv I E N U basis L).symm.measurableEmbedding

theorem forecastRawGrid_integral
    (f : MixedCoveredJetSource I single E n N → ℂ) (hf : Integrable f raw) :
    (∫ z, f z ∂raw) =
      ∫ ks : short → ℤ, ∫ deck : Deck, ∫ v : RealAxis → ℝ, ∫ ka : active → ℤ,
        f (forecastSingleMixedRawPoint I E n N v
          (forecastIntegerAxisMerge U basis L ks ka) deck)
          ∂Measure.count ∂volume ∂deckLaw ∂Measure.count := by
  let : IsProbabilityMeasure deckLaw := by unfold mixedCoveredJetDeckReference; infer_instance
  have hi := (forecastRawGrid_integrable_iff I E N U basis L f).mpr hf
  have he := ((forecastRawGridEquiv_measurePreserving I E N U basis L).symm
    (forecastRawGridEquiv I E N U basis L)).integral_comp
      (forecastRawGridEquiv I E N U basis L).symm.measurableEmbedding f
  change (∫ p, f (forecastSingleMixedRawPoint I E n N p.2.1
    (forecastIntegerAxisMerge U basis L p.1.1 p.2.2) p.1.2) ∂gridMeasure) = _ at he
  rw [← he, integral_prod _ hi, integral_prod _ hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hi.prod_right_ae] with ks hks
  apply integral_congr_ae
  filter_upwards [hks] with deck hdeck
  exact integral_prod _ hdeck

theorem forecastRawGrid_rows_integrable_ae
    (f : MixedCoveredJetSource I single E n N → ℂ) (hf : Integrable f raw) :
    ∀ᵐ ks : short → ℤ ∂Measure.count, ∀ᵐ deck : Deck ∂deckLaw,
      Integrable (fun p : (RealAxis → ℝ) × (active → ℤ) =>
        f (forecastSingleMixedRawPoint I E n N p.1
          (forecastIntegerAxisMerge U basis L ks p.2) deck))
        ((volume : Measure (RealAxis → ℝ)).prod Measure.count) := by
  let : IsProbabilityMeasure deckLaw := by unfold mixedCoveredJetDeckReference; infer_instance
  exact Measure.ae_ae_of_ae_prod
    ((forecastRawGrid_integrable_iff I E N U basis L f).mpr hf).prod_right_ae

theorem forecastRawGrid_normalized_integral
    (R : Fin m → ℝ) (hR : ∀ j, 0 < R j)
    (f : MixedCoveredJetSource I single E n N → ℂ) (hf : Integrable f raw) :
    (∫ z, f z ∂raw) = ((∏ a : RealAxis, R a.1 : ℝ) : ℂ) *
      ∫ ks : short → ℤ, ∫ deck : Deck, ∫ v : RealAxis → ℝ, ∫ ka : active → ℤ,
        f (forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
          (forecastIntegerAxisMerge U basis L ks ka) deck)
          ∂Measure.count ∂volume ∂deckLaw ∂Measure.count := by
  rw [forecastRawGrid_integral I E N U basis L f hf]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun ks => ?_)
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun deck => ?_)
  dsimp only
  exact complex_integral_eq_positive_diagonal (fun a : RealAxis => R a.1)
    (fun a => hR a.1) _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

private theorem productLeftComm_preserving
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : A × (B × C) => (p.2.1, (p.1, p.2.2)))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) := by
  have h₁ := (measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc
  have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ρ)
  convert (measurePreserving_prodAssoc ν μ ρ).comp (h₂.comp h₁) using 1
  rfl

private theorem spatialGridReorder_preserving
    {K S D V A : Type*} [MeasurableSpace K] [MeasurableSpace S] [MeasurableSpace D]
    [MeasurableSpace V] [MeasurableSpace A]
    (μK : Measure K) (μS : Measure S) (μD : Measure D) (μV : Measure V) (μA : Measure A)
    [SFinite μK] [SFinite μS] [SFinite μD] [SFinite μV] [SFinite μA] :
    MeasurePreserving (fun p : K × ((S × D) × (V × A)) =>
      (p.2.1.2, (p.2.2.1, (p.2.1.1, (p.1, p.2.2.2)))))
      (μK.prod ((μS.prod μD).prod (μV.prod μA)))
      (μD.prod (μV.prod (μS.prod (μK.prod μA)))) := by
  have h₁ := (MeasurePreserving.id μK).prod (measurePreserving_prodAssoc μS μD (μV.prod μA))
  have h₂ := productLeftComm_preserving μK μS (μD.prod (μV.prod μA))
  have h₃ := (MeasurePreserving.id μS).prod (productLeftComm_preserving μK μD (μV.prod μA))
  have h₄ := (MeasurePreserving.id μS).prod
    ((MeasurePreserving.id μD).prod (productLeftComm_preserving μK μV μA))
  have h₅ := productLeftComm_preserving μS μD (μV.prod (μK.prod μA))
  have h₆ := (MeasurePreserving.id μD).prod (productLeftComm_preserving μS μV (μK.prod μA))
  convert h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))) using 1
  rfl

private theorem integerSumCoordinates_preserving {X A : Type*} [Finite X] [Finite A] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : X ⊕ A => ℤ))
      Measure.count (Measure.count.prod Measure.count) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : X ⊕ A => ℤ)
  refine ⟨e.measurable, ?_⟩
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply e.measurable (measurableSet_singleton z)]
  have he : e ⁻¹' {z} = {e.symm z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact e.toEquiv.eq_symm_apply.symm
  rw [he, Measure.count_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, one_mul]

variable {m : ℕ} (I E : Fin m → Type*) [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (N : ℕ) [NeZero N]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ) (X : Type*) [Fintype X]

local notation "single" => (fun _ : Fin m => Unit)
local notation "RealAxis" => (Σ j, I j)
local notation "Deck" => ForecastSingleDeckResidues E N
local notation "RawSource" => MixedCoveredJetSource I single E n N
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := E) (n := n) N
local notation "deckLaw" => mixedCoveredJetDeckReference single E N
local notation "short" => AllocatedShortIntegerAxis U basis L
local notation "active" => AllocatedActiveIntegerAxis U basis L
local notation "Target" => Deck × ((RealAxis → ℝ) × ((short → ℤ) × ((X ⊕ active) → ℤ)))
local notation "targetLaw" => Measure.prod deckLaw (Measure.prod (volume : Measure (RealAxis → ℝ))
  (Measure.prod (Measure.count : Measure (short → ℤ)) (Measure.count : Measure ((X ⊕ active) → ℤ))))

noncomputable def forecastRawSpatialEquiv : ((X → ℤ) × RawSource) ≃ᵐ Target where
  toFun p := (p.2.2, ((fun a => (p.2.1 a.1).1 a.2 ()),
    ((fun a => (p.2.1 a.val.1).2 a.val.2 ()),
      Sum.elim p.1 (fun a => (p.2.1 a.val.1).2 a.val.2 ()))))
  invFun p := ((fun x => p.2.2.2 (Sum.inl x)),
    forecastSingleMixedRawPoint I E n N p.2.1
      (forecastIntegerAxisMerge U basis L p.2.2.1 (fun a => p.2.2.2 (Sum.inr a))) p.1)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext j
        apply Prod.ext
        · funext i t
          cases t
          rfl
        · funext i t
          cases t
          simp only [forecastSingleMixedRawPoint, forecastIntegerAxisMerge]
          split <;> rfl
      · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext a
          exact forecastIntegerAxisMerge_short U basis L p.2.2.1
            (fun a => p.2.2.2 (Sum.inr a)) a
        · funext a
          cases a with
          | inl x => rfl
          | inr a =>
            exact forecastIntegerAxisMerge_active U basis L p.2.2.1
              (fun a => p.2.2.2 (Sum.inr a)) a
  measurable_toFun := by
    change Measurable (fun p : (X → ℤ) × RawSource =>
      (p.2.2, ((fun a : RealAxis => (p.2.1 a.1).1 a.2 ()),
        ((fun a : short => (p.2.1 a.val.1).2 a.val.2 ()),
          Sum.elim p.1 (fun a : active => (p.2.1 a.val.1).2 a.val.2 ())))))
    apply Measurable.prodMk measurable_snd.snd
    apply Measurable.prodMk
    · fun_prop
    apply Measurable.prodMk
    · fun_prop
    apply Measurable.of_eval
    intro a
    cases a <;> fun_prop
  measurable_invFun := by
    have hm := (forecastIntegerAxisSplit U basis L).symm.measurable
    change Measurable (fun p : Target => ((fun x => p.2.2.2 (Sum.inl x)),
      (fun j => (fun i (_ : Unit) => p.2.1 ⟨j,i⟩,
        fun i (_ : Unit) => (forecastIntegerAxisSplit U basis L).symm
          (p.2.2.1, fun a => p.2.2.2 (Sum.inr a)) ⟨j,i⟩), p.1)))
    fun_prop

theorem forecastRawSpatialEquiv_measurePreserving :
    MeasurePreserving (forecastRawSpatialEquiv I E N U basis L X)
      ((Measure.count : Measure (X → ℤ)).prod raw) targetLaw := by
  let : IsProbabilityMeasure deckLaw := by unfold mixedCoveredJetDeckReference; infer_instance
  let : SigmaFinite raw := by rw [forecastSingleMixedRawReference_eq I E n N]; infer_instance
  have h₁ := (MeasurePreserving.id (Measure.count : Measure (X → ℤ))).prod
    (forecastRawGridEquiv_measurePreserving I E N U basis L)
  have h₂ := spatialGridReorder_preserving (Measure.count : Measure (X → ℤ))
    (Measure.count : Measure (short → ℤ)) deckLaw (volume : Measure (RealAxis → ℝ))
    (Measure.count : Measure (active → ℤ))
  have hjoin := (integerSumCoordinates_preserving (X := X) (A := active)).symm
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : X ⊕ active => ℤ))
  have h₃ := (MeasurePreserving.id deckLaw).prod
    ((MeasurePreserving.id (volume : Measure (RealAxis → ℝ))).prod
      ((MeasurePreserving.id (Measure.count : Measure (short → ℤ))).prod hjoin))
  convert h₃.comp (h₂.comp h₁) using 1
  rfl

theorem forecastRawSpatial_integral
    (F : (X → ℤ) → RawSource → ℂ)
    (hF : Integrable (fun p : (X → ℤ) × RawSource => F p.1 p.2)
      ((Measure.count : Measure (X → ℤ)).prod raw)) :
    (∫ p : (X → ℤ) × RawSource, F p.1 p.2
      ∂(Measure.count : Measure (X → ℤ)).prod raw) =
      ∫ deck : Deck, ∫ v : RealAxis → ℝ,
        ∑' ks : short → ℤ, ∑' k : (X ⊕ active) → ℤ,
          F (fun x => k (Sum.inl x)) (forecastSingleMixedRawPoint I E n N v
            (forecastIntegerAxisMerge U basis L ks (fun a => k (Sum.inr a))) deck)
        ∂volume ∂deckLaw := by
  let : IsProbabilityMeasure deckLaw := by unfold mixedCoveredJetDeckReference; infer_instance
  let e := forecastRawSpatialEquiv I E N U basis L X
  have hp := (forecastRawSpatialEquiv_measurePreserving I E N U basis L X).symm e
  have hi := (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have he := hp.integral_comp e.symm.measurableEmbedding (fun p => F p.1 p.2)
  change (∫ p : Target, F (fun x => p.2.2.2 (Sum.inl x))
    (forecastSingleMixedRawPoint I E n N p.2.1
      (forecastIntegerAxisMerge U basis L p.2.2.1 (fun a => p.2.2.2 (Sum.inr a))) p.1)
      ∂targetLaw) = _ at he
  change Integrable (fun p : Target => F (fun x => p.2.2.2 (Sum.inl x))
    (forecastSingleMixedRawPoint I E n N p.2.1
      (forecastIntegerAxisMerge U basis L p.2.2.1 (fun a => p.2.2.2 (Sum.inr a))) p.1))
      targetLaw at hi
  rw [← he, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with deck hd
  rw [integral_prod _ hd]
  apply integral_congr_ae
  filter_upwards [hd.prod_right_ae] with v hv
  rw [integral_prod _ hv, integral_countable hv.integral_prod_left]
  simp only [count_real_singleton, one_smul]
  apply tsum_congr
  intro ks
  have hrow := Measure.ae_count_iff.mp hv.prod_right_ae ks
  simpa only [count_real_singleton, one_smul] using integral_countable hrow

theorem forecastRawSpatialBox_normalized_integral
    (R : Fin m → ℝ) (hR : ∀ j, 0 < R j)
    (F : (X → ℤ) → RawSource → ℂ) (s : Finset (X → ℤ))
    (hf : ∀ u ∈ s, Integrable (F u) raw)
    (hzero : ∀ u ∉ s, ∀ z, F u z = 0) :
    (∑ u ∈ s, ∫ z, F u z ∂raw) = ((∏ a : RealAxis, R a.1 : ℝ) : ℂ) *
      ∫ deck : Deck, ∫ v : RealAxis → ℝ,
        ∑' ks : short → ℤ, ∑' k : (X ⊕ active) → ℤ,
          F (fun x => k (Sum.inl x))
            (forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
              (forecastIntegerAxisMerge U basis L ks (fun a => k (Sum.inr a))) deck)
        ∂volume ∂deckLaw := by
  let : IsProbabilityMeasure deckLaw := by unfold mixedCoveredJetDeckReference; infer_instance
  let : SigmaFinite raw := by rw [forecastSingleMixedRawReference_eq I E n N]; infer_instance
  have hF := forecastFiniteSpatialFamily_integrable raw F s hf hzero
  rw [forecastFiniteSpatialFamily_sum_integral raw F s hf hzero,
    forecastRawSpatial_integral I E N U basis L X F hF]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun deck => ?_)
  dsimp only
  exact complex_integral_eq_positive_diagonal (fun a : RealAxis => R a.1)
    (fun a => hR a.1) _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSpatialWitnessComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in

theorem exists_allocated_spatial_chart_event_comparison
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q] (hq : 0 < q)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hqPs : (q : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * q : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (event : ((Option (LayerSamplerVariables G I n B) × X) → ZMod q) →
      CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      |(∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
          (if coefficientDeckChartEvent U bW b hb o q (event (fun v => (z v : ZMod q))) (sample z) then 1 else 0)) -
        ∑' z, (selectedResidueSmoothPMF stride cells width hwidth hZ z).toReal *
          ∫ y, allocatedMaskedCoefficientDensity B U b o S q
            (coefficientDeckResidueMask U bW b hb q
              (fun a => if event (fun v => (z v : ZMod q)) a then 1 else 0)) y ∂μ| ≤
        12 * (2 * δ + ε) := by
  dsimp only
  let mask := fun r => coefficientDeckResidueMask U bW b hb q
    (fun a => if event r a then (1 : ℝ) else 0)
  have hmask : ∀ r z, mask r z ∈ Set.Icc (0 : ℝ) 1 := by
    intro r z
    simp only [mask, coefficientDeckResidueMask]
    split_ifs <;> constructor <;> norm_num
  obtain ⟨hD0, hZ, hDpos, hmass, hlower, hupper, he⟩ :=
    exists_allocated_spatial_residue_masked_comparison B U b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall q hq hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hqP hδ hδP μ ν poly hp hm hPs hX hframe hqPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells mask hmask width hwidth hwide
      hfreqPs hmassPs hsmallError
  let D := allocatedCoefficientDensity B U b hb o hR hσ S
  let Dc := fun x => D (quotientIntegerCover (coefficientIntegerLattice U) q x)
  let A := fun r => allocatedMaskedCoefficientDensity B U b o S q (mask r)
  let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
    affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))
  let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
    D (affineSampleCoefficientTorus U poly hm (fun k x => (z (k,x) : ℝ)))
  let ev := fun z => coefficientDeckChartEvent U bW b hb o q
    (event (fun v => (z v : ZMod q))) (sample z)
  have hdom (r) := allocatedMaskedCoefficientDensity_le_density B U b o S C V hC hV hb
    hR hσ hσ1 Cinv hCinv hchart hsmall q (mask r) (hmask r)
  have hmean := selectedResidueDensityPMF_mean_congr_density stride cells width hwidth hZ
    Dphysical hD0 hDpos (fun z => if ev z then (1 : ℂ) else 0)
    (fun z => dominatedDensityRatio Dc (A (fun v => (z v : ZMod q))) (sample z)) (by
      intro z
      have hd : Dc (sample z) = Dphysical z :=
        coefficientCover_density_sample U poly hm q hq D _
      rw [← hd, dominatedDensityRatio_mul Dc (A _) (fun x => (hdom _ x).1) (fun x => (hdom _ x).2)]
      have hid := allocatedMaskedCoefficientDensity_event B U bW b hb o S hR hσ hσ1
        Cinv hCinv hchart hsmall C V hC hV q (event (fun v => (z v : ZMod q))) (sample z)
      simpa only [Complex.ofReal_mul, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
        using congrArg Complex.ofReal hid)
  change ‖(∑' z, ((selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal : ℂ) *
    dominatedDensityRatio Dc (A (fun v => (z v : ZMod q))) (sample z)) - _‖ ≤ _ at he
  rw [← hmean] at he
  simp only [mask] at he
  refine ⟨hD0, hZ, hDpos, hmass, hlower, hupper, ?_⟩
  have he' := he
  rw [show (∑' z, ((selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal : ℂ) *
      (if ev z then (1 : ℂ) else 0)) =
      ((∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
        (if ev z then (1 : ℝ) else 0) : ℝ) : ℂ) by
        simp only [Complex.ofReal_tsum, Complex.ofReal_mul, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]] at he'
  simp only [integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_tsum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at he'
  exact he'

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in

theorem exists_allocated_spatial_witness_comparison
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q] (hq : 0 < q)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hqPs : (q : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * q : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (event : ((Option (LayerSamplerVariables G I n B) × X) → ZMod q) →
      CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      |(∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
          (if coefficientDeckChartEvent U bW b hb o q (event (fun v => (z v : ZMod q))) (sample z) then 1 else 0)) -
        ∑' z, (selectedResidueSmoothPMF stride cells width hwidth hZ z).toReal *
          ∫ p : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
              CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q,
            (if event (fun v => (z v : ZMod q)) (coefficientSamplerChartResidues q p.1 p.2) then (1 : ℝ) else 0)
            ∂(allocatedCoefficientSource B U b hR hσ S).prod
              (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).toMeasure| ≤
        12 * (2 * δ + ε) := by
  dsimp only
  obtain ⟨hD0, hZ, hDpos, hmass, hlower, hupper, he⟩ :=
    exists_allocated_spatial_chart_event_comparison B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall q hq hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hqP hδ hδP μ ν poly hp hm hPs hX hframe hqPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells event width hwidth hwide
      hfreqPs hmassPs hsmallError
  have hhaar (r) := allocatedMaskedCoefficientDensity_haar_integral B U bW b hb o S C V hC hV μ ν
    hR hσ hσ1 Cinv hCinv hchart hsmall q
    (fun a => if event r a then (1 : ℝ) else 0)
    (fun a => by split_ifs <;> constructor <;> norm_num)
  simp_rw [hhaar] at he
  exact ⟨hD0, hZ, hDpos, hmass, hlower, hupper, he⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedOriginalForecastSpatialIntegral
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem translatedForecastSpatialPoint_mem_integerBox
    {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
    (u : X → ℤ)
    (hsupport : ∀ i, |((u i : ℝ) - base i) / (τ * N i / 8)| ≤ 2) :
    u ∈ integerBox N := by
  have hdelta (i : X) : |(u - base) i| ≤ (spatialTrimMargin τ N i : ℤ) := by
    have hNi : 0 < (N i : ℝ) := by exact_mod_cast hN i
    have hscale : 0 < τ * (N i : ℝ) / 8 := by positivity
    have habs : |(u i : ℝ) - base i| ≤ τ * N i / 4 := by
      have h := hsupport i
      rw [abs_div, abs_of_pos hscale] at h
      have h' := (div_le_iff₀ hscale).mp h
      linarith
    have hceil : τ * (N i : ℝ) / 4 ≤ (spatialTrimMargin τ N i : ℝ) := Nat.le_ceil _
    have hr : |((u - base) i : ℝ)| ≤ (spatialTrimMargin τ N i : ℝ) := by
      simpa only [Pi.sub_apply, Int.cast_sub] using habs.trans hceil
    exact_mod_cast hr
  have h := trimmedIntegerBox_add_mem N (spatialTrimMargin τ N) hmargin hbase (u - base) hdelta
  simpa only [add_sub_cancel] using h

theorem translatedForecastDensity_zero_outside_integerBox
    {X Y : Type*} [Fintype X] [DecidableEq X]
    (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × Y) → ℝ)
    (hsupport : ∀ z, density z ≠ 0 → ∀ i : X, |z.1 ⟨i, .inl ()⟩| ≤ 2)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
    (u : X → ℤ) (y : Y) (hu : u ∉ integerBox N) :
    density ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)), y) = 0 := by
  by_contra hn
  apply hu
  exact translatedForecastSpatialPoint_mem_integerBox N hN hτ hmargin base hbase u
    (hsupport _ hn)

theorem translatedForecastDensity_tsum_eq_box_sum
    {X Y : Type*} [Fintype X] [DecidableEq X]
    (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × Y) → ℝ)
    (hsupport : ∀ z, density z ≠ 0 → ∀ i : X, |z.1 ⟨i, .inl ()⟩| ≤ 2)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
    (y : (X → ℤ) → Y) (test : (X → ℤ) → ℂ) :
    (∑' u : X → ℤ, (density
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)), y u) : ℂ) * test u) =
    ∑ u ∈ integerBox N, (density
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)), y u) : ℂ) * test u := by
  apply tsum_eq_sum
  intro u hu
  rw [translatedForecastDensity_zero_outside_integerBox density hsupport N hN hτ
    hmargin base hbase u (y u) hu, Complex.ofReal_zero, zero_mul]

theorem translatedForecastDensity_box_mean_eq_tsum
    {X Y : Type*} [Fintype X] [DecidableEq X]
    (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × Y) → ℝ)
    (hsupport : ∀ z, density z ≠ 0 → ∀ i : X, |z.1 ⟨i, .inl ()⟩| ≤ 2)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
    (y : (X → ℤ) → Y) (test : (X → ℤ) → ℂ) :
    (𝔼 u ∈ integerBox N, (density
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)), y u) : ℂ) * test u) =
    (∑' u : X → ℤ, (density
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)), y u) : ℂ) * test u) /
      (integerBox N).card := by
  rw [translatedForecastDensity_tsum_eq_box_sum density hsupport N hN hτ hmargin base hbase,
    Finset.expect_eq_sum_div_card]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "amin" => unitProfilePrincipalLowerBound B
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable [DecidableEq X]

theorem allocatedOriginalSampleForecastDensity_zero_outside_integerBox
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (sample : Sample) (physicalN : X → ℕ) (hN : ∀ i, 0 < physicalN i)
    {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (u : X → ℤ) (y : Output → ℝ) (hu : u ∉ integerBox physicalN) :
    allocatedOriginalSampleForecastDensity (X := X) B U basis S s root D hp hW hL
      hB lower width sample
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)), y) = 0 :=
  translatedForecastDensity_zero_outside_integerBox _
    (allocatedOriginalSampleForecastDensity_coordinate_bound_two
      B U basis S s root D hp hW hL hB lower width hroot sample)
    physicalN hN hτ hmargin base hbase u y hu

theorem allocatedOriginalSampleForecastDensity_box_mean_eq_tsum
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (sample : Sample) (physicalN : X → ℕ) (hN : ∀ i, 0 < physicalN i)
    {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (y : (X → ℤ) → Output → ℝ) (test : (X → ℤ) → ℂ) :
    (𝔼 u ∈ integerBox physicalN, (allocatedOriginalSampleForecastDensity (X := X)
      B U basis S s root D hp hW hL hB lower width sample
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)), y u) : ℂ) * test u) =
    (∑' u : X → ℤ, (allocatedOriginalSampleForecastDensity (X := X)
      B U basis S s root D hp hW hL hB lower width sample
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)), y u) : ℂ) * test u) /
      (integerBox physicalN).card :=
  translatedForecastDensity_box_mean_eq_tsum _
    (allocatedOriginalSampleForecastDensity_coordinate_bound_two
      B U basis S s root D hp hW hL hB lower width hroot sample)
    physicalN hN hτ hmargin base hbase y test

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical Matrix

theorem canonicalSpatialSiteDensity_root_lt_two
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (v : (Unit ⊕ I) → ℝ)
    (hne : canonicalSpatialSiteDensity s root D hp W L hW hL v ≠ 0) :
    |v (.inl ())| < 2 := by
  let H := 1 + W
  have hH : 0 < H := by dsimp [H]; linarith
  let P := physicalSpatialOutputScale I H 1 L
  have hP : ∀ i, 0 < P i := physicalSpatialOutputScale_pos I hH zero_lt_one hL
  let w := fun i => H / P i * v i
  have hn : normalizedFiberDensity (selectedSpatialPivot root D s) hp
      (selectedSpatialFreeColumns root D s) (anisotropicSpatialScale I H 1) P (fun _ => 1)
      (anisotropicSpatialScale_pos I hH zero_lt_one) hP
      (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) w ≠ 0 := hne
  have hrow := normalizedFiberDensity_row_bound (selectedSpatialPivot root D s) hp
    (selectedSpatialFreeColumns root D s) (anisotropicSpatialScale I H 1) P (fun _ => 1)
    (anisotropicSpatialScale_pos I hH zero_lt_one) hP (fun _ => zero_le_one)
    (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))
    (smoothSplitProfile_zero_outside (UnselectedColumn s) (Unit ⊕ I)) w hn
  have hscale (i) : P i * w i = H * v i := by
    dsimp only [w]
    field_simp [(hP i).ne']
  have hr : |H * v (.inl ())| ≤ H + W := by
    have h := hrow (.inl ())
    rw [hscale, selectedSpatial_root_row_mass] at h
    exact h.trans (add_le_add le_rfl hroot)
  rw [abs_mul, abs_of_pos hH] at hr
  dsimp only [H] at hr hH
  nlinarith

theorem translatedForecastRealPoint_mem_positiveUnitBox
    {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
    (v : X → ℝ)
    (hsupport : ∀ i, |(v i - (base i : ℝ) / N i) / (τ / 8)| < 2) :
    v ∈ positiveUnitBox X := by
  intro i _
  have hNi : 0 < (N i : ℝ) := by exact_mod_cast hN i
  have hbi : (spatialTrimMargin τ N i : ℤ) ≤ base i ∧
      base i < (N i : ℤ) - spatialTrimMargin τ N i := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hbase
    have hai := (mem_integerBox _ _).mp ha i
    have hei := congrFun he i
    have hmi := hmargin i
    simp only [Pi.add_apply] at hei
    omega
  have hbr : (spatialTrimMargin τ N i : ℝ) ≤ (base i : ℝ) ∧
      (base i : ℝ) < (N i : ℝ) - spatialTrimMargin τ N i := by exact_mod_cast hbi
  have hceil : τ * (N i : ℝ) / 4 ≤ (spatialTrimMargin τ N i : ℝ) := Nat.le_ceil _
  have he : (v i - (base i : ℝ) / N i) / (τ / 8) =
      (v i * N i - base i) / (τ * N i / 8) := by
    field_simp [hτ.ne', hNi.ne']
  have hsp := hsupport i
  rw [he, abs_div, abs_of_pos (show 0 < τ * (N i : ℝ) / 8 by positivity)] at hsp
  have hraw : |v i * N i - base i| < τ * N i / 4 := by
    have h := (div_lt_iff₀ (show 0 < τ * (N i : ℝ) / 8 by positivity)).mp hsp
    linarith
  have hl := (abs_lt.mp hraw).1
  have hu := (abs_lt.mp hraw).2
  constructor <;> nlinarith

theorem translatedForecastDensity_unitBox_integral_eq_integral
    {X Y : Type*} [Fintype X] [DecidableEq X]
    (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) × Y) → ℝ)
    (hsupport : ∀ z, density z ≠ 0 → ∀ i : X, |z.1 ⟨i, .inl ()⟩| < 2)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox N (spatialTrimMargin τ N))
    (y : (X → ℝ) → Y) (test : (X → ℝ) → ℂ) :
    (∫ v, (density ((fun a => (v a.1 - (base a.1 : ℝ) / N a.1) / (τ / 8)), y v) : ℂ) *
      test v ∂unitBoxMeasure X) =
    ∫ v, (density ((fun a => (v a.1 - (base a.1 : ℝ) / N a.1) / (τ / 8)), y v) : ℂ) * test v := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have hzero : density ((fun a => (v a.1 - (base a.1 : ℝ) / N a.1) / (τ / 8)), y v) = 0 := by
    by_contra hn
    exact hv (translatedForecastRealPoint_mem_positiveUnitBox N hN hτ hmargin base hbase v
      (hsupport _ hn))
  rw [hzero, Complex.ofReal_zero, zero_mul]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "amin" => unitProfilePrincipalLowerBound B
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

theorem allocatedOriginalSampleForecastDensity_coordinate_lt_two
    [∀ a, DecidableEq (B a)]
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (sample : Sample) (v : Domain)
    (hne : allocatedOriginalSampleForecastDensity (X := X) B U basis S s root D hp hW hL
      hB lower width sample v ≠ 0) :
    ∀ i : X, |v.1 ⟨i, .inl ()⟩| < 2 := by
  intro i
  apply canonicalSpatialSiteDensity_root_lt_two s root D hp hW hL hroot
    (fun a => v.1 ⟨i, a⟩)
  have hs := (mul_ne_zero_iff.mp hne).1
  change (∏ j : X, canonicalSpatialSiteDensity s root D hp W L hW hL
    (fun a => v.1 ⟨j, a⟩)) ≠ 0 at hs
  exact (Finset.prod_ne_zero_iff.mp hs) i (Finset.mem_univ _)

variable [∀ a, DecidableEq (B a)] [DecidableEq X]

theorem allocatedOriginalSampleForecastDensity_unitBox_integral_eq_integral
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (sample : Sample) (physicalN : X → ℕ) (hN : ∀ i, 0 < physicalN i)
    {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (base : X → ℤ) (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (y : (X → ℝ) → Output → ℝ) (test : (X → ℝ) → ℂ) :
    (∫ v, (allocatedOriginalSampleForecastDensity (X := X)
      B U basis S s root D hp hW hL hB lower width sample
      ((fun a => (v a.1 - (base a.1 : ℝ) / physicalN a.1) / (τ / 8)), y v) : ℂ) *
      test v ∂unitBoxMeasure X) =
    ∫ v, (allocatedOriginalSampleForecastDensity (X := X)
      B U basis S s root D hp hW hL hB lower width sample
      ((fun a => (v a.1 - (base a.1 : ℝ) / physicalN a.1) / (τ / 8)), y v) : ℂ) * test v :=
  translatedForecastDensity_unitBox_integral_eq_integral _
    (allocatedOriginalSampleForecastDensity_coordinate_lt_two
      B U basis S s root D hp hW hL hB lower width hroot sample)
    physicalN hN hτ hmargin base hbase y test

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineScaleEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineReferenceCoefficientLog {A : Type*} [Semiring A] (D L : A) : A :=
  8 * (D + 1) * (L + 1)

theorem affineReferenceCoefficient_bounds
    {D L dlog slog P ideal Ki Cmask boundary : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hdlog : dlog ≤ L) (hslog : slog ≤ L) (hP : P ≤ L)
    (hideal : ideal ≤ Real.exp L) (hKi : Ki ≤ Real.exp L)
    (hCmask0 : 0 ≤ Cmask) (hCmask : Cmask ≤ Real.exp L)
    (hb0 : 0 ≤ boundary) (hb : boundary ≤ Real.exp L)
    (axes output unselected integer : ℕ)
    (ha : (axes : ℝ) ≤ D) (ho : (output : ℝ) ≤ D)
    (hu : (unselected : ℝ) ≤ D) (hi : (integer : ℝ) ≤ D) :
    let cap := (Real.exp dlog) ^ axes
    let lip := (axes : ℝ) * Real.exp dlog * cap
    let radius := max (Real.exp P * ideal) (Real.exp slog)
    let mask := Cmask ^ axes
    let support := (2 * Real.exp slog) ^ output
    let Q := affineReferenceCoefficientLog D L
    mask ≤ Real.exp Q ∧
    mask * (2 * cap * boundary + lip * 2) * support ≤ Real.exp Q ∧
    mask * lip * support ≤ Real.exp Q ∧
    mask * (2 * radius) ^ unselected * ((2 * radius + 2) ^ integer * (Ki + lip)) ≤ Real.exp Q := by
  intro cap lip radius mask support Q
  have hDL : 0 ≤ D * L := mul_nonneg hD hL
  have hcap : cap ≤ Real.exp (D * L) :=
    pow_le_exp_mul_of_le_exp (Real.exp_pos _).le (Real.exp_le_exp.mpr hdlog) hL axes ha
  have hm : mask ≤ Real.exp (D * L) :=
    pow_le_exp_mul_of_le_exp hCmask0 hCmask hL axes ha
  have haxes : (axes : ℝ) ≤ Real.exp D := ha.trans (by linarith [Real.add_one_le_exp D])
  have hlip : lip ≤ Real.exp (D + L + D * L) := by
    calc
      _ ≤ Real.exp D * Real.exp L * Real.exp (D * L) := by dsimp [lip, cap]; gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hrad : radius ≤ Real.exp (2 * L) := by
    apply max_le
    · calc
        _ ≤ Real.exp P * Real.exp L := mul_le_mul_of_nonneg_left hideal (Real.exp_pos _).le
        _ ≤ Real.exp L * Real.exp L := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · exact Real.exp_le_exp.mpr (by linarith)
  have hrad0 : 0 ≤ radius := (Real.exp_pos slog).le.trans (le_max_right _ _)
  have hsuppBase : 2 * Real.exp slog ≤ Real.exp (L + 2) := by
    calc
      _ ≤ Real.exp L * Real.exp 2 := by rw [mul_comm 2]; gcongr
      _ = _ := (Real.exp_add _ _).symm
  have hsupp : support ≤ Real.exp (D * (L + 2)) :=
    pow_le_exp_mul_of_le_exp (by positivity) hsuppBase (by positivity) output ho
  have hradBase : 2 * radius ≤ Real.exp (2 * L + 2) := by
    calc
      _ ≤ Real.exp (2 * L) * Real.exp 2 := by rw [mul_comm 2]; gcongr
      _ = _ := (Real.exp_add _ _).symm
  have hradPlus : 2 * radius + 2 ≤ Real.exp (2 * L + 4) := by
    have h1 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by positivity)
    calc
      _ ≤ 4 * Real.exp (2 * L) := by linarith only [hrad, h1]
      _ ≤ Real.exp (2 * L) * Real.exp 4 := by nlinarith [Real.exp_pos (2 * L)]
      _ = _ := (Real.exp_add _ _).symm
  have hru := pow_le_exp_mul_of_le_exp (mul_nonneg (by norm_num) hrad0) hradBase
    (by positivity : 0 ≤ 2 * L + 2) unselected hu
  have hri := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ 2 * radius + 2) hradPlus
    (by positivity : 0 ≤ 2 * L + 4) integer hi
  have hbl : 2 * cap * boundary ≤ Real.exp (D * L + L + 2) := by
    calc
      _ ≤ Real.exp (D * L) * Real.exp L * Real.exp 2 := by
        rw [show 2 * cap * boundary = cap * boundary * 2 by ring]
        gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have hll : lip * 2 ≤ Real.exp (D + L + D * L + 2) := by
    calc
      _ ≤ Real.exp (D + L + D * L) * Real.exp 2 := by gcongr
      _ = _ := (Real.exp_add _ _).symm
  have hboundary := add_le_exp_add_one (by positivity : 0 ≤ D * L + L + 2)
    (by positivity : 0 ≤ D + L + D * L + 2) hbl hll
  have hsum := add_le_exp_add_one hL (by positivity : 0 ≤ D + L + D * L) hKi hlip
  have hlog₀ : D * L ≤ Q := by dsimp [Q, affineReferenceCoefficientLog]; nlinarith only [hDL, hD, hL]
  have hlog₁ : D * L + ((D * L + L + 2) + (D + L + D * L + 2) + 1) + D * (L + 2) ≤ Q := by
    dsimp [Q, affineReferenceCoefficientLog]; nlinarith only [hDL, hD, hL]
  have hlog₂ : D * L + (D + L + D * L) + D * (L + 2) ≤ Q := by
    dsimp [Q, affineReferenceCoefficientLog]; nlinarith only [hDL, hD, hL]
  have hlog₃ : D * L + D * (2 * L + 2) +
      (D * (2 * L + 4) + (L + (D + L + D * L) + 1)) ≤ Q := by
    dsimp [Q, affineReferenceCoefficientLog]; nlinarith only [hDL, hD, hL]
  refine ⟨hm.trans (Real.exp_le_exp.mpr hlog₀), ?_, ?_, ?_⟩
  · calc
      _ ≤ Real.exp (D * L) * Real.exp ((D * L + L + 2) + (D + L + D * L + 2) + 1) *
          Real.exp (D * (L + 2)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hlog₁
  · calc
      _ ≤ Real.exp (D * L) * Real.exp (D + L + D * L) * Real.exp (D * (L + 2)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hlog₂
  · by_cases hneg : Ki + lip < 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le)).trans (Real.exp_pos Q).le
    · have hsum0 := le_of_not_gt hneg
      calc
        _ ≤ Real.exp (D * L) * Real.exp (D * (2 * L + 2)) *
            (Real.exp (D * (2 * L + 4)) * Real.exp (L + (D + L + D * L) + 1)) := by gcongr
        _ ≤ _ := by simp only [← Real.exp_add]; exact Real.exp_le_exp.mpr hlog₃

theorem affineReferenceError_accuracy {target Q mask cap lip boundary support volume Ki η ratio ε mesh : ℝ}
    (hη0 : 0 ≤ η) (hratio0 : 0 ≤ ratio) (hε0 : 0 ≤ ε) (hmesh0 : 0 ≤ mesh)
    (hcoeff : mask ≤ Real.exp Q ∧
      mask * (2 * cap * boundary + lip * 2) * support ≤ Real.exp Q ∧
      mask * lip * support ≤ Real.exp Q ∧ mask * volume * (Ki + lip) ≤ Real.exp Q)
    (hη : η ≤ Real.exp (-(target + Q + 4)))
    (hratio : ratio ≤ Real.exp (-(target + Q + 4)))
    (hε : ε ≤ Real.exp (-(target + Q + 4)))
    (hmesh : mesh ≤ Real.exp (-(target + Q + 4))) :
    mask * (η + ((2 * cap * boundary + lip * 2) * ratio + lip * ε) * support +
      volume * (Ki + lip) * mesh) ≤ Real.exp (-target) := by
  have hterm {c x : ℝ} (hc : c ≤ Real.exp Q) (hx0 : 0 ≤ x)
      (hx : x ≤ Real.exp (-(target + Q + 4))) : c * x ≤ Real.exp (-(target + 4)) := by
    calc
      _ ≤ Real.exp Q * Real.exp (-(target + Q + 4)) :=
        (mul_le_mul_of_nonneg_right hc hx0).trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h₁ := hterm hcoeff.1 hη0 hη
  have h₂ := hterm hcoeff.2.1 hratio0 hratio
  have h₃ := hterm hcoeff.2.2.1 hε0 hε
  have h₄ := hterm hcoeff.2.2.2 hmesh0 hmesh
  have hsum : mask * (η + ((2 * cap * boundary + lip * 2) * ratio + lip * ε) * support +
      volume * (Ki + lip) * mesh) ≤ 4 * Real.exp (-(target + 4)) := by
    nlinarith only [h₁, h₂, h₃, h₄]
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (-(target + 4)) := hsum
    _ ≤ Real.exp 4 * Real.exp (-(target + 4)) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem affineReferenceError_accuracy_separated {target Q Qη mask cap lip boundary support volume Ki η ratio ε mesh : ℝ}
    (hη0 : 0 ≤ η) (hratio0 : 0 ≤ ratio) (hε0 : 0 ≤ ε) (hmesh0 : 0 ≤ mesh)
    (hcoeff : mask ≤ Real.exp Qη ∧
      mask * (2 * cap * boundary + lip * 2) * support ≤ Real.exp Q ∧
      mask * lip * support ≤ Real.exp Q ∧ mask * volume * (Ki + lip) ≤ Real.exp Q)
    (hη : η ≤ Real.exp (-(target + Qη + 4)))
    (hratio : ratio ≤ Real.exp (-(target + Q + 4)))
    (hε : ε ≤ Real.exp (-(target + Q + 4)))
    (hmesh : mesh ≤ Real.exp (-(target + Q + 4))) :
    mask * (η + ((2 * cap * boundary + lip * 2) * ratio + lip * ε) * support +
      volume * (Ki + lip) * mesh) ≤ Real.exp (-target) := by
  have hterm {c x Q : ℝ} (hc : c ≤ Real.exp Q) (hx0 : 0 ≤ x)
      (hx : x ≤ Real.exp (-(target + Q + 4))) : c * x ≤ Real.exp (-(target + 4)) := by
    calc
      _ ≤ Real.exp Q * Real.exp (-(target + Q + 4)) :=
        (mul_le_mul_of_nonneg_right hc hx0).trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h₁ := hterm hcoeff.1 hη0 hη
  have h₂ := hterm hcoeff.2.1 hratio0 hratio
  have h₃ := hterm hcoeff.2.2.1 hε0 hε
  have h₄ := hterm hcoeff.2.2.2 hmesh0 hmesh
  have hsum : mask * (η + ((2 * cap * boundary + lip * 2) * ratio + lip * ε) * support +
      volume * (Ki + lip) * mesh) ≤ 4 * Real.exp (-(target + 4)) := by
    nlinarith only [h₁, h₂, h₃, h₄]
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (-(target + 4)) := hsum
    _ ≤ Real.exp 4 * Real.exp (-(target + 4)) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

def allocatedAffineL1Log {A : Type*} [Semiring A] (m : ℕ) (D P Prho Pk : A) : A :=
  P + ((m * 2 ^ (m + 1) : ℕ) * Pk + allocatedDensityEnvelope m D P) +
    allocatedSupportEnvelope m D P + allocatedIdealLipEnvelope D P Prho +
    ((m + 1 : ℕ) * D + 2) + scalarCubeRiemannLog D

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedAffineL1_primitive_bounds {D P Prho Pk : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hP : 0 ≤ P) (hPrho : 0 ≤ Prho) (hPk : 0 ≤ Pk)
    {Mk : ℕ} (hMk : (Mk : ℝ) ≤ Real.exp Pk)
    (partition : LayerSamplerAxis I n → Prop)
    (R : Fin m → ℝ) (hR : ∀ j, 0 ≤ R j) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (ρ : ℝ≥0) (hρ : (ρ : ℝ)⁻¹ ≤ Real.exp Prho) :
    let L := allocatedAffineL1Log m D P Prho Pk
    let Output := Σ a : {a // ¬partition a}, O a.val.1
    0 ≤ L ∧ P ≤ L ∧
      allocatedDensityLog (G := G) B α O P ≤ L ∧
      allocatedJetSupportLog (G := G) B α O P ≤ L ∧
      (layerKernelIndexBound m Mk : ℝ) * Real.exp (allocatedDensityLog (G := G) B α O P) ≤ Real.exp L ∧
      partitionedIdealRadius α m + 1 ≤ Real.exp L ∧
      ‖(∏ o : Output, |R o.1.val.1|)⁻¹‖ *
        ((affineProductProfileLip Output ρ : ℝ) * Real.exp P) ≤ Real.exp L ∧
      ((m * 2 ^ (m + 1) : ℕ) : ℝ) * Pk ≤ L ∧
      scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) ≤ Real.exp L := by
  intro L Output
  have hD := hdim.nonneg
  have hden := allocatedDensityEnvelope_nonneg m hD hP
  have hsupp := allocatedSupportEnvelope_nonneg m hD hP
  have hindex : 0 ≤ ((m * 2 ^ (m + 1) : ℕ) : ℝ) * Pk := mul_nonneg (Nat.cast_nonneg _) hPk
  have hlip : 0 ≤ allocatedIdealLipEnvelope D P Prho := by
    unfold allocatedIdealLipEnvelope
    positivity
  have hradius : 0 ≤ ((m + 1 : ℕ) : ℝ) * D + 2 := by positivity
  have hboundary : 0 ≤ scalarCubeRiemannLog D := by unfold scalarCubeRiemannLog; positivity
  have hpieces : 0 ≤ L ∧ P ≤ L ∧
      ((m * 2 ^ (m + 1) : ℕ) : ℝ) * Pk + allocatedDensityEnvelope m D P ≤ L ∧
      allocatedSupportEnvelope m D P ≤ L ∧ allocatedIdealLipEnvelope D P Prho ≤ L ∧
      ((m + 1 : ℕ) : ℝ) * D + 2 ≤ L ∧ scalarCubeRiemannLog D ≤ L := by
    dsimp only [L, allocatedAffineL1Log]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hdenL : allocatedDensityEnvelope m D P ≤ L := by linarith only [hpieces.2.2.1, hindex]
  refine ⟨hpieces.1, hpieces.2.1, (allocatedDensityLog_le_envelope B hdim hP).trans hdenL,
    (allocatedJetSupportLog_le_envelope B hdim hP).trans hpieces.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ Real.exp (((m * 2 ^ (m + 1) : ℕ) : ℝ) * Pk) * Real.exp (allocatedDensityEnvelope m D P) :=
        mul_le_mul (layerKernelIndexBound_le_exp m hMk)
          (Real.exp_le_exp.mpr (allocatedDensityLog_le_envelope B hdim hP)) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hpieces.2.2.1
  · apply (partitionedIdealRadius_add_one_le_exp α m).trans
    apply Real.exp_le_exp.mpr
    have hdim' := mul_le_mul_of_nonneg_left hdim.cube (by positivity : 0 ≤ (m : ℝ) + 1)
    have hb := hpieces.2.2.2.2.2.1
    push_cast at hb
    linarith
  · have hk := diagonalProfileLip_le_exp (fun o : Output => R o.1.val.1)
      (fun o => hR o.1.val.1) hP hPrho (hdim.active_outputs B partition) hdim.profile
      (fun o => hRi o.1.val.1) hρ
    simp only [NNReal.coe_mul, NNReal.coe_mk, coe_nnnorm] at hk
    simp_rw [abs_of_nonneg (hR _)]
    exact hk.trans (Real.exp_le_exp.mpr hpieces.2.2.2.2.1)
  · linarith only [hpieces.2.2.1, hden]
  · exact (scalarCubeRiemannBoundary_le_exp α hD hdim.cube).trans
      (Real.exp_le_exp.mpr hpieces.2.2.2.2.2.2)

theorem exists_allocatedAffineL1Log_bound (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ D P Prho Pk : ℝ,
      0 ≤ D → 0 ≤ P → 0 ≤ Prho → 0 ≤ Pk →
      allocatedAffineL1Log m D P Prho Pk ≤ (D + P + Prho + Pk + A) ^ A := by
  let X : Polynomial ℕ := Polynomial.X
  let poly := allocatedAffineL1Log m X X X X
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro D P Prho Pk hD hP hPrho hPk
  let Q := D + P + Prho + Pk
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hDQ : D ≤ Q := by dsimp [Q]; linarith
  have hPQ : P ≤ Q := by dsimp [Q]; linarith
  have hrQ : Prho ≤ Q := by dsimp [Q]; linarith
  have hkQ : Pk ≤ Q := by dsimp [Q]; linarith
  have hkernel : kernelOutputEnvelope D (4 * (P + 8)) ≤ kernelOutputEnvelope Q (4 * (Q + 8)) := by
    unfold kernelOutputEnvelope kernelGeometryEnvelope kernelInverseEnvelope
    gcongr
  have hden : allocatedDensityEnvelope m D P ≤ allocatedDensityEnvelope m Q Q := by
    unfold allocatedDensityEnvelope
    gcongr
  have hsupp : allocatedSupportEnvelope m D P ≤ allocatedSupportEnvelope m Q Q := by
    unfold allocatedSupportEnvelope
    gcongr
  have hmono : allocatedAffineL1Log m D P Prho Pk ≤ allocatedAffineL1Log m Q Q Q Q := by
    unfold allocatedAffineL1Log allocatedIdealLipEnvelope scalarCubeRiemannLog
    gcongr
  apply hmono.trans
  simpa [poly, X, allocatedAffineL1Log, allocatedDensityEnvelope, allocatedSupportEnvelope,
    allocatedIdealLipEnvelope, scalarCubeRiemannLog, kernelOutputEnvelope,
    kernelGeometryEnvelope, kernelInverseEnvelope, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul]
    using hbound Q hQ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

noncomputable def allocatedAffineCoefficientAccuracyLog {A : Type*} [Semiring A]
    (m : ℕ) (D P Prho Pk target : A) : A :=
  target + 1 + coefficientReplacementErrorLog D (allocatedAffineL1Log m D P Prho Pk)

noncomputable def allocatedAffineReferenceAccuracyLog {A : Type*} [Semiring A]
    (m : ℕ) (D P Prho Pk target : A) : A :=
  target + 1 + affineReferenceCoefficientLog D (allocatedAffineL1Log m D P Prho Pk) + 4

noncomputable def allocatedAffineLengthLog {A : Type*} [Semiring A]
    (m : ℕ) (D P Prho Pk target F T : A) : A :=
  m * allocatedFrontEnvelope m D P (allocatedAffineCoefficientAccuracyLog m D P Prho Pk target) +
    progressionSliceLengthLog D (allocatedAffineReferenceAccuracyLog m D P Prho Pk target) F T

 theorem allocatedAffineL1Log_nonneg (m : ℕ) {D P Prho Pk : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk) :
    0 ≤ allocatedAffineL1Log m D P Prho Pk := by
  have hd := allocatedDensityEnvelope_nonneg m hD hP
  have hs := allocatedSupportEnvelope_nonneg m hD hP
  dsimp only [allocatedAffineL1Log, allocatedIdealLipEnvelope, scalarCubeRiemannLog]
  positivity

 theorem allocatedAffineLengthLog_bounds (m : ℕ) {D P Prho Pk target F T : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk)
    (ht : 0 ≤ target) (hF : 0 ≤ F) (hT : 0 ≤ T) :
    let e := allocatedAffineCoefficientAccuracyLog m D P Prho Pk target
    let E := allocatedAffineReferenceAccuracyLog m D P Prho Pk target
    let L := allocatedAffineLengthLog m D P Prho Pk target F T
    0 ≤ e ∧ 0 ≤ E ∧ 0 ≤ L ∧ E ≤ L ∧
      (m : ℝ) * allocatedFrontEnvelope m D P e ≤ L ∧
      progressionSliceLengthLog D E F T ≤ L := by
  intro e E L
  have hb := allocatedAffineL1Log_nonneg m hD hP hr hk
  have he : 0 ≤ e := by dsimp [e, allocatedAffineCoefficientAccuracyLog, coefficientReplacementErrorLog]; positivity
  have hE : 0 ≤ E := by dsimp [E, allocatedAffineReferenceAccuracyLog, affineReferenceCoefficientLog]; positivity
  have hki := kernelInverseEnvelope_nonneg hD hP
  have hf : 0 ≤ (m : ℝ) * allocatedFrontEnvelope m D P e := by
    dsimp [allocatedFrontEnvelope, allocatedKernelEnvelope]; positivity
  have hs : 0 ≤ progressionSliceLengthLog D E F T := by
    dsimp [progressionSliceLengthLog, scalarCubeRiemannLog]; positivity
  have hEL : E ≤ progressionSliceLengthLog D E F T := by
    have hB : 0 ≤ scalarCubeRiemannLog D := by unfold scalarCubeRiemannLog; positivity
    dsimp only [progressionSliceLengthLog]; linarith
  refine ⟨he, hE, add_nonneg hf hs, ?_, le_add_of_nonneg_right hs, le_add_of_nonneg_left hf⟩
  exact hEL.trans (le_add_of_nonneg_left hf)

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedAffineScale (D P Prho Pk target F T : ℝ) :
    LayerSamplerScale (G := G) B U basis R σ :=
  selectedLayerSamplerScale B U basis R σ hR hσ
    ⌈Real.exp (allocatedAffineLengthLog m D P Prho Pk target F T)⌉₊

 theorem allocatedAffineScale_lower (D P Prho Pk target F T : ℝ) :
    Real.exp (allocatedAffineLengthLog m D P Prho Pk target F T) ≤
      ((allocatedAffineScale (G := G) B U basis hR hσ D P Prho Pk target F T).value : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (selectedLayerSamplerScale_bounds B U basis R σ hR hσ _).1)

 theorem allocatedAffineScale_upper {D P Prho Pk target F T : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk) (ht : 0 ≤ target)
    (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P) :
    ((allocatedAffineScale (G := G) B U basis hR hσ D P Prho Pk target F T).value : ℝ) ≤
      Real.exp (allocatedScaleLog (D + P + allocatedAffineLengthLog m D P Prho Pk target F T + 1)) := by
  let L := allocatedAffineLengthLog m D P Prho Pk target F T
  let Q := D + P + L + 1
  have hD := hdim.nonneg
  have hL := (allocatedAffineLengthLog_bounds m hD hP hr hk ht hF hT).2.2.1
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hDQ : D ≤ Q := by dsimp [Q]; linarith
  have hPQ : P ≤ Q := by dsimp [Q]; linarith
  have hLQ : L + 1 ≤ Q := by dsimp [Q]; linarith
  apply selectedLayerSamplerScale_exp_bound B U basis R σ hR hσ _ hQ
    (hdim.degree.trans hDQ) (fun j => (hdim.integer_axes B j).trans hDQ)
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hPQ))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hPQ))
    (fun j => (hdim.coefficients j).trans hDQ)
  · exact (hdim.profile.trans hDQ).trans (by linarith [Real.add_one_le_exp Q])
  · exact (natCeil_le_exp_succ_of_le hL le_rfl).trans (Real.exp_le_exp.mpr hLQ)

 theorem allocatedAffineLength_ready {D P Prho Pk target F T : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk) (ht : 0 ≤ target)
    (hF : 0 ≤ F) (hT : 0 ≤ T)
    (S : LayerSamplerScale (G := G) B U basis R σ)
    (hS : Real.exp (allocatedAffineLengthLog m D P Prho Pk target F T) ≤ S.value) :
    let e := allocatedAffineCoefficientAccuracyLog m D P Prho Pk target
    let E := allocatedAffineReferenceAccuracyLog m D P Prho Pk target
    Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value ∧
      1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ Real.exp (-E) ∧
      Real.exp (progressionSliceLengthLog D E F T) ≤ S.value := by
  intro e E
  obtain ⟨he, hE, _, hEL, hf, hs⟩ :=
    allocatedAffineLengthLog_bounds m hdim.nonneg hP hr hk ht hF hT
  refine ⟨?_, ?_, (Real.exp_le_exp.mpr hs).trans hS⟩
  · exact (Real.exp_le_exp.mpr ((allocatedKernelReplacementLog_le_envelope B hdim hP).trans hf)).trans hS
  · have hES : Real.exp E ≤ S.value := (Real.exp_le_exp.mpr hEL).trans hS
    have hS1 : (1 : ℝ) ≤ S.value := (Real.one_le_exp_iff.mpr hE).trans hES
    have hpow : (S.value : ℝ) ≤ (S.value : ℝ) ^ (layerTailDegree m + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hS1 (Nat.succ_le_succ (Nat.zero_le _))
    calc
      _ ≤ 1 / Real.exp E := one_div_le_one_div_of_le (Real.exp_pos _) (hES.trans hpow)
      _ = _ := by rw [Real.exp_neg, one_div]

 theorem AllocatedComparisonDimensions.active_tuples {D : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (partition : LayerSamplerAxis I n → Prop) :
    (Fintype.card (PrincipalTupleIndex (fun a : {a // ¬partition a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)) : ℝ) ≤ D :=
  (Nat.cast_le.mpr (dependentAxis_card_restrict_le
    (fun a => B a × Fin (layerSamplerDegree I n a)) (fun a => ¬partition a))).trans hdim.tuples

 theorem allocatedAffineLength_slice_ready [DecidableEq α]
    {D P Prho Pk target F T δ : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk) (ht : 0 ≤ target)
    (hF : 0 ≤ F) (hT : 0 ≤ T)
    (S : LayerSamplerScale (G := G) B U basis R σ)
    (hS : Real.exp (allocatedAffineLengthLog m D P Prho Pk target F T) ≤ S.value)
    (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
    (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S j : ℤ))
    (hδ : 0 < δ) (hδF : δ⁻¹ ≤ Real.exp F)
    (modulus : ℕ) (hm : 0 < modulus) (hmT : (modulus : ℝ) ≤ Real.exp T) :
    let grid := allocatedGridAxis (I := I) U basis S.value
    let Tuple := PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    let embed := fun j : Tuple => (⟨j.1.val, j.2⟩ : PrincipalTupleIndex B (layerSamplerDegree I n))
    let E := allocatedAffineReferenceAccuracyLog m D P Prho Pk target
    (∀ j : Tuple, 0 < step (embed j)) →
    (∀ j : Tuple, δ * allocatedPrincipalSides B U basis S (embed j) ≤
      ((integerProgressionSupport (c (embed j)) (step (embed j) : ℤ) (H (embed j))).card : ℝ)) →
    (∀ j : Tuple, 2 ≤ H (embed j)) ∧
    (∀ j : Tuple, (Fintype.card α + 1) * modulus ≤ H (embed j)) ∧
    (∀ j : Tuple, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H (embed j)) <
      MeasureTheory.volume.real (scalarCubeDomain α)) ∧
    (∑ j : Tuple, (modulus : ℝ) / H (embed j)) ≤ Real.exp (-E) ∧
    (∀ j : Tuple, (step (embed j) : ℝ) / allocatedPrincipalSides B U basis S (embed j) ≤
      Real.exp (-E)) := by
  intro grid Tuple embed E hstep hdense
  have hlen (j : Tuple) : allocatedPrincipalSides B U basis S (embed j) = S.value :=
    allocatedPrincipalSides_long B U basis S j.1.val j.1.property j.2.1 j.2.2
  have hready := allocatedAffineLength_ready B U basis hdim hP hr hk ht hF hT S hS
  have hE := (allocatedAffineLengthLog_bounds m hdim.nonneg hP hr hk ht hF hT).2.1
  have hslices := progressionSlice_scale_bounds (α := α)
    (fun j : Tuple => H (embed j)) (fun j : Tuple => step (embed j)) (fun j : Tuple => c (embed j))
    hdim.nonneg hE hF hT (hdim.active_tuples B grid) hdim.cube hδ hδF hm hmT hready.2.2 hstep
    (fun j => by simpa only [hlen j] using hsubset (embed j))
    (fun j => by simpa only [hlen j] using hdense j)
  simpa only [hlen] using hslices

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedAffineLengthLog_kernel_bound {m : ℕ} (hm : 0 < m)
    {D P Prho Pk target F T : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk)
    (ht : 0 ≤ target) (hF : 0 ≤ F) (hT : 0 ≤ T) :
    Pk ≤ allocatedAffineLengthLog m D P Prho Pk target F T := by
  let L := allocatedAffineL1Log m D P Prho Pk
  have hL : 0 ≤ L := allocatedAffineL1Log_nonneg m hD hP hr hk
  have hd := allocatedDensityEnvelope_nonneg m hD hP
  have hs := allocatedSupportEnvelope_nonneg m hD hP
  have hi : 0 ≤ allocatedIdealLipEnvelope D P Prho := by
    unfold allocatedIdealLipEnvelope
    positivity
  have hb : 0 ≤ scalarCubeRiemannLog D := by unfold scalarCubeRiemannLog; positivity
  have hc : (1 : ℝ) ≤ ((m * 2 ^ (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos hm (pow_pos (by decide : 0 < (2 : ℕ)) _))
  have hkL : Pk ≤ L := by
    have hprod := mul_le_mul_of_nonneg_right hc hk
    dsimp only [L, allocatedAffineL1Log]
    have hrad : 0 ≤ ((m + 1 : ℕ) : ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hD
    nlinarith
  have hLE : L ≤ allocatedAffineReferenceAccuracyLog m D P Prho Pk target := by
    have hp := mul_nonneg hD (add_nonneg hL zero_le_one)
    dsimp only [allocatedAffineReferenceAccuracyLog, affineReferenceCoefficientLog]
    change L ≤ target + 1 + 8 * (D + 1) * (L + 1) + 4
    nlinarith
  exact hkL.trans (hLE.trans (allocatedAffineLengthLog_bounds m hD hP hr hk ht hF hT).2.2.2.1)

theorem allocatedAffineLength_kernel_ready {m : ℕ} (hm : 0 < m)
    {D P Prho Pk target F T : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hr : 0 ≤ Prho) (hk : 0 ≤ Pk)
    (ht : 0 ≤ target) (hF : 0 ≤ F) (hT : 0 ≤ T)
    {Mk S : ℕ} (hMk : (Mk : ℝ) ≤ Real.exp Pk)
    (hS : Real.exp (allocatedAffineLengthLog m D P Prho Pk target F T) ≤ (S : ℝ)) : Mk ≤ S := by
  exact_mod_cast hMk.trans ((Real.exp_le_exp.mpr
    (allocatedAffineLengthLog_kernel_bound hm hD hP hr hk ht hF hT)).trans hS)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedAffineScalePolynomial {A : Type*} [Semiring A]
    (m : ℕ) (D P Lb target F T : A) : A :=
  let e := target + 1 + coefficientReplacementErrorLog D Lb
  let E := target + 1 + affineReferenceCoefficientLog D Lb + 4
  let Q := D + P + (m * allocatedFrontEnvelope m D P e + progressionSliceLengthLog D E F T) + 1
  (1 + Q ^ 2) * (5 * Q + 49)

 theorem exists_allocatedAffineScaleLog_bound (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ D P Prho Pk target F T : ℝ,
      0 ≤ D → 0 ≤ P → 0 ≤ Prho → 0 ≤ Pk → 0 ≤ target → 0 ≤ F → 0 ≤ T →
      allocatedScaleLog (D + P + allocatedAffineLengthLog m D P Prho Pk target F T + 1) ≤
        (D + P + Prho + Pk + target + F + T + A) ^ A := by
  obtain ⟨b, hb, hLb⟩ := exists_allocatedAffineL1Log_bound m
  let X : Polynomial ℕ := Polynomial.X
  let poly := allocatedAffineScalePolynomial m X X ((X + Polynomial.C b) ^ b) X X X
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro D P Prho Pk target F T hD hP hr hk ht hF hT
  let Q := D + P + Prho + Pk + target + F + T
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hDQ : D ≤ Q := by dsimp [Q]; linarith
  have hPQ : P ≤ Q := by dsimp [Q]; linarith
  have htQ : target ≤ Q := by dsimp [Q]; linarith
  have hFQ : F ≤ Q := by dsimp [Q]; linarith
  have hTQ : T ≤ Q := by dsimp [Q]; linarith
  have hl0 := allocatedAffineL1Log_nonneg m hD hP hr hk
  have hl : allocatedAffineL1Log m D P Prho Pk ≤ (Q + b) ^ b := by
    apply (hLb D P Prho Pk hD hP hr hk).trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [Q]; linarith
  have he : allocatedAffineCoefficientAccuracyLog m D P Prho Pk target ≤
      Q + 1 + coefficientReplacementErrorLog Q ((Q + b) ^ b) := by
    dsimp only [allocatedAffineCoefficientAccuracyLog, coefficientReplacementErrorLog]
    gcongr
  have hE : allocatedAffineReferenceAccuracyLog m D P Prho Pk target ≤
      Q + 1 + affineReferenceCoefficientLog Q ((Q + b) ^ b) + 4 := by
    dsimp only [allocatedAffineReferenceAccuracyLog, affineReferenceCoefficientLog]
    gcongr
  have hi : kernelInverseEnvelope D P ≤ kernelInverseEnvelope Q Q := by
    unfold kernelInverseEnvelope
    gcongr
  have hfront : allocatedFrontEnvelope m D P (allocatedAffineCoefficientAccuracyLog m D P Prho Pk target) ≤
      allocatedFrontEnvelope m Q Q (Q + 1 + coefficientReplacementErrorLog Q ((Q + b) ^ b)) := by
    have hki := kernelInverseEnvelope_nonneg hD hP
    dsimp only [allocatedFrontEnvelope, allocatedKernelEnvelope]
    gcongr
  have hslice : progressionSliceLengthLog D (allocatedAffineReferenceAccuracyLog m D P Prho Pk target) F T ≤
      progressionSliceLengthLog Q (Q + 1 + affineReferenceCoefficientLog Q ((Q + b) ^ b) + 4) Q Q := by
    dsimp only [progressionSliceLengthLog, scalarCubeRiemannLog]
    gcongr
  have hL0 := (allocatedAffineLengthLog_bounds m hD hP hr hk ht hF hT).2.2.1
  have hL : allocatedAffineLengthLog m D P Prho Pk target F T ≤
      (m : ℝ) * allocatedFrontEnvelope m Q Q (Q + 1 + coefficientReplacementErrorLog Q ((Q + b) ^ b)) +
        progressionSliceLengthLog Q (Q + 1 + affineReferenceCoefficientLog Q ((Q + b) ^ b) + 4) Q Q := by
    exact add_le_add (mul_le_mul_of_nonneg_left hfront (Nat.cast_nonneg _)) hslice
  have hmono : allocatedScaleLog (D + P + allocatedAffineLengthLog m D P Prho Pk target F T + 1) ≤
      allocatedAffineScalePolynomial m Q Q ((Q + b) ^ b) Q Q Q := by
    dsimp only [allocatedScaleLog, allocatedAffineScalePolynomial]
    gcongr
  apply hmono.trans
  simpa [poly, X, allocatedAffineScalePolynomial, allocatedFrontEnvelope, allocatedKernelEnvelope,
    kernelInverseEnvelope, kernelGeometryEnvelope, coefficientReplacementErrorLog,
    affineReferenceCoefficientLog, progressionSliceLengthLog, scalarCubeRiemannLog,
    Polynomial.eval₂_pow] using hbound Q hQ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedPerturbativeSeedPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem slicedPrincipalBoundaryRadius_inverse_le_exp (N : ℕ) {η P : ℝ}
    (hη : 0 < η) (hP : 0 ≤ P) (hN : (N : ℝ) + 1 ≤ Real.exp P)
    (hηP : η⁻¹ ≤ Real.exp P) :
    (slicedPrincipalBoundaryRadius N η)⁻¹ ≤ Real.exp (2 * P + 4) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc
      _ = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  unfold slicedPrincipalBoundaryRadius
  apply inv_min_le_of_inv_le
  · norm_num
    have he := Real.exp_le_exp.mpr (show 4 ≤ 2 * P + 4 by linarith)
    linarith [Real.add_one_le_exp (4 : ℝ)]
  · calc
      (η / (16 * ((N : ℝ) + 1)))⁻¹ = 16 * ((N : ℝ) + 1) * η⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 4 * Real.exp P * Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem slicedPrincipalMinor_inverse_le_exp (N m : ℕ) {a δ η P : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hη : 0 < η) (hP : 0 ≤ P)
    (hN : (N : ℝ) + 1 ≤ Real.exp P) (haP : a⁻¹ ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P) :
    (a * δ * (δ * slicedPrincipalBoundaryRadius N η) ^ m)⁻¹ ≤
      Real.exp (2 * P + (3 * P + 4) * m) := by
  have haInv : 0 < a⁻¹ := inv_pos.mpr ha
  have hr := (slicedPrincipalBoundaryRadius_spec N hη).1
  have hrP := slicedPrincipalBoundaryRadius_inverse_le_exp N hη hP hN hηP
  calc
    _ = (a⁻¹ * δ⁻¹) * (δ⁻¹ * (slicedPrincipalBoundaryRadius N η)⁻¹) ^ m := by
      simp only [mul_inv_rev]
      ring
    _ ≤ (Real.exp P * Real.exp P) * (Real.exp P * Real.exp (2 * P + 4)) ^ m := by gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

theorem slicedPrincipalComparisonBudget_le_exp (N m : ℕ) {C A r κ P : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hr : 0 < r) (hκ : 0 < κ) (hP : 0 ≤ P)
    (hN : (N : ℝ) ≤ Real.exp P) (hm : (m : ℝ) ≤ Real.exp P)
    (hCP : C ≤ Real.exp P) (hAP : A ≤ Real.exp P)
    (hrP : r⁻¹ ≤ Real.exp P) (hκP : κ⁻¹ ≤ Real.exp P) :
    slicedPrincipalComparisonBudget N m C A r κ ≤ Real.exp (8 * P + 5) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : (N : ℝ) * (N * ((m : ℝ) * ((m : ℝ) * C))) ≤ Real.exp (5 * P) := by
    calc
      _ ≤ Real.exp P * (Real.exp P * (Real.exp P * (Real.exp P * Real.exp P))) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hH1 : (N : ℝ) * (N * ((m : ℝ) * ((m : ℝ) * C))) + 1 ≤ Real.exp (5 * P + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ (by positivity : 0 ≤ 5 * P) hH
  have hS : 2 * κ⁻¹ * (2 * (N : ℝ) ^ 2 * A / r) ≤ Real.exp (5 * P + 2) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 1 * Real.exp P * (Real.exp 1 * (Real.exp P)^2 * Real.exp P * Real.exp P) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; ring
  have hT : (N : ℝ) * ((2 * κ⁻¹)^2 * (N * (N * ((m : ℝ) * ((m : ℝ) * C))) + 1)) ≤
      Real.exp (8 * P + 3) := by
    calc
      _ ≤ Real.exp P * ((Real.exp 1 * Real.exp P)^2 * Real.exp (5 * P + 1)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1; ring
  have hS' := hS.trans (Real.exp_le_exp.mpr (show 5 * P + 2 ≤ 8 * P + 3 by linarith))
  have hsum : 2 * κ⁻¹ * (2 * (N : ℝ)^2 * A / r) +
      N * ((2 * κ⁻¹)^2 * (N * (N * ((m : ℝ) * ((m : ℝ) * C))) + 1)) ≤ Real.exp (8 * P + 4) := by
    calc
      _ ≤ 2 * Real.exp (8 * P + 3) := by linarith
      _ ≤ Real.exp 1 * Real.exp (8 * P + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hb := one_add_le_exp_succ (by positivity : 0 ≤ 8 * P + 4) hsum
  rw [show 8 * P + 4 + 1 = 8 * P + 5 by ring] at hb
  simpa only [slicedPrincipalComparisonBudget, ← add_assoc] using hb

end Erdos3

end

section

namespace Erdos3

noncomputable def slicedPrincipalComparisonBudgetLog (D : ℝ) (m : ℕ)
    (P Rlog Klog : ℝ) : ℝ :=
  8 * (D + (m : ℝ) + P + Rlog + Klog + 8)

theorem slicedPrincipalComparisonBudget_le_exp_of_separate_logs (N m : ℕ)
    {D A r κ P Rlog Klog : ℝ}
    (hD : 0 ≤ D) (hN : (N : ℝ) ≤ D) (hA : 0 ≤ A)
    (hr : 0 < r) (hκ : 0 < κ)
    (hP : 0 ≤ P) (hRlog : 0 ≤ Rlog) (hKlog : 0 ≤ Klog)
    (hAP : A ≤ Real.exp P) (hrR : r⁻¹ ≤ Real.exp Rlog)
    (hκK : κ⁻¹ ≤ Real.exp Klog) :
    slicedPrincipalComparisonBudget N m 1 A r κ ≤
      Real.exp (slicedPrincipalComparisonBudgetLog D m P Rlog Klog) := by
  let H := D + (m : ℝ) + P + Rlog + Klog
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hDH : D ≤ H := by dsimp [H]; linarith
  have hmH : (m : ℝ) ≤ H := by dsimp [H]; linarith
  have hPH : P ≤ H := by dsimp [H]; linarith
  have hRH : Rlog ≤ H := by dsimp [H]; linarith
  have hKH : Klog ≤ H := by dsimp [H]; linarith
  have hNexp : (N : ℝ) ≤ Real.exp H :=
    hN.trans (hDH.trans (by linarith [Real.add_one_le_exp H]))
  have hmexp : (m : ℝ) ≤ Real.exp H :=
    hmH.trans (by linarith [Real.add_one_le_exp H])
  have h := slicedPrincipalComparisonBudget_le_exp N m zero_le_one hA hr hκ hH
    hNexp hmexp (Real.one_le_exp hH) (hAP.trans (Real.exp_le_exp.mpr hPH))
    (hrR.trans (Real.exp_le_exp.mpr hRH)) (hκK.trans (Real.exp_le_exp.mpr hKH))
  apply h.trans (Real.exp_le_exp.mpr ?_)
  dsimp [H, slicedPrincipalComparisonBudgetLog]
  linarith

end Erdos3

end

section

namespace Erdos3

theorem slicedEndpointUniformScale_inverse_le_exp (N O m : ℕ)
    {a δ A η P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) (hP : 0 ≤ P)
    (hN : (N : ℝ) + 1 ≤ Real.exp P) (hO : (O : ℝ) ≤ Real.exp P) (hm : (m : ℝ) ≤ Real.exp P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hAP : A ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P) :
    let L := (3 * P + 4) * m + 5 * P + 10
    (slicedPolynomialScale N O N m m 1 1 a δ A η)⁻¹ ≤ Real.exp (48 * L + 2 * P + 2 * m + 47) := by
  let L := (3 * P + 4) * m + 5 * P + 10
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hPL : P ≤ L := by dsimp [L]; nlinarith
  have hLP : Real.exp P ≤ Real.exp L := Real.exp_le_exp.mpr hPL
  let r := slicedPrincipalBoundaryRadius N η
  let κ := a * δ * (δ * r)^m
  have hr : 0 < r := (slicedPrincipalBoundaryRadius_spec N hη).1
  have hκ : 0 < κ := mul_pos (mul_pos ha hδ) (pow_pos (mul_pos hδ hr) _)
  have hN0 : (N : ℝ) ≤ Real.exp P := by linarith
  have hrL : r⁻¹ ≤ Real.exp L :=
    (slicedPrincipalBoundaryRadius_inverse_le_exp N hη hP hN hηP).trans
      (Real.exp_le_exp.mpr (by dsimp [L]; nlinarith))
  have hκL : κ⁻¹ ≤ Real.exp L :=
    (slicedPrincipalMinor_inverse_le_exp N m ha hδ hη hP hN haP hδP hηP).trans
      (Real.exp_le_exp.mpr (by dsimp [L]; nlinarith))
  let Q := slicedPrincipalComparisonBudget N m 1 A r κ
  have hQ : 0 ≤ Q := slicedPrincipalComparisonBudget_nonneg N m zero_le_one hA hr hκ
  have hQL : Q ≤ Real.exp (8 * L + 5) := slicedPrincipalComparisonBudget_le_exp N m
    zero_le_one hA hr hκ hL (hN0.trans hLP) (hm.trans hLP)
    (Real.one_le_exp_iff.mpr hL) (hAP.trans hLP) hrL hκL
  have hLS : L ≤ 8 * L + 6 := by linarith
  have hPS : P ≤ 8 * L + 6 := hPL.trans hLS
  have hhalf : (η / 2)⁻¹ ≤ Real.exp (8 * L + 6) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * η⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 1 * Real.exp P := by gcongr
      _ = Real.exp (P + 1) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have ht : (slicedPrincipalC2Tolerance N O m 1 a δ A η)⁻¹ ≤ Real.exp (48 * L + 44) := by
    have he := polynomialPerturbationScale_inverse_le_exp (inv_nonneg.mpr hκ.le) zero_le_one hQ
      (half_pos hη) (show 0 ≤ 8 * L + 6 by positivity) O
      (hO.trans (Real.exp_le_exp.mpr hPS))
      (hκL.trans (Real.exp_le_exp.mpr hLS))
      (Real.one_le_exp_iff.mpr (by positivity))
      (hQL.trans (Real.exp_le_exp.mpr (by linarith))) hhalf
    change (slicedPrincipalC2Tolerance N O m 1 a δ A η)⁻¹ ≤ Real.exp (6 * (8 * L + 6) + 8) at he
    convert he using 1
    congr 1
    ring
  have hM : polynomialMassC2Budget N m 1 ≤ Real.exp (2 * P + 2 * m + 2) := by
    simpa only [add_zero] using polynomialMassC2Budget_le_exp N m hP zero_le_one hN0
      (show (1 : ℝ) ≤ Real.exp 0 by simp)
  have hM1 := one_add_le_exp_succ (show 0 ≤ 2 * P + 2 * m + 2 by positivity) hM
  have htpos := (slicedPrincipalC2Tolerance_pos_le_one N O m zero_le_one ha hδ hA hη).1
  change (slicedPolynomialScale N O N m m 1 1 a δ A η)⁻¹ ≤ _
  rw [slicedPolynomialScale, inv_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp (2 * P + 2 * m + 2 + 1) * Real.exp (48 * L + 44) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem slicedEndpointUniformScale_log_inverse_le (N O m : ℕ)
    {a δ A η P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) (hP : 0 ≤ P)
    (hN : (N : ℝ) + 1 ≤ Real.exp P) (hO : (O : ℝ) ≤ Real.exp P) (hm : (m : ℝ) ≤ Real.exp P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hAP : A ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P) :
    Real.log (slicedPolynomialScale N O N m m 1 1 a δ A η)⁻¹ ≤
      48 * ((3 * P + 4) * m + 5 * P + 10) + 2 * P + 2 * m + 47 := by
  have ht := (slicedEndpointUniformScale_spec N O m ha hδ hA hη).1
  exact (Real.log_le_log (inv_pos.mpr ht)
    (slicedEndpointUniformScale_inverse_le_exp N O m ha hδ hA hη hP hN hO hm haP hδP hAP hηP)).trans_eq
    (Real.log_exp _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {D : Type*} [Fintype D] (B : D → Type*) [∀ d, Fintype (B d)]

theorem unitProfilePrincipalLowerBound_inv_le_exp {C : ℝ}
    (hsize : ((∑ d, Fintype.card (B d) : ℕ) : ℝ) ≤ C) :
    (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp (C + 4) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hcard : ((∑ d, Fintype.card (B d) : ℕ) : ℝ) + 1 ≤ Real.exp C := by
    linarith [Real.add_one_le_exp C]
  simp only [unitProfilePrincipalLowerBound, one_div, inv_inv]
  calc
    _ ≤ Real.exp 3 * Real.exp C :=
      mul_le_mul h8 hcard (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (C + 3) := by rw [← Real.exp_add, add_comm]
    _ ≤ Real.exp (C + 4) := Real.exp_le_exp.mpr (by linarith)

theorem principalBlock_card_le_input_card (F : D → Type*) [∀ d, Fintype (F d)]
    (hF : ∀ d, 1 ≤ Fintype.card (F d)) :
    (∑ d, Fintype.card (B d)) ≤ Fintype.card (Σ d, B d × F d) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro d _
  rw [Fintype.card_prod]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Fintype.card (B d)) (hF d)

theorem unitProfilePrincipalLowerBound_inv_le_exp_of_input_card
    (F : D → Type*) [∀ d, Fintype (F d)]
    (hF : ∀ d, 1 ≤ Fintype.card (F d)) {C : ℝ}
    (hsize : (Fintype.card (Σ d, B d × F d) : ℝ) ≤ C) :
    (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp (C + 4) := by
  apply unitProfilePrincipalLowerBound_inv_le_exp B
  apply le_trans _ hsize
  exact_mod_cast principalBlock_card_le_input_card B F hF

namespace VectorPolynomial

theorem allocatedUnitProfilePrincipalLowerBound_inv_le_exp
    {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] {C : ℝ}
    (hsize : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ C) :
    (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp (C + 4) := by
  exact unitProfilePrincipalLowerBound_inv_le_exp_of_input_card B
    (fun a => Fin (layerSamplerDegree I n a))
    (fun a => by
      rw [Fintype.card_fin]
      exact Nat.succ_le_succ (Nat.zero_le _)) hsize

end VectorPolynomial

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬short a},
  B (Subtype.val a) × Fin (degree (Subtype.val a)))

theorem allocatedOriginalSampleLiftLip_eq_card :
    allocatedOriginalSampleLiftLip B U basis S = (Fintype.card Input : ℝ≥0) * m := rfl

theorem allocatedOriginalSampleLiftLip_coe_eq_card :
    (allocatedOriginalSampleLiftLip B U basis S : ℝ) =
      (Fintype.card Input : ℝ) * (m : ℝ) := by
  simp only [allocatedOriginalSampleLiftLip, NNReal.coe_mul, NNReal.coe_natCast]

theorem allocatedOriginalSampleFullSliceLip_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    allocatedOriginalSampleFullSliceLip B U basis S t ≤
      2 * allocatedOriginalSampleLiftLip B U basis S := by
  unfold allocatedOriginalSampleFullSliceLip
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat,
    abs_of_nonneg ht0, Real.coe_toNNReal t ht0]
  linarith

theorem allocatedOriginalSampleFullSliceLip_coe_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (allocatedOriginalSampleFullSliceLip B U basis S t : ℝ) ≤
      2 * (allocatedOriginalSampleLiftLip B U basis S : ℝ) := by
  exact_mod_cast allocatedOriginalSampleFullSliceLip_le_two B U basis S ht0 ht1

theorem allocatedOriginalSampleLiftInput_card_le_allAxis :
    Fintype.card Input ≤ Fintype.card (PrincipalTupleIndex B degree) := by
  simp only [PrincipalTupleIndex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_le_sum_of_injOn Subtype.val
    (fun _ _ _ _ h => Subtype.val_injective h) (Finset.subset_univ _)
  · intro a _
    exact le_rfl
  · intro a _ _
    exact Nat.zero_le _

theorem allocatedOriginalSampleLiftLip_le_fullInputCount :
    allocatedOriginalSampleLiftLip B U basis S ≤
      (Fintype.card (PrincipalTupleIndex B degree) : ℝ≥0) * m := by
  rw [allocatedOriginalSampleLiftLip_eq_card]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast allocatedOriginalSampleLiftInput_card_le_allAxis B U basis S

theorem allocatedOriginalSampleLiftLip_coe_le_allAxis :
    (allocatedOriginalSampleLiftLip B U basis S : ℝ) ≤
      (Fintype.card (PrincipalTupleIndex B degree) : ℝ) * (m : ℝ) := by
  exact_mod_cast allocatedOriginalSampleLiftLip_le_fullInputCount B U basis S

theorem allocatedOriginalSampleLiftLip_le_exp_of_allAxis {P : ℝ}
    (hcount : (Fintype.card (PrincipalTupleIndex B degree) : ℝ) * (m : ℝ) ≤ P) :
    (allocatedOriginalSampleLiftLip B U basis S : ℝ) ≤ Real.exp P := by
  exact (allocatedOriginalSampleLiftLip_coe_le_allAxis B U basis S).trans
    (hcount.trans (by linarith [Real.add_one_le_exp P]))

theorem allocatedOriginalSampleFullSliceLip_le_two_exp_of_allAxis
    {P t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcount : (Fintype.card (PrincipalTupleIndex B degree) : ℝ) * (m : ℝ) ≤ P) :
    (allocatedOriginalSampleFullSliceLip B U basis S t : ℝ) ≤ 2 * Real.exp P :=
  (allocatedOriginalSampleFullSliceLip_coe_le_two B U basis S ht0 ht1).trans
    (mul_le_mul_of_nonneg_left
      (allocatedOriginalSampleLiftLip_le_exp_of_allAxis B U basis S hcount) (by norm_num))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def fixedPathPerturbationLog (D P E : ℝ) (m : ℕ) : ℝ :=
  let Q := D + P + E + m + 2
  48 * ((3 * Q + 4) * m + 5 * Q + 10) + 2 * Q + 2 * m + 47

theorem fixedPathPerturbationLog_nonneg {D P E : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (m : ℕ) :
    0 ≤ fixedPathPerturbationLog D P E m := by
  unfold fixedPathPerturbationLog
  positivity

theorem fixedPathPerturbation_scale_lower
    (N O m : ℕ) {D P E a A η : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hO : (O : ℝ) ≤ D)
    (ha : 0 < a) (hA : 0 ≤ A) (hη : 0 < η)
    (haP : a⁻¹ ≤ Real.exp P) (hAP : A ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E) :
    Real.exp (-fixedPathPerturbationLog D P E m) ≤
      slicedPolynomialScale N O N m m 1 1 a (1 / 2) A η := by
  let Q := D + P + E + m + 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hDQ : D ≤ Q := by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hPQ : P ≤ Q := by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hEQ : E ≤ Q := by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmQ : (m : ℝ) ≤ Q := by dsimp only [Q]; linarith
  have hNQ : (N : ℝ) + 1 ≤ Real.exp Q :=
    ((show (N : ℝ) + 1 ≤ D + 1 by linarith).trans
      (Real.add_one_le_exp D)).trans (Real.exp_le_exp.mpr hDQ)
  have hOQ : (O : ℝ) ≤ Real.exp Q :=
    hO.trans ((by linarith [Real.add_one_le_exp D] : D ≤ Real.exp D).trans
      (Real.exp_le_exp.mpr hDQ))
  have hmexp : (m : ℝ) ≤ Real.exp Q :=
    (by linarith [Real.add_one_le_exp (m : ℝ)] : (m : ℝ) ≤ Real.exp m).trans
      (Real.exp_le_exp.mpr hmQ)
  have hδQ : (1 / 2 : ℝ)⁻¹ ≤ Real.exp Q := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    norm_num only [one_div, inv_inv]
    exact htwo.trans (Real.exp_le_exp.mpr (by dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hi := slicedEndpointUniformScale_inverse_le_exp N O m ha (by norm_num) hA hη hQ
    hNQ hOQ hmexp (haP.trans (Real.exp_le_exp.mpr hPQ)) hδQ
    (hAP.trans (Real.exp_le_exp.mpr hPQ)) (hηE.trans (Real.exp_le_exp.mpr hEQ))
  have hs := (slicedEndpointUniformScale_spec N O m ha (by norm_num : (0 : ℝ) < 1 / 2) hA hη).1
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hs (by simpa only [fixedPathPerturbationLog, Q] using hi)

theorem fixedPathPerturbation_tail
    (N O m : ℕ) {D P E a A η : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hO : (O : ℝ) ≤ D)
    (ha : 0 < a) (hA : 0 ≤ A) (hη : 0 < η)
    (haP : a⁻¹ ≤ Real.exp P) (hAP : A ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {N' O' : ℕ} (hNN : N' ≤ N) (hOO : O' ≤ O) {t : ℝ}
    (ht : |t| ≤ Real.exp (-fixedPathPerturbationLog D P E m)) :
    |t| * polynomialMassC2Budget N' m 1 ≤
      slicedPrincipalC2Tolerance N' O' m 1 a (1 / 2) A η :=
  (slicedEndpointUniformScale_spec N O m ha (by norm_num) hA hη).2.2 N' O' hNN hOO t
    (ht.trans (fixedPathPerturbation_scale_lower N O m hD hP hE hN hO ha hA hη haP hAP hηE))

theorem fixedPathPerturbation_tolerance_ratio_lower
    (N O m : ℕ) {D P E a A η : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hO : (O : ℝ) ≤ D)
    (ha : 0 < a) (hA : 0 ≤ A) (hη : 0 < η)
    (haP : a⁻¹ ≤ Real.exp P) (hAP : A ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {N' O' : ℕ} (hNN : N' ≤ N) (hOO : O' ≤ O) :
    Real.exp (-fixedPathPerturbationLog D P E m) ≤
      slicedPrincipalC2Tolerance N' O' m 1 a (1 / 2) A η /
        polynomialMassC2Budget N' m 1 := by
  apply (le_div_iff₀ (by unfold polynomialMassC2Budget; positivity)).mpr
  simpa only [abs_of_pos (Real.exp_pos _)] using
    fixedPathPerturbation_tail N O m hD hP hE hN hO ha hA hη haP hAP hηE hNN hOO
      (t := Real.exp (-fixedPathPerturbationLog D P E m)) (by rw [abs_of_pos (Real.exp_pos _)])

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}

theorem allocatedFixedPathPerturbation_tail_uniform
    {D P E η : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η)
    (haP : (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {t : ℝ} (ht : |t| ≤ Real.exp (-fixedPathPerturbationLog D P E m))
    (S : LayerSamplerScale (G := G) B U basis R σ) :
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    |t| * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) (1 / 2) A η := by
  intro active inputs
  exact fixedPathPerturbation_tail
    (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))
    (Fintype.card (LayerSamplerAxis I n)) m hD hP hE hInput hAxis
    (unitProfilePrincipalLowerBound_pos B) A.coe_nonneg hη haP hAP hηE
    (allocatedOriginalSampleLiftInput_card_le_allAxis B U basis S)
    (Fintype.card_subtype_le _) ht

theorem allocatedFixedPathPerturbation_ratio_lower_uniform
    {D P E η : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η)
    (haP : (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    (S : LayerSamplerScale (G := G) B U basis R σ) :
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    Real.exp (-fixedPathPerturbationLog D P E m) ≤
      slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) (1 / 2) A η /
          polynomialMassC2Budget (Fintype.card inputs) m 1 := by
  intro active inputs
  exact fixedPathPerturbation_tolerance_ratio_lower
    (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))
    (Fintype.card (LayerSamplerAxis I n)) m hD hP hE hInput hAxis
    (unitProfilePrincipalLowerBound_pos B) A.coe_nonneg hη haP hAP hηE
    (allocatedOriginalSampleLiftInput_card_le_allAxis B U basis S)
    (Fintype.card_subtype_le _)

theorem allocatedFixedPathPerturbation_tail_of_inputCount
    {D P E η : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η) (hAP : (A : ℝ) ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {t : ℝ} (ht : |t| ≤ Real.exp (-fixedPathPerturbationLog D (D + P + 4) E m))
    (S : LayerSamplerScale (G := G) B U basis R σ) :
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    |t| * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) (1 / 2) A η := by
  exact allocatedFixedPathPerturbation_tail_uniform B U basis hD (by positivity) hE
    hInput hAxis A hη
    ((allocatedUnitProfilePrincipalLowerBound_inv_le_exp B hInput).trans
      (Real.exp_le_exp.mpr (by linarith)))
    (hAP.trans (Real.exp_le_exp.mpr (by linarith))) hηE ht S

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedPerturbativeSeed_power_budget (m inputPower : ℕ) :
    ∃ outputPower : ℕ, 2 ≤ outputPower ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ D pRadius Ptail Prho Pk target F Tmod Ppert Epert : ℝ,
        D ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        pRadius ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        Ptail ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        Prho ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        Pk ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        target ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        F ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        Tmod ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        Ppert ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        Epert ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        let Qσ := fixedPathPerturbationLog D (D + Ppert + 4) Epert m
        let Pscale := pRadius + Ptail + Qσ
        let lengthLog := allocatedAffineLengthLog m D Pscale Prho Pk target F Tmod
        let Pseed := allocatedScaleLog (D + Pscale + lengthLog + 1)
        Qσ ∈ Set.Icc 0 ((p + 2) ^ outputPower) ∧
        Pscale ∈ Set.Icc 0 ((p + 2) ^ outputPower) ∧
        Pseed ∈ Set.Icc 0 ((p + 2) ^ outputPower) := by
  obtain ⟨A, _, hseed⟩ := exists_allocatedAffineScaleLog_bound m
  let T : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower
  let B : Polynomial ℕ := 4 * T + Polynomial.C m + 6
  let sigma : Polynomial ℕ := 48 * ((3 * B + 4) * Polynomial.C m + 5 * B + 10) +
    2 * B + 2 * Polynomial.C m + 47
  let scale : Polynomial ℕ := 2 * T + sigma
  let bound : Polynomial ℕ := sigma + scale + (6 * T + scale + Polynomial.C A) ^ A
  obtain ⟨outputPower, houtputPower, hbound⟩ := exists_natPolynomial_fixed_power_budget bound
  refine ⟨outputPower, houtputPower, ?_⟩
  intro p hp D pRadius Ptail Prho Pk target F Tmod Ppert Epert
    hD hRadius hTail hRho hK hTarget hF hTmod hPert hEpert Qσ Pscale lengthLog Pseed
  let t := (p + 2) ^ inputPower
  let b := 4 * t + (m : ℝ) + 6
  let sigmaBound := 48 * ((3 * b + 4) * (m : ℝ) + 5 * b + 10) + 2 * b + 2 * m + 47
  let scaleBound := 2 * t + sigmaBound
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hSigmaBound : 0 ≤ sigmaBound := by dsimp [sigmaBound]; positivity
  have hScaleBound : 0 ≤ scaleBound := by dsimp [scaleBound]; positivity
  have hPert0 : 0 ≤ D + Ppert + 4 := by linarith [hD.1, hPert.1]
  have hσ : 0 ≤ Qσ := fixedPathPerturbationLog_nonneg hD.1 hPert0 hEpert.1 m
  have hσB : Qσ ≤ sigmaBound := by
    have hinner : D + (D + Ppert + 4) + Epert + (m : ℝ) + 2 ≤ b := by
      dsimp [b, t]
      linarith [hD.2, hPert.2, hEpert.2]
    dsimp only [Qσ, fixedPathPerturbationLog, sigmaBound]
    gcongr
  have hscale : 0 ≤ Pscale := add_nonneg (add_nonneg hRadius.1 hTail.1) hσ
  have hscaleB : Pscale ≤ scaleBound := by
    dsimp [Pscale, scaleBound, t]
    linarith [hRadius.2, hTail.2]
  have hLength : 0 ≤ lengthLog :=
    (allocatedAffineLengthLog_bounds m hD.1 hscale hRho.1 hK.1 hTarget.1 hF.1 hTmod.1).2.2.1
  have hSeed : 0 ≤ Pseed := allocatedScaleLog_nonneg (by linarith [hD.1])
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hSeedB : Pseed ≤ (6 * t + scaleBound + A) ^ A := by
    apply (hseed D Pscale Prho Pk target F Tmod hD.1 hscale hRho.1 hK.1
      hTarget.1 hF.1 hTmod.1).trans
    apply pow_le_pow_left₀ (by linarith [hD.1, hRho.1, hK.1, hTarget.1, hF.1, hTmod.1])
    dsimp [t]
    linarith [hD.2, hRho.2, hK.2, hTarget.2, hF.2, hTmod.2]
  have hmajor : sigmaBound + scaleBound + (6 * t + scaleBound + A) ^ A ≤
      (p + 2) ^ outputPower := by
    simpa [bound, scale, sigma, B, T, t, b, sigmaBound, scaleBound,
      Polynomial.eval₂_pow] using hbound p hp
  have hlast : 0 ≤ (6 * t + scaleBound + A) ^ A := by positivity
  refine ⟨⟨hσ, ?_⟩, ⟨hscale, ?_⟩, ⟨hSeed, ?_⟩⟩ <;> linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlicedUniformTailTolerance
noncomputable section
namespace OAI

section

namespace Erdos3

theorem slicedEndpointUniformScale_exp_lower (N O m : ℕ)
    {a δ A η P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) (hP : 0 ≤ P)
    (hN : (N : ℝ) + 1 ≤ Real.exp P) (hO : (O : ℝ) ≤ Real.exp P) (hm : (m : ℝ) ≤ Real.exp P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hAP : A ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P) :
    Real.exp (-(48 * ((3 * P + 4) * m + 5 * P + 10) + 2 * P + 2 * m + 47)) ≤
      slicedPolynomialScale N O N m m 1 1 a δ A η := by
  have hpos := (slicedEndpointUniformScale_spec N O m ha hδ hA hη).1
  have hinv := slicedEndpointUniformScale_inverse_le_exp N O m
    ha hδ hA hη hP hN hO hm haP hδP hAP hηP
  have h := one_div_le_one_div_of_le (inv_pos.mpr hpos) hinv
  simpa only [one_div, inv_inv, ← Real.exp_neg] using h

theorem slicedEndpointUniformScale_exp_lower_div (N O m : ℕ)
    {a δ A η P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) (hP : 0 ≤ P)
    (hN : (N : ℝ) + 1 ≤ Real.exp P) (hO : (O : ℝ) ≤ Real.exp P) (hm : (m : ℝ) ≤ Real.exp P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hAP : A ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P) :
    Real.exp (-(48 * ((3 * P + 4) * m + 5 * P + 10) + 2 * P + 2 * m + 47)) ≤
      slicedPrincipalC2Tolerance N O m 1 a δ A η / (1 + polynomialMassC2Budget N m 1) :=
  slicedEndpointUniformScale_exp_lower N O m ha hδ hA hη hP hN hO hm haP hδP hAP hηP

theorem slicedEndpointUniformScale_exp_tail_tolerance (N O m : ℕ)
    {a δ A η P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η) (hP : 0 ≤ P)
    (hN : (N : ℝ) + 1 ≤ Real.exp P) (hO : (O : ℝ) ≤ Real.exp P) (hm : (m : ℝ) ≤ Real.exp P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hAP : A ≤ Real.exp P) (hηP : η⁻¹ ≤ Real.exp P)
    (N' O' : ℕ) (hN' : N' ≤ N) (hO' : O' ≤ O) :
    Real.exp (-(48 * ((3 * P + 4) * m + 5 * P + 10) + 2 * P + 2 * m + 47)) *
        polynomialMassC2Budget N' m 1 ≤
      slicedPrincipalC2Tolerance N' O' m 1 a δ A η := by
  have hs := slicedEndpointUniformScale_exp_lower N O m
    ha hδ hA hη hP hN hO hm haP hδP hAP hηP
  have h := (slicedEndpointUniformScale_spec N O m ha hδ hA hη).2.2 N' O' hN' hO'
    (Real.exp (-(48 * ((3 * P + 4) * m + 5 * P + 10) + 2 * P + 2 * m + 47)))
    (by simpa only [abs_of_pos (Real.exp_pos _)] using hs)
  simpa only [abs_of_pos (Real.exp_pos _)] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSlicedProxyLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "Output" => (Σ _e : Row, Unit)

theorem allocatedSlicedOneCube_uniform_density_comparison
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hx : ∀ g, IntegerScalarCube S.value (fun j => (x g j : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun a => (u j a : ℤ)))
    {a δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hσ : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a δ A η)
    (φ : (Output → ℝ) → ℝ) (hφ : Measurable φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    |(∫ y, allocatedSlicedAveragedIdealDensity B U basis S hB lower width y *
          φ (fun o => R o.1.2.val.1 * y o)) -
      ∫ p, φ (allocatedSlicedOneCubeEndpointMap B U basis S x u lower width p.1 p.2)
        ∂(unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint)| ≤ η := by
  let t := slicedPolynomialScale N O N m m 1 1 a δ A η
  have ht := slicedEndpointUniformScale_spec N O m ha hδ A.coe_nonneg hη
  have hsmall := ht.2.2 (Fintype.card Endpoint) (Fintype.card Row) hN hO t (le_of_eq (abs_of_pos ht.1))
  have hb (j : {a // ¬grid a}) : Nonempty (B j.val) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num : 0 < 4) (hB j))
  let b := fun j : {a // ¬grid a} => Classical.choice (hb j)
  have hcomp := allocatedSlicedOneCubeEndpoint_average_comparison B U basis S x u lower width hwidth
    hx hu b ha hδ hδone hη hprincipal (fun j l => hw j (b j, l)) (fun j l => hl j (b j, l))
    A hA ht.1 hσ hsmall (fun p => φ p.2) (hφ.comp measurable_snd) (fun p => hφone p.2)
  let Φ : (Output → ℝ) → ℝ := fun y => φ (fun o => R o.1.2.val.1 * y o)
  have hΦ : Measurable Φ := hφ.comp (Measurable.of_eval (fun o => measurable_const.mul (measurable_pi_apply o)))
  have hd := allocatedSlicedAveragedIdealDensity_law_probability B U basis S hB lower width ha hδ hprincipal hw hl
  have hm : Measurable (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) :=
    (allocatedSlicedConditionalIdealDensity_measurable B U basis S hB lower width).stronglyMeasurable.integral_prod_left'.measurable
  have he := mappedTest_eq_density
    ((unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint)) volume
    (fun p => allocatedSlicedNormalizedIdeal B U basis S lower width p.1 p.2)
    (allocatedSlicedNormalizedIdeal_measurable B U basis S lower width)
    (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) hm hd.2.1 hd.1 Φ hΦ
  change (∫ p, φ (allocatedSlicedOneCubeIdeal B U basis S lower width p.1 p.2)
      ∂(unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint)) =
    ∫ y, allocatedSlicedAveragedIdealDensity B U basis S hB lower width y *
      φ (fun o => R o.1.2.val.1 * y o) at he
  rw [he] at hcomp
  exact hcomp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [decidableB : ∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def allocatedSlicedLongJetDensity (y : Endpoint → ℝ) : (Jet → ℝ) → ℝ :=
  allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA
    (oneCubeSlicedParameter degree grid lower width y)

noncomputable def allocatedSlicedLongJetProxy : (Jet → ℝ) → ℝ :=
  densityMixture (unitBoxMeasure Endpoint) (allocatedSlicedLongJetDensity B U basis S x u s hA lower width)

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)

include hR hσ hσ1 in
omit decidableB in
theorem allocatedSlicedLongJetDensity_measurable [∀ a, DecidableEq (B a)] :
    Measurable (Function.uncurry (allocatedSlicedLongJetDensity B U basis S x u s hA lower width)) := by
  have hd := allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u (fun _ => id) s hA hσ1
  have hy := oneCubeSlicedParameter_measurable degree grid lower width
  have hin : Measurable (fun p : (Endpoint → ℝ) × (Jet → ℝ) =>
      (oneCubeSlicedParameter degree grid lower width p.1, p.2)) :=
    (hy.comp measurable_fst).prodMk measurable_snd
  have he := hd.comp hin
  exact he

include hR hσ hσ1 in
omit decidableB in
theorem allocatedSlicedLongJetDensity_probability [∀ a, DecidableEq (B a)] (y : Endpoint → ℝ) :
    (∀ z, 0 ≤ allocatedSlicedLongJetDensity B U basis S x u s hA lower width y z) ∧
    Integrable (allocatedSlicedLongJetDensity B U basis S x u s hA lower width y) ∧
    (∫ z, allocatedSlicedLongJetDensity B U basis S x u s hA lower width y z) = 1 :=
  allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u (fun _ => id) s hA hσ1 _

omit decidableB in
theorem allocatedSlicedLongJetMap_measurable [∀ a, DecidableEq (B a)] :
    Measurable (fun p : (Endpoint → ℝ) × (Coeff → ℝ) =>
      allocatedNormalizedLongJetMap B U basis S x u (fun _ => id)
        (oneCubeSlicedParameter degree grid lower width p.1) p.2) := by
  have hm := allocatedNormalizedLongJetMap_measurable B U basis S x u
    (O := fun _ => Finset (Fin 1)) (fun _ => id)
  have hy := oneCubeSlicedParameter_measurable degree grid lower width
  have hin : Measurable (fun p : (Endpoint → ℝ) × (Coeff → ℝ) =>
      (oneCubeSlicedParameter degree grid lower width p.1, p.2)) :=
    (hy.comp measurable_fst).prodMk measurable_snd
  have he := hm.comp hin
  exact he

include hR hσ hσ1 in
theorem allocatedSlicedLongJetProxy_image_law :
    ((unitBoxMeasure Endpoint).prod (unitCoefficientSource Coeff)).map
      (fun p => allocatedNormalizedLongJetMap B U basis S x u (fun _ => id)
        (oneCubeSlicedParameter degree grid lower width p.1) p.2) =
      realDensityMeasure volume (allocatedSlicedLongJetProxy B U basis S x u s hA lower width) := by
  have hm := allocatedSlicedLongJetMap_measurable B U basis S x u lower width
  have hd := allocatedSlicedLongJetDensity_measurable B U basis S x u s hA lower width hR hσ hσ1
  have hp := allocatedSlicedLongJetDensity_probability B U basis S x u s hA lower width hR hσ hσ1
  have hlaw (y : Endpoint → ℝ) := allocatedNormalizedLongJetDensity_unit_law
    B U basis hR hσ S x u (fun _ => id) s hA hσ1
      (oneCubeSlicedParameter degree grid lower width y)
  have he := densityMixture_image_law (unitBoxMeasure Endpoint) (unitCoefficientSource Coeff) volume
    _ hm (allocatedSlicedLongJetDensity B U basis S x u s hA lower width) hd hp hlaw
  exact he

include hR hσ hσ1 in
theorem allocatedSlicedLongJetProxy_probability :
    (∀ z, 0 ≤ allocatedSlicedLongJetProxy B U basis S x u s hA lower width z) ∧
    Integrable (allocatedSlicedLongJetProxy B U basis S x u s hA lower width) ∧
    (∫ z, allocatedSlicedLongJetProxy B U basis S x u s hA lower width z) = 1 :=
  densityMixture_probability_density _ _ _
    (allocatedSlicedLongJetDensity_measurable B U basis S x u s hA lower width hR hσ hσ1)
    (Filter.Eventually.of_forall
      (allocatedSlicedLongJetDensity_probability B U basis S x u s hA lower width hR hσ hσ1))

include hR hσ hσ1 in
theorem allocatedSlicedLongJetProxy_endpoint_test
    (φ : ((Σ _e : OneCubeActiveRow grid, Unit) → ℝ) → ℝ) (hφ : Measurable φ) :
    (∫ z, allocatedSlicedLongJetProxy B U basis S x u s hA lower width z *
        φ (oneCubeJointJetEndpoints grid z)) =
      ∫ p, φ (allocatedSlicedOneCubeEndpointMap B U basis S x u lower width p.1 p.2)
        ∂(unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint) := by
  have hm := allocatedSlicedLongJetMap_measurable B U basis S x u lower width
  have hd : Measurable (allocatedSlicedLongJetProxy B U basis S x u s hA lower width) :=
    (allocatedSlicedLongJetDensity_measurable B U basis S x u s hA lower width hR hσ hσ1).stronglyMeasurable.integral_prod_left'.measurable
  have hp := allocatedSlicedLongJetProxy_probability B U basis S x u s hA lower width hR hσ hσ1
  have ht := mappedTest_eq_density ((unitBoxMeasure Endpoint).prod (unitCoefficientSource Coeff)) volume
    _ hm _ hd hp.1
    (allocatedSlicedLongJetProxy_image_law B U basis S x u s hA lower width hR hσ hσ1)
    (φ ∘ oneCubeJointJetEndpoints grid) (hφ.comp (oneCubeJointJetEndpoints_measurable grid))
  exact ht.symm.trans (integral_prod_swap
    (fun p : (Endpoint → ℝ) × (Coeff → ℝ) =>
      φ (allocatedSlicedOneCubeEndpointMap B U basis S x u lower width p.2 p.1))).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedPathSlicedSourceErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators NNReal Classical

noncomputable def fixedPathSlicedPerturbationLog (D P Pslice E : ℝ) (m : ℕ) : ℝ :=
  fixedPathPerturbationLog D (P + Pslice) E m

theorem fixedPathSlicedPerturbationLog_nonneg {D P Pslice E : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hPslice : 0 ≤ Pslice) (hE : 0 ≤ E) (m : ℕ) :
    0 ≤ fixedPathSlicedPerturbationLog D P Pslice E m :=
  fixedPathPerturbationLog_nonneg hD (add_nonneg hP hPslice) hE m

theorem fixedPathSlicedPerturbation_tail
    (N O m : ℕ) {D P Pslice E a δ A η : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hPslice : 0 ≤ Pslice) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hO : (O : ℝ) ≤ D)
    (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp Pslice)
    (hAP : A ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {N' O' : ℕ} (hNN : N' ≤ N) (hOO : O' ≤ O) {t : ℝ}
    (ht : |t| ≤ Real.exp (-fixedPathSlicedPerturbationLog D P Pslice E m)) :
    |t| * polynomialMassC2Budget N' m 1 ≤
      slicedPrincipalC2Tolerance N' O' m 1 a δ A η := by
  let Q := D + (P + Pslice) + E + m + 2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hDQ : D ≤ Q := by dsimp only [Q]; linarith
  have hPQ : P ≤ Q := by dsimp only [Q]; linarith
  have hsQ : Pslice ≤ Q := by dsimp only [Q]; linarith
  have hEQ : E ≤ Q := by dsimp only [Q]; linarith
  have hmQ : (m : ℝ) ≤ Q := by dsimp only [Q]; linarith
  have hNQ : (N : ℝ) + 1 ≤ Real.exp Q :=
    ((show (N : ℝ) + 1 ≤ D + 1 by linarith).trans
      (Real.add_one_le_exp D)).trans (Real.exp_le_exp.mpr hDQ)
  have hOQ : (O : ℝ) ≤ Real.exp Q :=
    hO.trans ((by linarith [Real.add_one_le_exp D] : D ≤ Real.exp D).trans
      (Real.exp_le_exp.mpr hDQ))
  have hmexp : (m : ℝ) ≤ Real.exp Q :=
    (by linarith [Real.add_one_le_exp (m : ℝ)] : (m : ℝ) ≤ Real.exp m).trans
      (Real.exp_le_exp.mpr hmQ)
  have he := slicedEndpointUniformScale_exp_tail_tolerance N O m ha hδ hA hη hQ
    hNQ hOQ hmexp (haP.trans (Real.exp_le_exp.mpr hPQ))
    (hδP.trans (Real.exp_le_exp.mpr hsQ)) (hAP.trans (Real.exp_le_exp.mpr hPQ))
    (hηE.trans (Real.exp_le_exp.mpr hEQ)) N' O' hNN hOO
  have hmass : 0 ≤ polynomialMassC2Budget N' m 1 := by unfold polynomialMassC2Budget; positivity
  exact (mul_le_mul_of_nonneg_right ht hmass).trans
    (by simpa only [fixedPathSlicedPerturbationLog, fixedPathPerturbationLog, Q] using he)

theorem fixedPathSlicedPerturbation_ratio_lower
    (N O m : ℕ) {D P Pslice E a δ A η : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hPslice : 0 ≤ Pslice) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hO : (O : ℝ) ≤ D)
    (ha : 0 < a) (hδ : 0 < δ) (hA : 0 ≤ A) (hη : 0 < η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp Pslice)
    (hAP : A ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {N' O' : ℕ} (hNN : N' ≤ N) (hOO : O' ≤ O) :
    Real.exp (-fixedPathSlicedPerturbationLog D P Pslice E m) ≤
      slicedPrincipalC2Tolerance N' O' m 1 a δ A η / polynomialMassC2Budget N' m 1 := by
  apply (le_div_iff₀ (by unfold polynomialMassC2Budget; positivity)).mpr
  simpa only [abs_of_pos (Real.exp_pos _)] using
    fixedPathSlicedPerturbation_tail N O m hD hP hPslice hE hN hO ha hδ hA hη
      haP hδP hAP hηE hNN hOO
      (t := Real.exp (-fixedPathSlicedPerturbationLog D P Pslice E m))
      (by rw [abs_of_pos (Real.exp_pos _)])

theorem fixedPathSliceWidth_budget {cost : ℝ} (hcost : 0 ≤ cost) :
    0 < Real.exp (-cost) / 2 ∧ Real.exp (-cost) / 2 ≤ 1 ∧
      (Real.exp (-cost) / 2)⁻¹ ≤ Real.exp (cost + 1) := by
  have he : Real.exp (-cost) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcost)
  refine ⟨by positivity, by linarith, ?_⟩
  rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg, Real.exp_add]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg cost)).trans_eq (mul_comm _ _)

theorem fixedPathSliceWidth_lower {cost : ℝ} {S step H : ℕ}
    (hS : 0 < S) (hstep : 0 < step) (hH : 2 ≤ H)
    (hdense : Real.exp (-cost) * S ≤ (H : ℝ)) :
    Real.exp (-cost) / 2 ≤ (step : ℝ) * ((H : ℝ) - 1) / S := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hstepr : (1 : ℝ) ≤ step := by exact_mod_cast hstep
  apply (le_div_iff₀ hSr).mpr
  calc
    Real.exp (-cost) / 2 * S = (Real.exp (-cost) * S) / 2 := by ring
    _ ≤ (H : ℝ) / 2 := div_le_div_of_nonneg_right hdense (by norm_num)
    _ ≤ (H : ℝ) - 1 := by linarith
    _ ≤ (step : ℝ) * ((H : ℝ) - 1) :=
      le_mul_of_one_le_left (by linarith) hstepr

theorem fixedPathSlice_step_le {cost : ℝ} {S step H : ℕ} (c : ℤ)
    (hS : 0 < S) (hstep : 0 < step) (hH : 2 ≤ H)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (S : ℤ))
    (hdense : Real.exp (-cost) * S ≤ (H : ℝ)) :
    (step : ℝ) ≤ 2 * Real.exp cost := by
  have hbase := hsubset (integerProgressionSupport_point c step H hstep 0 (by omega))
  have hlast := hsubset (integerProgressionSupport_point c step H hstep (H - 1) (by omega))
  have hc : (0 : ℝ) ≤ c := by
    have hh : 0 ≤ c := by simpa using (Finset.mem_Ico.mp hbase).1
    exact_mod_cast hh
  have hh : (c : ℝ) + (step : ℝ) * ((H : ℝ) - 1) < S := by
    have he : (c : ℝ) + (step : ℝ) * ((H - 1 : ℕ) : ℝ) < S := by
      exact_mod_cast (Finset.mem_Ico.mp hlast).2
    simpa only [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one] using he
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hstep0 : (0 : ℝ) ≤ step := Nat.cast_nonneg _
  have hd := mul_le_mul_of_nonneg_left hdense hstep0
  have hb := mul_le_mul_of_nonneg_left
    (show (H : ℝ) ≤ 2 * ((H : ℝ) - 1) by linarith) hstep0
  have hi : (step : ℝ) * Real.exp (-cost) ≤ 2 := by
    apply (mul_le_mul_iff_right₀ hSr).mp
    nlinarith only [hh, hc, hd, hb]
  calc
    (step : ℝ) ≤ 2 / Real.exp (-cost) := (le_div_iff₀ (Real.exp_pos _)).mpr hi
    _ = 2 * Real.exp cost := by rw [Real.exp_neg]; field_simp

theorem fixedPathSlice_mesh_le {cost : ℝ} {S step H : ℕ} (c : ℤ)
    (hS : 0 < S) (hstep : 0 < step) (hH : 2 ≤ H)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (S : ℤ))
    (hdense : Real.exp (-cost) * S ≤ (H : ℝ)) :
    (step : ℝ) / S ≤ 2 * Real.exp cost / S :=
  div_le_div_of_nonneg_right (fixedPathSlice_step_le c hS hstep hH hsubset hdense)
    (Nat.cast_nonneg _)

namespace VectorPolynomial
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem allocatedFixedPathSlicedPerturbation_tail_uniform
    {D P Pslice E δ η : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hPslice : 0 ≤ Pslice) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hδ : 0 < δ) (hη : 0 < η)
    (haP : (unitProfilePrincipalLowerBound B)⁻¹ ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp Pslice) (hAP : (A : ℝ) ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    {t : ℝ} (ht : |t| ≤ Real.exp (-fixedPathSlicedPerturbationLog D P Pslice E m))
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ) :
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    |t| * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) δ A η := by
  intro active inputs
  exact fixedPathSlicedPerturbation_tail
    (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))
    (Fintype.card (LayerSamplerAxis I n)) m hD hP hPslice hE hInput hAxis
    (unitProfilePrincipalLowerBound_pos B) hδ A.coe_nonneg hη haP hδP hAP hηE
    (allocatedOriginalSampleLiftInput_card_le_allAxis B U basis S)
    (Fintype.card_subtype_le _) ht

theorem allocatedFixedPathSlicedPerturbation_tail_of_inputCount
    {D P cost E η : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hcost : 0 ≤ cost) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η) (hAP : (A : ℝ) ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    {t : ℝ}
    (ht : |t| ≤ Real.exp (-fixedPathSlicedPerturbationLog D (D + P + 4) (cost + 1) E m))
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ) :
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    |t| * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) (Real.exp (-cost) / 2) A η := by
  exact allocatedFixedPathSlicedPerturbation_tail_uniform B U basis hD (by positivity)
    (by positivity) hE hInput hAxis A (fixedPathSliceWidth_budget hcost).1 hη
    ((allocatedUnitProfilePrincipalLowerBound_inv_le_exp B hInput).trans
      (Real.exp_le_exp.mpr (by linarith)))
    (fixedPathSliceWidth_budget hcost).2.2
    (hAP.trans (Real.exp_le_exp.mpr (by linarith))) hηE ht S

theorem allocatedFixedPathSlicedPerturbation_chosen_tail
    {D P cost E η : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hcost : 0 ≤ cost) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (A : ℝ≥0) (hη : 0 < η) (hAP : (A : ℝ) ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E) :
    let Qσ := fixedPathSlicedPerturbationLog D (D + P + 4) (cost + 1) E m
    let t := Real.exp (-Qσ)
    0 < t ∧ t ≤ 1 ∧ ∀ {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ),
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let inputs := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    |t| * polynomialMassC2Budget (Fintype.card inputs) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card inputs) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) (Real.exp (-cost) / 2) A η := by
  intro Qσ t
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (fixedPathSlicedPerturbationLog_nonneg hD (by positivity) (by positivity) hE m)), ?_⟩
  intro R σ S
  exact allocatedFixedPathSlicedPerturbation_tail_of_inputCount B U basis hD hP hcost hE
    hInput hAxis A hη hAP hηE (by rw [abs_of_pos (Real.exp_pos _)]) S

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem fixedPathSlicedGridMesh_scalar_of_floor {D C V cost E : ℝ} {q S : ℕ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : fixedPathSlicedGridMeshFloor D C V cost E ≤ S) :
    2 * Real.exp cost / S ≤ Real.exp (-E) := by
  have hS := (fixedPathSlicedGridMeshFloor_pos D C V cost E).trans_le hfloor
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hr : 0 ≤ Real.exp cost * ((q : ℝ) / S) := by positivity
  calc
    _ ≤ 2 * (Real.exp cost * ((q : ℝ) / S)) := by
      rw [mul_div_assoc, ← mul_div_assoc (Real.exp cost)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (Real.exp_nonneg _) hq1) (Nat.cast_nonneg _)
    _ ≤ (D + C + 8) * (Real.exp cost * ((q : ℝ) / S)) :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    _ ≤ Real.exp (-(E + 2)) := fixedPathSlicedGridMesh_prefactor hD hC hq hfloor
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem fixedPathSlicedSourceErrorBudget_of_floor
    {D P V cost E : ℝ} (hD : 0 ≤ D) (hP : 2 ≤ P) (hE : 0 ≤ E)
    {Input Kernel : Type*} [Fintype Input] [Fintype Kernel]
    (HP : Input → ℕ) (HG : Kernel → ℕ)
    (hInput : (Fintype.card Input : ℝ) ≤ D) (hKernel : (Fintype.card Kernel : ℝ) ≤ D)
    {q S : ℕ} (hq0 : 0 < q) (hq : (q : ℝ) ≤ Real.exp V)
    (hfloor : fixedPathSlicedGridMeshFloor D 4 V cost (P + E + 12) ≤ S)
    (hHP : ∀ i, Real.exp (-cost) * S ≤ (HP i : ℝ))
    (hHG : ∀ i, Real.exp (-cost) * S ≤ (HG i : ℝ))
    {K Kφ ξ : ℝ} (hK0 : 0 ≤ K) (hKφ0 : 0 ≤ Kφ) (hξ0 : 0 ≤ ξ)
    (hK : K ≤ Real.exp P) (hKφ : Kφ ≤ Real.exp P)
    (hξ : ξ ≤ Real.exp (-(P + E + 12))) :
    (∀ i, 2 ≤ HP i ∧ q ≤ HP i ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HP i) < 1) ∧
    (∀ i, 2 ≤ HG i ∧ q ≤ HG i ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG i) < 1) ∧
    fixedPathSlicedSourceError (∑ i, (q : ℝ) / HP i) (∑ i, (q : ℝ) / HG i)
      (scalarCubeGridBoundaryConstant Empty) K Kφ (2 * Real.exp cost / S)
      (Real.exp (-(P + E + 12))) ξ ≤ Real.exp (-E) := by
  have hP0 : 0 ≤ P := by linarith
  have hF : 0 ≤ P + E + 12 := by positivity
  have hPmesh := fixedPathSlicedGridMesh_of_floor hD (by norm_num : (0 : ℝ) ≤ 4) hF
    HP hInput hq0 hq hfloor hHP (fun _ => 2 * Real.exp cost / S) (fun _ => le_rfl)
  have hGmesh := fixedPathSlicedGridMesh_of_floor hD (by norm_num : (0 : ℝ) ≤ 4) hF
    HG hKernel hq0 hq hfloor hHG (fun _ => 2 * Real.exp cost / S) (fun _ => le_rfl)
  have hC : scalarCubeGridBoundaryConstant Empty = 4 := by
    norm_num [scalarCubeGridBoundaryConstant]
  have hCP : scalarCubeGridBoundaryConstant Empty ≤ Real.exp P := by
    rw [hC]
    have he := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at he
    exact (by linarith : (4 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr hP)
  refine ⟨hPmesh.2.2.2, hGmesh.2.2.2, ?_⟩
  apply fixedPathSlicedSourceError_absorb hP0 hE
    (by rw [hC]; norm_num) hK0 hKφ0 hCP hK hKφ
    (by positivity) (by positivity) (by positivity) (Real.exp_nonneg _) hξ0
    hPmesh.1 hGmesh.1
    (fixedPathSlicedGridMesh_scalar_of_floor hD (by norm_num) hq0 hq hfloor)
    le_rfl hξ

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem allocatedFixedPathSlicedSourceErrorBudget
    {D P V cost E : ℝ} (hD : 0 ≤ D) (hP : 2 ≤ P)
    (hV : 0 ≤ V) (hcost : 0 ≤ cost) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hG : (Fintype.card G : ℝ) ≤ D)
    (hLift : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) * m ≤ P)
    (A : ℝ≥0) (hAP : (A : ℝ) ≤ Real.exp P) :
    let F := 2 * P + E + 14
    let η := Real.exp (-F)
    let Qσ := fixedPathSlicedPerturbationLog D (D + P + 4) (cost + 1) F m
    let t := Real.exp (-Qσ)
    let Lmin := fixedPathSlicedGridMeshFloor D 4 V cost F
    0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (D + 2 * P + V + cost + E + 28) ∧
    0 < t ∧ t ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ),
    let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
    let Input := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)
    |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card {a // active a})
        m 1 (unitProfilePrincipalLowerBound B) (Real.exp (-cost) / 2) A η ∧
    ∀ (HP : Input → ℕ) (HG : G → ℕ) (Kφ : ℝ≥0),
    (Kφ : ℝ) ≤ Real.exp P → ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ Real.exp V →
    Lmin ≤ S.value →
    (∀ i, Real.exp (-cost) * S.value ≤ (HP i : ℝ)) →
    (∀ i, Real.exp (-cost) * S.value ≤ (HG i : ℝ)) →
    ∀ {ξ : ℝ}, 0 ≤ ξ → ξ ≤ η →
    (∀ i, 2 ≤ HP i ∧ q ≤ HP i ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HP i) < 1) ∧
    (∀ i, 2 ≤ HG i ∧ q ≤ HG i ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG i) < 1) ∧
    fixedPathSlicedSourceError (∑ i, (q : ℝ) / HP i) (∑ i, (q : ℝ) / HG i)
      (scalarCubeGridBoundaryConstant Empty)
      ((Kφ : ℝ) * allocatedOriginalSampleFullSliceLip B U basis S t) Kφ
      (2 * Real.exp cost / S.value) η ξ ≤ Real.exp (-E) := by
  intro F η Qσ t Lmin
  have hP0 : 0 ≤ P := by linarith
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hη : 0 < η := Real.exp_pos _
  have hηF : η⁻¹ ≤ Real.exp F := by
    dsimp only [η]
    rw [Real.exp_neg, inv_inv]
  have htdata := allocatedFixedPathSlicedPerturbation_chosen_tail (G := G) B U basis hD hP0 hcost hF
    hInput hAxis A hη hAP hηF
  change 0 < t ∧ t ≤ 1 ∧ _ at htdata
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    have he := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at he
    linarith
  refine ⟨fixedPathSlicedGridMeshFloor_pos _ _ _ _ _, ?_, htdata.1, htdata.2.1,
    hη, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hF), ?_⟩
  · apply (fixedPathSlicedGridMeshFloor_le_exp_of_prefactor hD (by norm_num)
      (by norm_num) hfour hV hcost hF).trans
    apply Real.exp_le_exp.mpr
    dsimp only [F]
    linarith
  intro R σ S active Input
  refine ⟨htdata.2.2 S, ?_⟩
  intro HP HG Kφ hKφ q hq0 hq hfloor hHP hHG ξ hξ0 hξ
  have hInput' : (Fintype.card Input : ℝ) ≤ D := by
    apply le_trans _ hInput
    exact_mod_cast allocatedOriginalSampleLiftInput_card_le_allAxis B U basis S
  have hL := allocatedOriginalSampleFullSliceLip_le_two_exp_of_allAxis B U basis S
    htdata.1.le htdata.2.1 hLift
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith
  have hKK : (Kφ : ℝ) * allocatedOriginalSampleFullSliceLip B U basis S t ≤
      Real.exp (2 * P + 2) := by
    calc
      _ ≤ Real.exp P * (2 * Real.exp P) :=
        mul_le_mul hKφ hL (NNReal.coe_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp (2 * P) := by rw [two_mul P, Real.exp_add]; ring
      _ ≤ Real.exp 2 * Real.exp (2 * P) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hKφ' : (Kφ : ℝ) ≤ Real.exp (2 * P + 2) :=
    hKφ.trans (Real.exp_le_exp.mpr (by linarith))
  have hprec : 2 * P + E + 14 = (2 * P + 2) + E + 12 := by ring
  have hfloor' : fixedPathSlicedGridMeshFloor D 4 V cost ((2 * P + 2) + E + 12) ≤ S.value := by
    simpa only [Lmin, F, hprec] using hfloor
  have hξ' : ξ ≤ Real.exp (-((2 * P + 2) + E + 12)) := by
    simpa only [η, F, hprec] using hξ
  simpa only [η, F, hprec] using
    fixedPathSlicedSourceErrorBudget_of_floor hD (by linarith : 2 ≤ 2 * P + 2) hE
      HP HG hInput' hG hq0 hq hfloor' hHP hHG (by positivity) Kφ.coe_nonneg hξ0 hKK hKφ' hξ'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSlicedIdealSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Output" => (Σ _e : Row, Unit)

omit [∀ index, DecidableEq (B index)] in
theorem allocatedSlicedNormalizedIdeal_norm_le [∀ index, DecidableEq (B index)]
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (r : Coeff → ℝ) (hr : ∀ j, |r j| ≤ 1)
    (x : Endpoint → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    ‖allocatedSlicedNormalizedIdeal B U basis S lower width r x‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
  intro o
  have hp := principalSliceValue_abs_le
    (jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B)) (fun e j => r ⟨e.2,j⟩) o.1)
    (lower o.1.2) (width o.1.2) (hwidth o.1.2)
    (fun j => x ⟨o.1,j⟩) (fun j => hx _)
  have hm := jointSlicedProfilePrincipal_unit_mass degree axis (fun e j => r ⟨e.2,j⟩) (fun e j => hr _) o.1
  have hc : |(1 / 4 : ℝ) * r ⟨o.1.2, constantCoefficientSlot _ _⟩| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_of_le_one_right (by norm_num) (hr _)
  change |(1 / 4 : ℝ) * r ⟨o.1.2, constantCoefficientSlot _ _⟩ +
    principalSliceValue _ _ _ _| ≤ 2
  exact (abs_add_le _ _).trans ((add_le_add hc (hp.trans hm)).trans (by norm_num))

theorem allocatedSlicedAveragedIdealDensity_zero_off_ball
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (z : Output → ℝ) (hz : 2 < ‖z‖) :
    allocatedSlicedAveragedIdealDensity B U basis S hB lower width z = 0 := by
  have hd := allocatedSlicedAveragedIdealDensity_law_probability B U basis S hB lower width ha hδ hprincipal hw hl
  have hb := allocatedSlicedAveragedIdealDensity_cap_lipschitz B U basis S hB lower width ha hδ hprincipal hw hl
  have hm := allocatedSlicedNormalizedIdeal_measurable B U basis S lower width
  apply continuousDensity_zero_off_closed volume _ hb.2.continuous hd.2.1 (S := Metric.closedBall 0 2) Metric.isClosed_closedBall ?_ z
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz)
  rw [← hd.1]
  apply (ae_map_iff hm.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
  apply (Measure.ae_prod_iff_ae_ae (Metric.isClosed_closedBall.measurableSet.preimage hm)).mpr
  filter_upwards [unitCoefficientSource_abs_le Coeff] with r hr
  filter_upwards [unitBoxMeasure_ae] with x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact allocatedSlicedNormalizedIdeal_norm_le B U basis S lower width hwidth r hr x
    (fun j => by rw [abs_of_nonneg (hx j).1.le]; exact (hx j).2)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedProxyQuadrature
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedLongJetProxy_residue_error (hσ1 : ∀ j, σ j ≤ 1)
    (L step H M : Tuple → ℕ) (c : Tuple → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Tuple → Option (Fin 1) → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((M j : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε) (z : Jet → ℝ) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun v => allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA
          (principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) (Fin 1)
            (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z) -
      allocatedSlicedLongJetProxy B U basis S x u s hA
        (fun a p => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩)
        (fun a p => (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩) z| ≤
      (2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε := by
  have hb := allocatedNormalizedLongJetDensity_parameter_bounds B U basis hR hσ S x
    (fun _ => id) s hA hMk hi hP hMkP hRP hRi hσi hcount u hσ1 z
  have hmeas := allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u
    (fun _ => id) s hA hσ1
  have ht := hmeas.comp (measurable_id.prodMk (measurable_const (a := z)))
  exact oneCubePrincipalSlice_residue_riemann B degree grid L step H M c hL hstep hH hδ
    hsubset hdense modulus residue hm hmM hsize hsmall hε hmesh
    (fun y => allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA y z)
    ht hb.2 (NNReal.coe_nonneg cap) (fun y _ => hb.1 y)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.EarlyAllocatedAffineResidueSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

include hrows hcard in
theorem exists_early_allocated_affine_proxy_l1_with_scales
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T δ ε) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T δ ε ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hR : ∀ j, 0 < R j) (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
        (center width : (PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∫ v, |diagonalImageDensity
          (fun o : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) => R o.1.val.1)
          (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
            (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)
            (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width) v -
        allocatedAffineLongJetProxy B U basis S x u rows s hA center width v|) ≤ ε := by
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_tail_test_comparison_with_scales (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hε
  refine ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, ?_⟩
  intro J _ U basis R σ hR hσ S hsmall x u center width hwidth hcenter s hA
  let P := allocatedGridAxis (I := I) U basis S.value
  have hρpos : 0 < ρ P := hρmin.trans_le (hρ P).1
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hsmall j).trans htone
  have hi := activeAveragedSlicedProfileIdeal_spec (G := G) (B := B)
    (G × Option α) (layerSamplerDegree I n) P (fun a => rows a.val.1) (ρ P) hρpos center width
  have hp := allocatedAffineLongJetProxy_probability B U basis hR hσ S x u rows s hA
    center width hσ1
  have hm : Measurable (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) :=
    (allocatedAffineLongJetDensity_measurable B U basis hR hσ S x u rows s hA
      center width hσ1).stronglyMeasurable.integral_prod_left'.measurable
  apply diagonalImageDensity_l1_le_of_tests _ (fun o => (hR o.1.val.1).ne') _ _
    hi.2.1.continuous.measurable hm hi.2.2.1 hp.2.1
  intro f hf hfb
  rw [allocatedAffineLongJetProxy_test_integral B U basis hR hσ S x u rows s hA center width hσ1 f hf]
  exact hs U basis hσ S hsmall x u center width hwidth hcenter f hf hfb

include hrows hcard in
theorem exists_early_allocated_affine_proxy_l1
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ ε : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hR : ∀ j, 0 < R j) (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
        (center width : (PrincipalAxisParameter (B := B) (h := (layerSamplerDegree I n)) (α := α) (fun a => ¬(allocatedGridAxis (I := I) U basis S.value) a)) → ℝ),
      (∀ i, δ ≤ |width i|) → (∀ i, |center i| + |width i| ≤ 1) →
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∫ v, |diagonalImageDensity
          (fun o : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) => R o.1.val.1)
          (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
            (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value)
            (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width) v -
        allocatedAffineLongJetProxy B U basis S x u rows s hA center width v|) ≤ ε := by
  obtain ⟨ρmin, hρmin, ρ, hρ, _, t, ht, htone, _, hs⟩ :=
    exists_early_allocated_affine_proxy_l1_with_scales (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hε
  exact ⟨ρmin, hρmin, ρ, hρ, t, ht, htone, hs⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j : Fin m, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := O j)
  S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B α O P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
set_option maxHeartbeats 560000 in
theorem allocatedAffineLongJetProxy_residue_error (hσ1 : ∀ j, σ j ≤ 1)
    (L step H M : Tuple → ℕ) (c : Tuple → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Tuple → Option α → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε) (z : Jet → ℝ) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
          (principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) α
            (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z) -
      allocatedAffineLongJetProxy B U basis S x u rows s hA
        (principalProgressionSliceCenter (α := α) (fun a : {a // ¬grid a} => B a.val)
          (fun a => degree a.val) L c)
        (principalProgressionSliceWidth (α := α) (fun a : {a // ¬grid a} => B a.val)
          (fun a => degree a.val) L H step) z| ≤
      (2 * (cap : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) +
        (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε := by
  have hb := allocatedNormalizedLongJetDensity_parameter_bounds B U basis hR hσ S x
    rows s hA hMk hi hP hMkP hRP hRi hσi hcount u hσ1 z
  exact principalProgressionSlice_residue_riemann
    (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val)
    L step H M c hL hstep hH hδ hsubset hdense modulus residue hm hmM hsize hsmall hε hmesh
    (fun y => allocatedNormalizedLongJetDensity B U basis S x u rows s hA y z)
    hb.2 (NNReal.coe_nonneg cap) (fun y _ => hb.1 y)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [dG : DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "radius" => Real.exp (allocatedJetSupportLog (G := G) B α O P)
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedAffineLongJetProxy_output_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (center width : input → ℝ) :
    let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), Real.exp_nonneg _⟩
    let cap := bound ^ Fintype.card (LayerSamplerAxis I n)
    let lip := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap
    (∀ z, allocatedAffineLongJetProxy B U basis S x u rows s hA center width z ∈ Set.Icc (0 : ℝ) cap) ∧
      LipschitzWith lip (allocatedAffineLongJetProxy B U basis S x u rows s hA center width) := by
  intro bound cap lip
  have hm := allocatedAffineLongJetDensity_measurable B U basis hR hσ S x u rows s hA center width hσ1
  have hb (y : input → ℝ) := allocatedNormalizedLongJetDensity_output_bounds
    B U basis hR hσ S x rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1
      (fun i => center i + width i * y i)
  exact densityMixture_uniform_bound (jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))
    (allocatedAffineLongJetDensity B U basis S x u rows s hA center width) cap lip
    (fun z => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall hb)

theorem allocatedAffineLongJetProxy_zero_off_ball (hσ1 : ∀ j, σ j ≤ 1)
    (center width : input → ℝ) (hw : ∀ i, |center i| + |width i| ≤ 1)
    (v : output → ℝ) (hv : radius < ‖v‖) :
    allocatedAffineLongJetProxy B U basis S x u rows s hA center width v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [jointBooleanSource_ae_closedBall (fun a : {a // ¬grid a} => B a.val)
    (fun a => layerSamplerDegree I n a.val)] with y hy
  have hy' : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hs : ‖fun i => center i + width i * y i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    have hiy : |y i| ≤ 1 := (norm_le_pi_norm y i).trans hy'
    calc
      ‖center i + width i * y i‖ ≤ |center i| + |width i| * |y i| := by
        simpa only [Real.norm_eq_abs, abs_mul] using norm_add_le (center i) (width i * y i)
      _ ≤ |center i| + |width i| := add_le_add le_rfl
        (by simpa using mul_le_mul_of_nonneg_left hiy (abs_nonneg (width i)))
      _ ≤ 1 := hw i
  exact allocatedNormalizedLongJetDensity_zero_off_ball B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1 _ hs v hv

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j : Fin m, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := O j)
  S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B α O P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedAffineLongJetProxy_residue_l1 (hσ1 : ∀ j, σ j ≤ 1)
    (L step H M : Tuple → ℕ) (c : Tuple → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Tuple → Option α → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ) / H j) <
      volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε) :
    let Δ := fun z : Jet → ℝ => (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
          (principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) α
            (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z) -
      allocatedAffineLongJetProxy B U basis S x u rows s hA
        (principalProgressionSliceCenter (α := α) (fun a : {a // ¬grid a} => B a.val)
          (fun a => degree a.val) L c)
        (principalProgressionSliceWidth (α := α) (fun a : {a // ¬grid a} => B a.val)
          (fun a => degree a.val) L H step) z
    Integrable Δ ∧ (∫ z, |Δ z|) ≤
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) +
        (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card Jet := by
  intro Δ
  let weights := FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
    (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))
  let tupleLower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
  let tupleWidth := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
    (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
  let F := fun (v : ∀ j, IntegerScalarCubeBox α (H j)) =>
    principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) α
      (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)
  let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬grid a} => B a.val)
    (fun a => degree a.val) L c
  let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬grid a} => B a.val)
    (fun a => degree a.val) L H step
  let proxy := allocatedAffineLongJetProxy B U basis S x u rows s hA center width
  let density := allocatedNormalizedLongJetDensity B U basis S x u rows s hA
  let radius := Real.exp (allocatedJetSupportLog (G := G) B α O P)
  have hw (a) (p) : |tupleLower a p| + |tupleWidth a p| ≤ 1 :=
    (progression_slice_endpoint_geometry (c ⟨a,p⟩) (hL _) (hstep _) (hH _) hδ
      (hsubset _) (hdense _)).2.2.1
  have hF (v) (hv : 0 < weights.weight v) : ‖F v‖ ≤ 1 := by
    apply (principalTupleFlatten_norm_apply_le _ _ _ _).trans
    apply progressionTuple_norm_le L step H c hH (fun j => hw j.1 j.2) v
    intro j
    exact scalarCubeResidueWeights_cube_support α (H j) (M j) (by have := hH j; omega)
      (modulus j) (residue j) (hm j) (hmM j) (hsize j) (v j)
      (FiniteProbabilityWeights.pi_weight_pos_component _ v hv j)
  have hs (z : Jet → ℝ) (hz : radius < ‖z‖) : Δ z = 0 := by
    have hp : proxy z = 0 := allocatedAffineLongJetProxy_zero_off_ball B U basis hR hσ S x rows s hA
      hMk hi hP hMkP hRP hRi hσi hcount u hσ1 center width
      (fun i => (principalProgressionSlice_parameters (α := α)
        (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val)
        L H step c hL hstep hH hδ hsubset hdense i).2.2) z hz
    have hd : weights.mean (fun v => density (F v) z) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : weights.weight v = 0
      · simp only [hv, zero_mul]
      · have hf := allocatedNormalizedLongJetDensity_zero_off_ball B U basis hR hσ S x
          rows s hA hMk hi hP hMkP hRP hRi hσi hcount u hσ1 (F v)
          (hF v (lt_of_le_of_ne (weights.nonneg v) (Ne.symm hv))) z hz
        exact mul_eq_zero_of_right _ hf
    exact sub_eq_zero.mpr (hd.trans hp.symm)
  have hint : Integrable (fun z => weights.mean (fun v => density (F v) z)) := by
    apply integrable_finsetSum
    intro v _
    exact ((allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u
      rows s hA hσ1 (F v)).2.1).const_mul (weights.weight v)
  have hip := (allocatedAffineLongJetProxy_probability B U basis hR hσ S x u rows s hA
    center width hσ1).2.1
  refine ⟨hint.sub hip, ?_⟩
  apply integral_norm_le_box Δ (Real.exp_nonneg _) hs
  intro z _
  exact allocatedAffineLongJetProxy_residue_error B U basis hR hσ S x u rows s hA hMk hi hP hMkP
    hRP hRi hσi hcount hσ1 L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators ContDiff NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, Nonempty (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hrows : ∀ j, Function.Injective (rows j)) (hcard : ∀ j o, (rows j o).card ≤ j.val + 1)

include hrows hcard in
theorem exists_early_allocated_affine_residue_source_with_scales
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧
      (∀ P, (ρ P : ℝ) = partitionedAffineSourceRadius (B := B)
        (O := fun a : {a // ¬P a} => O a.val.1) (α := α) (layerSamplerDegree I n) P A T (δ / 2) η) ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = allocatedAffineSourceTolerance (G := G) (O := O) (α := α) B A T (δ / 2) η ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hR : ∀ j, 0 < R j) (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)),
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ {Mk : ℕ} (_ : 0 < Mk)
        (_ : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j)
          (s j) (hA j) (1 / (Mk : ℝ)))
        {P : ℝ} (_ : 0 ≤ P) (_ : (Mk : ℝ) ≤ Real.exp P)
        (_ : ∀ j, R j ≤ Real.exp P) (_ : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_ : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_ : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P),
      ∀ (L step H M : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℕ) (c : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℤ)
        (_ : ∀ j, 0 < L j) (_ : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
        (_ : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
        (_ : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
        (modulus : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → Option α → ℕ) (residue : ∀ j i, ZMod (modulus j i))
        (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
        (hsize : ∀ j, (Fintype.card α + 1) * M j ≤ H j)
        (_ : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain α))
        {ε : ℝ} (_ : 0 ≤ ε) (_ : ∀ j, (step j : ℝ) / L j ≤ ε),
      let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L c
      let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step
      let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width)
      let discrete := fun z : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) → ℝ =>
        (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
          (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
          (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
            (principalTupleFlatten (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) α
              (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), Real.exp_nonneg _⟩
      let cap := bound ^ Fintype.card (LayerSamplerAxis I n)
      let lip := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap
      (∫ z, |ideal z - discrete z|) ≤ η +
        ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) +
          (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
          (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) := by
  have hδhalf1 : δ / 2 ≤ 1 := by linarith
  obtain ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, hs⟩ :=
    exists_early_allocated_affine_proxy_l1_with_scales (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock (half_pos hδ) hδhalf1 hη
  refine ⟨ρmin, hρmin, ρ, hρ, hρeq, t, ht, htone, hteq, ?_⟩
  intro J _ U basis R σ hR hσ S hσsmall x u s hA Mk hMk hi P hP hMkP hRP hRi hσi hcount
    L step H M c hL hstep hH hsubset hdense modulus residue hm hmM hsize hsmall ε hε hmesh
    center width ideal discrete bound cap lip
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσsmall j).trans htone
  have hg := principalProgressionSlice_parameters (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)
    L H step c hL hstep hH hδ hsubset hdense
  have hcont := hs U basis hR hσ S hσsmall x u center width
    (fun i => (hg i).2.1) (fun i => (hg i).2.2) s hA
  have hdisc := allocatedAffineLongJetProxy_residue_l1 B U basis hR hσ S x u rows s hA
    hMk hi hP hMkP hRP hRi hσi hcount hσ1 L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh
  let proxy := allocatedAffineLongJetProxy B U basis S x u rows s hA center width
  have hρpos : 0 < ρ (allocatedGridAxis (I := I) U basis S.value) := hρmin.trans_le (hρ (allocatedGridAxis (I := I) U basis S.value)).1
  have hideal := activeAveragedSlicedProfileIdeal_spec (G := G) (B := B)
    (G × Option α) (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) hρpos center width
  have hIi : Integrable ideal := diagonalImageDensity_integrable
    (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1) (fun o => (hR o.1.val.1).ne') hideal.2.2.1
  have hp := (allocatedAffineLongJetProxy_probability B U basis hR hσ S x u rows s hA center width hσ1).2.1
  have hdiff : Integrable (fun z => ideal z - proxy z) := hIi.sub hp
  calc
    _ ≤ ∫ z, (|ideal z - proxy z| + |discrete z - proxy z|) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (hdiff.abs.add hdisc.1.abs)
      apply Filter.Eventually.of_forall
      intro z
      change |ideal z - discrete z| ≤ |ideal z - proxy z| + |discrete z - proxy z|
      simpa only [abs_sub_comm (proxy z) (discrete z)] using abs_sub_le (ideal z) (proxy z) (discrete z)
    _ = (∫ z, |ideal z - proxy z|) + ∫ z, |discrete z - proxy z| := integral_add hdiff.abs hdisc.1.abs
    _ ≤ _ := add_le_add hcont hdisc.2

include hrows hcard in
theorem exists_early_allocated_affine_residue_source
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (block : ∀ a : LayerSamplerAxis I n, O a.1 → B a)
    (hblock : ∀ a, Function.Injective (block a))
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η) :
    ∃ ρmin : ℝ≥0, 0 < ρmin ∧ ∃ ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0,
      (∀ P, ρmin ≤ ρ P ∧ ρ P ≤ 1) ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R σ : Fin m → ℝ} (_hR : ∀ j, 0 < R j) (_hσ : ∀ j, 0 < σ j)
        (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ t) →
      ∀ (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)),
      ∀ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      ∀ {Mk : ℕ} (_ : 0 < Mk)
        (_ : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j)
          (s j) (hA j) (1 / (Mk : ℝ)))
        {P : ℝ} (_ : 0 ≤ P) (_ : (Mk : ℝ) ≤ Real.exp P)
        (_ : ∀ j, R j ≤ Real.exp P) (_ : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_ : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_ : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P),
      ∀ (L step H M : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℕ) (c : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → ℤ)
        (_ : ∀ j, 0 < L j) (_ : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
        (_ : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
        (_ : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
        (modulus : (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val)) → Option α → ℕ) (residue : ∀ j i, ZMod (modulus j i))
        (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
        (hsize : ∀ j, (Fintype.card α + 1) * M j ≤ H j)
        (_ : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain α))
        {ε : ℝ} (_ : 0 ≤ ε) (_ : ∀ j, (step j : ℝ) / L j ≤ ε),
      let center := principalProgressionSliceCenter (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L c
      let width := principalProgressionSliceWidth (α := α) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) L H step
      let ideal := diagonalImageDensity (fun o : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1) (ρ (allocatedGridAxis (I := I) U basis S.value)) center width)
      let discrete := fun z : (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) → ℝ =>
        (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
          (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
          (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
            (principalTupleFlatten (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => B a.val) (fun a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a} => layerSamplerDegree I n a.val) α
              (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), Real.exp_nonneg _⟩
      let cap := bound ^ Fintype.card (LayerSamplerAxis I n)
      let lip := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap
      (∫ z, |ideal z - discrete z|) ≤ η +
        ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) +
          (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
          (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P)) ^ Fintype.card (Σ a : {a // ¬(allocatedGridAxis (I := I) U basis S.value) a}, O a.val.1) := by
  obtain ⟨ρmin, hρmin, ρ, hρ, _, t, ht, htone, _, hs⟩ :=
    exists_early_allocated_affine_residue_source_with_scales (G := G) B rows hrows hcard
      ψ hψ hrange hzero hone A T hLip hTransition block hblock hδ hδone hη
  exact ⟨ρmin, hρmin, ρ, hρ, t, ht, htone, hs⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedEndpointPerturbationPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_preparedEndpointPerturbation_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {t D primitiveCap Ptest Ecompare cost : ℝ},
      0 ≤ t → D ∈ Set.Icc 0 t → primitiveCap ∈ Set.Icc 0 t →
      Ptest ∈ Set.Icc 0 t → Ecompare ∈ Set.Icc 0 t → cost ∈ Set.Icc 0 t →
      let sourceLog := 2 + D ^ 2 + primitiveCap + max 0 Ptest
      fixedPathSlicedPerturbationLog D (D + sourceLog + 4) (cost + 1)
          (2 * sourceLog + Ecompare + 18) m ∈ Set.Icc 0 ((t + C) ^ C) ∧
        2 * sourceLog + Ecompare + 18 ∈ Set.Icc 0 ((t + C) ^ C) := by
  let Lpoly : Polynomial ℕ := 2 + Polynomial.X ^ 2 + 2 * Polynomial.X
  let Epoly : Polynomial ℕ := 2 * Lpoly + Polynomial.X + 18
  let Qpoly : Polynomial ℕ := 4 * Polynomial.X + 3 * Lpoly + Polynomial.C m + 25
  let Tpoly : Polynomial ℕ :=
    48 * ((3 * Qpoly + 4) * Polynomial.C m + 5 * Qpoly + 10) +
      2 * Qpoly + 2 * Polynomial.C m + 47
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (Tpoly + Epoly)
  refine ⟨C, hC, ?_⟩
  intro t D primitiveCap Ptest Ecompare cost ht hD hprimitive htest hcompare hcost
  let sourceLog := 2 + D ^ 2 + primitiveCap + max 0 Ptest
  let L := 2 + t ^ 2 + 2 * t
  let E := 2 * L + t + 18
  let Q := 4 * t + 3 * L + m + 25
  let T := 48 * ((3 * Q + 4) * m + 5 * Q + 10) + 2 * Q + 2 * m + 47
  have hsource : 0 ≤ sourceLog := by
    dsimp only [sourceLog]
    exact add_nonneg (add_nonneg (by positivity) hprimitive.1) (le_max_left _ _)
  have hsourceL : sourceLog ≤ L := by
    have hsquare := pow_le_pow_left₀ hD.1 hD.2 2
    dsimp only [sourceLog, L]
    rw [max_eq_right htest.1]
    linarith only [hsquare, hprimitive.2, htest.2]
  have hE : 0 ≤ E := by dsimp only [E, L]; positivity
  have hT : 0 ≤ T := by dsimp only [T, Q, L]; positivity
  have hcoarse : 0 ≤ 2 * sourceLog + Ecompare + 18 := by
    linarith only [hsource, hcompare.1]
  have hcoarseE : 2 * sourceLog + Ecompare + 18 ≤ E := by
    dsimp only [E]
    linarith only [hsourceL, hcompare.2]
  have hQ : D + ((D + sourceLog + 4) + (cost + 1)) +
      (2 * sourceLog + Ecompare + 18) + m + 2 ≤ Q := by
    dsimp only [Q]
    linarith only [hsourceL, hD.2, hcost.2, hcompare.2]
  have hQm := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α := ℝ) m)
  have hperturb : fixedPathSlicedPerturbationLog D (D + sourceLog + 4) (cost + 1)
      (2 * sourceLog + Ecompare + 18) m ≤ T := by
    dsimp only [fixedPathSlicedPerturbationLog, fixedPathPerturbationLog, T]
    nlinarith only [hQ, hQm]
  have htotal : T + E ≤ (t + C) ^ C := by
    simpa [Tpoly, Epoly, Qpoly, Lpoly, T, Q, E, L] using hbound t ht
  exact ⟨⟨fixedPathSlicedPerturbationLog_nonneg hD.1
      (by linarith only [hD.1, hsource]) (by linarith only [hcost.1]) hcoarse m,
      hperturb.trans ((le_add_of_nonneg_right hE).trans htotal)⟩,
    ⟨hcoarse, hcoarseE.trans ((le_add_of_nonneg_left hT).trans htotal)⟩⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedRelativeEndpointComparisonBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def preparedRelativeEndpointTestLog (localBudget earlyNative : ℝ) : ℝ :=
  max localBudget (3 * earlyNative + 3)

def preparedRelativeEndpointComparisonLog
    (localBudget earlyNative earlyMass u p cost : ℝ) : ℝ :=
  max (preparedRelativeEndpointTestLog localBudget earlyNative)
    (2 * u + 4 * p + max 0 earlyMass + 20) + 2 + cost + cost + 8

theorem preparedRelativeEndpointTestLog_nonneg {localBudget earlyNative : ℝ}
    (hlocal : 0 ≤ localBudget) :
    0 ≤ preparedRelativeEndpointTestLog localBudget earlyNative :=
  hlocal.trans (le_max_left _ _)

theorem preparedRelativeEndpointTestLog_local (localBudget earlyNative : ℝ) :
    localBudget ≤ preparedRelativeEndpointTestLog localBudget earlyNative :=
  le_max_left _ _

theorem preparedRelativeEndpointTestLog_native (localBudget earlyNative : ℝ) :
    3 * earlyNative + 3 ≤ preparedRelativeEndpointTestLog localBudget earlyNative :=
  le_max_right _ _

theorem preparedRelativeEndpointComparisonLog_nonneg
    {localBudget earlyNative earlyMass u p cost : ℝ}
    (hlocal : 0 ≤ localBudget) (hcost : 0 ≤ cost) :
    0 ≤ preparedRelativeEndpointComparisonLog localBudget earlyNative earlyMass u p cost := by
  have ht := preparedRelativeEndpointTestLog_nonneg (earlyNative := earlyNative) hlocal
  have hm := le_max_left (preparedRelativeEndpointTestLog localBudget earlyNative)
    (2 * u + 4 * p + max 0 earlyMass + 20)
  unfold preparedRelativeEndpointComparisonLog
  linarith only [ht, hm, hcost]

theorem preparedRelativeEndpointComparisonLog_test_precision
    (localBudget earlyNative earlyMass u p cost : ℝ) :
    preparedRelativeEndpointTestLog localBudget earlyNative + 2 + cost + cost + 8 ≤
      preparedRelativeEndpointComparisonLog localBudget earlyNative earlyMass u p cost := by
  unfold preparedRelativeEndpointComparisonLog
  linarith only [le_max_left (preparedRelativeEndpointTestLog localBudget earlyNative)
    (2 * u + 4 * p + max 0 earlyMass + 20)]

theorem preparedRelativeEndpointComparisonLog_model_precision
    {localBudget earlyNative earlyMass native mass u p cost : ℝ}
    (hnative : native ≤ earlyNative) (hmass : mass ≤ earlyMass) :
    max (max localBudget (3 * native + 3)) (2 * u + 4 * p + max 0 mass + 20) +
        2 + cost + cost + 8 ≤
      preparedRelativeEndpointComparisonLog localBudget earlyNative earlyMass u p cost := by
  have htest : max localBudget (3 * native + 3) ≤
      preparedRelativeEndpointTestLog localBudget earlyNative :=
    max_le_max le_rfl (by linarith only [hnative])
  have hmodel : 2 * u + 4 * p + max 0 mass + 20 ≤
      2 * u + 4 * p + max 0 earlyMass + 20 := by
    linarith only [max_le_max (le_refl (0 : ℝ)) hmass]
  have hmax := max_le_max htest hmodel
  unfold preparedRelativeEndpointComparisonLog
  linarith only [hmax]

theorem preparedRelativeEndpointComparisonLog_forecast_accuracy
    {localBudget earlyNative earlyMass u p cost : ℝ} (hcost : 0 ≤ cost) :
    2 * u + 4 * p + 12 ≤
      preparedRelativeEndpointComparisonLog localBudget earlyNative earlyMass u p cost := by
  have hmax := le_max_right (preparedRelativeEndpointTestLog localBudget earlyNative)
    (2 * u + 4 * p + max 0 earlyMass + 20)
  have hmass : 0 ≤ max 0 earlyMass := le_max_left _ _
  unfold preparedRelativeEndpointComparisonLog
  linarith only [hmax, hmass, hcost]

theorem exists_preparedRelativeEndpointComparisonLog_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {t localBudget earlyNative earlyMass u p cost : ℝ},
      0 ≤ t → localBudget ∈ Set.Icc 0 t → earlyNative ∈ Set.Icc 0 t →
      earlyMass ∈ Set.Icc 0 t → u ∈ Set.Icc 0 t → p ∈ Set.Icc 0 t →
      cost ∈ Set.Icc 0 t →
      preparedRelativeEndpointTestLog localBudget earlyNative ∈ Set.Icc 0 ((t + C) ^ C) ∧
      preparedRelativeEndpointComparisonLog localBudget earlyNative earlyMass u p cost ∈
        Set.Icc 0 ((t + C) ^ C) := by
  let poly : Polynomial ℕ := 9 * Polynomial.X + 30
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro t localBudget earlyNative earlyMass u p cost ht hlocal hnative hmass hu hp hcost
  have htest : preparedRelativeEndpointTestLog localBudget earlyNative ≤ 3 * t + 3 :=
    max_le (by linarith only [hlocal.2, ht]) (by linarith only [hnative.2])
  have hmodel : max (preparedRelativeEndpointTestLog localBudget earlyNative)
      (2 * u + 4 * p + max 0 earlyMass + 20) ≤ 7 * t + 20 := by
    rw [max_eq_right hmass.1]
    exact max_le (by linarith only [htest, ht])
      (by linarith only [hu.2, hp.2, hmass.2])
  have hcompare : preparedRelativeEndpointComparisonLog localBudget earlyNative earlyMass u p cost ≤
      9 * t + 30 := by
    unfold preparedRelativeEndpointComparisonLog
    linarith only [hmodel, hcost.2]
  have hbound : 9 * t + 30 ≤ (t + C) ^ C := by
    simpa [poly] using hpoly t ht
  exact ⟨⟨preparedRelativeEndpointTestLog_nonneg hlocal.1,
      (by linarith only [htest, ht] : preparedRelativeEndpointTestLog localBudget earlyNative ≤
        9 * t + 30).trans hbound⟩,
    ⟨preparedRelativeEndpointComparisonLog_nonneg hlocal.1 hcost.1, hcompare.trans hbound⟩⟩

def preparedRelativeEndpointSourceLog (D primitiveCap Ptest : ℝ) : ℝ :=
  2 + D ^ 2 + primitiveCap + max 0 Ptest

def preparedRelativeEndpointCoarseLog (D primitiveCap Ptest Ecompare : ℝ) : ℝ :=
  2 * preparedRelativeEndpointSourceLog D primitiveCap Ptest + Ecompare + 18

noncomputable def preparedRelativeEndpointSigmaLog
    (D primitiveCap Ptest Ecompare cost : ℝ) (m : ℕ) : ℝ :=
  fixedPathSlicedPerturbationLog D
    (D + preparedRelativeEndpointSourceLog D primitiveCap Ptest + 4) (cost + 1)
    (preparedRelativeEndpointCoarseLog D primitiveCap Ptest Ecompare) m

theorem preparedRelativeEndpointSourceLog_nonneg {D primitiveCap Ptest : ℝ}
    (hcap : 0 ≤ primitiveCap) : 0 ≤ preparedRelativeEndpointSourceLog D primitiveCap Ptest := by
  unfold preparedRelativeEndpointSourceLog
  positivity

theorem preparedRelativeEndpointCoarseLog_nonneg {D primitiveCap Ptest Ecompare : ℝ}
    (hcap : 0 ≤ primitiveCap) (hE : 0 ≤ Ecompare) :
    0 ≤ preparedRelativeEndpointCoarseLog D primitiveCap Ptest Ecompare := by
  have hsource := preparedRelativeEndpointSourceLog_nonneg (D := D) (Ptest := Ptest) hcap
  unfold preparedRelativeEndpointCoarseLog
  positivity

theorem preparedRelativeEndpointSigmaLog_nonneg {D primitiveCap Ptest Ecompare cost : ℝ}
    (hD : 0 ≤ D) (hcap : 0 ≤ primitiveCap) (hE : 0 ≤ Ecompare) (hcost : 0 ≤ cost) (m : ℕ) :
    0 ≤ preparedRelativeEndpointSigmaLog D primitiveCap Ptest Ecompare cost m := by
  have hsource := preparedRelativeEndpointSourceLog_nonneg (D := D) (Ptest := Ptest) hcap
  exact fixedPathSlicedPerturbationLog_nonneg hD (by positivity) (by positivity)
    (preparedRelativeEndpointCoarseLog_nonneg hcap hE) m

theorem exists_preparedRelativeEndpointPerturbationLog_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {t D primitiveCap Ptest Ecompare cost : ℝ},
      0 ≤ t → D ∈ Set.Icc 0 t → primitiveCap ∈ Set.Icc 0 t →
      Ptest ∈ Set.Icc 0 t → Ecompare ∈ Set.Icc 0 t → cost ∈ Set.Icc 0 t →
      preparedRelativeEndpointSigmaLog D primitiveCap Ptest Ecompare cost m ∈
        Set.Icc 0 ((t + C) ^ C) ∧
      preparedRelativeEndpointCoarseLog D primitiveCap Ptest Ecompare ∈
        Set.Icc 0 ((t + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedEndpointPerturbation_budget m
  refine ⟨C, hC, ?_⟩
  intro t D primitiveCap Ptest Ecompare cost ht hD hcap htest hcompare hcost
  exact hbound ht hD hcap htest hcompare hcost

end Erdos3.VectorPolynomial

end

end OAI
end

