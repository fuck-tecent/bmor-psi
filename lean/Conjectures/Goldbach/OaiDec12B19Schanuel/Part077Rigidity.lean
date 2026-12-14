import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part068ProBetti
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.PiTopology
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part066Transport
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part071TensorPoly

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma invProdEq77 {G : Type*} [Group G] (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev _ _

-- OAI.NumberTheory.Transcendence.Curves.Paths.TWordsNorm
section

/-!
# Sum norm on truncated words

On a finite alphabet, use the ℓ¹ norm so multiplication is contractive.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α R S : Type*} [Finite α] {n : ℕ} {l : List α}

section
variable [NormedAddCommGroup R]

/-- Implementation via PiLp; keep reductions light by not exposing it.
Use the instance below instead. -/
def normedGroupAux : ULift.{0} (NormedAddCommGroup (TWords R α n)) := by
  letI := (PiLp.normedAddCommGroupToPi 1 (fun _ : Word α n => R)).toNormedAddGroup
  exact ⟨NormedAddCommGroup.induced _ _ (coeffEquivₗ ℤ) coeff_injective⟩

instance normedGroup : NormedAddCommGroup (TWords R α n) where
  __ := normedGroupAux.down
  toAddCommGroup := inferInstance
  toUniformSpace := inferInstance
  uniformity_dist := by exact normedGroupAux.down.uniformity_dist
  dist_eq := by exact normedGroupAux.down.dist_eq

theorem norm_eq_sum (f : TWords R α n) :
    ‖f‖ = ∑ w : Word α n, ‖f w‖ := by
  change ‖WithLp.toLp 1 f.coeff‖ = _
  rw [PiLp.norm_eq_of_L1]
  simp

theorem norm_apply_le (f : TWords R α n) (l : List α) :
    ‖f l‖ ≤ ‖f‖ := by
  by_cases hl : l.length ≤ n
  · rw [norm_eq_sum]
    exact Finset.single_le_sum (f := fun w : Word α n => ‖f w‖)
      (by intros; exact norm_nonneg _) (Finset.mem_univ ⟨l, hl⟩)
  · rw [apply_of_length_gt _ (Nat.lt_of_not_ge hl), norm_zero]
    exact norm_nonneg _

theorem norm_le_card_mul {f : TWords R α n} {C : ℝ}
    (h : ∀ l : List α, l.length ≤ n → ‖f l‖ ≤ C) :
    ‖f‖ ≤ Fintype.card (Word α n) * C := by
  rw [norm_eq_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun w : Word α n => ‖f w‖) (g := fun _ => C) (fun w _ => h _ w.isLe)

instance [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (TWords R α n) := by
  refine IsBoundedSMul.of_norm_smul_le fun r f => ?_
  rw [norm_eq_sum, norm_eq_sum, Finset.mul_sum]
  simp only [smul_apply]
  exact Finset.sum_le_sum fun _ _ => norm_smul_le ..

instance [NormedField S] [NormedSpace S R] : NormedSpace S (TWords R α n) where
  norm_smul_le := norm_smul_le

end

section
variable [NormedRing R]

theorem norm_smul_W (r : R) (hl : l.length ≤ n) :
    ‖(r • W l : TWords R α n)‖ = ‖r‖ := by
  classical
  rw [norm_eq_sum, Finset.sum_eq_single (⟨l, hl⟩ : Word α n)]
  · simp [hl]
  · intro w _ hw
    have : l ≠ w.val := fun h => hw (BWord.ext h.symm)
    simp [this]
  · simp

theorem norm_smul_W_le (r : R) (l : List α) :
    ‖(r • W l : TWords R α n)‖ ≤ ‖r‖ := by
  by_cases h : l.length ≤ n
  · rw [norm_smul_W _ h]
  · simp [W_of_length_gt (Nat.lt_of_not_ge h)]

section
omit [Finite α]
private theorem left (r : R) (f : TWords R α n) : const r * f = r • f := by apply Series.ext; intro l hl; simp

private theorem right (r : R) (l : List α) :
    (W l * const r : TWords R α n) = const r * W l := by
  classical
  apply Series.ext; intro l hl; simp

private theorem smul_product (r s : R) (l q : List α) :
    ((r • W l) * (s • W q) : TWords R α n) = (r*s) • W (l++q) := by
  simp only [← left]
  rw [mul_assoc, ← mul_assoc (W l), right, mul_assoc (const s), W_mul_W, ← mul_assoc,
      const_mul]
end

instance : NormedRing (TWords R α n) where
  dist_eq := normedGroup.dist_eq
  norm_mul_le f g := by
    conv_lhs => rw [← sum_W f, ← sum_W g, Finset.sum_mul]
    conv_rhs => rw [norm_eq_sum, norm_eq_sum, Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [smul_product]
    exact (norm_smul_W_le _ _).trans (norm_mul_le ..)

instance [NormedField S] [NormedAlgebra S R] : NormedAlgebra S (TWords R α n) where
  norm_smul_le := norm_smul_le

@[simp] theorem norm_const (r : R) : ‖(const r : TWords R α n)‖ = ‖r‖ := by
  simpa [← left] using norm_smul_W (α := α) (n := n) r (l := []) (by simp)

instance [NormOneClass R] : NormOneClass (TWords R α n) where
  norm_one := (norm_const _).trans norm_one

@[simp] theorem norm_W [NormOneClass R] (l : List α) :
    ‖(W l : TWords R α n)‖ = if l.length ≤ n then 1 else 0 := by
  split
  · rename_i h; simpa using norm_smul_W (1 : R) h
  · rename_i h; simp [W_of_length_gt (Nat.lt_of_not_ge h)]

@[simp] theorem norm_X [NormOneClass R] (a : α) :
    ‖(X a : TWords R α n)‖ = if 1 ≤ n then 1 else 0 := norm_W _

theorem norm_X_le [NormOneClass R] (a : α) :
    ‖(X a : TWords R α n)‖ ≤ 1 := by rw [norm_X]; split <;> simp

end

theorem norm_trunc_le [NormedCommRing R] {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (f : TWords R α n) : ‖trunc h f‖ ≤ ‖f‖ := by
  rw [norm_eq_sum f]
  conv_lhs => rw [← sum_W f, map_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [map_smul, trunc_W]
  exact norm_smul_W_le ..

end OAI.NumberTheory.Transcendence.Curves.Series

end
end
end

-- OAI.Algebra.PowerSeries.Derivation
section

/-!
# Coefficientwise derivation

A derivation of the coefficient ring extends to a derivation of the power series ring
that kills the variable and commutes with formal differentiation.
-/

noncomputable section

open PowerSeries

namespace OAI.Algebra.PowerSeries

variable {R K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable (D : Derivation R K K)

/-- Apply a derivation to each coefficient of a formal power series. -/
def coeffDeriv : Derivation R K⟦X⟧ K⟦X⟧ where
  toFun f := mk fun n => D (coeff n f)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp
  map_one_eq_zero' := by ext; simp [coeff_one, apply_ite D]
  leibniz' f g := by
    change mk (fun n => D (coeff n (f * g))) =
      f * mk (fun n => D (coeff n g)) + g * mk (fun n => D (coeff n f))
    rw [mul_comm g]
    ext n
    simp only [map_add, coeff_mul, coeff_mk, map_sum, D.leibniz, smul_eq_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    rw [mul_comm _ (D (coeff _ f))]

lemma coeff_coeffDeriv (f : K⟦X⟧) (n : ℕ) : coeff n (coeffDeriv D f) = D (coeff n f) :=
  coeff_mk n (fun i => D (coeff i f))

lemma constantCoeff_coeffDeriv (f : K⟦X⟧) :
    constantCoeff (coeffDeriv D f) = D (constantCoeff f) := by
  simpa using coeff_coeffDeriv D f 0

lemma coeffDeriv_C (x : K) : coeffDeriv D (C x) = C (D x) := by
  ext
  simp [coeff_coeffDeriv, coeff_C, apply_ite D]

lemma coeffDeriv_X : coeffDeriv D X = 0 := by
  ext
  simp [coeff_coeffDeriv, coeff_X, apply_ite D]

/-- Coefficientwise derivation commutes with differentiation in the variable. -/
lemma derivative_coeffDeriv (f : K⟦X⟧) :
    derivative (coeffDeriv D f) = coeffDeriv D (derivative f) := by
  ext
  simp [coeff_coeffDeriv, coeff_derivative, D.leibniz, mul_comm]

end OAI.Algebra.PowerSeries

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Differential
section

/-!
# Formal transport and the connection

Along a straight formal arc, differentiating in the arc variable gives
the horizontal equation by formal iterated integration. Now let an
absolute derivation act on the coefficients (both basepoint and slope
can move). The discrepancy of horizontal compatibility for that
derivation is a solution of the original ODE with zero constant
coefficient: here one uses the integrability of the connection.
We work at the level of an individual endpoint, then assemble.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open PowerSeries OAI.Algebra.PowerSeries

variable (p : Pole) {n : ℕ}

section alg

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (D : Derivation k R R)

def wsp : Words R n →+ Words R n where
  toFun f := Series.of (D ∘ f)
  map_zero' := by
    apply Series.ext; intro w hw
    simp [Series.of_apply _ hw]
  map_add' _ _ := by
    apply Series.ext; intro w hw
    simp [Series.of_apply _ hw]

variable (f g : Words R n)

lemma wsp_apply (l) : wsp D f l = D (f l) := by
  by_cases h : (Bound.fin n).Allows l.length
  · exact Series.of_apply (D ∘ f) h
  · rw [Series.apply_long _ h, Series.apply_long _ h, map_zero]

lemma wsp_one : wsp D (1 : Words R n) = 0 := by
  apply Series.ext; intro l hl; simp [wsp_apply, apply_ite D]

lemma wsp_mul :
    wsp D (f*g) = wsp D f * g + f * wsp D g := by
  apply Series.ext; intro l hl
  simp only [Series.add_apply, wsp_apply, Series.mul_apply _ _ hl, map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [D.leibniz]; simp; ring

lemma wsp_W (w) : wsp D (Series.W w : Words R n) = 0 := by
  apply Series.ext; intro l hl; simp [wsp_apply, apply_ite D]

lemma wsp_letters (c : Bool → R) :
    wsp D (letters n c) = letters n (D ∘ c) := by
  apply Series.ext; intro l hl
  simp [wsp_apply, letters, apply_ite D]

lemma wsp_leftMatrix :
    (Series.leftMatrix f).map D = Series.leftMatrix (wsp D f) := by
  ext w v
  rw [Matrix.map_apply, Series.leftMatrix_apply, Series.leftMatrix_apply,
    ← wsp_apply, wsp_mul, wsp_W, mul_zero, add_zero]

lemma wsp_rightMatrix :
    (rightMatrix f).map D = rightMatrix (wsp D f) := by
  ext w v
  rw [Matrix.map_apply, rightMatrix_apply, rightMatrix_apply, ← wsp_apply, wsp_mul, wsp_W,
    zero_mul, zero_add]

lemma dmat_mul {μ ν σ : Type*} [Fintype ν]
    (A : Matrix μ ν R) (B : Matrix ν σ R) :
    (A * B).map D = (A.map D) * B + A * (B.map D) := by
  ext
  simp [Matrix.mul_apply, D.leibniz, Finset.sum_add_distrib, add_comm, mul_comm]

lemma wsp_inv {F : Ones R n} {a b}
    (h : wsp D F.val = a * F.val - F.val * b) :
    wsp D (F⁻¹).val = b * (F⁻¹).val - (F⁻¹).val * a := by
  have left : (F⁻¹).val * F.val = 1 := congrArg Subtype.val (inv_mul_cancel F)
  have zero := wsp_mul D (F⁻¹).val F.val
  rw [left, wsp_one, h, mul_sub, ← mul_assoc, ← mul_assoc _ F.val, left, one_mul] at zero
  apply (Series.isUnit_of_aug_one F.property).mul_left_inj.mp
  rw [sub_mul, mul_assoc, left, mul_one]
  rw [← add_sub_assoc] at zero
  exact eq_sub_of_add_eq (sub_eq_zero.mp zero.symm)

lemma dmat_switch {F G : Ones R n} {a b u v}
    (hF : wsp D F.val = a * F.val - F.val * u)
    (hG : wsp D G.val = b * G.val - G.val * v) :
    (switch (F,G)).val.map D =
      (Series.leftMatrix b - rightMatrix a) * (switch (F,G)).val -
      (switch (F,G)).val * (Series.leftMatrix v - rightMatrix u) := by
  simp only [switch_val, dmat_mul, wsp_leftMatrix, wsp_rightMatrix, wsp_inv D hF, hG,
    map_sub, map_mul, rightMatrix_mul, sub_mul, mul_sub, mul_assoc]
  rw [(leftMatrix_comm v _).eq, (leftMatrix_comm G.val a).symm.left_comm]
  abel

variable {ι μ : Type*} [DecidableEq ι]

/-- Product rule, adapting the proof in JetBound. -/
lemma dprod (s : Finset ι) (r : ι → R) :
    D (∏ i ∈ s, r i) = ∑ i ∈ s, D (r i) * ∏ j ∈ s.erase i, r j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, add_comm, Finset.sum_insert hi,
      Finset.erase_insert hi, smul_eq_mul, mul_comm, ih, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
      Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h)),
      mul_left_comm]

variable [Fintype ι] [Fintype μ] [DecidableEq μ]

lemma dmat_kron {A M N : ι → Matrix μ μ R}
    (h : ∀ i, (A i).map D = M i * A i - A i * N i) :
    (piKronecker A).map D =
      (∑ i, TPower.slot i (M i)) * piKronecker A -
      piKronecker A * (∑ i, TPower.slot i (N i)) := by
  ext w v
  rw [Matrix.map_apply, piKronecker_apply, dprod, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have aux B : piKronecker (Function.update A i B) w v =
      B (w i) (v i) * ∏ j ∈ Finset.univ.erase i, A j (w j) (v j) := by
    rw [piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change ((A i).map D) (w i) (v i) * _ = _
  rw [slot_kron, kron_slot, Matrix.sub_apply, aux, aux, h i, Matrix.sub_apply, sub_mul]

end alg

section curl
variable (n)
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (x : R)

lemma commute_form (a b : R) :
    Commute (letters n (form p x a)) (letters n (form p x b)) := by
  rw [← mul_one a, ← mul_one b, form_smul, form_smul, letters_smul, letters_smul]
  exact ((Commute.refl _).smul_left _).smul_right _

variable (D E : Derivation ℚ R R)

lemma curl_form (hx : Clear p x) (he : Function.Commute D E) :
    wsp D (letters n (form p x (E x))) =
      wsp E (letters n (form p x (D x))) := by
  rw [wsp_letters, wsp_letters]
  congr 1
  ext b
  have aux (D : Derivation ℚ R R) (a : R) :
      (x - algebraMap ℚ R (p.emb b)) * D (form p x a b) =
        D a - a * D x * Ring.inverse (x - algebraMap ℚ R (p.emb b)) := by
    have t := D.leibniz (x - algebraMap ℚ R (p.emb b)) (form p x a b)
    rw [form, mul_left_comm, Ring.mul_inverse_cancel _ (hx _), mul_one,
      map_sub, D.map_algebraMap, sub_zero, smul_eq_mul, smul_eq_mul] at t
    rw [t]
    unfold form; ring
  apply (hx b).mul_right_inj.mp
  rw [Function.comp_apply, Function.comp_apply, aux, aux, he x,
    mul_comm (E x) (D x)]

end curl

variable {K : Type*} [Field K] [Algebra ℚ K]

section
omit [Algebra ℚ K] in
lemma flat_iff (c) (H : Words K⟦X⟧ n) :
    FormalHol.Flat c H ↔
      wsp (derivative (R := K)) H = letters n c * H := by
  constructor
  · intro h
    apply Series.ext; intro l hl
    rw [wsp_apply]
    cases l with
    | nil => simp [h.deriv_nil, letters_nil]
    | cons => rw [h.deriv_cons _ _ hl, letters_mul_cons _ _ _ _ hl]
  · intro h
    constructor
    · rw [← wsp_apply, h]; simp [letters_nil]
    intro b l hl
    rw [← wsp_apply, h, letters_mul_cons _ _ _ _ hl]

variable (n)
variable (x a : K)

lemma derivative_blade :
    wsp (derivative (R := K)) (blade p n x a).val =
      letters n (form p (line x a) (C a)) * (blade p n x a).val := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  exact (flat_iff ..).mp (FormalHol.flat_frame _)

variable (D : Derivation ℚ K K)

lemma coeffDeriv_transport (hx : Safe p x) :
    wsp (coeffDeriv D) (blade p n x a).val =
      letters n (form p (line x a) (coeffDeriv D (line x a))) * (blade p n x a).val -
      (blade p n x a).val * letters n (form p (C x) (C (D x))) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let H := (blade p n x a).val
  let L := letters n (form p (line x a) (coeffDeriv D (line x a)))
  let c := form p (line x a) (C a)
  have curl : wsp (derivative (R := K)) L = wsp (coeffDeriv D) (letters n c) := by
    have h := curl_form p n (line x a) ((derivative (R := K)).restrictScalars ℚ) (coeffDeriv D)
      (clear_line _ _ _ hx) (derivative_coeffDeriv D)
    change wsp (derivative (R := K)) L = wsp (coeffDeriv D)
      (letters n (form p (line x a) (derivative (R := K) (line x a)))) at h
    rw [derivative_line] at h
    exact h
  have flat : FormalHol.Flat c (wsp (coeffDeriv D) H - L * H) := by
    rw [flat_iff, map_sub, wsp_mul]
    have e : wsp (derivative (R := K)) (wsp (coeffDeriv D) H) =
        wsp (coeffDeriv D) (wsp (derivative (R := K)) H) := by apply Series.ext; intro l hl; simp [wsp_apply, derivative_coeffDeriv]
    have hd : wsp (derivative (R := K)) H = letters n c * H := derivative_blade ..
    have cd : Commute L (letters n c) := commute_form _ _ _ _ _
    rw [e, hd, wsp_mul, curl, mul_sub, cd.left_comm]
    abel
  have l0 : Series.map constantCoeff L = letters n (form p x (D x)) := by
    unfold L
    rw [letters_map, map_form _ _ _ _ (clear_line _ _ _ hx),
      constantCoeff_coeffDeriv, constantCoeff_line]
  have h0 : Series.map constantCoeff H = 1 :=
    congrArg Subtype.val (constant_blade ..)
  have d0 : Series.map constantCoeff (wsp (coeffDeriv D) H) = 0 := by
    rw [show Series.map constantCoeff (wsp (coeffDeriv D) H) =
          wsp D (Series.map constantCoeff H) by apply Series.ext; intro l hl; simp [wsp_apply, constantCoeff_coeffDeriv],
      h0, wsp_one]
  have t := flat.factor
  rw [map_sub, d0, map_mul, h0, mul_one, zero_sub, l0, map_neg, letters_map,
    map_form _ _ _ _ ((clear_iff _ _).mpr hx), mul_neg] at t
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at t
  exact t

end

variable (n) {ι : Type} [Fintype ι] [DecidableEq ι]
variable (z c : Coord ι → K)

lemma derivative_drive1 (x y a b : K) :
    (drive1 p n x y a b).val.map (derivative (R := K)) =
      omega1 p n (line x a) (line y b) (C a) (C b) * (drive1 p n x y a b).val := by
  unfold omega1 drive1
  have h (x a : K) :
      wsp (derivative (R := K)) (blade p n x a).val =
        letters n (form p (line x a) (C a)) * (blade p n x a).val - (blade p n x a).val * 0 := by
    rw [derivative_blade, mul_zero, sub_zero]
  rw [dmat_switch _ (h x a) (h y b), map_zero, map_zero, sub_zero, mul_zero, sub_zero]

lemma derivative_drive :
    (drive p n z c).val.map (derivative (R := K)) =
      omega p n (lines z c) (C ∘ c) * (drive p n z c).val := by
  rw [← sub_zero (_ * _), ← mul_zero (drive p n z c).val]
  have e : (0 : Matrix (Ix n ι) (Ix n ι) K⟦X⟧) = ∑ i, TPower.slot i 0 := by simp
  rw [e, drive, tensorFamily_val, omega]
  apply dmat_kron
  intro i
  rw [derivative_drive1, mul_zero, sub_zero]
  rfl

lemma coeffDeriv_tensor (D : Derivation ℚ K K) (hz : ∀ i, Safe p (z i)) :
    (drive p n z c).val.map (coeffDeriv D) =
      omega p n (lines z c) (coeffDeriv D ∘ lines z c) * (drive p n z c).val -
      (drive p n z c).val * (omega p n z (D ∘ z)).map C := by
  rw [map_omega _ _ _ _ _ (fun i => (clear_iff ..).mpr (hz i)), drive, tensorFamily_val,
    omega, omega]
  apply dmat_kron
  intro i
  exact dmat_switch _
    (coeffDeriv_transport p n _ (c (i,false)) D (hz (i,false)))
    (coeffDeriv_transport p n _ (c (i,true)) D (hz (i,true)))

lemma drive_factor (G : Matrix (Ix n ι) (Ix n ι) K⟦X⟧)
    (h : G.map (derivative (R := K)) = omega p n (lines z c) (C ∘ c) * G) :
    G = (drive p n z c).val * (G.map constantCoeff).map C := by
  let B := drive p n z c
  let H := (B⁻¹).val * G
  have e : B.val * H = G := B.mul_inv_cancel_left G
  have d : H.map (derivative (R := K)) = 0 := by
    apply B.isUnit.mul_right_inj.mp
    apply add_left_cancel (a := B.val.map (derivative (R := K)) * H)
    rw [← dmat_mul, e, h, mul_zero, add_zero,
      show B.val.map _ = _ from derivative_drive p n z c, mul_assoc, e]
  have h0 : G.map constantCoeff = H.map constantCoeff := by
    have b0 : B.val.map constantCoeff = 1 := congrArg Units.val (constant_drive p n z c)
    rw [← e, Matrix.map_mul, b0, one_mul]
  rw [h0]
  refine e.symm.trans (congrArg _ ?_)
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.map_apply]
  apply derivative.ext
  · rw [derivative_C]
    exact congrFun (congrFun d i) j
  · simp

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic
section

/-!
# Analytic endpoints

The comparison matrix is locally holomorphic with derivative
given by the connection. Along a ray Taylor transport equals the
formal `drive`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open Filter Topology
open scoped Matrix.Norms.Operator

variable {p : Pole} {ι : Type} (n : ℕ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {s : ℂ}

namespace Dot

variable {d : Dot p} {w : ℂ}

open Path.Homotopic.Quotient Analytic

lemma continuousAt_go_left (h : d.Sees w) : ContinuousAt d.go w :=
  (continuousAt_go h).comp (continuousAt_const.prodMk continuousAt_id)

lemma branch (d : Dot p) :
    BranchAt (x := p.equiv p.one) (fun d => p.equiv (pt d))
      (fun e => e.path.map (Y := ↑(poleDomain p.punct)) p.equiv) d := by
  intro U hU
  filter_upwards [pathComponentIn_mem_nhds
    ((p.equiv.continuous.comp projection.continuous).continuousAt hU)] with e he
  obtain ⟨q,hq⟩ := he
  refine ⟨(q.map projection.continuous).map p.equiv.continuous, hq, ?_⟩
  let δ : πpath d.pt e.pt := (Path.Homotopic.Quotient.mk q).map projection
  have eq : e.path = d.path.trans δ := by
    rw [show δ = d.link e from proj_path _]
    simp [link]
  rw [eq]
  exact πpath.map_trans d.path δ (Y := ↑(poleDomain p.punct)) p.equiv

def H (d : Dot p) : Words ℂ n := (hol n d.path).val

lemma z_go_near (h : d.Sees w) :
    z ∘ d.go =ᶠ[𝓝 w] id :=
  (eventually_segment_subset p.safe_open h).mono fun _ hv => z_go hv

lemma deriv_H_go (h : d.Sees w) :
    HasDerivAt (fun v => H n (d.go v)) (letters n (form p w 1) * H n (d.go w)) w := by
  let R : Words ℂ n ≃L[ℂ] (W n → ℂ) :=
    (Series.coeffEquivₗ ℂ).toContinuousLinearEquiv
  suffices k : HasDerivAt (fun v => R (H n (d.go v)))
      (R (letters n (form p w 1) * H n (d.go w))) w by
    simpa [Function.comp_def] using! R.symm.hasFDerivAt.comp_hasDerivAt w k
  apply hasDerivAt_pi.mpr
  rintro ⟨l,hl⟩
  simp_rw [show ∀ F, R F = F.coeff from fun _ => rfl, Series.coeff_eq]
  change HasDerivAt (fun v => H n (d.go v) l)
    ((letters n (form p w 1) * H n (d.go w)) l) w
  cases l with
  | nil =>
    simp only [Series.mul_apply_nil, letters_nil, zero_mul]
    simp_rw [show ∀ e : Dot p, H n e [] = 1 from fun e => (hol n e.path).prop]
    exact hasDerivAt_const ..
  | cons b l =>
    rw [letters_mul_cons _ _ _ _ hl]
    let f v := p.equiv (d.go v).pt
    have hf : HolAt f w :=
      regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr (z_go_near h).symm))
    have eval : (poleForm p.punct b).eval f w = form p w 1 b := by
      rw [poleForm_eval _ _ hf]
      change deriv (z ∘ d.go) w / ((d.go w).z - _) = _
      rw [z_go h, (z_go_near h).deriv_eq, deriv_id, div_eq_mul_inv, form,
        Ring.inverse_eq_inv]
      rfl
    rw [← eval]
    exact (holonomy_deriv_cons (b := .fin n) (poleForm p.punct) _ _ _ hl).branch hf
      ((branch _).comp (continuousAt_go_left h))

lemma go_z_near (d : Dot p) : ∀ᶠ e in 𝓝 d, d.go e.z = e := by
  obtain ⟨U,hU,hd,hi⟩ := lh.isLocallyInjective d
  filter_upwards [hU.eventually_mem hd, continuous_z.continuousAt.eventually d.eventually_sees,
    ((continuousAt_go_left d.sees_self).comp continuous_z.continuousAt).eventually
      (hU.eventually_mem (by simpa))] with e he hs hu
  exact hi hu he (z_go hs)

lemma deriv_H {f : ℂ → Dot p} (hf : ContinuousAt f s) {a}
    (ha : HasDerivAt (z ∘ f) a s) :
    HasDerivAt (fun v => H n (f v)) (letters n (form p (f s).z a) * H n (f s)) s := by
  have h := (deriv_H_go n (f s).sees_self).scomp s ha
  rw [go_self, ← smul_mul_assoc, ← letters_smul, ← form_smul, mul_one] at h
  exact h.congr_of_eventuallyEq ((hf.eventually (go_z_near _)).mono fun v hv => congrArg _ hv.symm)

lemma analytic_H {f : E → Dot p} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (z ∘ f) x) :
    AnalyticAt ℂ (fun v => H n (f v)) x := by
  have h : AnalyticAt ℂ (fun w => H n ((f x).go w)) (f x).z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((f x).eventually_sees.mono fun _ hw => (deriv_H_go n hw).differentiableAt)
  refine (h.comp (f := z ∘ f) (x := x) ha).congr ?_
  exact (hf.eventually (go_z_near (f x))).mono fun v hv => congrArg (H n) hv

def Hu (d : Dot p) : (Words ℂ n)ˣ :=
  MonoidHom.toHomUnits (Submonoid.subtype _) (hol n d.path)

def Hi (d : Dot p) : Words ℂ n := ((hol n d.path)⁻¹).val

lemma H_Hi (d : Dot p) : H n d * Hi n d = 1 :=
  (Hu n d).mul_inv

lemma inverse_H (d : Dot p) : Ring.inverse (H n d) = Hi n d :=
  Ring.inverse_unit (Hu n d)

lemma analytic_Hi {f : E → Dot p} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (z ∘ f) x) :
    AnalyticAt ℂ (fun v => Hi n (f v)) x := by
  simp_rw [← inverse_H]
  exact (analyticAt_inverse (Hu n (f x))).comp (x := x) (f := fun v => H n (f v)) (analytic_H n hf ha)

lemma deriv_Hi {f : ℂ → Dot p} (hf : ContinuousAt f s) {a}
    (ha : HasDerivAt (z ∘ f) a s) :
    HasDerivAt (fun v => Hi n (f v)) (-(Hi n (f s) * letters n (form p (f s).z a))) s := by
  have d := (hasFDerivAt_ringInverse (𝕜 := ℂ) (Hu n (f s))).comp_hasDerivAt s
    (f := fun v => H n (f v)) (deriv_H n hf ha)
  rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    show ((Hu n (f s))⁻¹).val = Hi n (f s) from rfl] at d
  simpa only [Function.comp_def, inverse_H, mul_assoc, H_Hi, mul_one] using d

end Dot

open Dot

lemma cmp1_expr (d e : Dot p) :
    (cmp1 n d e).val = Series.leftMatrix (H n e) * rightMatrix (Hi n d) * rootMat p n := rfl

lemma lin_comp {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : V →ₗ[ℂ] Y) {f : E → V} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun v => L (f v)) x :=
  (L.toContinuousLinearMap.analyticAt _).comp hf

lemma lin_der {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : V →ₗ[ℂ] Y) {f : ℂ → V} {a : V} (hf : HasDerivAt f a s) :
    HasDerivAt (fun v => L (f v)) (L a) s :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf

lemma analytic_cmp1 {f g : E → Dot p} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (ha : AnalyticAt ℂ (z ∘ f) x) (hb : AnalyticAt ℂ (z ∘ g) x) :
    AnalyticAt ℂ (fun v => (cmp1 n (f v) (g v)).val) x := by
  simp_rw [cmp1_expr]
  apply AnalyticAt.op_mul _ analyticAt_const
  apply AnalyticAt.op_mul
  · have e := lin_comp Series.leftMatrix.toLinearMap (analytic_H n hg hb)
    simp only [AlgHom.toLinearMap_apply] at e
    exact e
  · exact lin_comp rightMatrix (analytic_Hi n hf ha)

lemma Dot.analytic_log {f : E → Dot p} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (z ∘ f) x) :
    AnalyticAt ℂ (fun v => (f v).log) x := by
  simpa only [cmp1_short_empty, log_one, sub_zero] using
    (analytic_cmp1 1 (f := fun _ => 1) continuousAt_const hf analyticAt_const ha).op_apply
      (short le_rfl) emptyW

lemma Dot.continuous_log : Continuous (log (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  exact ((analytic_log (continuousAt_go_left d.sees_self)
    (analyticAt_id.congr (z_go_near d.sees_self).symm)).continuousAt.comp
      (x := d) continuous_z.continuousAt).congr
        ((go_z_near d).mono fun _ h => congrArg log h)

lemma deriv_cmp1 {f g : ℂ → Dot p} (hf : ContinuousAt f s) (hg : ContinuousAt g s) {a b}
    (ha : HasDerivAt (z ∘ f) a s) (hb : HasDerivAt (z ∘ g) b s) :
    HasDerivAt (fun v => (cmp1 n (f v) (g v)).val)
      (omega1 p n (f s).z (g s).z a b * (cmp1 n (f s) (g s)).val) s := by
  have d := ((lin_der Series.leftMatrix.toLinearMap (deriv_H n hg hb)).mul
    (lin_der rightMatrix (deriv_Hi n hf ha))).mul_const (rootMat p n)
  simp only [AlgHom.toLinearMap_apply, map_mul, map_neg, rightMatrix_mul,
    mul_neg, ← sub_eq_add_neg] at d
  simp_rw [cmp1_expr, omega1]
  rw [← mul_assoc, sub_mul, ← mul_assoc, ← mul_assoc, ← (leftMatrix_comm _ _).eq, mul_assoc
    (Series.leftMatrix (H n (g s)))]
  exact d

variable [Fintype ι]

namespace Site

variable (t : Site p ι)

lemma z_go_near : z ∘ t.go =ᶠ[𝓝 t.z] id :=
  t.eventually_sees.mono fun _ => z_go

lemma go_z_near : ∀ᶠ u in 𝓝 t, t.go u.z = u := by
  have h : ∀ᶠ u in 𝓝 t, ∀ i, t.go u.z i = u i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually ((t i).go_z_near)
  exact h.mono fun _ => funext

omit [Fintype ι] in
lemma continuousAt_go_self : ContinuousAt t.go t.z :=
  (continuousAt_go t.sees_self).comp (continuousAt_const.prodMk continuousAt_id)

lemma map_z : Filter.map z (𝓝 t) = 𝓝 t.z := by
  refine le_antisymm continuous_z.continuousAt ?_
  calc
    𝓝 t.z = Filter.map id (𝓝 t.z) := by simp
    _ = Filter.map (z ∘ t.go) (𝓝 t.z) := (map_congr t.z_go_near).symm
    _ ≤ _ := by
      rw [← Filter.map_map]
      apply Filter.map_mono
      simpa [Tendsto] using t.continuousAt_go_self.tendsto

omit [Fintype ι] in
lemma continuous_log : Continuous (log (p := p) (ι := ι)) :=
  continuous_pi fun i => (Dot.continuous_log.comp (continuous_apply (i,true))).sub
    (Dot.continuous_log.comp (continuous_apply (i,false)))

end Site

variable [DecidableEq ι]

lemma analytic_cmp {f : E → Site p ι} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (Site.z ∘ f) x) :
    AnalyticAt ℂ (fun v => (cmp n (f v)).val) x := by
  have hz (i) : AnalyticAt ℂ (fun v => (f v i).z) x :=
    (analyticAt_pi_iff (f := fun i v => (f v i).z)).mp ha i
  apply analyticAt_op_iff.mpr
  intro w u
  simp only [cmp, tensorFamily_val, piKronecker_apply]
  refine Finset.analyticAt_fun_prod _ (f := fun i v =>
    (cmp1 n (f v (i,false)) (f v (i,true))).val (w i) (u i)) (fun i _ => ?_)
  exact (analytic_cmp1 n (continuousAt_pi.mp hf (i,false)) (continuousAt_pi.mp hf (i,true))
    (hz _) (hz _)).op_apply (w i) (u i)

lemma analytic_cmp_go (t : Site p ι) :
    AnalyticAt ℂ (fun w => (cmp n (t.go w)).val) t.z :=
  analytic_cmp n t.continuousAt_go_self (analyticAt_id.congr t.z_go_near.symm)

lemma continuous_cmp :
    Continuous (fun t : Site p ι => (cmp n t).val) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    ((analytic_cmp_go n t).continuousAt.comp (x := t) Site.continuous_z.continuousAt).congr ?_
  exact t.go_z_near.mono fun _ h => congrArg (fun e => (cmp n e).val) h

open scoped Matrix.Norms.Elementwise in
lemma deriv_kron {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A : ℂ → ι → Matrix μ μ ℂ} {M : ι → Matrix μ μ ℂ}
    (h : ∀ i, HasDerivAt (fun v => A v i) (M i * A s i) s) :
    HasDerivAt (fun v => piKronecker (A v))
      ((∑ i, TPower.slot i (M i)) * piKronecker (A s)) s := by
  rw [Finset.sum_mul]
  simp_rw [slot_kron]
  have hA : HasDerivAt A (fun i => M i * A s i) s := hasDerivAt_pi.mpr h
  have d := ((TPower.isPoly_piKronecker ℂ).differentiable (A s)).hasFDerivAt.comp_hasDerivAt s hA
  exact d.congr_deriv (TPower.fderiv_piKronecker ℂ (A s) (fun i => M i * A s i))

lemma deriv_cmp {f : ℂ → Site p ι} (hf : ContinuousAt f s) {a}
    (ha : HasDerivAt (Site.z ∘ f) a s) :
    HasDerivAt (fun v => (cmp n (f v)).val)
      (omega p n (f s).z a * (cmp n (f s)).val) s := by
  unfold omega cmp
  simp_rw [tensorFamily_val]
  refine deriv_kron (fun i => ?_)
  exact deriv_cmp1 n (continuousAt_pi.mp hf (i,false)) (continuousAt_pi.mp hf (i,true))
    (hasDerivAt_pi.mp ha _) (hasDerivAt_pi.mp ha _)

open PowerSeries Flags

set_option maxHeartbeats 950000 in
lemma tay_omega (z a : ℂ → Coord ι → ℂ)
    (hz : AnalyticAt ℂ z 0) (ha : AnalyticAt ℂ a 0)
    (hs : ∀ s i, Safe p (z s i)) :
    AnalyticAt ℂ (fun s => omega p n (z s) (a s)) 0 ∧
    taylorMatrix (fun s => omega p n (z s) (a s)) =
      omega p n (fun i => taylorSeries 0 (fun s => z s i))
        (fun i => taylorSeries 0 (fun s => a s i)) := by
  let R := analyticAtSubalgebra 0
  let ev s : R →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) s).comp R.val.toRingHom
  let Z (i) : R := ⟨fun s => z s i, (analyticAt_pi_iff (f := fun i s => z s i)).mp hz i⟩
  let A (i) : R := ⟨fun s => a s i, (analyticAt_pi_iff (f := fun i s => a s i)).mp ha i⟩
  have clear (i) : Clear p (Z i) := by
    intro b
    let u : R := Z i - algebraMap ℚ R (p.emb b)
    have ne (s) : u.val s ≠ 0 := by
      change ev s (Z i - _) ≠ 0
      rw [map_sub, RingHom.map_rat_algebraMap]
      exact ((clear_iff p _).mpr (hs s i) b).ne_zero
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, (mem_analyticAtSubalgebra.mp u.property).inv (ne 0)⟩, ?_⟩
    exact Subtype.ext (funext fun s => mul_inv_cancel₀ (ne s))
  have eq (s) : omega p n (z s) (a s) = (omega p n Z A).map (ev s) :=
    (map_omega p n (ev s) Z A clear).symm
  simp_rw [eq]
  exact ⟨analyticAt_op_iff.mpr (fun i j => (omega p n Z A i j).property),
    map_omega p n (taylorSeriesHom 0).toRingHom Z A clear⟩

variable (t : Site p ι) (c : Coord ι → ℂ)

omit [DecidableEq ι] in
lemma analytic_z_ray :
    AnalyticAt ℂ (Site.z ∘ t.ray c) 0 :=
  (analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)).congr
    (show (fun s : ℂ => t.z + s • c) =ᶠ[𝓝 0] _ from (t.ray_near c).mono fun _ h => h.1.symm)

lemma analytic_cmp_ray : AnalyticAt ℂ (fun s => (cmp n (t.ray c s)).val) 0 :=
  analytic_cmp n (t.ray_near c).self_of_nhds.2 (analytic_z_ray t c)

lemma taylorMatrix_cmp :
    taylorMatrix (fun s => (cmp n (t.ray c s)).val) =
      (drive p n t.z c).val * (cmp n t).val.map C := by
  let f s := (cmp n (t.ray c s)).val
  have hf : AnalyticAt ℂ f 0 := analytic_cmp_ray ..
  let z := Site.z ∘ t.ray c
  have he : z =ᶠ[𝓝 0] fun s => t.z + s • c := (t.ray_near c).mono fun _ h => h.1
  have dz : ∀ᶠ s in 𝓝 0, HasDerivAt z c s := by
    filter_upwards [he.eventually_nhds] with s hs
    apply HasDerivAt.congr_of_eventuallyEq _ hs
    simpa using (((hasDerivAt_id' s).smul_const c).const_add t.z)
  have hd : deriv f =ᶠ[𝓝 0] fun s => omega p n (z s) c * f s := by
    filter_upwards [dz,t.ray_near c] with s e g
    exact (deriv_cmp n g.2 e).deriv
  have hc : (taylorMatrix f).map constantCoeff = (cmp n t).val := calc
    _ = f 0 := Matrix.ext fun _ _ => constantCoeff_taylorSeries ..
    _ = _ := by simp [f]
  rw [← hc]
  apply drive_factor p n t.z c (taylorMatrix f)
  obtain ⟨ao,eo⟩ := tay_omega n z (fun _ => c) (analytic_z_ray ..) analyticAt_const
    (p := p) (fun _ => Site.safe _)
  have tz (i) : taylorSeries 0 (fun s => z s i) = lines t.z c i := calc
    _ = taylorSeries 0 (fun s => t.z i + c i * s) := by
      apply taylorSeries_congr
      exact he.mono fun s hs => (congrFun hs i).trans (congrArg (t.z i + ·) (mul_comm s (c i)))
    _ = _ := by
      rw [taylorSeries_fun_add analyticAt_const (g := fun s => c i * s) (analyticAt_const.mul analyticAt_id),
        taylorSeries_const_mul _ _ (fun s => s)]
      simp [lines,line]
  rw [← taylorMatrix_deriv hf, taylorMatrix_congr hd, taylorMatrix_mul ao hf, eo]
  simp only [tz, taylorSeries_const]
  rfl

/-! ## Normalized transport -/

lemma analytic_unit_inv {μ : Type*} [Fintype μ] [DecidableEq μ] {f : E → GL μ ℂ}
    (hf : AnalyticAt ℂ (fun v => (f v).val) x) :
    AnalyticAt ℂ (fun v => ((f v)⁻¹).val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact hf.op_inv (f x).isUnit

/-- Transport from one site to another. -/
def ride (u : Site p ι) : GL (Ix n ι) ℂ := cmp n u * (cmp n t)⁻¹

@[simp] lemma ride_self : ride n t t = 1 := mul_inv_cancel _

lemma inv_ride (u) : (ride n t u)⁻¹ = ride n u t := by rw [ride, invProdEq77, inv_inv, ride]

lemma ride_mul (u v) : ride n u v * ride n t u = ride n t v := by
  simp [ride, mul_assoc]

lemma analytic_ride {f : E → Site p ι} (hf : ContinuousAt f x)
    (ha : AnalyticAt ℂ (Site.z ∘ f) x) :
    AnalyticAt ℂ (fun v => (ride n t (f v)).val) x :=
  (analytic_cmp n hf ha).op_mul analyticAt_const

lemma analytic_ride_ray :
    AnalyticAt ℂ (fun s => (ride n t (t.ray c s)).val) 0 :=
  (analytic_cmp_ray n t c).op_mul analyticAt_const

lemma taylorMatrix_ride :
    taylorMatrix (fun s => (ride n t (t.ray c s)).val) =
      (drive p n t.z c).val := by
  simp only [ride, Units.val_mul]
  rw [taylorMatrix_mul (analytic_cmp_ray ..) analyticAt_const, taylorMatrix_cmp, taylorMatrix_const,
    mul_assoc, ← Matrix.map_mul, Units.mul_inv]
  simp

lemma taylorMatrix_ride_inv :
    taylorMatrix (fun s => ((ride n t (t.ray c s))⁻¹).val) =
      ((drive p n t.z c)⁻¹).val := by
  symm
  apply Units.inv_eq_of_mul_eq_one_right
  rw [← taylorMatrix_ride, ← taylorMatrix_mul (analytic_ride_ray ..) (analytic_unit_inv (analytic_ride_ray ..))]
  simp only [Units.mul_inv, taylorMatrix_one]

lemma ride_switch (u) :
    ride n t u =
      tensorFamily (fun i => switch (hol n ((t (i,false)).link (u (i,false))),
        hol n ((t (i,true)).link (u (i,true))))) := by
  rw [ride, mul_inv_eq_iff_eq_mul, cmp, cmp, ← tensorFamily_mul]
  exact congrArg tensorFamily (funext fun _ => cmp1_move ..)

lemma gradedScaling_ride (u) : GradedScaling deg 1 (ride n t u).val := by
  rw [ride_switch]
  exact GradedScaling.kron (fun _ => gradedScaling_switch _)

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Rigidity
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

namespace Returns

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Pole} {m n : ℕ}

abbrev Mat (n) (ι) := Matrix (Ix n ι) (Ix n ι) ℂ

/-- First-column constraint. -/
def Test (m : ℕ) (T : Mat n ι) : Prop :=
  ∀ w, m < deg w → T w emptyIx = 0

/-- Return at the basepoint. -/
def R (n : ℕ) (g : LoopFamily p ι) :=
  ride n 1 (Site.twist 1 g)

variable (n)

lemma R_one : R n (1 : LoopFamily p ι) = 1 := by simp [R]

lemma R_mul (g h : LoopFamily p ι) : R n (g*h) = R n g * R n h := by
  simp only [R, ride, cmp_twist, map_mul, mul_assoc, inv_mul_cancel_left]

lemma R_switch (g : LoopFamily p ι) :
    R n g = tensorFamily (fun i =>
      switch (hol n (g (i,false)), hol n (g (i,true)))) := by
  rw [R, ride_switch]
  have link (a : Loop p) : hol n (Dot.link 1 (Dot.twist 1 a)) = hol n a := by
    rw [Dot.link, hol_trans, Dot.path_twist, hol_trans, hol_symm, Dot.path_one, hol_refl]
    rw [inv_one, one_mul, mul_one]
  simp only [Pi.one_apply, Site.twist, link]

def duo (g h : ι → Loop p) : LoopFamily p ι
  | (i,false) => g i
  | (i,true) => h i

def L (g : Loop p) := Series.leftMatrix (hol n g).val
def S (g : Loop p) := rightMatrix (hol n g).val

lemma L_one : L n (1 : Loop p) = 1 := by rw [L, BasedLoop.one_def, hol_refl]; exact map_one _
lemma S_one : S n (1 : Loop p) = 1 := by
  rw [S, BasedLoop.one_def, hol_refl]; exact rightMatrix_one

lemma R_left (g : ι → Loop p) :
    (R n (duo 1 g)).val = piKronecker (fun i => L n (g i)) := by
  simp only [R_switch, tensorFamily_val, switch_val, duo, Pi.one_apply, BasedLoop.one_def,
    hol_refl, inv_one, Submonoid.coe_one, rightMatrix_one, mul_one, L]

lemma R_right (g : ι → Loop p) :
    (R n (duo g⁻¹ 1)).val = piKronecker (fun i => S n (g i)) := by
  simp only [R_switch, tensorFamily_val, switch_val, duo, Pi.one_apply, Pi.inv_apply,
    BasedLoop.one_def, BasedLoop.inv_def, hol_symm, hol_refl, inv_inv,
    Submonoid.coe_one, map_one, one_mul, S]

lemma L_empty (g : Loop p) (w : W n) :
    L n g w emptyW = (hol n g).val.coeff w := by
  simp [L, Series.leftMatrix_apply, emptyW, Series.coeff_eq]

lemma S_empty (g : Loop p) (w : W n) :
    S n g w emptyW = (hol n g).val.coeff w := by
  simp [S, rightMatrix_apply, emptyW, Series.coeff_eq]

lemma base_cmp :
    (cmp n (1 : Site p ι)).val = piKronecker (fun _ => rootMat p n) := by
  simp only [cmp, tensorFamily_val, Pi.one_apply, cmp1, Dot.path_one, hol_refl,
    ← Prod.one_eq_mk, map_one, one_mul, rootGL_val]

lemma L_many (g : ι → Loop p) :
    (piKronecker (fun i => L n (g i))).col emptyIx =
      (cmp n (1 : Site p ι)).val *ᵥ bettiTensor ℂ n g := by
  rw [base_cmp, bettiTensor, piKronecker_mulVec]
  simp_rw [rootMat_bet]
  ext w
  simp only [col_apply, piKronecker_apply, emptyIx, L_empty, piKVec_apply]

omit [DecidableEq ι] in
lemma S_many (g : ι → Loop p) :
    (piKronecker (fun i => S n (g i))).col emptyIx =
      (piKronecker (fun i => L n (g i))).col emptyIx := by
  ext w
  simp only [col_apply, piKronecker_apply, emptyIx, L_empty, S_empty]

lemma span_hol (p : Pole) :
    Submodule.span ℂ (Set.range (fun g : Loop p => (hol n g).val)) = ⊤ := by
  let M := (rootGL p n).val
  let e : Words ℂ n ≃ₗ[ℂ] _ := Series.coeffEquivₗ ℂ
  let A := ((M.toLinearEquiv' (rootGL p n).invertible).trans e.symm).toLinearMap
  have he : (fun g : Loop p => (hol n g).val) =
      A ∘ (fun g => (bet p ℂ n g).coeff) :=
    funext fun g => (e.symm_apply_apply _).symm.trans (congrArg e.symm (rootMat_bet p n g).symm)
  rw [he, Set.range_comp, ← Submodule.map_span, span_bet, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)

variable {n}
open TPower

lemma column_slot {T : Mat n ι}
    (h : ∀ g : LoopFamily p ι, Commute (R n g).val T) (i : ι) (F : Words ℂ n) :
    slot i (Series.leftMatrix F) *ᵥ T.col emptyIx = slot i (rightMatrix F) *ᵥ T.col emptyIx := by
  have k (g : ι → Loop p) :
      piKronecker (fun j => L n (g j)) *ᵥ T.col emptyIx =
        piKronecker (fun j => S n (g j)) *ᵥ T.col emptyIx := by
    rw [← R_left, ← R_right]
    change (_ * T).col _ = (_ * T).col _
    rw [(h _).eq, (h _).eq, R_left, R_right]
    exact congrArg (T.mulVec) (S_many n g).symm
  have hf : F ∈ Submodule.span ℂ (Set.range (fun g : Loop p => (hol n g).val)) := by
    rw [span_hol]
    trivial
  induction hf using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨l,rfl⟩ := hg
    change slot i (L n l) *ᵥ _ = slot i (S n l) *ᵥ _
    have u (D : Loop p → Matrix (W n) (W n) ℂ) (hd : D 1 = 1) :
        slot i (D l) = piKronecker (fun j => D ((Pi.mulSingle i l : ι → Loop p) j)) := by
      rw [slot_apply]
      congr 1
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Pi.mulSingle_eq_same]
      · rw [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, hd]
    rw [u _ (L_one n), u _ (S_one n)]
    exact k _
  | zero => simp only [map_zero]
  | add _ _ _ _ x y => rw [map_add, map_add, add_mulVec, x, y, map_add, map_add, add_mulVec]
  | smul _ _ _ x => rw [map_smul, map_smul, smul_mulVec, x, map_smul, map_smul, smul_mulVec]

lemma column_small {T : Mat n ι}
    (h : ∀ g : LoopFamily p ι, Commute (R n g).val T)
    (w : Ix n ι) (hne : w ≠ emptyIx) (hw : deg w < n) :
    T w emptyIx = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ emptyW := by
    by_contra! hh; exact hne (funext hh)
  have wi : len (w i) < n := lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => len (w j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hw
  have nil : (w i).val ≠ [] := fun q => hi (BWord.ext q)
  obtain ⟨b,l,e⟩ := List.exists_cons_of_ne_nil nil
  obtain ⟨a,ha⟩ := exists_ne b
  let u : W n := ⟨(w i).val ++ [a], by simpa [len] using wi⟩
  have q := congrFun (column_slot h i (Series.X a)) (Function.update w i u)
  simp only [slot_mulVec, Function.update_self, left_X, right_X,
    Function.update_idem, u, col_apply, ite_mul, zero_mul, one_mul] at q
  have miss (v : W n) : a :: v.val ≠ (w i).val ++ [a] := by rw [e]; simp [ha]
  simpa [miss, ← BWord.ext_iff] using q.symm

lemma scalar_of_commute {T : Mat n ι} (hn : m < n)
    (h : ∀ g : LoopFamily p ι, Commute (R n g).val T)
    (ht : Test m T) :
    ∃ a : ℂ, T = a • 1 := by
  let A : Mat n ι := T emptyIx emptyIx • 1
  refine ⟨_, show T = A from ?_⟩
  have col : T.col emptyIx = A.col emptyIx := by
    ext w
    simp only [A, col_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with hw
    · rw [hw, smul_eq_mul, mul_one]
    rw [smul_zero]
    rcases lt_or_ge m (deg w) with hdeg | hdeg
    · exact ht _ hdeg
    · exact column_small h _ hw (hdeg.trans_lt hn)
  apply (cmp n (1 : Site p ι)).isUnit.mul_left_inj.mp
  apply bettiTensor_test p
  intro g
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← L_many, ← R_left]
  let B := (R n (duo 1 g)).val
  change (T * B).col emptyIx = (A * B).col emptyIx
  have Bt : Commute B T := h _
  have AB : Commute A B := (Commute.one_left _).smul_left _
  rw [← Bt.eq, AB.eq]
  exact congrArg B.mulVec col

open ConjAct

lemma trace_diff (M : GL (Ix n ι) ℂ) (T : Mat n ι) :
    Matrix.trace (toConjAct M • T - T) = 0 := by
  rw [trace_sub, ConjAct.units_smul_def, trace_units_conj, sub_self]

lemma shift_diff (M : GL (Ix n ι) ℂ) (hm : GradedScaling deg 1 M.val) {k} {T : Mat n ι}
    (ht : ShiftGE (fun i => deg i) (fun i => deg i) (k-1) T) :
    ShiftGE (fun i => deg i) (fun i => deg i) k (toConjAct M • T - T) := by
  have hM := (GradedScaling.iff_triDeg.mp hm).sub_one
  have h1 := hM.mul ht
  have h2 := ht.mul hM
  rw [show 1 + (k-1) = k by omega] at h1
  rw [sub_add_cancel] at h2
  have h := (h1.sub h2).mul_zero hm.ge.inv
  rw [sub_mul _ _ T, one_mul, mul_sub, mul_one, sub_sub_sub_cancel_right, sub_mul, mul_assoc T,
    Units.mul_inv, mul_one] at h
  exact h

lemma commute_diff (M : GL (Ix n ι) ℂ) (T : Mat n ι)
    (h : ∃ a : ℂ, toConjAct M • T - T = a • 1) :
    Commute M.val T := by
  have : Nonempty (Ix n ι) := ⟨emptyIx⟩
  obtain ⟨a,ha⟩ := h
  have tr := trace_diff M T
  rw [ha, trace_smul, trace_one, smul_eq_mul] at tr
  rw [(mul_eq_zero.mp tr).resolve_right (by exact_mod_cast Fintype.card_ne_zero), zero_smul, sub_eq_zero] at ha
  exact (Units.mul_inv_eq_iff_eq_mul M).mp ha

lemma scalar_of_returns (hn : m < n) (T : Mat n ι)
    (h : ∀ g : LoopFamily p ι, Test m (toConjAct (R n g) • T)) :
    ∃ a : ℂ, T = a • 1 := by
  obtain ⟨b,hb⟩ := (Set.finite_range (deg : Ix n ι → ℕ)).bddAbove
  have bd (w : Ix n ι) : deg w ≤ b := hb (Set.mem_range_self w)
  suffices k : ∀ k : ℤ, k ≤ b+1 → ShiftGE (fun w => deg w) (fun w => deg w) k T →
      ∃ a : ℂ, T = a • 1 by
    apply k (-b) (by omega)
    intro w v hw
    have := bd v
    dsimp at hw
    omega
  intro k hk
  induction k, hk using Int.leInductionDown generalizing T with
  | base =>
    intro sh
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact Matrix.ext fun w _ => sh (by have := bd w; dsimp; omega)
  | pred k _ ih =>
    intro sh
    have test := h 1
    rw [R_one, map_one, one_smul] at test
    apply scalar_of_commute (p := p) hn _ test
    intro g
    apply commute_diff
    refine ih _ ?_ (shift_diff (R n g) (gradedScaling_ride n 1 _) sh)
    intro j
    rw [smul_sub, ← mul_smul, ← map_mul, ← R_mul]
    intro w hw
    rw [Matrix.sub_apply, h _ w hw, h _ w hw, sub_self]

/-- Scalar test by all analytic transport. -/
lemma scalar_of_tests (hn : m < n) (t : Site p ι) (T : Mat n ι)
    (h : ∀ u, Test m ((ride n t u).val * T * ((ride n t u)⁻¹).val)) :
    ∃ a : ℂ, T = a • 1 := by
  have k : ∃ a : ℂ, toConjAct (ride n t 1) • T = a • 1 := by
    apply scalar_of_returns (p := p) hn
    intro g
    rw [← mul_smul, ← map_mul, R, ride_mul]
    exact h _
  obtain ⟨a,ha⟩ := k
  refine ⟨a, MulAction.injective (toConjAct (ride n t 1)) ?_⟩
  dsimp only
  rw [ha, units_smul_def]
  simp

end Returns

namespace Detect

open PowerSeries Filter Topology Metric
variable {ι K : Type} [Fintype ι] [Field K] (φ : K →+* ℂ)
variable {p : Pole}

/-! ## Continuation from subfield directions -/

lemma local_zero {x : ι → ℂ} {f : (ι → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ c : ι → K, taylorSeries 0 (fun s => f (x + s • (φ ∘ c))) = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p,r,hp⟩ := hf
  have line (d : ι → ℂ) (n) :
      coeff n (taylorSeries 0 (fun s => f (x + s • d))) = p n (fun _ => d) := by
    refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => p n (fun _ => d)) ?_ n
    have t : Tendsto (fun s : ℂ => s • d) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℂ => s • d) by fun_prop).tendsto 0
    filter_upwards [t.eventually hp.eventually_hasSum] with s hs
    refine hs.congr_fun (fun i => ?_)
    rw [(p i).map_smul_univ]
    simp [mul_comm]
  have : CharZero K := φ.charZero
  have van (n) (d : ι → ℂ) : p n (fun _ => d) = 0 := by
    have poly : IsPoly ℂ (fun d => p n (fun _ => d)) := (IsPoly.cmm (p n)).comp (IsPoly.pi fun _ => IsPoly.id)
    obtain ⟨P,hP⟩ := IsPoly.mvPolynomial_iff.mp poly
    have : P = 0 := by
      apply MvPolynomial.funext_set (fun _ => Set.range φ) (fun _ : ι => Set.infinite_range_of_injective φ.injective)
      intro v hv
      choose c hc using show ∀ i, ∃ a, φ a = v i from fun i => hv i (Set.mem_univ i)
      rw [← show φ ∘ c = v from funext hc, hP, ← line, h]
      simp
    rw [← hP, this, map_zero]
  have t : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using! ((continuous_id.sub continuous_const).tendsto x : Tendsto (fun y => y-x) _ _)
  filter_upwards [t.eventually hp.eventually_hasSum] with y hy
  rw [add_sub_cancel] at hy
  exact hy.unique (by simp [van])

lemma continued (t : Site p ι) {f : Site p ι → ℂ}
    (hf : ∀ u : Site p ι, AnalyticAt ℂ (f ∘ u.go) u.z)
    (h : ∀ c : Coord ι → K, taylorSeries 0 (fun s => f (t.ray (φ ∘ c) s)) = 0)
    (u) : f u = 0 := by
  let P v := f =ᶠ[𝓝 v] 0
  have chart (v : Site p ι) :
      ∀ᶠ a in 𝓝 v, P a ↔ (f ∘ v.go) =ᶠ[𝓝 a.z] 0 := by
    filter_upwards [v.go_z_near.eventually_nhds] with a ha
    rw [← a.map_z, EventuallyEq, eventually_map]
    exact eventually_congr (ha.mono fun b hb => by simp [hb])
  have lc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    obtain ⟨r,hr,an⟩ := eventually_nhds_iff_ball.mp (hf v).eventually_analyticAt
    let B := ball v.z r
    have ab : AnalyticOnNhd ℂ (f ∘ v.go) B := an
    have key : ∀ᶠ a in 𝓝 v, P a ↔ B.EqOn (f ∘ v.go) 0 := by
      filter_upwards [chart v, Site.continuous_z.continuousAt (ball_mem_nhds _ hr)] with a ha hb
      exact ha.trans ⟨ab.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball ..).isPreconnected hb, fun e => e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb)⟩
    exact key.mono fun _ ha => propext (ha.trans key.self_of_nhds.symm)
  suffices P u from this.self_of_nhds
  rw [lc.apply_eq_of_preconnectedSpace u t]
  exact (chart t).self_of_nhds.mpr (local_zero φ (hf t) h)

open Flags Returns
open scoped Matrix.Norms.Operator
variable [DecidableEq ι] (t : Site p ι) {m n : ℕ}

def Good (m : ℕ) (T : Matrix (Ix n ι) (Ix n ι) ℂ⟦X⟧) : Prop :=
  ∀ (c : Coord ι → K) w, m < deg w →
    ((drive p n t.z (φ ∘ c)).val * T * (drive p n t.z (φ ∘ c))⁻¹.val) w emptyIx = 0

lemma scalar_const (hn : m < n) (M : Mat n ι)
    (h : Good φ t m (M.map C)) : ∃ a : ℂ, M = a • 1 := by
  apply scalar_of_tests hn t
  intro u w hw
  let f (v) := (ride n t v).val * M * ((ride n t v)⁻¹).val
  refine continued φ t (f := fun v => f v w emptyIx) (fun v => ?_) (fun c => ?_) u
  · have av := analytic_ride n t v.continuousAt_go_self
      (analyticAt_id.congr v.z_go_near.symm)
    exact ((av.op_mul analyticAt_const).op_mul (analytic_unit_inv av)).op_apply _ _
  · change taylorMatrix (fun s => f (t.ray (φ ∘ c) s)) w emptyIx = 0
    have a := analytic_ride_ray n t (φ ∘ c)
    unfold f
    rw [taylorMatrix_mul (a.op_mul analyticAt_const) (analytic_unit_inv a),
      taylorMatrix_mul a analyticAt_const, taylorMatrix_ride, taylorMatrix_const, taylorMatrix_ride_inv]
    exact h c w hw

/-! ## Scaling and specialization -/

lemma rescale_drive (n : ℕ) (a : ℂ) (d : Coord ι → ℂ) :
    GeneralLinearGroup.map (rescale a) (drive p n t.z d) =
      drive p n t.z (a • d) := by
  apply Units.ext
  change (drive p n t.z d).val.map _ = _
  rw [← taylorMatrix_ride, ← taylorMatrix_ride]
  apply Matrix.ext
  intro w v
  rw [Matrix.map_apply, taylorMatrix_apply, taylorMatrix_apply, rescale_eq_subst]
  have eq := taylorSeries_comp_zero ((analytic_ride_ray n t d).op_apply w v)
    (x := 0) (g := a • id) (analyticAt_const.smul analyticAt_id) (by simp)
  rw [taylorSeries_smul, taylorSeries_id, map_zero, add_zero] at eq
  rw [← eq]
  simp only [Site.ray, Function.comp_def, Pi.smul_apply, id_eq, smul_eq_mul,
    ← mul_smul, mul_comm a]

variable {φ t}
variable {T : Matrix (Ix n ι) (Ix n ι) ℂ⟦X⟧}

lemma Good.scale (h : Good φ t m T) {a : K} (ha : a ≠ 0) :
    Good φ t m (T.map (rescale (φ a))) := by
  intro c w hw
  let A := drive p n t.z (φ ∘ (a⁻¹ • c))
  have eq : GeneralLinearGroup.map (rescale (φ a)) A = drive p n t.z (φ ∘ c) := by
    unfold A
    rw [rescale_drive]
    congr 1
    ext
    simp [← map_mul, ha]
  rw [← eq, ← map_inv]
  let f := rescale (φ a)
  change (A.val.map f * T.map f * (A⁻¹).val.map f) w _ = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, h _ w hw, map_zero]

open PowerSeries.WithPiTopology in
lemma Good.head (h : Good φ t m T) :
    Good φ t m ((T.map constantCoeff).map C) := by
  have cr : Continuous (fun a => T.map (rescale a)) := by
    apply continuous_matrix
    intro w v
    simp only [Matrix.map_apply]
    refine continuous_iff_continuousAt.mpr fun a => ?_
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    simp only [coeff_rescale]
    intro d
    exact (tendsto_id.pow d).mul tendsto_const_nhds
  intro c w hw
  let A := drive p n t.z (φ ∘ c)
  let f (a : ℂ) := (A.val * T.map (rescale a) * (A⁻¹).val) w emptyIx
  have cf : Continuous f := by
    unfold f
    exact ((continuous_const.mul cr).mul continuous_const).matrix_elem _ _
  rw [Matrix.map_map, ← RingHom.coe_comp, ← rescale_zero]
  change f 0 = 0
  have := φ.charZero
  have lim : Tendsto (fun i : ℕ => φ (2⁻¹ ^ i)) atTop (𝓝 0) := by
    simp only [map_pow, map_inv₀, map_ofNat]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  exact tendsto_nhds_unique ((cf.tendsto 0).comp lim)
    (tendsto_const_nhds.congr (fun i => (h.scale (a := 2⁻¹ ^ i) (by simp) c w hw).symm))

lemma Good.zero_head (h : Good φ t m T) (hn : m < n)
    (hz : T emptyIx emptyIx = 0) (w v) :
    constantCoeff (T w v) = 0 := by
  obtain ⟨a,e⟩ := scalar_const φ t hn _ h.head
  have ha : a = 0 := by simpa [hz] using congrArg (fun M => M emptyIx emptyIx) e.symm
  rw [ha, zero_smul] at e
  exact congrArg (fun M => M w v) e

lemma Good.zero (h : Good φ t m T) (hn : m < n)
    (hz : T emptyIx emptyIx = 0) :
    T = 0 := by
  ext w v k
  rw [Matrix.zero_apply, map_zero]
  induction k generalizing T with
  | zero => simpa using h.zero_head hn hz w v
  | succ k ih =>
    obtain ⟨S,rfl⟩ : ∃ S, T = (X : ℂ⟦X⟧) • S := by
      choose a e using fun i j => X_dvd_iff.mpr (h.zero_head hn hz i j)
      exact ⟨Matrix.of a, Matrix.ext fun _ _ => e _ _⟩
    have hs : Good φ t m S := by
      intro c i hi
      have := h c i hi
      rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left X_ne_zero
    rw [Matrix.smul_apply, smul_eq_mul] at hz
    simpa using ih hs ((mul_eq_zero.mp hz).resolve_left X_ne_zero)

lemma Good.scalar (h : Good φ t m T) (hn : m < n) :
    ∃ a : ℂ⟦X⟧, T = a • 1 := by
  refine ⟨T emptyIx emptyIx, sub_eq_zero.mp (Good.zero (φ := φ) (t := t) ?_ hn (by simp))⟩
  intro c w hw
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv,
    Matrix.sub_apply, h c w hw, Matrix.smul_apply, Matrix.one_apply, ite_eq_right,
    smul_zero, sub_self]
  rintro rfl
  rw [deg_emptyIx] at hw
  exact Nat.not_lt_zero _ hw

variable (φ t)

lemma sep_all (v : Ix n ι → ℂ⟦X⟧)
    (h : ∀ c : Coord ι → K, v ⬝ᵥ ((drive p n t.z (φ ∘ c))⁻¹).val.col emptyIx = 0) :
    v = 0 := by
  have vz : v emptyIx = 0 := by
    have := h 0
    rw [show φ ∘ (0 : Coord ι → K) = 0 from funext fun _ => map_zero φ, drive_zero,
      inv_one, Units.val_one] at this
    exact (congrFun (vecMul_one v).symm emptyIx).trans this
  by_cases hn : n = 0
  · subst n
    funext w
    rw [show w = emptyIx from funext fun i => (len_eq_zero _).mp
      (Nat.eq_zero_of_le_zero (w i).2)]
    exact vz
  let T := Matrix.of (fun _ : Ix n ι => v)
  have ht : Good φ t 0 T := by
    intro c w _
    rw [mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (h c)
  exact funext fun w => congrArg (fun M => M emptyIx w) (ht.zero (Nat.pos_of_ne_zero hn) vz)

lemma cyclic (n : ℕ) :
    ∃ S : Finset (Coord ι → K), S.Nonempty ∧
      ∀ v : Ix n ι → ℂ⟦X⟧,
        (∀ c ∈ S, v ⬝ᵥ (drive p n t.z (φ ∘ c))⁻¹.val.col emptyIx = 0) → v = 0 := by
  classical
  let d (c : Coord ι → K) := (drive p n t.z (φ ∘ c))⁻¹.val.col emptyIx
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ⟦X⟧)
    (Set.range d)).mp (IsNoetherian.noetherian _)
  choose c hc using show ∀ x : s, ∃ c, d c = x.val from fun x => hs x.prop
  refine ⟨insert 0 (Finset.univ.image c), Finset.insert_nonempty .., fun v h =>
    sep_all φ t v (fun a => ?_)⟩
  have ha : d a ∈ Submodule.span ℂ⟦X⟧ (s : Set _) := e ▸ Submodule.subset_span (Set.mem_range_self _)
  change v ⬝ᵥ d a = 0
  generalize d a = x at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    let y : s := ⟨x,hx⟩
    rw [show x = d (c y) from (hc y).symm]
    exact h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  | zero => exact dotProduct_zero _
  | add _ _ _ _ x y => rw [dotProduct_add, x, y, add_zero]
  | smul _ _ _ x => rw [dotProduct_smul, x, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma lift_center (z : Coord ι → ℂ) (hz : ∀ i, Safe p (z i)) :
    ∃ t : Site p ι, t.z = z := by
  let t : Site p ι := fun i => ⟨p.point (z i),
    .mk (PathConnectedSpace.somePath _ _)⟩
  exact ⟨t, funext fun i => p.z_point (hz i)⟩

end Detect

theorem ScalarRigidity.of_estimates : ScalarRigidity where
  detect φ p _ _ hn z hz T h := by
    obtain ⟨t,rfl⟩ := Detect.lift_center z hz
    exact Detect.Good.scalar (t := t) (φ := φ) h hn
  cyclic φ p n z hz := by
    obtain ⟨t,rfl⟩ := Detect.lift_center z hz
    exact Detect.cyclic φ t n

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy

end
end
