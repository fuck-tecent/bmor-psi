import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/- Derived from FixedDiameterClusterPowerExceptions.FourierBilinear in the same project. -/

/-! Uniform Fourier estimates tested against two arbitrary sets of distinct frequencies.
The finite-grid orthogonality and Parseval argument are adapted from
`Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Inversion`. -/

noncomputable section
open Finset ComplexConjugate PrimeMid
namespace FixedCluster

def FBound (T : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ (A B : Finset ℕ) (p r : ℕ → ℕ), Set.InjOn p (↑A) → Set.InjOn r (↑B) →
    (∀ i ∈ A, ∀ j ∈ B, r j ≤ p i) →
    ∀ g : ℕ → ℝ, |∑ i ∈ A, ∑ j ∈ B, g j * H (p i - r j)| ≤
      T * Real.sqrt A.card * Real.sqrt (∑ j ∈ B, g j ^ 2)

namespace FourierGrid

private def root (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

private def χ (M a j : ℕ) : ℂ := (root M ^ a) ^ j

private theorem phase (M a j : ℕ) :
    e ((a : ℝ) * ((j : ℝ) / M)) = χ M a j := by
  unfold e χ root
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem orthogonal {M a b : ℕ} (ha : a < M) (hb : b < M) :
    ∑ j ∈ range M, conj (χ M a j) * χ M b j = if a = b then (M : ℂ) else 0 := by
  have hm : M ≠ 0 := by omega
  have hp : IsPrimitiveRoot (root M) M := Complex.isPrimitiveRoot_exp M hm
  have hi : conj (root M ^ a) * root M ^ a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
      Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one hm]
    simp
  let r := conj (root M ^ a) * root M ^ b
  have he : (∑ j ∈ range M, conj (χ M a j) * χ M b j) = ∑ j ∈ range M, r ^ j := by
    refine sum_congr rfl (fun j _ => ?_)
    rw [χ, χ, map_pow, ← mul_pow]
  rw [he]
  by_cases hab : a = b
  · subst b
    simp [r, hi]
  rw [ite_eq_right hab]
  have hr : r ≠ 1 := by
    intro hr
    apply hab
    apply hp.pow_inj ha hb
    calc
      root M ^ a = r * root M ^ a := by rw [hr, one_mul]
      _ = root M ^ b := by
        dsimp only [r]
        rw [mul_right_comm, hi, one_mul]
  have hpow (k : ℕ) : (root M ^ k) ^ M = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  have hp' : r ^ M = 1 := by
    dsimp only [r]
    rw [mul_pow, ← map_pow, hpow, hpow, map_one, mul_one]
  exact (mul_eq_zero.mp ((geom_sum_mul r M).trans (sub_eq_zero.mpr hp'))).resolve_right
    (sub_ne_zero.mpr hr)

private def poly (M : ℕ) (A : Finset ℕ) (p : ℕ → ℕ) (f : ℕ → ℝ) (j : ℕ) : ℂ :=
  ∑ a ∈ A, (f a : ℂ) * χ M (p a) j

private theorem expand (M : ℕ) (A B : Finset ℕ) (p r : ℕ → ℕ) (f g : ℕ → ℝ) (w : ℕ → ℂ) :
    ∑ j ∈ range M, w j * (conj (poly M A p f j) * poly M B r g j) =
    ∑ a ∈ A, ∑ b ∈ B, (f a : ℂ) * (g b : ℂ) *
      ∑ j ∈ range M, w j * (conj (χ M (p a) j) * χ M (r b) j) := by
  simp only [poly, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun j _ => ?_))
  ring

/-- Parseval for a set of distinct frequencies below the grid size. -/
private theorem parseval {M : ℕ} {A : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ a ∈ A, p a < M) (hinj : Set.InjOn p (↑A)) (f : ℕ → ℝ) :
    ∑ j ∈ range M, ‖poly M A p f j‖ ^ 2 = (M : ℝ) * ∑ a ∈ A, f a ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ j ∈ range M, (1 : ℂ) * (conj (poly M A p f j) * poly M A p f j) := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [one_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    _ = _ := by
      rw [expand M A A p p f f (fun _ => 1), mul_sum]
      refine sum_congr rfl (fun a ha => ?_)
      rw [sum_eq_single_of_mem a ha]
      · simp only [one_mul, orthogonal (hp a ha) (hp a ha), ite_true]
        ring
      · intro b hb hba
        simp only [one_mul, orthogonal (hp a ha) (hp b hb),
          ite_eq_right (fun h : p a = p b => hba (hinj hb ha h.symm)), mul_zero]

private theorem recover {S : Finset ℕ} {M a b : ℕ} (H : ℕ → ℝ)
    (ha : a < M) (hb : ∀ n ∈ S, n + b < M) (hba : b ≤ a) :
    ∑ j ∈ range M, (∑ n ∈ S, (H n : ℂ) * e ((n : ℝ) * ((j : ℝ) / M))) *
       (conj (χ M a j) * χ M b j) =
      (M : ℂ) * ((if a - b ∈ S then H (a - b) else 0 : ℝ) : ℂ) := by
  calc
    _ = ∑ n ∈ S, (H n : ℂ) *
          ∑ j ∈ range M, conj (χ M a j) * χ M (n + b) j := by
      simp only [phase, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun n _ => sum_congr rfl (fun j _ => ?_))
      simp only [χ, pow_add, mul_pow]
      ring
    _ = _ := by
      by_cases h : a - b ∈ S
      · rw [ite_eq_left h, sum_eq_single_of_mem _ h]
        · rw [orthogonal ha (hb _ h), ite_eq_left (Nat.sub_add_cancel hba).symm, mul_comm]
        · intro n hn hne
          rw [orthogonal ha (hb n hn), ite_eq_right (by omega), mul_zero]
      · rw [ite_eq_right h, Complex.ofReal_zero, mul_zero]
        refine sum_eq_zero fun n hn => ?_
        have hne : n ≠ a - b := by rintro rfl; contradiction
        rw [orthogonal ha (hb n hn), ite_eq_right (by omega), mul_zero]

end FourierGrid
open FourierGrid

theorem fourier_bilinear_fin {S : Finset ℕ} {T : ℝ} {H : ℕ → ℝ}
    (hT : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖∑ n ∈ S, (H n : ℂ) * e ((n : ℝ) * α)‖ ≤ T) :
    FBound T (fun k => if k ∈ S then H k else 0) := by
  intro A B p r hp hr hpr g
  let M := S.sup id + A.sup p + B.sup r + 1
  have hpos : (0 : ℝ) < M := by unfold M; positivity
  have hpm : ∀ i ∈ A, p i < M := by
    intro i hi
    have := le_sup (f := p) hi
    unfold M
    omega
  have hrm : ∀ j ∈ B, r j < M := by
    intro j hj
    have := le_sup (f := r) hj
    unfold M
    omega
  have hsm : ∀ j ∈ B, ∀ n ∈ S, n + r j < M := by
    intro j hj n hn
    have hn' : n ≤ S.sup id := le_sup (f := id) hn
    have := le_sup (f := r) hj
    unfold M
    omega
  let F := poly M A p (fun _ => 1)
  let G := poly M B r g
  let W := fun j : ℕ => ∑ n ∈ S, (H n : ℂ) * e ((n : ℝ) * ((j : ℝ) / M))
  have hF : ∑ j ∈ range M, ‖F j‖ ^ 2 = (M : ℝ) * A.card := by
    simpa using parseval hpm hp (fun _ => 1)
  have hG : ∑ j ∈ range M, ‖G j‖ ^ 2 = (M : ℝ) * ∑ b ∈ B, g b ^ 2 := parseval hrm hr g
  have hw : ∀ j ∈ range M, ‖W j‖ ≤ T := by
    intro j hj
    apply hT
    exact ⟨by positivity, (div_le_one hpos).mpr (by exact_mod_cast (mem_range.mp hj).le)⟩
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0 (by simp))
  have he : ∑ j ∈ range M, W j * (conj (F j) * G j) =
      (M : ℂ) * ((∑ i ∈ A, ∑ j ∈ B, g j *
        (if p i - r j ∈ S then H (p i - r j) else 0) : ℝ) : ℂ) := by
    rw [expand M A B p r (fun _ => 1) g W]
    conv_rhs => simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    dsimp only [W]
    rw [recover H (hpm i hi) (hsm j hj) (hpr i hi j hj), Complex.ofReal_one]
    ring
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  calc
    _ = ‖∑ j ∈ range M, W j * (conj (F j) * G j)‖ := by
      rw [he, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ T * ∑ j ∈ range M, ‖F j‖ * ‖G j‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hw j hj) (by positivity)
    _ ≤ T * (Real.sqrt (∑ j ∈ range M, ‖F j‖ ^ 2) *
          Real.sqrt (∑ j ∈ range M, ‖G j‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hT0
    _ = _ := by
      rw [hF, hG, Real.sqrt_mul hpos.le, Real.sqrt_mul hpos.le]
      calc
        _ = Real.sqrt (M : ℝ) ^ 2 * (T * Real.sqrt A.card * Real.sqrt (∑ j ∈ B, g j ^ 2)) := by ring
        _ = _ := by rw [Real.sq_sqrt hpos.le]

theorem fourier_bilinear {X : ℕ} {T : ℝ} {H : ℕ → ℝ}
    (hT : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖ft X H α‖ ≤ T) :
    FBound T (fun k => if k ∈ Icc 1 (3*X) then H k else 0) :=
  fourier_bilinear_fin hT

end FixedCluster
