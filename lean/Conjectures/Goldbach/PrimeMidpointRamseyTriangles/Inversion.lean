import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Kernel

/-! Orthogonality on a finite grid recovers a real bilinear form from a
uniform bound for the truncated Fourier transform. -/
noncomputable section
open Finset ComplexConjugate
namespace PrimeMid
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

private theorem expand (M : ℕ) (A : Finset ℕ) (p r : ℕ → ℕ) (f g : ℕ → ℝ) (w : ℕ → ℂ) :
    ∑ j ∈ range M, w j * (conj (poly M A p f j) * poly M A r g j) =
    ∑ a ∈ A, ∑ b ∈ A, (f a : ℂ) * (g b : ℂ) *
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
    (hp : ∀ a ∈ A, p a < M) (hinj : Function.Injective p) (f : ℕ → ℝ) :
    ∑ j ∈ range M, ‖poly M A p f j‖ ^ 2 = (M : ℝ) * ∑ a ∈ A, f a ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ j ∈ range M, (1 : ℂ) * (conj (poly M A p f j) * poly M A p f j) := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [one_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    _ = _ := by
      rw [expand M A p p f f (fun _ => 1), mul_sum]
      refine sum_congr rfl (fun a ha => ?_)
      rw [sum_eq_single_of_mem a ha]
      · simp only [one_mul, orthogonal (hp a ha) (hp a ha), ite_true]
        ring
      · intro b hb hba
        simp only [one_mul, orthogonal (hp a ha) (hp b hb),
          ite_eq_right (fun h : p a = p b => hba (hinj h.symm)), mul_zero]

/-- Both frequencies 2a and n + b lie below M. Their equality singles out n = 2a-b. -/
private theorem recover {X M a b : ℕ} (H : ℕ → ℝ) (hM : 5 * X < M)
    (ha : X < a ∧ a ≤ 2 * X) (hb : X < b ∧ b ≤ 2 * X) :
    ∑ j ∈ range M, ft X H ((j : ℝ) / M) * (conj (χ M (2 * a) j) * χ M b j) =
      (M : ℂ) * H (2 * a - b) := by
  have hm : 2 * a < M := by omega
  have hn : 2 * a - b ∈ Icc 1 (3 * X) := mem_Icc.mpr (by omega)
  calc
    _ = ∑ n ∈ Icc 1 (3 * X), (H n : ℂ) *
          ∑ j ∈ range M, conj (χ M (2 * a) j) * χ M (n + b) j := by
      simp only [ft, phase, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun n _ => sum_congr rfl (fun j _ => ?_))
      simp only [χ, pow_add, mul_pow]
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem _ hn]
      · rw [orthogonal hm (by omega), ite_eq_left (by omega), mul_comm]
      · intro n hmem hne
        obtain ⟨_, hhi⟩ := mem_Icc.mp hmem
        rw [orthogonal hm (by omega), ite_eq_right (by omega), mul_zero]

private theorem identity {X M : ℕ} {A : Finset ℕ} (H f g : ℕ → ℝ)
    (hM : 5 * X < M) (hA : Good X A) :
    ∑ j ∈ range M, ft X H ((j : ℝ) / M) *
      (conj (poly M A (fun a => 2 * a) f j) * poly M A id g j) =
    (M : ℂ) * (B A (fun a b => H (2 * a - b)) f g : ℂ) := by
  rw [expand M A _ _ f g (fun j => ft X H ((j : ℝ) / M))]
  conv_rhs => simp only [B, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  simp only [id_eq]
  refine sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_))
  rw [recover H hM (hA.mem a ha).2 (hA.mem b hb).2]
  ring

private theorem product_bound {T : ℝ} {w : ℂ} (hw : ‖w‖ ≤ T) (u v : ℂ) :
    2 * ‖w * (conj u * v)‖ ≤ T * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc
    _ = ‖w‖ * (2 * ‖u‖ * ‖v‖) := by ring
    _ ≤ _ := mul_le_mul hw (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
      (by positivity) ((norm_nonneg w).trans hw)

end FourierGrid
open FourierGrid

/-- A uniform Fourier estimate on 1 through 3X dominates the bilinear
form at 2a-b. The grid has 8X points, so distinct frequencies remain distinct. -/
theorem inversion {X : ℕ} {A : Finset ℕ} {H : ℕ → ℝ} {T : ℝ}
    (hX : 0 < X) (hA : Good X A)
    (hT : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖ft X H α‖ ≤ T) :
    Dom A (fun a b => H (2 * a - b)) (fun a b => T * diag a b) := by
  intro f g
  let M := 8 * X
  have hM : 5 * X < M := by unfold M; omega
  have hpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let F := poly M A (fun a => 2 * a) f
  let G := poly M A id g
  let W := fun j : ℕ => ft X H ((j : ℝ) / M)
  have hF : ∑ j ∈ range M, ‖F j‖ ^ 2 = (M : ℝ) * ∑ a ∈ A, f a ^ 2 := by
    apply parseval
    · intro a ha
      have := (hA.mem a ha).2.2
      omega
    · intro a b hab
      dsimp at hab
      omega
  have hG : ∑ j ∈ range M, ‖G j‖ ^ 2 = (M : ℝ) * ∑ a ∈ A, g a ^ 2 := by
    apply parseval _ Function.injective_id
    intro b hb
    have := (hA.mem b hb).2.2
    change b < M
    omega
  have hw : ∀ j ∈ range M, ‖W j‖ ≤ T := by
    intro j hj
    apply hT
    exact ⟨by positivity, (div_le_one hpos).mpr (by exact_mod_cast (mem_range.mp hj).le)⟩
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  calc
    _ = 2 * ‖(M : ℂ) * (B A (fun a b => H (2 * a - b)) f g : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      ring
    _ = 2 * ‖∑ j ∈ range M, W j * (conj (F j) * G j)‖ := by
      rw [← FourierGrid.identity H f g hM hA]
    _ ≤ 2 * ∑ j ∈ range M, ‖W j * (conj (F j) * G j)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ ∑ j ∈ range M, T * (‖F j‖ ^ 2 + ‖G j‖ ^ 2) := by
      rw [mul_sum]
      exact sum_le_sum (fun j hj => product_bound (hw j hj) (F j) (G j))
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, hF, hG, B_smul_diag, B_smul_diag]
      ring

end PrimeMid
