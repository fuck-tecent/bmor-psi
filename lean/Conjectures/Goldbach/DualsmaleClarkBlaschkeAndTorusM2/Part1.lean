import Mathlib

/-!
Skeleton for L-goldbach-dualsmale-clark-blaschke-and-torus-m2.

Conventions used in comments: a = P' = prod_j (1 - z/zeta_j), ak k = prod over j /= k,
akl k l = prod over j not in {k, l}, an = a.coeff n, D = n a - z a',
s z = sum_j 1/(1 - z/zeta_j).  Every helper lives in namespace DSCB.
-/

namespace DSCB

open Polynomial

/-! ## Definitions mirroring the let-bindings of the frozen statement -/

/-- `P'` of the statement. -/
noncomputable def a (n : ℕ) (ζ : Fin n → ℂ) : Polynomial ℂ :=
  Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)

/-- `P` of the statement (antiderivative of `a` vanishing at 0). -/
noncomputable def Pint (n : ℕ) (ζ : Fin n → ℂ) : Polynomial ℂ :=
  Finset.sum (Finset.range (n + 1))
    (fun m => Polynomial.C ((a n ζ).coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))

/-- `v` of the statement. -/
noncomputable def v (n : ℕ) (ζ : Fin n → ℂ) : Fin n → ℂ :=
  fun k => ((n + 1 : ℕ) : ℂ) * (Pint n ζ).eval (ζ k) / ζ k

/-- `F` of the statement. -/
noncomputable def Fp (n : ℕ) (ζ : Fin n → ℂ) : Polynomial ℂ :=
  Finset.sum (Finset.range (n + 1))
    (fun m => Polynomial.C ((((n + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * (a n ζ).coeff m) * Polynomial.X ^ m)

/-- `G` of the statement. -/
noncomputable def Gp (n : ℕ) (ζ : Fin n → ℂ) : Polynomial ℂ :=
  Finset.sum (Finset.range (n + 1))
    (fun m => Polynomial.C ((((n + 1 : ℕ) : ℂ) / ((n + 1 - m : ℕ) : ℂ)) * (a n ζ).coeff m) * Polynomial.X ^ m)

/-- `D` of the statement. -/
noncomputable def Dp (n : ℕ) (ζ : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.C (n : ℂ) * a n ζ - Polynomial.X * Polynomial.derivative (a n ζ)

/-- `q` of the statement. -/
noncomputable def qp (n : ℕ) (ζ : Fin n → ℂ) : Polynomial ℂ :=
  ((Fp n ζ - a n ζ) * Dp n ζ) % a n ζ

/-- `B` of the statement. -/
noncomputable def Bf (n : ℕ) (ζ : Fin n → ℂ) : ℂ → ℂ :=
  fun z => -(z * (Polynomial.derivative (a n ζ)).eval z) / (Dp n ζ).eval z

/-- `ak k = prod_{j /= k} (1 - X/zeta_j)`. -/
noncomputable def ak (n : ℕ) (ζ : Fin n → ℂ) (k : Fin n) : Polynomial ℂ :=
  Finset.prod (Finset.univ.erase k) (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)

/-- `akl k l = prod_{j not in {k,l}} (1 - X/zeta_j)`. -/
noncomputable def akl (n : ℕ) (ζ : Fin n → ℂ) (k l : Fin n) : Polynomial ℂ :=
  Finset.prod ((Finset.univ.erase k).erase l)
    (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)

/-- `s z = sum_j 1/(1 - z/zeta_j)`; equals `D z / a z` where `a z /= 0`. -/
noncomputable def sf (n : ℕ) (ζ : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin n, 1 / (1 - z / ζ j)

/-- `W theta = (n+1) P(e^{i theta}) / (gamma e^{i omega theta})`, omega = (n+2)/2. -/
noncomputable def Wf (n : ℕ) (ζ : Fin n → ℂ) (γ : ℂ) (θ : ℝ) : ℂ :=
  (((n + 1 : ℕ) : ℂ) * (Pint n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I))) /
    (γ * Complex.exp ((((((n + 2 : ℕ) : ℝ) / 2) * θ : ℝ) : ℂ) * Complex.I))

/-- `A theta = a(e^{i theta}) / (gamma e^{i n theta / 2})` (the `p_tilde` before taking re). -/
noncomputable def Af (n : ℕ) (ζ : Fin n → ℂ) (γ : ℂ) (θ : ℝ) : ℂ :=
  (a n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I)) /
    (γ * Complex.exp ((((n : ℝ) / 2 * θ : ℝ) : ℂ) * Complex.I))

variable {n : ℕ} {ζ : Fin n → ℂ}

/-! ## Group G1: algebraic foundations -/

theorem G1_zeta_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) (j : Fin n) : ζ j ≠ 0 := by
  intro h
  have h1 := hζ j
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem G1_factor_natDegree_le (w : ℂ) :
    ((1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).natDegree ≤ 1 := by
  compute_degree

theorem a_eval (z : ℂ) : (a n ζ).eval z = ∏ j : Fin n, (1 - z / ζ j) := by
  unfold a
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [div_eq_mul_inv, mul_comm]

theorem a_eval_zero : (a n ζ).eval 0 = 1 := by
  rw [a_eval]
  simp

theorem a_ne_zero : a n ζ ≠ 0 := by
  intro h
  have h1 := a_eval_zero (n := n) (ζ := ζ)
  rw [h, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

theorem a_natDegree_le : (a n ζ).natDegree ≤ n := by
  unfold a
  refine (Polynomial.natDegree_prod_le Finset.univ
    (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun j _ => G1_factor_natDegree_le _)).trans ?_
  simp

theorem a_coeff_n (hζ : ∀ j, ‖ζ j‖ = 1) : (a n ζ).coeff n = ∏ j : Fin n, -(ζ j)⁻¹ := by
  have h := Polynomial.coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin n))
    (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X) 1
    (fun j _ => G1_factor_natDegree_le _)
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at h
  unfold a
  rw [h]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp [Polynomial.coeff_one]

theorem a_natDegree (hζ : ∀ j, ‖ζ j‖ = 1) : (a n ζ).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero a_natDegree_le
  rw [a_coeff_n hζ]
  exact Finset.prod_ne_zero_iff.mpr
    (fun j _ => neg_ne_zero.mpr (inv_ne_zero (G1_zeta_ne_zero hζ j)))

theorem norm_a_coeff_n (hζ : ∀ j, ‖ζ j‖ = 1) : ‖(a n ζ).coeff n‖ = 1 := by
  rw [a_coeff_n hζ, norm_prod]
  simp [hζ]

theorem a_coeff_n_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) : (a n ζ).coeff n ≠ 0 := by
  rw [a_coeff_n hζ]
  exact Finset.prod_ne_zero_iff.mpr
    (fun j _ => neg_ne_zero.mpr (inv_ne_zero (G1_zeta_ne_zero hζ j)))

theorem a_eq_mul_ak (k : Fin n) :
    a n ζ = ((1 : Polynomial ℂ) - Polynomial.C (ζ k)⁻¹ * Polynomial.X) * ak n ζ k := by
  unfold a ak
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm

theorem ak_mul_ak (k l : Fin n) (hkl : k ≠ l) :
    ak n ζ k * ak n ζ l = a n ζ * akl n ζ k l := by
  have h1 : ak n ζ k =
      ((1 : Polynomial ℂ) - Polynomial.C (ζ l)⁻¹ * Polynomial.X) * akl n ζ k l := by
    unfold ak akl
    exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)).symm
  have h2 : ak n ζ l =
      ((1 : Polynomial ℂ) - Polynomial.C (ζ k)⁻¹ * Polynomial.X) * akl n ζ k l := by
    unfold ak akl
    rw [Finset.erase_right_comm]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩)).symm
  rw [h2, a_eq_mul_ak k, h1]
  ring

theorem ak_natDegree_le (k : Fin n) : (ak n ζ k).natDegree ≤ n - 1 := by
  unfold ak
  refine (Polynomial.natDegree_prod_le (Finset.univ.erase k)
    (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun j _ => G1_factor_natDegree_le _)).trans ?_
  simp

theorem ak_eval_zero (k : Fin n) : (ak n ζ k).eval 0 = 1 := by
  unfold ak
  rw [Polynomial.eval_prod]
  simp

theorem akl_eval_zero (k l : Fin n) : (akl n ζ k l).eval 0 = 1 := by
  unfold akl
  rw [Polynomial.eval_prod]
  simp

theorem derivative_a :
    Polynomial.derivative (a n ζ) = ∑ k : Fin n, Polynomial.C (-(ζ k)⁻¹) * ak n ζ k := by
  unfold a ak
  rw [Polynomial.derivative_prod_finset]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul_X,
    map_neg]
  ring

theorem Dp_eq_sum : Dp n ζ = ∑ k : Fin n, ak n ζ k := by
  have hC : Polynomial.C (n : ℂ) * a n ζ = ∑ _k : Fin n, a n ζ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_natCast]
  unfold Dp
  rw [hC, derivative_a, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [a_eq_mul_ak k, map_neg]
  ring

theorem Dp_eval_zero : (Dp n ζ).eval 0 = (n : ℂ) := by
  unfold Dp
  simp [a_eval_zero]

theorem derivative_Pint : Polynomial.derivative (Pint n ζ) = a n ζ := by
  unfold Pint
  rw [Polynomial.derivative_sum]
  conv_rhs => rw [(a n ζ).as_sum_range' (n + 1) (Nat.lt_succ_of_le a_natDegree_le)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
    Nat.add_sub_cancel, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

theorem X_mul_Fp : Polynomial.X * Fp n ζ = Polynomial.C ((n + 1 : ℕ) : ℂ) * Pint n ζ := by
  unfold Fp Pint
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h : ((n + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) * (a n ζ).coeff m =
      ((n + 1 : ℕ) : ℂ) * ((a n ζ).coeff m / ((m + 1 : ℕ) : ℂ)) := by ring
  rw [h, Polynomial.C_mul, pow_succ]
  ring

theorem v_eq (hζ : ∀ j, ‖ζ j‖ = 1) (k : Fin n) : v n ζ k = (Fp n ζ).eval (ζ k) := by
  have h := congrArg (Polynomial.eval (ζ k)) (X_mul_Fp (n := n) (ζ := ζ))
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
  unfold v
  rw [← h, mul_div_cancel_left₀ _ (G1_zeta_ne_zero hζ k)]

theorem Fp_coeff (m : ℕ) :
    (Fp n ζ).coeff m = ((n + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) * (a n ζ).coeff m := by
  unfold Fp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have hm : (a n ζ).natDegree < m := by
      have := a_natDegree_le (n := n) (ζ := ζ)
      simp only [Finset.mem_range, not_lt] at h
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]

theorem Gp_coeff (m : ℕ) :
    (Gp n ζ).coeff m = ((n + 1 : ℕ) : ℂ) / ((n + 1 - m : ℕ) : ℂ) * (a n ζ).coeff m := by
  unfold Gp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have hm : (a n ζ).natDegree < m := by
      have := a_natDegree_le (n := n) (ζ := ζ)
      simp only [Finset.mem_range, not_lt] at h
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]

theorem Fp_natDegree_le : (Fp n ζ).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Fp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt a_natDegree_le hN),
    mul_zero]

theorem a_eval_eq_zero_iff (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) :
    (a n ζ).eval z = 0 ↔ ∃ k, z = ζ k := by
  rw [a_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k, ?_⟩
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (G1_zeta_ne_zero hζ k)] at hk
    exact hk
  · rintro ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ _, by rw [div_self (G1_zeta_ne_zero hζ k), sub_self]⟩

theorem a_eval_root (k : Fin n) (hζ : ∀ j, ‖ζ j‖ = 1) : (a n ζ).eval (ζ k) = 0 :=
  (a_eval_eq_zero_iff hζ _).mpr ⟨k, rfl⟩

theorem a_eval_ne_zero_of_norm_lt (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    (a n ζ).eval z ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := (a_eval_eq_zero_iff hζ z).mp h
  rw [hζ k] at hz
  exact lt_irrefl _ hz

theorem ak_eval_of_ne (hζ : ∀ j, ‖ζ j‖ = 1) (k l : Fin n) (hlk : l ≠ k) :
    (ak n ζ l).eval (ζ k) = 0 := by
  unfold ak
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hlk.symm, Finset.mem_univ k⟩)
  simp [G1_zeta_ne_zero hζ k]

theorem Dp_eval_root (hζ : ∀ j, ‖ζ j‖ = 1) (k : Fin n) :
    (Dp n ζ).eval (ζ k) = (ak n ζ k).eval (ζ k) := by
  rw [Dp_eq_sum, Polynomial.eval_finsetSum, Finset.sum_eq_single k]
  · intro l _ hlk
    exact ak_eval_of_ne hζ k l hlk
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem ak_eval_root_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) (k : Fin n) :
    (ak n ζ k).eval (ζ k) ≠ 0 := by
  unfold ak
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  intro h
  rw [sub_eq_zero, eq_comm, inv_mul_eq_one₀ (G1_zeta_ne_zero hζ j)] at h
  exact hjk (hinj h)

/-- `Re (1/(1-x)) - 1/2 = (1 - |x|^2) / (2 |1-x|^2)`. -/
theorem re_one_div_one_sub (x : ℂ) (hx : x ≠ 1) :
    (1 / (1 - x)).re - 1 / 2 = (1 - ‖x‖ ^ 2) / (2 * ‖1 - x‖ ^ 2) := by
  have hx' : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hn : Complex.normSq (1 - x) ≠ 0 := (Complex.normSq_pos.mpr hx').ne'
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.div_re]
  simp only [Complex.normSq_apply, Complex.one_re, Complex.one_im, Complex.sub_re,
    Complex.sub_im, zero_sub, neg_mul_neg, one_mul, zero_mul] at hn ⊢
  rw [zero_div, add_zero, div_sub_div _ _ hn two_ne_zero,
    div_eq_div_iff (mul_ne_zero hn two_ne_zero) (mul_ne_zero two_ne_zero hn)]
  ring

/-! ## Group G2: conjugation on the unit circle and self-inversion -/

theorem G2_sphere_infinite : (Metric.sphere (0 : ℂ) 1).Infinite := by
  have hne : ∀ k : ℕ, ((k : ℂ) - Complex.I) ≠ 0 := by
    intro k h
    have := congrArg Complex.im h
    simp at this
  refine Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun k : ℕ => ((k : ℂ) + Complex.I) / ((k : ℂ) - Complex.I)) ?_ ?_
  · intro k m hkm
    simp only at hkm
    rw [div_eq_div_iff (hne k) (hne m)] at hkm
    have h2 := congrArg Complex.im hkm
    simp at h2
    exact_mod_cast (by linarith : (k : ℝ) = m)
  · intro k
    rw [mem_sphere_zero_iff_norm, norm_div]
    have h1 : ((k : ℂ) - Complex.I) = (starRingEnd ℂ) ((k : ℂ) + Complex.I) := by
      simp [map_add]; ring
    rw [h1, Complex.norm_conj]
    have h2 : ((k : ℂ) + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    field_simp

theorem G2_ne_zero_of_norm {w : ℂ} (hw : ‖w‖ = 1) : w ≠ 0 := by
  intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw

theorem G2_conj_factor (w z : ℂ) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (1 - w⁻¹ * z) = -w * (z⁻¹ * (1 - w⁻¹ * z)) := by
  have hw0 := G2_ne_zero_of_norm hw
  have hz0 := G2_ne_zero_of_norm hz
  rw [map_sub, map_one, map_mul, map_inv₀, ← Complex.inv_eq_conj hw, ← Complex.inv_eq_conj hz,
    inv_inv]
  field_simp
  ring

theorem G2_eval_prod (s : Finset (Fin n)) (z : ℂ) :
    (∏ j ∈ s, ((1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)).eval z =
      ∏ j ∈ s, (1 - (ζ j)⁻¹ * z) := by
  rw [Polynomial.eval_prod]
  simp

theorem G2_conj_prod (hζ : ∀ j, ‖ζ j‖ = 1) (s : Finset (Fin n)) (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (∏ j ∈ s, (1 - (ζ j)⁻¹ * z)) =
      (∏ j ∈ s, -(ζ j)) * ((z ^ s.card)⁻¹ * ∏ j ∈ s, (1 - (ζ j)⁻¹ * z)) := by
  rw [map_prod, Finset.prod_congr rfl (fun j _ => G2_conj_factor (ζ j) z (hζ j) hz),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]

theorem G2_prod_neg_inv (s : Finset (Fin n)) :
    ∏ j ∈ s, -(ζ j)⁻¹ = (∏ j ∈ s, -(ζ j))⁻¹ := by
  simp only [neg_inv]
  exact Finset.prod_inv_distrib _

theorem G2_prod_neg_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) (s : Finset (Fin n)) :
    ∏ j ∈ s, -(ζ j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => neg_ne_zero.mpr (G2_ne_zero_of_norm (hζ j)))

theorem conj_a_eval (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) ((a n ζ).eval z) = (a n ζ).eval z / ((a n ζ).coeff n * z ^ n) := by
  have hz0 := G2_ne_zero_of_norm hz
  have hev : (a n ζ).eval z = ∏ j : Fin n, (1 - (ζ j)⁻¹ * z) := by
    rw [a, G2_eval_prod]
  rw [a_coeff_n hζ, hev, G2_conj_prod hζ Finset.univ z hz, Finset.card_univ, Fintype.card_fin,
    G2_prod_neg_inv]
  have hne := G2_prod_neg_ne_zero hζ (Finset.univ : Finset (Fin n))
  field_simp

theorem a_coeff_selfinv (hζ : ∀ j, ‖ζ j‖ = 1) (i : ℕ) (hi : i ≤ n) :
    (a n ζ).coeff i = (a n ζ).coeff n * (starRingEnd ℂ) ((a n ζ).coeff (n - i)) := by
  obtain ⟨b, hb⟩ : ∃ b : Polynomial ℂ, b = ∑ m ∈ Finset.range (n + 1),
      Polynomial.C ((a n ζ).coeff n * (starRingEnd ℂ) ((a n ζ).coeff (n - m))) *
        Polynomial.X ^ m := ⟨_, rfl⟩
  have hab : a n ζ = b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply G2_sphere_infinite.mono
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    show Polynomial.eval z (a n ζ) = Polynomial.eval z b
    have hz0 := G2_ne_zero_of_norm hz
    have han : (a n ζ).coeff n ≠ 0 := a_coeff_n_ne_zero hζ
    have h1 : (a n ζ).eval z = (a n ζ).coeff n * z ^ n * (starRingEnd ℂ) ((a n ζ).eval z) := by
      rw [conj_a_eval hζ z hz]; field_simp
    have h2 : (starRingEnd ℂ) ((a n ζ).eval z) = ∑ j ∈ Finset.range (n + 1),
        (starRingEnd ℂ) ((a n ζ).coeff j) * (z ^ j)⁻¹ := by
      rw [Polynomial.eval_eq_sum_range' (n := n + 1)
        (by have := a_natDegree_le (n := n) (ζ := ζ); omega), map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, map_pow, ← Complex.inv_eq_conj hz, inv_pow]
    rw [h1, h2, Finset.mul_sum, hb]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    rw [show n + 1 - 1 - j = n - j by omega]
    have hpow : z ^ n = z ^ (n - j) * z ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have : z ^ (n - j) ≠ 0 := pow_ne_zero _ hz0
    field_simp
  have hcoeff : b.coeff i = (a n ζ).coeff n * (starRingEnd ℂ) ((a n ζ).coeff (n - i)) := by
    rw [hb, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem]
  conv_lhs => rw [hab]
  exact hcoeff

theorem Gp_coeff_eq (hζ : ∀ j, ‖ζ j‖ = 1) (i : ℕ) (hi : i ≤ n) :
    (Gp n ζ).coeff i = (a n ζ).coeff n * (starRingEnd ℂ) ((Fp n ζ).coeff (n - i)) := by
  rw [Gp_coeff, Fp_coeff, map_mul, map_div₀, map_natCast, map_natCast, a_coeff_selfinv hζ i hi,
    show n + 1 - i = n - i + 1 by omega]
  ring

theorem conj_ak_eval (hζ : ∀ j, ‖ζ j‖ = 1) (l : Fin n) (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) ((ak n ζ l).eval z) =
      (∏ j ∈ Finset.univ.erase l, -(ζ j)) * ((z ^ (n - 1))⁻¹ * (ak n ζ l).eval z) := by
  have hev : (ak n ζ l).eval z = ∏ j ∈ Finset.univ.erase l, (1 - (ζ j)⁻¹ * z) := by
    rw [ak, G2_eval_prod]
  rw [hev, G2_conj_prod hζ _ z hz, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ, Fintype.card_fin]

theorem conj_Dp_eval (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) ((Dp n ζ).eval z) =
      (Polynomial.derivative (a n ζ)).eval z / ((a n ζ).coeff n * z ^ (n - 1)) := by
  have hz0 := G2_ne_zero_of_norm hz
  rw [Dp_eq_sum, Polynomial.eval_finsetSum, map_sum, derivative_a, Polynomial.eval_finsetSum,
    Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hsplit : ∏ j : Fin n, -(ζ j)⁻¹ = -(ζ k)⁻¹ * ∏ j ∈ Finset.univ.erase k, -(ζ j)⁻¹ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  rw [conj_ak_eval hζ k z hz, Polynomial.eval_mul, Polynomial.eval_C, a_coeff_n hζ, hsplit,
    G2_prod_neg_inv]
  have hne := G2_prod_neg_ne_zero hζ (Finset.univ.erase k)
  have hk := G2_ne_zero_of_norm (hζ k)
  field_simp

theorem conj_akl_div_deriv (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (k l : Fin n) (hkl : k ≠ l)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) ((akl n ζ k l).eval z / (Polynomial.derivative (a n ζ)).eval z) =
      ((∏ j ∈ (Finset.univ.erase k).erase l, -(ζ j)) / (starRingEnd ℂ) ((a n ζ).coeff n)) *
        (z * (akl n ζ k l).eval z / (Dp n ζ).eval z) := by
  have hn2 : 2 ≤ n := by
    have := k.isLt
    have := l.isLt
    have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
    omega
  have hz0 := G2_ne_zero_of_norm hz
  have han : (starRingEnd ℂ) ((a n ζ).coeff n) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (a_coeff_n_ne_zero hζ)
  have hconj : (starRingEnd ℂ) ((Polynomial.derivative (a n ζ)).eval z) =
      (starRingEnd ℂ) ((a n ζ).coeff n) * ((z ^ (n - 1))⁻¹ * (Dp n ζ).eval z) := by
    have h2 := congrArg (starRingEnd ℂ) (conj_Dp_eval hn hζ z hz)
    rw [Complex.conj_conj, map_div₀, map_mul, map_pow, ← Complex.inv_eq_conj hz, inv_pow] at h2
    rw [h2]
    have : z ^ (n - 1) ≠ 0 := pow_ne_zero _ hz0
    field_simp
  have hev : (akl n ζ k l).eval z = ∏ j ∈ (Finset.univ.erase k).erase l, (1 - (ζ j)⁻¹ * z) := by
    rw [akl, G2_eval_prod]
  have hcard : ((Finset.univ.erase k).erase l).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩),
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  have hpow : z ^ (n - 1) = z ^ (n - 2) * z := by
    rw [← pow_succ]; congr 1; omega
  rw [map_div₀, hconj, hev, G2_conj_prod hζ _ z hz, hcard, hpow]
  have : z ^ (n - 2) ≠ 0 := pow_ne_zero _ hz0
  by_cases hD0 : (Dp n ζ).eval z = 0
  · simp [hD0]
  · field_simp

/-! ## Group G3: conjuncts c1-c4 -/

theorem G3_factor_ne (z : ℂ) (ha : (a n ζ).eval z ≠ 0) (j : Fin n) : 1 - z / ζ j ≠ 0 := by
  rw [a_eval] at ha
  exact Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ j)

theorem G3_zeta_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) (j : Fin n) : ζ j ≠ 0 := by
  intro h
  have h1 := hζ j
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem Dp_eval_eq_mul_sf (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (ha : (a n ζ).eval z ≠ 0) :
    (Dp n ζ).eval z = (a n ζ).eval z * sf n ζ z := by
  rw [Dp_eq_sum, Polynomial.eval_finsetSum, sf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg (Polynomial.eval z) (a_eq_mul_ak (n := n) (ζ := ζ) k)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X] at h
  have e : (ζ k)⁻¹ * z = z / ζ k := by rw [div_eq_mul_inv, mul_comm]
  rw [e] at h
  have hk : (1 - z / ζ k) ≠ 0 := G3_factor_ne z ha k
  rw [h]
  field_simp

theorem z_deriv_eval_eq (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (ha : (a n ζ).eval z ≠ 0) :
    z * (Polynomial.derivative (a n ζ)).eval z = (a n ζ).eval z * ((n : ℂ) - sf n ζ z) := by
  have h1 := Dp_eval_eq_mul_sf hζ z ha
  have h2 : (Dp n ζ).eval z =
      (n : ℂ) * (a n ζ).eval z - z * (Polynomial.derivative (a n ζ)).eval z := by
    simp only [Dp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [h2] at h1
  linear_combination -h1

theorem G3_re_term_ge (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) (ha : (a n ζ).eval z ≠ 0)
    (j : Fin n) : (1 : ℝ) / 2 ≤ (1 / (1 - z / ζ j)).re := by
  have hx : z / ζ j ≠ 1 := by
    intro h
    exact G3_factor_ne z ha j (by rw [h, sub_self])
  have h := re_one_div_one_sub (z / ζ j) hx
  have hnorm : ‖z / ζ j‖ = ‖z‖ := by rw [norm_div, hζ j, div_one]
  rw [hnorm] at h
  have h0 : 0 ≤ (1 - ‖z‖ ^ 2) / (2 * ‖1 - z / ζ j‖ ^ 2) := by
    apply div_nonneg
    · nlinarith [norm_nonneg z]
    · positivity
  linarith

theorem re_sf_ge (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1) (ha : (a n ζ).eval z ≠ 0) :
    (n : ℝ) / 2 ≤ (sf n ζ z).re := by
  unfold sf
  rw [Complex.re_sum]
  calc (n : ℝ) / 2 = ∑ _j : Fin n, (1 : ℝ) / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ => G3_re_term_ge hζ z hz ha j

theorem re_sf_eq (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ = 1) (ha : (a n ζ).eval z ≠ 0) :
    (sf n ζ z).re = (n : ℝ) / 2 := by
  have key : ∀ j : Fin n, (1 / (1 - z / ζ j)).re = 1 / 2 := by
    intro j
    have hx : z / ζ j ≠ 1 := by
      intro h
      exact G3_factor_ne z ha j (by rw [h, sub_self])
    have h := re_one_div_one_sub (z / ζ j) hx
    have hnorm : ‖z / ζ j‖ = ‖z‖ := by rw [norm_div, hζ j, div_one]
    rw [hnorm, hz, one_pow, sub_self, zero_div] at h
    linarith
  unfold sf
  rw [Complex.re_sum, Finset.sum_congr rfl fun j _ => key j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem c1 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (Dp n ζ).eval z ≠ 0 := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  by_cases ha : (a n ζ).eval z = 0
  · obtain ⟨k, rfl⟩ := (a_eval_eq_zero_iff hζ z).mp ha
    rw [Dp_eval_root hζ k]
    exact ak_eval_root_ne_zero hζ hinj k
  · rw [Dp_eval_eq_mul_sf hζ z ha]
    refine mul_ne_zero ha ?_
    intro hs
    have h1 := re_sf_ge hζ z hz' ha
    rw [hs, Complex.zero_re] at h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem c3 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) :
    ∀ k : Fin n, Bf n ζ (ζ k) = 1 := by
  intro k
  have hD := c1 hn hζ hinj (ζ k) (by simp [hζ k])
  have h2 : (Dp n ζ).eval (ζ k) = -(ζ k * (Polynomial.derivative (a n ζ)).eval (ζ k)) := by
    simp only [Dp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      a_eval_root k hζ]
    ring
  show -(ζ k * (Polynomial.derivative (a n ζ)).eval (ζ k)) / (Dp n ζ).eval (ζ k) = 1
  rw [← h2]
  exact div_self hD

theorem G3_Bf_eq (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (ha : (a n ζ).eval z ≠ 0) :
    sf n ζ z ≠ 0 ∧ Bf n ζ z = (sf n ζ z - n) / sf n ζ z := by
  have hs := Dp_eval_eq_mul_sf hζ z ha
  have hd := z_deriv_eval_eq hζ z ha
  have hre := re_sf_ge hζ z hz ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : sf n ζ z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    linarith
  refine ⟨hs0, ?_⟩
  show -(z * (Polynomial.derivative (a n ζ)).eval z) / (Dp n ζ).eval z = _
  rw [hd, hs]
  field_simp
  ring

theorem c2 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) :
    ∀ z : ℂ, ‖z‖ = 1 → ‖Bf n ζ z‖ = 1 := by
  intro z hz
  by_cases ha : (a n ζ).eval z = 0
  · obtain ⟨k, rfl⟩ := (a_eval_eq_zero_iff hζ z).mp ha
    rw [c3 hn hζ hinj k, norm_one]
  · obtain ⟨hs0, hB⟩ := G3_Bf_eq hn hζ z hz.le ha
    have hre := re_sf_eq hζ z hz ha
    rw [hB, norm_div]
    have h1 : ‖sf n ζ z - n‖ ^ 2 = ‖sf n ζ z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, hre]
      ring
    have h2 : ‖sf n ζ z - n‖ = ‖sf n ζ z‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
    rw [h2, div_self (norm_ne_zero_iff.mpr hs0)]

theorem c4 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + Bf n ζ z) / (1 - Bf n ζ z) =
      ((n : ℂ)⁻¹) * Finset.sum Finset.univ (fun k : Fin n => (ζ k + z) / (ζ k - z)) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have ha := a_eval_ne_zero_of_norm_lt hζ z hz'
  obtain ⟨hs0, hB⟩ := G3_Bf_eq hn hζ z hz'.le ha
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      (ζ k + z) / (ζ k - z) = 2 * (1 / (1 - z / ζ k)) - 1 := by
    intro k _
    have hζk := G3_zeta_ne_zero hζ k
    have hk : ζ k - z ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, hζ k] at hz'
      exact lt_irrefl _ hz'
    have hk' : 1 - z / ζ k ≠ 0 := G3_factor_ne z ha k
    field_simp
    ring
  have hsum : ∑ k : Fin n, (ζ k + z) / (ζ k - z) = 2 * sf n ζ z - n := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [sf]
  rw [hB, hsum]
  have h1 : 1 - (sf n ζ z - n) / sf n ζ z = n / sf n ζ z := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

/-! ## Group G4: Lagrange step for q (G4 also owns the diagonal Gram lemmas further below) -/

theorem qp_eq (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) :
    qp n ζ = ∑ k : Fin n, Polynomial.C (v n ζ k) * ak n ζ k := by
  have ha0 : a n ζ ≠ 0 := a_ne_zero
  have hdeg : (a n ζ).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree ha0, a_natDegree hζ]
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := ζ) hinj.injOn
  · rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · unfold qp
      rw [← hdeg]
      exact EuclideanDomain.mod_lt _ ha0
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun l _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (ak_natDegree_le l))) ?_
      have hlt : n - 1 < n := by omega
      exact WithBot.coe_lt_coe.mpr hlt
  · intro i _
    have hai : (a n ζ).eval (ζ i) = 0 := a_eval_root i hζ
    unfold qp
    rw [EuclideanDomain.mod_eq_sub_mul_div, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, hai, Polynomial.eval_finsetSum,
      Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, v_eq hζ i, Dp_eval_root hζ i]
      ring
    · intro l _ hli
      rw [Polynomial.eval_mul, ak_eval_of_ne hζ i l hli, mul_zero]
    · simp

/-! ## Group G5: off-diagonal Gram entries vanish -/

theorem G5_zeta_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) (j : Fin n) : ζ j ≠ 0 := by
  intro h
  have := hζ j
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem G5_c_mul_an (hζ : ∀ j, ‖ζ j‖ = 1) (l : Fin n) :
    (∏ j ∈ Finset.univ.erase l, -(ζ j)) * (a n ζ).coeff n = -(ζ l)⁻¹ := by
  rw [a_coeff_n hζ, ← Finset.mul_prod_erase Finset.univ (fun j => -(ζ j)⁻¹) (Finset.mem_univ l),
    mul_left_comm, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
  intro j _
  rw [neg_mul_neg, mul_inv_cancel₀ (G5_zeta_ne_zero hζ j)]

theorem deriv_eval_ne_zero_of_norm_eq_one (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1)
    (hinj : Function.Injective ζ) (z : ℂ) (hz : ‖z‖ = 1) :
    (Polynomial.derivative (a n ζ)).eval z ≠ 0 := by
  intro h
  have hD := c1 hn hζ hinj z (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hz]))
  have hc := conj_Dp_eval hn hζ z hz
  rw [h, zero_div, map_eq_zero] at hc
  exact hD hc

theorem gram_integrand_offdiag (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (k l : Fin n) (hkl : k ≠ l)
    (z : ℂ) (hz : ‖z‖ = 1) (hD : (Dp n ζ).eval z ≠ 0) :
    (ak n ζ k).eval z / (Dp n ζ).eval z * (starRingEnd ℂ) ((ak n ζ l).eval z / (Dp n ζ).eval z) =
      -((ζ l)⁻¹ / (n : ℂ)) *
        ((akl n ζ k l).eval z / (Polynomial.derivative (a n ζ)).eval z +
          z * (akl n ζ k l).eval z / (Dp n ζ).eval z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hw0 : z ^ (n - 1) ≠ 0 := pow_ne_zero _ hz0
  have hζl := G5_zeta_ne_zero hζ l
  have han : (a n ζ).coeff n ≠ 0 := a_coeff_n_ne_zero hζ
  have hcD := conj_Dp_eval hn hζ z hz
  have hAp : (Polynomial.derivative (a n ζ)).eval z ≠ 0 := by
    intro h
    rw [h, zero_div, map_eq_zero] at hcD
    exact hD hcD
  have hAB : (ak n ζ k).eval z * (ak n ζ l).eval z = (a n ζ).eval z * (akl n ζ k l).eval z := by
    rw [← Polynomial.eval_mul, ak_mul_ak k l hkl, Polynomial.eval_mul]
  have hcan := G5_c_mul_an hζ l
  have hnaz : (n : ℂ) * (a n ζ).eval z =
      (Dp n ζ).eval z + z * (Polynomial.derivative (a n ζ)).eval z := by
    simp only [Dp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [map_div₀, conj_ak_eval hζ l z hz, hcD]
  generalize (ak n ζ k).eval z = A at hAB ⊢
  generalize (ak n ζ l).eval z = B at hAB ⊢
  generalize (akl n ζ k l).eval z = K at hAB ⊢
  generalize (a n ζ).eval z = az at hAB hnaz ⊢
  generalize (Dp n ζ).eval z = Dz at hD hnaz ⊢
  generalize (Polynomial.derivative (a n ζ)).eval z = Ap at hAp hnaz ⊢
  generalize (a n ζ).coeff n = an at han hcan ⊢
  generalize (∏ j ∈ Finset.univ.erase l, -(ζ j)) = c at hcan ⊢
  generalize z ^ (n - 1) = w at hw0 ⊢
  have haz : az = (Dz + z * Ap) / (n : ℂ) := by
    rw [eq_div_iff hn0]
    linear_combination hnaz
  calc A / Dz * (c * (w⁻¹ * B) / (Ap / (an * w)))
      = (A * B) * (c * an) / (Dz * Ap) := by
        field_simp
    _ = az * K * (-(ζ l)⁻¹) / (Dz * Ap) := by rw [hAB, hcan]
    _ = -((ζ l)⁻¹ / (n : ℂ)) * (K / Ap + z * K / Dz) := by
        rw [haz]
        field_simp

theorem G5_int_akl_div_deriv (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k l : Fin n) :
    CircleIntegrable
      (fun z => (akl n ζ k l).eval z / (Polynomial.derivative (a n ζ)).eval z) 0 1 := by
  apply ContinuousOn.circleIntegrable zero_le_one
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa using hz
  have h0 := deriv_eval_ne_zero_of_norm_eq_one hn hζ hinj z hz'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := exact h0)

theorem G5_int_z_akl_div_Dp (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k l : Fin n) :
    CircleIntegrable (fun z => z * (akl n ζ k l).eval z / (Dp n ζ).eval z) 0 1 := by
  apply ContinuousOn.circleIntegrable zero_le_one
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa using hz
  have h0 := c1 hn hζ hinj z (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hz']))
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := exact h0)

theorem avg_z_akl_div_Dp (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k l : Fin n) :
    Real.circleAverage (fun z => z * (akl n ζ k l).eval z / (Dp n ζ).eval z) 0 1 = 0 := by
  have hdc : DiffContOnCl ℂ (fun z => z * (akl n ζ k l).eval z / (Dp n ζ).eval z)
      (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    intro z hz
    have h0 := c1 hn hζ hinj z hz
    apply DifferentiableAt.differentiableWithinAt
    exact ((differentiableAt_id.mul (Polynomial.differentiableAt _)).div
      (Polynomial.differentiableAt _) h0)
  rw [hdc.circleAverage]
  simp

theorem avg_akl_div_deriv (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k l : Fin n) (hkl : k ≠ l) :
    Real.circleAverage
      (fun z => (akl n ζ k l).eval z / (Polynomial.derivative (a n ζ)).eval z) 0 1 = 0 := by
  have hint := G5_int_akl_div_deriv hn hζ hinj k l
  have hcomm := ContinuousLinearMap.circleAverage_comp_comm
    (Complex.conjCLE.toContinuousLinearMap) hint
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = (∏ j ∈ (Finset.univ.erase k).erase l, -(ζ j)) /
      (starRingEnd ℂ) ((a n ζ).coeff n) := ⟨_, rfl⟩
  have h2 : Real.circleAverage ((Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘
      (fun z => (akl n ζ k l).eval z / (Polynomial.derivative (a n ζ)).eval z)) 0 1 = 0 := by
    rw [Real.circleAverage_congr_sphere
      (f₂ := fun z => K • (z * (akl n ζ k l).eval z / (Dp n ζ).eval z))]
    · rw [Real.circleAverage_fun_smul, avg_z_akl_div_Dp hn hζ hinj k l, smul_zero]
    · intro z hz
      rw [abs_one] at hz
      have hz' : ‖z‖ = 1 := by simpa using hz
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        smul_eq_mul, hK]
      exact conj_akl_div_deriv hn hζ k l hkl z hz'
  rw [hcomm] at h2
  simpa using h2

theorem gram_offdiag (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k l : Fin n) (hkl : k ≠ l) :
    Real.circleAverage (fun z => (ak n ζ k).eval z / (Dp n ζ).eval z *
      (starRingEnd ℂ) ((ak n ζ l).eval z / (Dp n ζ).eval z)) 0 1 = 0 := by
  rw [Real.circleAverage_congr_sphere (f₂ := fun z => (-((ζ l)⁻¹ / (n : ℂ))) •
      (fun z => (akl n ζ k l).eval z / (Polynomial.derivative (a n ζ)).eval z +
        z * (akl n ζ k l).eval z / (Dp n ζ).eval z) z)]
  · rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_add (G5_int_akl_div_deriv hn hζ hinj k l)
      (G5_int_z_akl_div_Dp hn hζ hinj k l), avg_akl_div_deriv hn hζ hinj k l hkl,
      avg_z_akl_div_Dp hn hζ hinj k l, add_zero, smul_zero]
  · intro z hz
    rw [abs_one] at hz
    have hz' : ‖z‖ = 1 := by simpa using hz
    have hD := c1 hn hζ hinj z (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hz']))
    simp only [smul_eq_mul]
    exact gram_integrand_offdiag hn hζ k l hkl z hz' hD

/-! ## Group G4 (continued): diagonal Gram entries; c5 below is already assembled -/

theorem integral_eq_circleAverage_one (f : ℂ → ℝ) :
    (1 / (2 * Real.pi)) * intervalIntegral (fun θ : ℝ => f (Complex.exp ((θ : ℂ) * Complex.I)))
      0 (2 * Real.pi) MeasureTheory.volume = Real.circleAverage f 0 1 := by
  rw [Real.circleAverage_def, smul_eq_mul, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [circleMap]

theorem avg_ak_div_Dp (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k : Fin n) :
    Real.circleAverage (fun z => (ak n ζ k).eval z / (Dp n ζ).eval z) 0 1 = 1 / (n : ℂ) := by
  have hD := c1 hn hζ hinj
  rw [circleAverage_of_differentiable_on_off_countable (s := ∅) Set.countable_empty]
  · simp [ak_eval_zero, Dp_eval_zero]
  · rw [abs_one]
    intro z hz
    have hDz := hD z hz
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hDz)
  · intro z hz
    rw [abs_one] at hz
    have hDz := hD z (Metric.ball_subset_closedBall hz.1)
    fun_prop (disch := exact hDz)

theorem gram_diag (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ)
    (k : Fin n) :
    Real.circleAverage (fun z => (ak n ζ k).eval z / (Dp n ζ).eval z *
      (starRingEnd ℂ) ((ak n ζ k).eval z / (Dp n ζ).eval z)) 0 1 = 1 / (n : ℂ) := by
  have hDs : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (Dp n ζ).eval z ≠ 0 := by
    intro z hz
    apply c1 hn hζ hinj z
    rw [Metric.mem_sphere] at hz
    exact Metric.mem_closedBall.mpr hz.le
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin n)), CircleIntegrable
      (fun z => (ak n ζ k).eval z / (Dp n ζ).eval z *
        (starRingEnd ℂ) ((ak n ζ l).eval z / (Dp n ζ).eval z)) 0 1 := by
    intro l _
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    have hDz := hDs z hz
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hDz)
  have hsum : (fun z => ∑ l : Fin n, (ak n ζ k).eval z / (Dp n ζ).eval z *
      (starRingEnd ℂ) ((ak n ζ l).eval z / (Dp n ζ).eval z)) =
      fun z => (ak n ζ k).eval z / (Dp n ζ).eval z *
        (starRingEnd ℂ) ((Dp n ζ).eval z / (Dp n ζ).eval z) := by
    funext z
    rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_div, ← Polynomial.eval_finsetSum, ← Dp_eq_sum]
  have hEq : Set.EqOn (fun z => (ak n ζ k).eval z / (Dp n ζ).eval z *
      (starRingEnd ℂ) ((Dp n ζ).eval z / (Dp n ζ).eval z))
      (fun z => (ak n ζ k).eval z / (Dp n ζ).eval z) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    rw [abs_one] at hz
    simp only [div_self (hDs z hz), map_one, mul_one]
  have key := Real.circleAverage_fun_sum hint
  rw [hsum, Real.circleAverage_congr_sphere hEq, avg_ak_div_Dp hn hζ hinj k,
    Finset.sum_eq_single k] at key
  · exact key.symm
  · intro l _ hlk
    exact gram_offdiag hn hζ hinj k l (Ne.symm hlk)
  · simp

theorem c5 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) (hinj : Function.Injective ζ) :
    Finset.sum Finset.univ (fun k : Fin n => ‖v n ζ k‖ ^ 2) / (n : ℝ) =
      (1 / (2 * Real.pi)) * intervalIntegral (fun θ : ℝ =>
        ‖(qp n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I)) /
          (Dp n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) 0 (2 * Real.pi)
        MeasureTheory.volume := by
  rw [integral_eq_circleAverage_one (fun z => ‖(qp n ζ).eval z / (Dp n ζ).eval z‖ ^ 2)]
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n → ℂ → ℂ, g = fun k l z => (ak n ζ k).eval z / (Dp n ζ).eval z *
      (starRingEnd ℂ) ((ak n ζ l).eval z / (Dp n ζ).eval z) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun z => ∑ k : Fin n, ∑ l : Fin n,
      (v n ζ k * (starRingEnd ℂ) (v n ζ l)) * g k l z := ⟨_, rfl⟩
  have hDs : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (Dp n ζ).eval z ≠ 0 := by
    intro z hz
    apply c1 hn hζ hinj z
    rw [Metric.mem_sphere] at hz
    exact Metric.mem_closedBall.mpr hz.le
  have hgc : ∀ k l, ContinuousOn (g k l) (Metric.sphere (0 : ℂ) 1) := by
    intro k l z hz
    have hD := hDs z hz
    apply ContinuousAt.continuousWithinAt
    rw [hg]
    fun_prop (disch := exact hD)
  have hgi : ∀ k l, CircleIntegrable (g k l) 0 1 := fun k l =>
    ContinuousOn.circleIntegrable zero_le_one (hgc k l)
  have hgcs : ∀ k l, ContinuousOn (fun z => (v n ζ k * (starRingEnd ℂ) (v n ζ l)) * g k l z)
      (Metric.sphere (0 : ℂ) 1) := fun k l => continuousOn_const.mul (hgc k l)
  have hgsi : ∀ k l, CircleIntegrable (fun z => (v n ζ k * (starRingEnd ℂ) (v n ζ l)) * g k l z) 0 1 :=
    fun k l => ContinuousOn.circleIntegrable zero_le_one (hgcs k l)
  have hgcs2 : ∀ k, ContinuousOn (fun z => ∑ l : Fin n, (v n ζ k * (starRingEnd ℂ) (v n ζ l)) * g k l z)
      (Metric.sphere (0 : ℂ) 1) := fun k => continuousOn_finsetSum _ fun l _ => hgcs k l
  have hgsi2 : ∀ k, CircleIntegrable (fun z => ∑ l : Fin n, (v n ζ k * (starRingEnd ℂ) (v n ζ l)) * g k l z) 0 1 :=
    fun k => ContinuousOn.circleIntegrable zero_le_one (hgcs2 k)
  have hHc : ContinuousOn H (Metric.sphere (0 : ℂ) 1) := by
    rw [hH]; exact continuousOn_finsetSum _ fun k _ => hgcs2 k
  have hHi : CircleIntegrable H 0 1 := ContinuousOn.circleIntegrable zero_le_one hHc
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := fun w => by
    rw [Complex.mul_conj']; norm_cast
  have hEq : Set.EqOn (fun z => ‖(qp n ζ).eval z / (Dp n ζ).eval z‖ ^ 2)
      (fun z => Complex.reCLM (H z)) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    rw [abs_one] at hz
    have hD := hDs z hz
    simp only [hH, hg, Complex.reCLM_apply, qp_eq hn hζ hinj, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [hnorm, Finset.sum_div, map_sum, Finset.sum_mul_sum]
    refine congrArg Complex.re (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
    simp only [map_mul, map_div₀]
    ring
  rw [Real.circleAverage_congr_sphere hEq]
  rw [show (fun z => Complex.reCLM (H z)) = Complex.reCLM ∘ H from rfl,
    ContinuousLinearMap.circleAverage_comp_comm _ hHi]
  have hav : Real.circleAverage H 0 1 = ∑ k : Fin n, (v n ζ k * (starRingEnd ℂ) (v n ζ k)) * (1 / (n : ℂ)) := by
    rw [hH, Real.circleAverage_fun_sum (fun k _ => hgsi2 k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.circleAverage_fun_sum (fun l _ => hgsi k l)]
    simp_rw [← smul_eq_mul (a := v n ζ k * _), Real.circleAverage_fun_smul]
    rw [Finset.sum_eq_single k]
    · rw [hg, gram_diag hn hζ hinj k, smul_eq_mul]
    · intro l _ hlk
      rw [hg, gram_offdiag hn hζ hinj k l (Ne.symm hlk), smul_zero]
    · simp
  rw [hav, Complex.reCLM_apply, Finset.sum_div, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj']
  rw [show (1 / (n : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ## Group G6: circle average of p(z) / z^e -/

theorem avg_poly_div_pow (p : Polynomial ℂ) (e : ℕ) (r : ℝ) (hr : 0 < r) :
    Real.circleAverage (fun z => p.eval z / z ^ e) 0 r = p.coeff e := by
  obtain ⟨N, hN⟩ : ∃ N, N = p.natDegree + e + 1 := ⟨_, rfl⟩
  have hlt : p.natDegree < N := by omega
  have heN : e ∈ Finset.range N := Finset.mem_range.2 (by omega)
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hcongr : Set.EqOn (fun z : ℂ => (z - 0)⁻¹ • (p.eval z / z ^ e))
      (fun z => ∑ i ∈ Finset.range N, p.coeff i * (z - 0) ^ ((i : ℤ) - e - 1))
      (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [Metric.mem_sphere, dist_self] at hz
      linarith
    simp only
    rw [Polynomial.eval_eq_sum_range' hlt, smul_eq_mul, sub_zero, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zpow_sub₀ hz0, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, zpow_one]
    field_simp
  rw [circleIntegral.integral_congr hr.le hcongr]
  have hint : ∀ i ∈ Finset.range N, CircleIntegrable
      (fun z : ℂ => p.coeff i * (z - 0) ^ ((i : ℤ) - e - 1)) 0 r := by
    intro i _
    have h1 : CircleIntegrable (fun z : ℂ => (z - 0) ^ ((i : ℤ) - e - 1)) 0 r := by
      rw [circleIntegrable_sub_zpow_iff]
      right; right
      simp [abs_of_pos hr, hr.ne]
    exact h1.const_fun_smul (a := p.coeff i)
  rw [circleIntegral.integral_fun_sum hint]
  simp only [circleIntegral.integral_const_mul]
  rw [Finset.sum_eq_single_of_mem e heN]
  · have : ((e : ℤ) - e - 1) = -1 := by ring
    simp_rw [this, zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (by simp [hr])]
    rw [smul_eq_mul]
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  · intro i _ hi
    rw [circleIntegral.integral_sub_zpow_of_ne, mul_zero]
    intro h
    apply hi
    omega

/-! ## Group G7: the radius-1/2 average I as a coefficient sum -/

theorem integral_eq_circleAverage_half (f : ℂ → ℂ) :
    (1 / (2 * (Real.pi : ℂ))) * intervalIntegral
      (fun θ : ℝ => f (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      0 (2 * Real.pi) MeasureTheory.volume = Real.circleAverage f 0 (1 / 2) := by
  rw [Real.circleAverage_def, Complex.real_smul]
  simp only [circleMap, zero_add]
  push_cast
  ring

theorem G7_geom (w z : ℂ) (hw : w ≠ 0) (hwz : w - z ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range m, z ^ j * w⁻¹ ^ (j + 1) + z ^ m * w⁻¹ ^ m / (w - z) = 1 / (w - z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, add_assoc]
    congr 1
    have hw' : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
    rw [eq_div_iff hwz, add_mul, div_mul_cancel₀ _ hwz]
    linear_combination (z ^ m * w⁻¹ ^ m) * hw'

theorem logderiv_expand (hζ : ∀ j, ‖ζ j‖ = 1) (z : ℂ) (hz : ‖z‖ < 1) :
    (Polynomial.derivative (a n ζ)).eval z / (a n ζ).eval z =
      -∑ k : Fin n, (∑ j ∈ Finset.range n, z ^ j * (ζ k)⁻¹ ^ (j + 1) +
        z ^ n * (ζ k)⁻¹ ^ n / (ζ k - z)) := by
  have ha := a_eval_ne_zero_of_norm_lt hζ z hz
  rw [derivative_a, Polynomial.eval_finsetSum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk0 : ζ k ≠ 0 := by
    intro h; have := hζ k; rw [h, norm_zero] at this; exact zero_ne_one this
  have hkz : ζ k - z ≠ 0 := by
    intro h
    have : ζ k = z := sub_eq_zero.mp h
    have h1 := hζ k
    rw [this] at h1
    linarith
  rw [G7_geom (ζ k) z hk0 hkz n]
  have hak := congrArg (Polynomial.eval z) (a_eq_mul_ak (n := n) (ζ := ζ) k)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X] at hak
  rw [Polynomial.eval_mul, Polynomial.eval_C, hak]
  have hak0 : (ak n ζ k).eval z ≠ 0 := by
    intro h; apply ha; rw [hak, h, mul_zero]
  have h1 : (1 - (ζ k)⁻¹ * z) ≠ 0 := by
    intro h; apply ha; rw [hak, h, zero_mul]
  field_simp

theorem avg_remainder (p : Polynomial ℂ) (w : ℂ) (hw : ‖w‖ = 1) :
    Real.circleAverage (fun z => z * p.eval z / (w - z)) 0 (1 / 2) = 0 := by
  have hd : DiffContOnCl ℂ (fun z => z * p.eval z / (w - z)) (Metric.ball 0 |(1 / 2 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl_ball (U := Metric.ball (0 : ℂ) 1)
    · intro z hz
      have hz' : ‖z‖ < 1 := by simpa using hz
      have hwz : w - z ≠ 0 := by
        intro h
        have : w = z := sub_eq_zero.mp h
        rw [this] at hw
        linarith
      apply DifferentiableAt.differentiableWithinAt
      fun_prop (disch := exact hwz)
    · intro z hz
      simp only [Metric.mem_closedBall, dist_zero_right] at hz
      simp only [Metric.mem_ball, dist_zero_right]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hz
      linarith
  rw [hd.circleAverage]
  simp

theorem G7_avg_const_mul (c : ℂ) (g : ℂ → ℂ) (x : ℂ) (R : ℝ) :
    Real.circleAverage (fun z => c * g z) x R = c * Real.circleAverage g x R :=
  Real.circleAverage_fun_smul (a := c) (f := g)

theorem I_formula (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) :
    (1 / (2 * Real.pi)) * intervalIntegral (fun θ : ℝ =>
        let z : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I);
        (Fp n ζ).eval z * (Gp n ζ).eval z * (Polynomial.derivative (a n ζ)).eval z /
          ((a n ζ).eval z * z ^ (n - 1))) 0 (2 * Real.pi) MeasureTheory.volume =
      -∑ k : Fin n, ∑ j ∈ Finset.range n,
        (ζ k)⁻¹ ^ (j + 1) * (Fp n ζ * Gp n ζ).coeff (n - 1 - j) := by
  have hL := integral_eq_circleAverage_half (fun z => (Fp n ζ).eval z * (Gp n ζ).eval z *
      (Polynomial.derivative (a n ζ)).eval z / ((a n ζ).eval z * z ^ (n - 1)))
  refine hL.trans ?_
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|, ‖z‖ = 1 / 2 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hz
    exact hz
  have hsph' : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ), ‖z‖ = 1 / 2 := by
    intro z hz
    rwa [mem_sphere_zero_iff_norm] at hz
  have hz0 : ∀ z : ℂ, ‖z‖ = 1 / 2 → z ≠ 0 := by
    intro z hz h; rw [h, norm_zero] at hz; norm_num at hz
  have hkz : ∀ k, ∀ z : ℂ, ‖z‖ = 1 / 2 → ζ k - z ≠ 0 := by
    intro k z hz h
    have : ζ k = z := sub_eq_zero.mp h
    have h1 := hζ k
    rw [this, hz] at h1
    norm_num at h1
  have hEq : Set.EqOn (fun z => (Fp n ζ).eval z * (Gp n ζ).eval z *
      (Polynomial.derivative (a n ζ)).eval z / ((a n ζ).eval z * z ^ (n - 1)))
      (fun z => ∑ k : Fin n, (∑ j ∈ Finset.range n, (-(ζ k)⁻¹ ^ (j + 1)) *
        ((Fp n ζ * Gp n ζ).eval z / z ^ (n - 1 - j)) +
        (-(ζ k)⁻¹ ^ n) * (z * (Fp n ζ * Gp n ζ).eval z / (ζ k - z))))
      (Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|) := by
    intro z hz
    have hz1 := hsph z hz
    have hzne := hz0 z hz1
    have hzlt : ‖z‖ < 1 := by rw [hz1]; norm_num
    have ha := a_eval_ne_zero_of_norm_lt hζ z hzlt
    have hl := logderiv_expand hζ z hzlt
    rw [div_eq_iff ha] at hl
    simp only []
    rw [hl, Polynomial.eval_mul, ← mul_assoc, mul_comm ((a n ζ).eval z) (z ^ (n - 1)),
      mul_div_mul_right _ _ ha]
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hkz k z hz1
    rw [mul_add, add_div, neg_add, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjn := Finset.mem_range.mp hj
      have hpow : z ^ (n - 1) = z ^ j * z ^ (n - 1 - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp
    · have hpow : z ^ n = z * z ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      field_simp
  rw [Real.circleAverage_congr_sphere hEq]
  have hc1 : ∀ (k : Fin n) (j : ℕ), CircleIntegrable (fun z => (-(ζ k)⁻¹ ^ (j + 1)) *
      ((Fp n ζ * Gp n ζ).eval z / z ^ (n - 1 - j))) 0 (1 / 2) := by
    intro k j
    apply ContinuousOn.circleIntegrable (by norm_num)
    intro z hz
    have hzne := hz0 z (hsph' z hz)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact pow_ne_zero _ hzne | exact hzne)
  have hc2 : ∀ (k : Fin n), CircleIntegrable (fun z => (-(ζ k)⁻¹ ^ n) *
      (z * (Fp n ζ * Gp n ζ).eval z / (ζ k - z))) 0 (1 / 2) := by
    intro k
    apply ContinuousOn.circleIntegrable (by norm_num)
    intro z hz
    have hk := hkz k z (hsph' z hz)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hk)
  have hc3 : ∀ (k : Fin n), CircleIntegrable (fun z => ∑ j ∈ Finset.range n, (-(ζ k)⁻¹ ^ (j + 1)) *
      ((Fp n ζ * Gp n ζ).eval z / z ^ (n - 1 - j))) 0 (1 / 2) := by
    intro k
    apply ContinuousOn.circleIntegrable (by norm_num)
    refine continuousOn_finsetSum _ fun j _ => ?_
    intro z hz
    have hzne := hz0 z (hsph' z hz)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact pow_ne_zero _ hzne | exact hzne)
  have hc4 : ∀ (k : Fin n), CircleIntegrable (fun z => ∑ j ∈ Finset.range n, (-(ζ k)⁻¹ ^ (j + 1)) *
      ((Fp n ζ * Gp n ζ).eval z / z ^ (n - 1 - j)) +
        (-(ζ k)⁻¹ ^ n) * (z * (Fp n ζ * Gp n ζ).eval z / (ζ k - z))) 0 (1 / 2) :=
    fun k => (hc3 k).add (hc2 k)
  rw [Real.circleAverage_fun_sum (fun k _ => hc4 k), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.circleAverage_fun_add (hc3 k) (hc2 k), Real.circleAverage_fun_sum (fun j _ => hc1 k j),
    G7_avg_const_mul, avg_remainder _ _ (hζ k), mul_zero, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G7_avg_const_mul, avg_poly_div_pow _ _ _ (by norm_num), neg_mul]

/-! ## Group G8: coefficient bookkeeping; c6 below is already assembled -/

theorem G8_swap (N : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N - m), f m j =
      ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (N - j), f m j := by
  apply Finset.sum_comm'
  intro x y
  simp only [Finset.mem_range]
  omega

theorem G8_split (N m : ℕ) (hm : m < N + 1) (f : ℕ → ℂ) :
    ∑ l ∈ Finset.range (N + 1), f l =
      ∑ l ∈ Finset.range m, f l + f m + ∑ j ∈ Finset.range (N - m), f (m + j + 1) := by
  rw [← Finset.sum_range_add_sum_Ico f (Nat.le_of_lt hm), Finset.sum_eq_sum_Ico_succ_bot hm,
    Finset.sum_Ico_eq_sum_range]
  have h : N + 1 - (m + 1) = N - m := by omega
  rw [h, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  omega

theorem G8_lower (N : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.range m, f m l =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (N - j), f (l + j + 1) l := by
  rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun l => Finset.Ico (l + 1) (N + 1))]
  · rw [Finset.sum_congr rfl fun l _ => Finset.sum_Ico_eq_sum_range (fun m => f m l) (l + 1) (N + 1)]
    rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun j => Finset.range (N - j))]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1
      omega
    · intro x y
      simp only [Finset.mem_range]
      omega
  · intro x y
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

theorem G8_point (c : ℕ → ℂ) (N : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ m ∈ Finset.range (N + 1), c m * z ^ m‖ ^ 2 =
      ∑ m ∈ Finset.range (N + 1), ‖c m‖ ^ 2 +
        2 * (∑ j ∈ Finset.range N, z⁻¹ ^ (j + 1) *
          ∑ m ∈ Finset.range (N - j), c m * (starRingEnd ℂ) (c (m + j + 1))).re := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hconj : (starRingEnd ℂ) z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ Finset.range N, z⁻¹ ^ (j + 1) *
      ∑ m ∈ Finset.range (N - j), c m * (starRingEnd ℂ) (c (m + j + 1)) := ⟨_, rfl⟩
  rw [← hT]
  have hsq : ∀ w : ℂ, (‖w‖ ^ 2 : ℝ) = (w * (starRingEnd ℂ) w).re := by
    intro w
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hzz : ∀ m : ℕ, z ^ m * z⁻¹ ^ m = 1 := fun m => by
    rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  rw [hsq, map_sum]
  simp_rw [map_mul, map_pow, hconj]
  rw [Finset.sum_mul_sum]
  have hsplit : ∀ m ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), c m * z ^ m * ((starRingEnd ℂ) (c l) * z⁻¹ ^ l) =
        ∑ l ∈ Finset.range m, c m * z ^ m * ((starRingEnd ℂ) (c l) * z⁻¹ ^ l) +
          c m * (starRingEnd ℂ) (c m) +
          ∑ j ∈ Finset.range (N - m), z⁻¹ ^ (j + 1) * (c m * (starRingEnd ℂ) (c (m + j + 1))) := by
    intro m hm
    rw [G8_split N m (Finset.mem_range.mp hm)]
    congr 1
    · congr 1
      linear_combination (c m * (starRingEnd ℂ) (c m)) * hzz m
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hp : z⁻¹ ^ (m + j + 1) = z⁻¹ ^ m * z⁻¹ ^ (j + 1) := by
        rw [← pow_add, add_assoc]
      rw [hp]
      linear_combination (c m * (starRingEnd ℂ) (c (m + j + 1)) * z⁻¹ ^ (j + 1)) * hzz m
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hL : ∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.range m,
      c m * z ^ m * ((starRingEnd ℂ) (c l) * z⁻¹ ^ l) = (starRingEnd ℂ) T := by
    rw [G8_lower N (fun m l => c m * z ^ m * ((starRingEnd ℂ) (c l) * z⁻¹ ^ l)), hT, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow, Complex.conj_conj, map_inv₀, hconj, inv_inv]
    have hp : z ^ (l + j + 1) = z ^ l * z ^ (j + 1) := by
      rw [← pow_add, add_assoc]
    rw [hp]
    linear_combination (c (l + j + 1) * (starRingEnd ℂ) (c l) * z ^ (j + 1)) * hzz l
  have hU : ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N - m),
      z⁻¹ ^ (j + 1) * (c m * (starRingEnd ℂ) (c (m + j + 1))) = T := by
    rw [G8_swap N (fun m j => z⁻¹ ^ (j + 1) * (c m * (starRingEnd ℂ) (c (m + j + 1)))), hT]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hD : (∑ m ∈ Finset.range (N + 1), c m * (starRingEnd ℂ) (c m)).re =
      ∑ m ∈ Finset.range (N + 1), ‖c m‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => (hsq (c m)).symm
  rw [hL, hU, Complex.add_re, Complex.add_re, hD, Complex.conj_re]
  ring

theorem FG_coeff (hζ : ∀ j, ‖ζ j‖ = 1) (j : ℕ) (hj : j < n) :
    (Fp n ζ * Gp n ζ).coeff (n - 1 - j) =
      (a n ζ).coeff n * ∑ m ∈ Finset.range (n - j),
        (Fp n ζ).coeff m * (starRingEnd ℂ) ((Fp n ζ).coeff (m + j + 1)) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : (n - 1 - j).succ = n - j := by omega
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  rw [Gp_coeff_eq hζ (n - 1 - j - m) (by omega)]
  have h2 : n - (n - 1 - j - m) = m + j + 1 := by omega
  rw [h2]
  ring

theorem sum_normsq_eval (p : Polynomial ℂ) (hp : p.natDegree ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) :
    ∑ k : Fin n, ‖p.eval (ζ k)‖ ^ 2 =
      (n : ℝ) * ∑ m ∈ Finset.range (n + 1), ‖p.coeff m‖ ^ 2 +
        2 * (∑ k : Fin n, ∑ j ∈ Finset.range n, (ζ k)⁻¹ ^ (j + 1) *
          ∑ m ∈ Finset.range (n - j), p.coeff m * (starRingEnd ℂ) (p.coeff (m + j + 1))).re := by
  have hlt : p.natDegree < n + 1 := Nat.lt_succ_of_le hp
  simp_rw [Polynomial.eval_eq_sum_range' hlt]
  rw [Finset.sum_congr rfl fun k _ => G8_point p.coeff n (ζ k) (hζ k)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.re_sum]
  simp only [Finset.mul_sum]

theorem c6 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) :
    Finset.sum Finset.univ (fun k : Fin n => ‖v n ζ k‖ ^ 2) =
      (n : ℝ) * Finset.sum (Finset.range (n + 1)) (fun m => ‖(Fp n ζ).coeff m‖ ^ 2) -
        2 * (((1 / (2 * Real.pi)) * intervalIntegral (fun θ : ℝ =>
          let z : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I);
          (Fp n ζ).eval z * (Gp n ζ).eval z * (Polynomial.derivative (a n ζ)).eval z /
            ((a n ζ).eval z * z ^ (n - 1))) 0 (2 * Real.pi) MeasureTheory.volume) /
          (a n ζ).coeff n).re := by
  rw [I_formula hn hζ]
  simp_rw [v_eq hζ]
  rw [sum_normsq_eval (Fp n ζ) Fp_natDegree_le hζ]
  have han := a_coeff_n_ne_zero hζ
  have key : (-∑ k : Fin n, ∑ j ∈ Finset.range n,
        (ζ k)⁻¹ ^ (j + 1) * (Fp n ζ * Gp n ζ).coeff (n - 1 - j)) / (a n ζ).coeff n =
      -(∑ k : Fin n, ∑ j ∈ Finset.range n, (ζ k)⁻¹ ^ (j + 1) *
          ∑ m ∈ Finset.range (n - j), (Fp n ζ).coeff m * (starRingEnd ℂ) ((Fp n ζ).coeff (m + j + 1))) := by
    rw [neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [FG_coeff hζ j (Finset.mem_range.mp hj)]
    field_simp
  rw [key, Complex.neg_re]
  ring

/-! ## Group G9: the ODE helpers; c7 below is already assembled -/

theorem norm_gamma (hζ : ∀ j, ‖ζ j‖ = 1) (γ : ℂ) (hγ : γ ^ 2 = (a n ζ).coeff n) : ‖γ‖ = 1 := by
  have h1 : ‖γ‖ ^ 2 = 1 := by rw [← norm_pow, hγ, norm_a_coeff_n hζ]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg γ) two_ne_zero).mp h1

theorem G9_gamma_ne_zero (hζ : ∀ j, ‖ζ j‖ = 1) (γ : ℂ) (hγ : γ ^ 2 = (a n ζ).coeff n) :
    γ ≠ 0 := by
  intro h
  have hg := norm_gamma hζ γ hγ
  rw [h, norm_zero] at hg
  exact zero_ne_one hg

theorem Af_im (hζ : ∀ j, ‖ζ j‖ = 1) (γ : ℂ) (hγ : γ ^ 2 = (a n ζ).coeff n) (θ : ℝ) :
    (Af n ζ γ θ).im = 0 := by
  have hg := norm_gamma hζ γ hγ
  have hγ0 := G9_gamma_ne_zero hζ γ hγ
  rw [← Complex.conj_eq_iff_im]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Complex.exp ((θ : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp ((((n : ℝ) / 2 * θ : ℝ) : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  have hAf : Af n ζ γ θ = (a n ζ).eval z / (γ * E) := by rw [hz, hE]; rfl
  have hzn : ‖z‖ = 1 := by rw [hz]; exact Complex.norm_exp_ofReal_mul_I θ
  have hEn : ‖E‖ = 1 := by rw [hE]; exact Complex.norm_exp_ofReal_mul_I _
  have hE0 : E ≠ 0 := by rw [hE]; exact Complex.exp_ne_zero _
  have hzE : z ^ n = E ^ 2 := by
    rw [hz, hE, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcγ : (starRingEnd ℂ) γ = γ⁻¹ := (Complex.inv_eq_conj hg).symm
  have hcE : (starRingEnd ℂ) E = E⁻¹ := (Complex.inv_eq_conj hEn).symm
  rw [hAf, map_div₀, map_mul, conj_a_eval hζ z hzn, ← hγ, hzE, hcγ, hcE]
  field_simp

theorem hasDerivAt_Wf (γ : ℂ) (hγ0 : γ ≠ 0) (θ : ℝ) :
    HasDerivAt (Wf n ζ γ)
      (Complex.I * ((n + 1 : ℕ) : ℂ) * Af n ζ γ θ -
        Complex.I * (((((n + 2 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) * Wf n ζ γ θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
  have hz : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := h1.cexp
  have hP : HasDerivAt (fun t : ℝ => (Pint n ζ).eval (Complex.exp ((t : ℂ) * Complex.I)))
      ((a n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
    have := (Polynomial.hasDerivAt (Pint n ζ) (Complex.exp ((θ : ℂ) * Complex.I))).comp θ hz
    rwa [derivative_Pint] at this
  have hN := hP.const_mul (((n + 1 : ℕ) : ℂ))
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = ((n + 2 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have h2 : HasDerivAt (fun t : ℝ => ((ω * t : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) θ := by
    simpa using ((hasDerivAt_id θ).const_mul ω).ofReal_comp.mul_const Complex.I
  have hD := (h2.cexp).const_mul γ
  have hD0 : γ * Complex.exp (((ω * θ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero hγ0 (Complex.exp_ne_zero _)
  have hdiv := hN.div hD hD0
  have hWf : Wf n ζ γ = fun t : ℝ => ((n + 1 : ℕ) : ℂ) *
      (Pint n ζ).eval (Complex.exp ((t : ℂ) * Complex.I)) /
        (γ * Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)) := by
    rw [hω]; rfl
  rw [hWf]
  refine hdiv.congr_deriv ?_
  have hE' : Complex.exp (((ω * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp ((((n : ℝ) / 2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, hω]
    congr 1
    push_cast
    ring
  have hz0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hE0 : Complex.exp ((((n : ℝ) / 2 * θ : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [← hω]
  unfold Af
  simp only []
  rw [hE']
  field_simp

theorem deriv_re_Wf (hζ : ∀ j, ‖ζ j‖ = 1) (γ : ℂ) (hγ : γ ^ 2 = (a n ζ).coeff n) :
    deriv (fun θ : ℝ => (Wf n ζ γ θ).re) =
      fun θ : ℝ => (((n + 2 : ℕ) : ℝ) / 2) * (Wf n ζ γ θ).im := by
  have hγ0 := G9_gamma_ne_zero hζ γ hγ
  funext θ
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_Wf (ζ := ζ) γ hγ0 θ)
  have h' : HasDerivAt (fun t : ℝ => (Wf n ζ γ t).re)
      (Complex.reCLM (Complex.I * ((n + 1 : ℕ) : ℂ) * Af n ζ γ θ -
        Complex.I * (((((n + 2 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) * Wf n ζ γ θ)) θ := h
  rw [h'.deriv, Complex.reCLM_apply]
  have hA := Af_im hζ γ hγ θ
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, hA]
  ring

theorem deriv_deriv_re_Wf (hζ : ∀ j, ‖ζ j‖ = 1) (γ : ℂ) (hγ : γ ^ 2 = (a n ζ).coeff n)
    (θ : ℝ) :
    deriv (deriv (fun θ : ℝ => (Wf n ζ γ θ).re)) θ =
      ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / 2) * (Af n ζ γ θ).re -
        (((n + 2 : ℕ) : ℝ) / 2) ^ 2 * (Wf n ζ γ θ).re := by
  have hγ0 := G9_gamma_ne_zero hζ γ hγ
  rw [deriv_re_Wf hζ γ hγ]
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_Wf (ζ := ζ) γ hγ0 θ)
  have h' : HasDerivAt (fun t : ℝ => (Wf n ζ γ t).im)
      (Complex.imCLM (Complex.I * ((n + 1 : ℕ) : ℂ) * Af n ζ γ θ -
        Complex.I * (((((n + 2 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) * Wf n ζ γ θ)) θ := h
  rw [(h'.const_mul ((((n + 2 : ℕ) : ℝ) / 2))).deriv, Complex.imCLM_apply]
  have hA := Af_im hζ γ hγ θ
  simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, hA]
  ring

theorem c7 (hn : 1 ≤ n) (hζ : ∀ j, ‖ζ j‖ = 1) :
    ∀ γ : ℂ, γ ^ 2 = (a n ζ).coeff n →
      let ω : ℝ := ((n + 2 : ℕ) : ℝ) / 2;
      let p_tilde : ℝ → ℝ := fun θ => ((a n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I)) /
        (γ * Complex.exp ((((n : ℝ) / 2 * θ : ℝ) : ℂ) * Complex.I))).re;
      let u : ℝ → ℝ := fun θ => ((((n + 1 : ℕ) : ℂ) *
        (Pint n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I))) /
          (γ * Complex.exp (((ω * θ : ℝ) : ℂ) * Complex.I))).re;
      ∀ θ : ℝ, deriv (deriv u) θ + ω ^ 2 * u θ = ((n + 1 : ℕ) : ℝ) * ω * p_tilde θ ∧
        u θ ^ 2 + (deriv u θ) ^ 2 / ω ^ 2 =
          (((n + 1 : ℕ) : ℝ) * ‖(Pint n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I))‖) ^ 2 := by
  intro γ hγ ω p_tilde u θ
  have hu : u = fun θ : ℝ => (Wf n ζ γ θ).re := rfl
  have hp : p_tilde θ = (Af n ζ γ θ).re := rfl
  have hω : ω = ((n + 2 : ℕ) : ℝ) / 2 := rfl
  have hω0 : ω ≠ 0 := by rw [hω]; positivity
  have hd := deriv_re_Wf hζ γ hγ
  have hdd := deriv_deriv_re_Wf hζ γ hγ θ
  rw [hu, hp]
  refine ⟨?_, ?_⟩
  · rw [hdd, hω]; ring
  · rw [hd]
    have hg := norm_gamma hζ γ hγ
    have hW : ‖Wf n ζ γ θ‖ = ((n + 1 : ℕ) : ℝ) * ‖(Pint n ζ).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
      unfold Wf
      rw [norm_div, norm_mul, norm_mul, hg, Complex.norm_exp_ofReal_mul_I, Complex.norm_natCast]
      ring
    rw [← hW, ← hω, Complex.sq_norm, Complex.normSq_apply]
    simp only []
    field_simp

/-! ## Group G11: explicit Part B inequalities for n = 2, 3 -/

theorem G11_conj_eq_inv {x : ℂ} (hx : ‖x‖ = 1) : starRingEnd ℂ x = x⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
  simp

theorem G11_ne_zero {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

theorem ineq2 (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (2 : ℝ) ≤ (6 - 3 / 2 * (x⁻¹ + y⁻¹) * (x + y) + x⁻¹ * y⁻¹ * (x ^ 2 + y ^ 2)).re := by
  have hx0 : x ≠ 0 := G11_ne_zero hx
  have hy0 : y ≠ 0 := G11_ne_zero hy
  have key : (6 - 3 / 2 * (x⁻¹ + y⁻¹) * (x + y) + x⁻¹ * y⁻¹ * (x ^ 2 + y ^ 2) : ℂ)
      = 2 + 1 / 2 * ((x - y) * starRingEnd ℂ (x - y)) := by
    rw [map_sub, G11_conj_eq_inv hx, G11_conj_eq_inv hy]
    field_simp
    ring
  rw [key, Complex.mul_conj]
  have h := Complex.normSq_nonneg (x - y)
  have h2 : (2 + 1 / 2 * ((Complex.normSq (x - y) : ℝ) : ℂ) : ℂ).re
      = 2 + 1 / 2 * Complex.normSq (x - y) := by
    norm_num [Complex.add_re, Complex.mul_re]
  rw [h2]
  linarith

theorem ineq3 (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    (3 : ℝ) ≤ (12 - 2 * (x⁻¹ + y⁻¹ + z⁻¹) * (x + y + z) +
      4 / 3 * (x⁻¹ * y⁻¹ + x⁻¹ * z⁻¹ + y⁻¹ * z⁻¹) * (x ^ 2 + y ^ 2 + z ^ 2) -
      x⁻¹ * y⁻¹ * z⁻¹ * (x ^ 3 + y ^ 3 + z ^ 3)).re := by
  have hx0 : x ≠ 0 := G11_ne_zero hx
  have hy0 : y ≠ 0 := G11_ne_zero hy
  have hz0 : z ≠ 0 := G11_ne_zero hz
  have hxc := G11_conj_eq_inv hx
  have hyc := G11_conj_eq_inv hy
  have hzc := G11_conj_eq_inv hz
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = 12 - 2 * (x⁻¹ + y⁻¹ + z⁻¹) * (x + y + z) +
      4 / 3 * (x⁻¹ * y⁻¹ + x⁻¹ * z⁻¹ + y⁻¹ * z⁻¹) * (x ^ 2 + y ^ 2 + z ^ 2) -
      x⁻¹ * y⁻¹ * z⁻¹ * (x ^ 3 + y ^ 3 + z ^ 3) := ⟨_, rfl⟩
  rw [← hE]
  obtain ⟨w1, hw1⟩ : ∃ w : ℂ, w = 4 * x ^ 2 + 2 * (y * z) - 3 * (x * z) - 3 * (x * y) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : ℂ, w = 4 * y ^ 2 - 3 * (y * z) + 2 * (x * z) - 3 * (x * y) := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : ℂ, w = 4 * z ^ 2 - 3 * (y * z) - 3 * (x * z) + 2 * (x * y) := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w : ℂ, w = 2 * (y * z) - x * z - x * y := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ w : ℂ, w = x * z - x * y := ⟨_, rfl⟩
  have key : 48 * (E + starRingEnd ℂ E - 6) =
      2 * (w1 * starRingEnd ℂ w1 + w2 * starRingEnd ℂ w2 + w3 * starRingEnd ℂ w3) +
      5 * (w4 * starRingEnd ℂ w4) + 15 * (w5 * starRingEnd ℂ w5) := by
    rw [hE, hw1, hw2, hw3, hw4, hw5]
    simp only [map_sub, map_add, map_mul, map_pow, map_div₀, map_ofNat, map_inv₀, hxc, hyc, hzc,
      inv_inv]
    field_simp
    ring
  rw [Complex.add_conj] at key
  simp only [Complex.mul_conj] at key
  have key' : 48 * (2 * E.re - 6) =
      2 * (Complex.normSq w1 + Complex.normSq w2 + Complex.normSq w3) +
      5 * Complex.normSq w4 + 15 * Complex.normSq w5 := by
    exact_mod_cast key
  nlinarith [Complex.normSq_nonneg w1, Complex.normSq_nonneg w2, Complex.normSq_nonneg w3,
    Complex.normSq_nonneg w4, Complex.normSq_nonneg w5]

end DSCB
