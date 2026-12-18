import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset Matrix
namespace FTriangleTwin.Spectral

theorem weighted_even {n : Type*} [Fintype n] (w x : n → ℝ) (r : ℕ)
    (hr : 1 ≤ r) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) :
    (∑ i, w i * x i)^(2*r) ≤ ∑ i, w i*x i^(2*r) := by
  have hc : ConvexOn ℝ Set.univ (fun z : ℝ => z^(2*r)) :=
    (even_two_mul r).convexOn_pow
  have h := hc.map_add_sum_le (t := univ) (w := w) (p := x)
    (v := 1-∑ i, w i) (q := 0) (fun i _ => hw i)
    (by ring) (fun _ _ => Set.mem_univ _) (by linarith) (Set.mem_univ _)
  simpa [smul_eq_mul, show 2*r ≠ 0 by omega] using h

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diag_le_one (P : Matrix n n ℝ) (ht : Pᵀ = P) (hp : P*P=P) (i : n) :
    P i i ≤ 1 := by
  have he : ∑ j, (P i j)^2 = P i i := by
    have h := congrArg (fun M : Matrix n n ℝ => M i i) hp
    rw [Matrix.mul_apply] at h
    convert h using 1
    apply sum_congr rfl
    intro j _
    have hij := congrArg (fun M : Matrix n n ℝ => M j i) ht
    simp only [Matrix.transpose_apply] at hij
    rw [← hij, pow_two]
  have hsq : (P i i)^2 ≤ ∑ j, (P i j)^2 :=
    single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
  rw [he] at hsq
  nlinarith

theorem diag_sandwich (Q : Matrix n n ℝ) (d : n → ℝ) (i : n) :
    (Q * diagonal d * Qᵀ) i i = ∑ j, (Q i j)^2*d j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply sum_congr rfl
  intro j _
  ring

theorem trace_power (A : Matrix n n ℝ) (hA : A.IsHermitian) (k : ℕ) :
    trace (A^k) = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow]
  simp [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.diagonal_pow]

theorem compression (P B : Matrix n n ℝ) (r : ℕ) (hr : 1 ≤ r)
    (ht : Pᵀ=P) (hp : P*P=P) (hb : Bᵀ=B) :
    trace ((P*B*P)^(2*r)) ≤ trace (P*(B^(2*r))*P) := by
  have hB : B.IsHermitian := by simpa [Matrix.IsHermitian] using hb
  have hA : (P*B*P).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.transpose_mul, ht, hb, mul_assoc]
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  let V : Matrix n n ℝ := hB.eigenvectorUnitary
  have hu : U*Uᵀ=1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hu' : Uᵀ*U=1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hv : V*Vᵀ=1 := by
    simpa only [V, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hbd : B = V*diagonal hB.eigenvalues*Vᵀ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  have had : Uᵀ*(P*B*P)*U = diagonal hA.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  let Q := Uᵀ*P*V
  let S := Uᵀ*P*U
  have hqq : Q*Qᵀ=S := by
    dsimp [Q, S]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ht, mul_assoc,
      ← mul_assoc V Vᵀ, hv, one_mul, ← mul_assoc P P, hp]
  have hst : Sᵀ=S := by simp [S, Matrix.transpose_mul, ht, mul_assoc]
  have hss : S*S=S := by
    dsimp [S]
    simp only [mul_assoc, ← mul_assoc U Uᵀ, hu, one_mul, ← mul_assoc P P, hp]
  have hqd : Q*diagonal hB.eigenvalues*Qᵀ = diagonal hA.eigenvalues := by
    rw [← had]
    conv_rhs => rw [hbd]
    simp [Q, Matrix.transpose_mul, ht, mul_assoc]
  have hrows (i : n) : ∑ j, (Q i j)^2 ≤ 1 := by
    have he : ∑ j, (Q i j)^2 = S i i := by
      rw [← hqq, Matrix.mul_apply]
      simp [pow_two]
    rw [he]
    exact diag_le_one S hst hss i
  have ha (i : n) : hA.eigenvalues i = ∑ j, (Q i j)^2*hB.eigenvalues j := by
    rw [← diag_sandwich, hqd, Matrix.diagonal_apply_eq]
  have hbound : ∑ i, hA.eigenvalues i^(2*r) ≤
      ∑ i, ∑ j, (Q i j)^2*hB.eigenvalues j^(2*r) := by
    apply sum_le_sum
    intro i _
    rw [ha]
    exact weighted_even _ _ r hr (fun j => sq_nonneg _) (hrows i)
  have hbp : B^(2*r) = V*diagonal (fun i => hB.eigenvalues i^(2*r))*Vᵀ := by
    conv_lhs => rw [hB.spectral_theorem, ← map_pow]
    simp [V, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow, Matrix.star_eq_conjTranspose,
      Pi.pow_def]
  have heq : trace (P*(B^(2*r))*P) =
      ∑ i, ∑ j, (Q i j)^2*hB.eigenvalues j^(2*r) := by
    have hc : Uᵀ*(P*(B^(2*r))*P)*U =
        Q*diagonal (fun i => hB.eigenvalues i^(2*r))*Qᵀ := by
      rw [hbp]
      simp [Q, Matrix.transpose_mul, ht, mul_assoc]
    have htr : trace (Uᵀ*(P*(B^(2*r))*P)*U) = trace (P*(B^(2*r))*P) := by
      rw [Matrix.trace_mul_cycle, hu, one_mul]
    rw [← htr, hc, Matrix.trace]
    apply sum_congr rfl
    intro i _
    exact diag_sandwich _ _ _
  rw [trace_power _ hA, heq]
  exact hbound

end FTriangleTwin.Spectral


open Finset
namespace FTriangleTwin.Trunc
variable {a b : Type*} [Fintype a] [Fintype b]

noncomputable def form (M : a → b → ℂ) (x : a → ℂ) (y : b → ℂ) : ℂ :=
  ∑ i, ∑ j, star (x i)*M i j*y j

theorem form_bound (M : a → b → ℂ) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (x : a → ℂ) (y : b → ℂ) :
    ‖form M x y‖ ≤ (∑ i, ‖x i‖)*(∑ j, ‖y j‖) := by
  unfold form
  calc
    _ ≤ ∑ i, ∑ j, ‖star (x i)*M i j*y j‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖x i‖*‖y j‖ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      simp only [norm_mul, norm_star]
      nlinarith [norm_nonneg (x i), norm_nonneg (y j), hM i j,
        mul_nonneg (norm_nonneg (x i)) (sub_nonneg.mpr (hM i j)),
        mul_nonneg (mul_nonneg (norm_nonneg (x i)) (sub_nonneg.mpr (hM i j)))
          (norm_nonneg (y j))]
    _ = _ := by rw [sum_mul]; simp only [mul_sum]

theorem l1_bound (x : a → ℂ) (hx : ∑ i, ‖x i‖^2 = (Fintype.card a : ℝ)) :
    ∑ i, ‖x i‖ ≤ (Fintype.card a : ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset a) (fun i => ‖x i‖) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hx] at h
  have hn : (0:ℝ) ≤ Fintype.card a := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ i, ‖x i‖ := sum_nonneg fun i _ => norm_nonneg _
  nlinarith

noncomputable def small (T : ℝ) (x : a → ℂ) : a → ℂ :=
  fun i => if ‖x i‖ ≤ T then x i else 0

theorem small_norm (T : ℝ) (hT : 0 < T) (x : a → ℂ) (i : a) :
    ‖small T x i‖ ≤ T := by
  unfold small
  split_ifs with h
  · exact h
  · simpa using hT.le

theorem small_l1 (T : ℝ) (x : a → ℂ) : ∑ i, ‖small T x i‖ ≤ ∑ i, ‖x i‖ := by
  apply sum_le_sum
  intro i _
  unfold small
  split_ifs <;> simp

theorem tail_l1 (T : ℝ) (hT : 0 < T) (x : a → ℂ)
    (hx : ∑ i, ‖x i‖^2 = (Fintype.card a : ℝ)) :
    ∑ i, ‖x i-small T x i‖ ≤ (Fintype.card a : ℝ)/T := by
  apply (le_div_iff₀ hT).2
  rw [sum_mul, ← hx]
  apply sum_le_sum
  intro i _
  unfold small
  split_ifs with h
  · simp
  · simp only [sub_zero]
    have hi : T ≤ ‖x i‖ := le_of_lt (lt_of_not_ge h)
    nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg (x i))]

theorem form_split (M : a → b → ℂ) (x sx : a → ℂ) (y sy : b → ℂ) :
    form M x y = form M sx sy + form M (fun i => x i-sx i) y +
      form M sx (fun j => y j-sy j) := by
  unfold form
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [star_sub]
  ring

theorem form_scale (M : a → b → ℂ) (x : a → ℂ) (y : b → ℂ) (T : ℝ) :
    form M (fun i => (T:ℂ)*x i) (fun j => (T:ℂ)*y j) = (T:ℂ)^2*form M x y := by
  unfold form
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem trunc_bound (M : a → b → ℂ) (η T : ℝ) (hT : 0 < T)
    (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hcut : ∀ (α : a → ℂ) (β : b → ℂ),
      (∀ i, ‖α i‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      ‖form M α β‖ ≤ η*((Fintype.card a : ℝ)*(Fintype.card b : ℝ)))
    (x : a → ℂ) (y : b → ℂ)
    (hx : ∑ i, ‖x i‖^2 = (Fintype.card a : ℝ))
    (hy : ∑ j, ‖y j‖^2 = (Fintype.card b : ℝ)) :
    ‖form M x y‖ ≤ (η*T^2+2/T)*((Fintype.card a : ℝ)*(Fintype.card b : ℝ)) := by
  let sx := small T x
  let sy := small T y
  let α : a → ℂ := fun i => sx i/(T:ℂ)
  let β : b → ℂ := fun j => sy j/(T:ℂ)
  have hnT : (T:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hT
  have halpha : ∀ i, ‖α i‖ ≤ 1 := by
    intro i
    dsimp [α, sx]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact (div_le_one hT).2 (small_norm T hT x i)
  have hbeta : ∀ j, ‖β j‖ ≤ 1 := by
    intro j
    dsimp [β, sy]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact (div_le_one hT).2 (small_norm T hT y j)
  have hsmall : ‖form M sx sy‖ ≤
      T^2*(η*((Fintype.card a : ℝ)*(Fintype.card b : ℝ))) := by
    have hs := form_scale M α β T
    have hex : (fun i => (T:ℂ)*α i) = sx := by
      funext i; dsimp [α]; field_simp
    have hey : (fun j => (T:ℂ)*β j) = sy := by
      funext j; dsimp [β]; field_simp
    rw [hex, hey] at hs
    rw [hs, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hcut α β halpha hbeta) (sq_nonneg T)
  have ht1 : ‖form M (fun i => x i-sx i) y‖ ≤
      ((Fintype.card a : ℝ)/T)*(Fintype.card b : ℝ) :=
    (form_bound M hM _ _).trans (mul_le_mul (tail_l1 T hT x hx) (l1_bound y hy)
      (sum_nonneg fun j _ => norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hT.le))
  have ht2 : ‖form M sx (fun j => y j-sy j)‖ ≤
      (Fintype.card a : ℝ)*((Fintype.card b : ℝ)/T) :=
    (form_bound M hM _ _).trans (mul_le_mul ((small_l1 T x).trans (l1_bound x hx))
      (tail_l1 T hT y hy) (sum_nonneg fun j _ => norm_nonneg _) (Nat.cast_nonneg _))
  rw [form_split M x sx y sy]
  calc
    _ ≤ ‖form M sx sy‖ + ‖form M (fun i => x i-sx i) y‖ +
        ‖form M sx (fun j => y j-sy j)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ T^2*(η*((Fintype.card a : ℝ)*(Fintype.card b : ℝ))) +
        ((Fintype.card a : ℝ)/T)*(Fintype.card b : ℝ) +
        (Fintype.card a : ℝ)*((Fintype.card b : ℝ)/T) :=
      by exact add_le_add (add_le_add hsmall ht1) ht2
    _ = _ := by ring

theorem final_bound (M : a → b → ℂ) (η : ℝ) (hη : 0 < η)
    (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hcut : ∀ (α : a → ℂ) (β : b → ℂ),
      (∀ i, ‖α i‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      ‖form M α β‖ ≤ η*((Fintype.card a : ℝ)*(Fintype.card b : ℝ)))
    (x : a → ℂ) (y : b → ℂ)
    (hx : ∑ i, ‖x i‖^2 = (Fintype.card a : ℝ))
    (hy : ∑ j, ‖y j‖^2 = (Fintype.card b : ℝ)) :
    ‖form M x y‖ ≤ 3*η^((1:ℝ)/3)*((Fintype.card a : ℝ)*(Fintype.card b : ℝ)) := by
  let t := η^((1:ℝ)/3)
  have ht : 0 < t := Real.rpow_pos_of_pos hη _
  have hc : t^3=η := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]
    norm_num
  have heq : η*(1/t)^2+2/(1/t) = 3*t := by
    rw [← hc]
    field_simp
    <;> ring
  have h := trunc_bound M η (1/t) (by positivity) hM hcut x y hx hy
  rwa [heq] at h

end FTriangleTwin.Trunc

theorem Conjectures.TwinPrimes.FqoddSpectralJensenAndL2Trunc : (by
  classical
  exact (
  (∀ (N R₀ : ℕ) (P B : Matrix (Fin N) (Fin N) ℝ),
    1 ≤ R₀ → P.transpose = P → P * P = P → B.transpose = B →
    Matrix.trace ((P * B * P) ^ (2 * R₀)) ≤ Matrix.trace (P * (B ^ (2 * R₀)) * P)) ∧
  (∀ (aN bN : ℕ) (M : Matrix (Fin aN) (Fin bN) ℂ) (η : ℝ),
    0 < η → η ≤ 1 →
    (∀ i : Fin aN, ∀ j : Fin bN, ‖M i j‖ ≤ 1) →
    (∀ (α : Fin aN → ℂ) (β : Fin bN → ℂ),
      (∀ i, ‖α i‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      ‖∑ i : Fin aN, ∑ j : Fin bN, star (α i) * M i j * β j‖ ≤ η * ((aN : ℝ) * (bN : ℝ))) →
    ∀ (x : Fin aN → ℂ) (y : Fin bN → ℂ),
      ∑ i : Fin aN, ‖x i‖ ^ 2 = (aN : ℝ) →
      ∑ j : Fin bN, ‖y j‖ ^ 2 = (bN : ℝ) →
      ‖∑ i : Fin aN, ∑ j : Fin bN, star (x i) * M i j * y j‖ ≤
        3 * η ^ ((1 : ℝ) / 3) * ((aN : ℝ) * (bN : ℝ)))
)) := by
  constructor
  · intro N R P B hR hP hPP hB
    exact FTriangleTwin.Spectral.compression P B R hR hP hPP hB
  · intro aN bN M η hη _hη1 hM hcut x y hx hy
    simpa [FTriangleTwin.Trunc.form] using
      FTriangleTwin.Trunc.final_bound M η hη hM
        (by simpa [FTriangleTwin.Trunc.form] using hcut) x y
        (by simpa using hx) (by simpa using hy)
