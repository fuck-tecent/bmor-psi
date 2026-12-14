import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

private lemma kernel_part1 (b c d e : ℝ)
    (h : ∀ x : ℝ, 0 ≤ 1 + 2 * (b * Real.cos x + c * Real.cos (2 * x) +
      d * Real.cos (3 * x) + e * Real.cos (4 * x))) :
    b ≤ Real.sqrt 3 / 2 := by
  have h1 := h (Real.pi / 2)
  have h2 := h (5 * Real.pi / 6)
  have hc1 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hc2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]
    exact Real.cos_pi
  have hc3 : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hc4 : Real.cos (4 * (Real.pi / 2)) = 1 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring]
    exact Real.cos_two_pi
  have hd1 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
  have hd2 : Real.cos (2 * (5 * Real.pi / 6)) = 1 / 2 := by
    rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have hd3 : Real.cos (3 * (5 * Real.pi / 6)) = 0 := by
    rw [show 3 * (5 * Real.pi / 6) = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_div_two]
  have hd4 : Real.cos (4 * (5 * Real.pi / 6)) = -(1 / 2) := by
    rw [show 4 * (5 * Real.pi / 6) = Real.pi / 3 + Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_three]
  rw [hc1, hc2, hc3, hc4] at h1
  rw [hd1, hd2, hd3, hd4] at h2
  have hcomb : 0 ≤ 3 - 2 * Real.sqrt 3 * b := by linarith
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

private lemma exp_I_nat_re (k : ℕ) (x : ℝ) :
    (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re = Real.cos ((k : ℝ) * x) := by
  have h : Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_nat_im (k : ℕ) (x : ℝ) :
    (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).im = Real.sin ((k : ℝ) * x) := by
  have h : Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

private lemma kernel_part2 (x : ℝ) :
    let a := Real.sqrt 3 / 2
    let u : Fin 5 → ℝ := ![1/2, a, 1, a, 1/2]
    1 + 2 * (a * Real.cos x + (7/12) * Real.cos (2*x) + (Real.sqrt 3/6) * Real.cos (3*x) +
      (1/12) * Real.cos (4*x)) =
    (1/3 : ℝ) * ‖Finset.univ.sum (fun k : Fin 5 =>
      (u k : ℂ) * Complex.exp (Complex.I * (k.val : ℂ) * (x : ℂ)))‖^2 ∧
    0 ≤ 1 + 2 * (a * Real.cos x + (7/12) * Real.cos (2*x) + (Real.sqrt 3/6) * Real.cos (3*x) +
      (1/12) * Real.cos (4*x)) := by
  intro a u
  set S : ℂ := Finset.univ.sum (fun k : Fin 5 =>
    (u k : ℂ) * Complex.exp (Complex.I * (k.val : ℂ) * (x : ℂ)))
  have hnorm : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hSre : S.re = 1/2 + a * Real.cos x + Real.cos (2 * x) +
      a * Real.cos (3 * x) + (1/2) * Real.cos (4 * x) := by
    dsimp only [S]
    rw [Fin.sum_univ_five]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, exp_I_nat_re, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
  have hSim : S.im = a * Real.sin x + Real.sin (2 * x) +
      a * Real.sin (3 * x) + (1/2) * Real.sin (4 * x) := by
    dsimp only [S]
    rw [Fin.sum_univ_five]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, exp_I_nat_im, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
  have hc2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have hs2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
  have hc3 : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := Real.cos_three_mul x
  have hs3 : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := Real.sin_three_mul x
  have hc4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul]
  have hs4 : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.sin_two_mul]
  have hss : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hSre_f : S.re = 2 * Real.cos x * (2 * Real.cos x ^ 2 - 1) * (Real.cos x + a) := by
    rw [hSre, hc4, hc2, hc3]; ring
  have hSim_f : S.im = Real.sin x * (4 * Real.cos x ^ 2 * (Real.cos x + a)) := by
    rw [hSim, hs4, hs2, hc2, hs3]
    have hcube : Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 := by ring
    rw [hcube, hss]
    ring
  have hSsq : ‖S‖ ^ 2 = 4 * Real.cos x ^ 2 * (Real.cos x + a) ^ 2 := by
    rw [hnorm, hSre_f, hSim_f]
    have : (Real.sin x * (4 * Real.cos x ^ 2 * (Real.cos x + a))) ^ 2 =
        Real.sin x ^ 2 * (4 * Real.cos x ^ 2 * (Real.cos x + a)) ^ 2 := by ring
    rw [this, hss]
    ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have heq : 1 + 2 * (a * Real.cos x + (7/12) * Real.cos (2*x) + (Real.sqrt 3/6) * Real.cos (3*x) +
      (1/12) * Real.cos (4*x)) = (1/3 : ℝ) * ‖S‖ ^ 2 := by
    rw [hSsq, hc4, hc2, hc3]
    dsimp only [a]
    linear_combination -(1 / 3) * Real.cos x ^ 2 * hsq3
  exact ⟨heq, by rw [heq]; positivity⟩

private lemma kernel_part4 (v : ℕ → ℝ) (hv : Summable (fun j => |v j|)) (hv0 : v 0 ≤ 1)
    (hpos : ∀ x : ℝ, 0 ≤ v 0 + 2 * tsum (fun j : ℕ => v (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x))) :
    let a := Real.sqrt 3 / 2
    let f := fun (x : ℝ) (j : ℕ) => v (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)
    (∀ x, Summable (f x)) ∧ Summable (fun j => |v (j + 5)|) ∧
    v 1 ≤ a * (1 + 2 * tsum (fun j => |v (j + 5)|)) := by
  intro a f
  have hv1 : Summable (fun j : ℕ => |v (j + 1)|) := (summable_nat_add_iff 1).mpr hv
  have hv5 : Summable (fun j : ℕ => |v (j + 5)|) := (summable_nat_add_iff 5).mpr hv
  have hf_sum : ∀ x : ℝ, Summable (f x) := by
    intro x
    apply Summable.of_norm_bounded hv1
    intro j
    rw [Real.norm_eq_abs, abs_mul]
    calc |v (j + 1)| * |Real.cos (((j + 1 : ℕ) : ℝ) * x)|
        ≤ |v (j + 1)| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |v (j + 1)| := mul_one _
  refine ⟨hf_sum, hv5, ?_⟩
  set tail := tsum (fun j : ℕ => |v (j + 5)|)
  have htail_nn : 0 ≤ tail := tsum_nonneg (fun j => abs_nonneg _)
  set M : ℝ := 1 + 2 * tail
  have hM_pos : 0 < M := by linarith
  have hT_nn : ∀ x : ℝ, 0 ≤ 1 + 2 * ((v 1 / M) * Real.cos x + (v 2 / M) * Real.cos (2 * x) +
      (v 3 / M) * Real.cos (3 * x) + (v 4 / M) * Real.cos (4 * x)) := by
    intro x
    have hx := hpos x
    have hsplit : tsum (f x) = (Finset.range 4).sum (f x) + tsum (fun j : ℕ => f x (j + 4)) := by
      exact (Summable.sum_add_tsum_nat_add 4 (hf_sum x)).symm
    have htail_le : tsum (fun j : ℕ => f x (j + 4)) ≤ tail := by
      have hsf4 : Summable (fun j : ℕ => f x (j + 4)) := (summable_nat_add_iff 4).mpr (hf_sum x)
      apply hsf4.tsum_le_tsum _ hv5
      intro j
      have harg : j + 4 + 1 = j + 5 := by omega
      dsimp only [f]
      rw [harg]
      calc v (j + 5) * Real.cos (((j + 5 : ℕ) : ℝ) * x)
          ≤ |v (j + 5) * Real.cos (((j + 5 : ℕ) : ℝ) * x)| := le_abs_self _
        _ = |v (j + 5)| * |Real.cos (((j + 5 : ℕ) : ℝ) * x)| := abs_mul _ _
        _ ≤ |v (j + 5)| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |v (j + 5)| := mul_one _
    have hsum4 : (Finset.range 4).sum (f x) =
        v 1 * Real.cos x + v 2 * Real.cos (2 * x) +
        v 3 * Real.cos (3 * x) + v 4 * Real.cos (4 * x) := by
      simp [Finset.sum_range_succ, f]
      ring
    have hmul_nn : 0 ≤ M + 2 * (v 1 * Real.cos x + v 2 * Real.cos (2 * x) +
        v 3 * Real.cos (3 * x) + v 4 * Real.cos (4 * x)) := by
      rw [hsplit, hsum4] at hx
      dsimp only [M]
      linarith
    have hdiv : 0 ≤ (M + 2 * (v 1 * Real.cos x + v 2 * Real.cos (2 * x) +
        v 3 * Real.cos (3 * x) + v 4 * Real.cos (4 * x))) / M := div_nonneg hmul_nn hM_pos.le
    have hEq : (M + 2 * (v 1 * Real.cos x + v 2 * Real.cos (2 * x) +
        v 3 * Real.cos (3 * x) + v 4 * Real.cos (4 * x))) / M =
        1 + 2 * ((v 1 / M) * Real.cos x + (v 2 / M) * Real.cos (2 * x) +
        (v 3 / M) * Real.cos (3 * x) + (v 4 / M) * Real.cos (4 * x)) := by
      field_simp [hM_pos.ne']
    rwa [← hEq]
  have hbound : v 1 / M ≤ a := kernel_part1 (v 1 / M) (v 2 / M) (v 3 / M) (v 4 / M) hT_nn
  exact (div_le_iff₀ hM_pos).mp hbound

private lemma kernel_part5 (B : ℝ) (hB : 0 < B) :
    let A := 1 / (4 * Real.sqrt 3)
    let s₀ := (B / A) ^ ((3 : ℝ) / 10)
    let w₀ := A ^ ((2 : ℝ) / 5) * B ^ ((3 : ℝ) / 5)
    (∀ (I : Type) [Fintype I] (w s : I → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, 0 < s i) →
      (Finset.univ.sum fun i => w i / (s i) ^ 2) ≤ A →
      (Finset.univ.sum fun i => w i * (s i) ^ ((4 : ℝ) / 3)) ≤ B →
      Finset.univ.sum w ≤ w₀) ∧
    0 < s₀ ∧ 0 < w₀ ∧ w₀ / s₀ ^ 2 = A ∧ w₀ * s₀ ^ ((4 : ℝ) / 3) = B := by
  intro A s₀ w₀
  have hA : 0 < A := by
    dsimp only [A]
    positivity
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hw₀ : 0 < w₀ := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hsum_bd : ∀ (I : Type) [Fintype I] (w s : I → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, 0 < s i) →
      (Finset.univ.sum fun i => w i / (s i) ^ 2) ≤ A →
      (Finset.univ.sum fun i => w i * (s i) ^ ((4 : ℝ) / 3)) ≤ B →
      Finset.univ.sum w ≤ w₀ := by
    intro I _ w s hw hs hsumA hsumB
    have hpt : ∀ i : I, w i / w₀ ≤
        ((2 : ℝ) / 5) * ((w i / (s i) ^ 2) / A) +
        ((3 : ℝ) / 5) * ((w i * (s i) ^ ((4 : ℝ) / 3)) / B) := by
      intro i
      have hwi := hw i
      have hsi := hs i
      have hx_nn : 0 ≤ (w i / (s i) ^ 2) / A := by positivity
      have hy_nn : 0 ≤ (w i * (s i) ^ ((4 : ℝ) / 3)) / B := by positivity
      have ham := Real.geom_mean_le_arith_mean2_weighted
        (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (0 : ℝ) ≤ 3 / 5)
        hx_nn hy_nn (by norm_num : (2 : ℝ) / 5 + 3 / 5 = 1)
      have hgeom : ((w i / (s i) ^ 2) / A) ^ ((2 : ℝ) / 5) *
          ((w i * (s i) ^ ((4 : ℝ) / 3)) / B) ^ ((3 : ℝ) / 5) = w i / w₀ := by
        have hs1 : (s i) ^ (2 : ℕ) = (s i) ^ (2 : ℝ) := (Real.rpow_natCast (s i) 2).symm
        rw [Real.div_rpow (by positivity) hA.le, Real.div_rpow (by positivity) hB.le,
          Real.div_rpow hwi (by positivity), Real.mul_rpow hwi (by positivity), hs1,
          ← Real.rpow_mul hsi.le, ← Real.rpow_mul hsi.le]
        have he1 : (2 : ℝ) * ((2 : ℝ) / 5) = (4 : ℝ) / 5 := by norm_num
        have he2 : ((4 : ℝ) / 3) * ((3 : ℝ) / 5) = (4 : ℝ) / 5 := by norm_num
        rw [he1, he2]
        have hspos : (s i) ^ ((4 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hsi _).ne'
        have hApos : A ^ ((2 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
        have hBpos : B ^ ((3 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
        have hwmul : w i ^ ((2 : ℝ) / 5) * w i ^ ((3 : ℝ) / 5) = w i := by
          rcases eq_or_lt_of_le hwi with h0 | hpos
          · rw [← h0, Real.zero_rpow (by norm_num), zero_mul]
          · rw [← Real.rpow_add hpos]
            norm_num
        dsimp only [w₀]
        field_simp [hspos, hApos, hBpos]
        exact hwmul
      rwa [hgeom] at ham
    have hsum_le : (Finset.univ.sum fun i => w i / w₀) ≤
        Finset.univ.sum (fun i =>
          ((2 : ℝ) / 5) * ((w i / (s i) ^ 2) / A) +
          ((3 : ℝ) / 5) * ((w i * (s i) ^ ((4 : ℝ) / 3)) / B)) :=
      Finset.sum_le_sum (fun i _ => hpt i)
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div] at hsum_le
    have h1 : (Finset.univ.sum fun i => w i / (s i) ^ 2) / A ≤ 1 :=
      (div_le_one hA).mpr hsumA
    have h2 : (Finset.univ.sum fun i => w i * (s i) ^ ((4 : ℝ) / 3)) / B ≤ 1 :=
      (div_le_one hB).mpr hsumB
    have hdiv1 : Finset.univ.sum w / w₀ ≤ 1 := by linarith
    exact (div_le_one hw₀).mp hdiv1
  have hsat1 : w₀ / s₀ ^ 2 = A := by
    dsimp only [w₀, s₀]
    rw [← Real.rpow_natCast ((B / A) ^ ((3 : ℝ) / 10)) 2, ← Real.rpow_mul (div_pos hB hA).le]
    have h35 : ((3 : ℝ) / 10) * (2 : ℕ) = (3 : ℝ) / 5 := by norm_num
    rw [h35, Real.div_rpow hB.le hA.le]
    have hBne : B ^ ((3 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hAne : A ^ ((3 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    field_simp [hBne, hAne]
    rw [← Real.rpow_add hA]
    norm_num
  have hsat2 : w₀ * s₀ ^ ((4 : ℝ) / 3) = B := by
    dsimp only [w₀, s₀]
    rw [← Real.rpow_mul (div_pos hB hA).le]
    have h25 : ((3 : ℝ) / 10) * ((4 : ℝ) / 3) = (2 : ℝ) / 5 := by norm_num
    rw [h25, Real.div_rpow hB.le hA.le]
    have hAne : A ^ ((2 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    field_simp [hAne]
    rw [← Real.rpow_add hB]
    norm_num
  exact ⟨hsum_bd, hs₀, hw₀, hsat1, hsat2⟩

theorem Conjectures.Erdos.EllipticArtinKernelOptimumAStar : (let a := Real.sqrt 3 / 2
let A := 1 / (4 * Real.sqrt 3)
let T := fun b c d e x : ℝ =>
  1 + 2 * (b*Real.cos x + c*Real.cos (2*x) + d*Real.cos (3*x) + e*Real.cos (4*x))
let u : Fin 5 → ℝ := ![1/2, a, 1, a, 1/2]
let K := T a (7/12) (Real.sqrt 3/6) (1/12)
(∀ b c d e : ℝ, (∀ x, 0 ≤ T b c d e x) → b ≤ a) ∧
(∀ x : ℝ, K x = (1/3 : ℝ) * ‖Finset.univ.sum (fun k : Fin 5 =>
  (u k : ℂ) * Complex.exp (Complex.I * (k.val : ℂ) * (x : ℂ)))‖^2 ∧ 0 ≤ K x) ∧
1 / (8*a) = A ∧
(∀ v : ℕ → ℝ, Summable (fun j => |v j|) → v 0 ≤ 1 →
  let f := fun (x : ℝ) (j : ℕ) => v (j+1) * Real.cos (((j+1 : ℕ) : ℝ) * x)
  (∀ x, 0 ≤ v 0 + 2 * tsum (f x)) →
  (∀ x, Summable (f x)) ∧ Summable (fun j => |v (j+5)|) ∧
  v 1 ≤ a * (1 + 2 * tsum (fun j => |v (j+5)|))) ∧
(∀ B : ℝ, 0 < B →
  let s₀ := (B/A)^((3 : ℝ)/10)
  let w₀ := A^((2 : ℝ)/5) * B^((3 : ℝ)/5)
  (∀ (I : Type) [Fintype I] (w s : I → ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, 0 < s i) →
    (Finset.univ.sum fun i => w i / (s i)^2) ≤ A →
    (Finset.univ.sum fun i => w i * (s i)^((4 : ℝ)/3)) ≤ B →
    Finset.univ.sum w ≤ w₀) ∧
  0 < s₀ ∧ 0 < w₀ ∧ w₀ / s₀^2 = A ∧ w₀ * s₀^((4 : ℝ)/3) = B)) := by
  refine ⟨kernel_part1, kernel_part2, ?_, kernel_part4, kernel_part5⟩
  congr 1
  ring
