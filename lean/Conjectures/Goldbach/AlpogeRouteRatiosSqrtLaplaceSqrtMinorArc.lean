import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceExpMinorArc
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel

/-!
# Minor arcs for square-root Laplace weights

We use the half-power integral of stardustlc666 (c601655d8) and
fboostr's exponential minor-arc bound (47edad564). A Chebyshev
estimate controls the difference of the two Laplace series near zero.
A second copy of the half-power kernel, at scale √Q, majorizes the
difference over the entire integration domain.
-/

open MeasureTheory Set

namespace SqrtMinorLaplace

open ArithmeticFunction

private theorem mass_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => vonMangoldt n * Real.exp (-(n:ℝ)/X)) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 (show 0 < 1/X by positivity)
  refine hs.of_nonneg_of_le
    (fun _ => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le) ?_
  intro n
  rw [pow_one, show -(1/X)*(n:ℝ) = -(n:ℝ)/X by ring]
  exact mul_le_mul_of_nonneg_right
    (vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))) (Real.exp_pos _).le

private theorem mass_bound {X : ℝ} (hX : 1 ≤ X) :
    ∑' n : ℕ, vonMangoldt n * Real.exp (-(n:ℝ)/X) ≤ 16*X := by
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let r := Real.exp (-(1/X))
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  have hp (n : ℕ) : Real.exp (-(n:ℝ)/X) = r^n := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hψ (n : ℕ) : ∑ i ∈ Finset.range (n+1), vonMangoldt i ≤ 8*((n+1:ℕ):ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
      show Finset.Icc 0 n = Finset.range (n+1) by ext; simp] at h
    have hh := Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, vonMangoldt i*r^i) +
        (8*(n:ℝ) - ∑ i ∈ Finset.range n, vonMangoldt i)*r^n ≤
      ∑ i ∈ Finset.range n, 8*r^i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : r^(n+1) ≤ r^n := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr1.le
      have hb := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr (hψ n))
      simp only [Finset.sum_range_succ, Nat.cast_succ] at hb ⊢
      linarith only [ih, hb]
  have inv : (1-r)⁻¹ ≤ 2*X := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr1)]
    have h := Real.add_one_le_exp (1/X)
    have hrx : r * Real.exp (1/X) = 1 := by
      dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h' := mul_le_mul_of_nonneg_left h hr.le
    rw [hrx] at h'
    have h'' := mul_le_mul_of_nonneg_right h' hx.le
    field_simp at h''
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hX)]
  refine (mass_summable hx).tsum_le_of_sum_range_le fun n => ?_
  simp_rw [hp]
  have hdef : 0 ≤ 8*(n:ℝ) - ∑ i ∈ Finset.range n, vonMangoldt i := by
    cases n with
    | zero => simp
    | succ n => exact sub_nonneg.mpr (hψ n)
  calc
    _ ≤ _ := (le_add_of_nonneg_right (mul_nonneg hdef (pow_nonneg hr.le n))).trans (hsum n)
    _ = 8 * ∑ i ∈ Finset.range n, r^i := (Finset.mul_sum ..).symm
    _ ≤ 8 * ∑' i : ℕ, r^i := by
      gcongr
      exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr.le i)
        (summable_geometric_of_lt_one hr.le hr1)
    _ ≤ 16*X := by rw [tsum_geometric_of_lt_one hr.le hr1]; linarith

private noncomputable def K (u v : ℝ) := (1 - Real.exp (-u*v))*v^(-3/2 : ℝ)

private noncomputable def a (f : ℕ → ℂ) (X : ℝ) (n : ℕ) :=
  (vonMangoldt n : ℂ) * (Real.exp (-(n:ℝ)/X) : ℂ) * f n

private theorem k_info {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (K u) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), K u v) = 2*Real.sqrt Real.pi*Real.sqrt u :=
  Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel u hu

private theorem k_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 0 ≤ K u v :=
  mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hv.le))) (by positivity)

variable {f : ℕ → ℂ} {X : ℝ}

private theorem norm_a (hf : ∀ n, ‖f n‖ = 1) (X : ℝ) (n : ℕ) :
    ‖a f X n‖ = vonMangoldt n * Real.exp (-(n:ℝ)/X) := by
  rw [a, norm_mul, norm_mul, hf, mul_one, Complex.norm_of_nonneg vonMangoldt_nonneg,
    Complex.norm_of_nonneg (Real.exp_pos _).le]

private theorem sum_a (hf : ∀ n, ‖f n‖ = 1) (hX : 0 < X) : Summable (a f X) :=
  (mass_summable hX).of_norm_bounded (fun n => (norm_a hf X n).le)

private theorem difference (f : ℕ → ℂ) (X v : ℝ) (n : ℕ) :
    a f X n - a f (X/(1+v)) n =
      a f X n * ((1 - Real.exp (-((n:ℝ)/X)*v) : ℝ) : ℂ) := by
  have he : Real.exp (-(n:ℝ)/(X/(1+v))) =
      Real.exp (-(n:ℝ)/X) * Real.exp (-((n:ℝ)/X)*v) := by
    rw [← Real.exp_add, div_div_eq_mul_div]; congr 1; ring
  unfold a
  rw [he]
  push_cast
  ring

private theorem diff_small (hf : ∀ n, ‖f n‖ = 1) (hX : 1 ≤ X) {v : ℝ} (hv : 0 < v) :
    ‖(∑' n, a f X n) - ∑' n, a f (X/(1+v)) n‖ ≤ 64*X*v := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hs := (mass_summable (show 0 < 2*X by positivity)).hasSum.mul_left (2*v)
  rw [← (sum_a hf hx).tsum_sub (sum_a hf (show 0 < X/(1+v) by positivity))]
  refine (tsum_of_norm_bounded hs ?_).trans ?_
  · intro n
    have hn : 0 ≤ (n:ℝ)/X := by positivity
    have h0 : 0 ≤ 1 - Real.exp (-((n:ℝ)/X)*v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
    have h1 : 1 - Real.exp (-((n:ℝ)/X)*v) ≤ (n:ℝ)/X*v := by
      linarith only [Real.add_one_le_exp (-((n:ℝ)/X)*v)]
    have h2 : Real.exp (-(n:ℝ)/X)*((n:ℝ)/X) ≤ 2*Real.exp (-(n:ℝ)/(2*X)) := by
      calc
        _ ≤ Real.exp (-(n:ℝ)/X)*(2*Real.exp ((n:ℝ)/(2*X))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith only [Real.add_one_le_exp ((n:ℝ)/(2*X)),
            show (n:ℝ)/X = 2*((n:ℝ)/(2*X)) by ring]
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [difference, norm_mul, norm_a hf, Complex.norm_of_nonneg h0]
    calc
      _ ≤ vonMangoldt n * Real.exp (-(n:ℝ)/X) * ((n:ℝ)/X*v) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
      _ = (vonMangoldt n*v)*(Real.exp (-(n:ℝ)/X)*((n:ℝ)/X)) := by ring
      _ ≤ (vonMangoldt n*v)*(2*Real.exp (-(n:ℝ)/(2*X))) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg vonMangoldt_nonneg hv.le)
      _ = _ := by ring
  · calc
      _ ≤ 2*v*(16*(2*X)) := mul_le_mul_of_nonneg_left (mass_bound (by linarith)) (by positivity)
      _ = _ := by ring

private theorem integrate_series (hf : ∀ n, ‖f n‖ = 1) (hx : 0 < X) :
    (∫ v in Ioi (0:ℝ), ((∑' n, a f X n) - ∑' n, a f (X/(1+v)) n) *
        ((v^(-3/2:ℝ) : ℝ) : ℂ)) =
    ((2*Real.sqrt Real.pi : ℝ) : ℂ) * ∑' n : ℕ, (Real.sqrt ((n:ℝ)/X) : ℂ) * a f X n := by
  let c := 2 * Real.sqrt Real.pi
  let F (n : ℕ) (v : ℝ) := a f X n * (K ((n:ℝ)/X) v : ℂ)
  have hi (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) := by
    have h : Integrable (K ((n:ℝ)/X)) (volume.restrict (Ioi 0)) :=
      (k_info (by positivity)).1
    exact (h.ofReal (𝕜 := ℂ)).const_mul _
  have norm_int (n : ℕ) : (∫ v in Ioi (0:ℝ), ‖F n v‖) =
      c * (Real.sqrt ((n:ℝ)/X) * vonMangoldt n * Real.exp (-(n:ℝ)/X)) := by
    calc
      _ = ∫ v in Ioi (0:ℝ), ‖a f X n‖ * K ((n:ℝ)/X) v := by
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro v hv
        dsimp only [F]
        rw [norm_mul, Complex.norm_of_nonneg (k_pos (by positivity) hv)]
      _ = _ := by
        rw [integral_const_mul, (k_info (show 0 ≤ (n:ℝ)/X by positivity)).2, norm_a hf]
        dsimp only [c]
        ring
  have hn : Summable (fun n => ∫ v in Ioi (0:ℝ), ‖F n v‖) := by
    simp_rw [norm_int]
    apply Summable.mul_left
    have h := (Real.summable_pow_mul_exp_neg_nat_mul 2
      (show 0 < 1/X by positivity)).mul_left (1/Real.sqrt X)
    refine h.of_nonneg_of_le (fun n => by positivity [vonMangoldt_nonneg (n:=n)]) ?_
    intro n
    have hb : vonMangoldt n ≤ (n:ℝ) :=
      vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))
    have hr : Real.sqrt (n:ℝ) ≤ (n:ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n⟩
    rw [Real.sqrt_div (Nat.cast_nonneg _), show -(1/X)*(n:ℝ) = -(n:ℝ)/X by ring]
    calc
      _ ≤ (n:ℝ)/Real.sqrt X * (n:ℝ) * Real.exp (-(n:ℝ)/X) := by
        have hΛ : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
        gcongr
      _ = _ := by ring
  calc
    _ = ∫ v in Ioi (0:ℝ), ∑' n, F n v := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro v hv
      have hv' := mem_Ioi.mp hv
      dsimp only
      rw [← (sum_a hf hx).tsum_sub (sum_a hf (show 0 < X/(1+v) by positivity)),
        ← tsum_mul_right]
      apply tsum_congr
      intro n
      simp only [F, K, difference, Complex.ofReal_mul, mul_assoc]
    _ = ∑' n, ∫ v in Ioi (0:ℝ), F n v := (integral_tsum_of_summable_integral_norm hi hn).symm
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp only [F]
      rw [integral_const_mul, integral_complex_ofReal, (k_info (show 0 ≤ (n:ℝ)/X by positivity)).2]
      push_cast
      ring

private theorem diff_bound {d b s : ℝ} (h : d ≤ b) (h' : d ≤ b*s)
    (hb : 0 ≤ b) (hs : 0 ≤ s) : d ≤ 2*b*(1-Real.exp (-s)) := by
  have hp := (Real.exp_pos (-s)).le
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) hp
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  have h0 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  linarith only [mul_le_mul_of_nonneg_right h h0, mul_le_mul_of_nonneg_right h' hp,
    mul_le_mul_of_nonneg_left he hb]

end SqrtMinorLaplace

open SqrtMinorLaplace

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorArc : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let w := fun (X : ℝ) (n : ℕ) =>
      (Real.sqrt ((n : ℝ)/X)*Λ n*Real.exp (-(n : ℝ)/X) : ℂ)
    let D := fun (Y t : ℝ) =>
      ∑' n : ℕ, (Λ n : ℂ)*(Real.exp (-(n : ℝ)/Y) : ℂ)*e (t*(n : ℝ))
    let minor := fun (X : ℝ) (Q : ℕ) (t : ℝ) =>
      ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
        (Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|
    let W := fun (X t : ℝ) =>
      ∑' n : ℕ, w X n*e (t*(n : ℝ))
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (Q : ℕ) (t : ℝ),
      1 ≤ X → 0 < Q → minor X Q t →
      ‖W X t‖ ≤ C*(X/(Q : ℝ)^(1/4 : ℝ)+X^(7/8 : ℝ)*(Q : ℝ)^(1/4 : ℝ))) := by

  intro Λ e w D minor W hGRH
  obtain ⟨C, hC, H⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceExpMinorArc hGRH
  refine ⟨2 * (2*C + 64), by positivity, ?_⟩
  intro X Q t hX hQ hm
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let f (n : ℕ) := e (t*(n:ℝ))
  have hf (n : ℕ) : ‖f n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let u := Real.sqrt (Q:ℝ)
  let M := X^(7/8:ℝ)+X/u
  let B := (2*C+64)*M
  have hu : 0 < u := Real.sqrt_pos.mpr hq
  have hM : 0 < M := by dsimp only [M]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hxB : 64*X ≤ B*u := by
    calc
      _ = 64*(X/u)*u := by field_simp
      _ ≤ (2*C+64)*M*u := by
        have hm' : X/u ≤ M := le_add_of_nonneg_left (by positivity)
        have hc : 64 ≤ 2*C+64 := by linarith
        gcongr
  have hd (v : ℝ) (hv : 0 < v) :
      ‖D X t - D (X/(1+v)) t‖ ≤ 2*B*(1 - Real.exp (-u*v)) := by
    have hy : 0 < X/(1+v) := by positivity
    have hyx : X/(1+v) ≤ X := div_le_self hx.le (by linarith)
    have hd₁ : ‖D X t‖ ≤ C*M := H X X Q t hX hx le_rfl hQ hm
    have hd₂ : ‖D (X/(1+v)) t‖ ≤ C*M := H X _ Q t hX hy hyx hQ hm
    rw [neg_mul]
    apply diff_bound _ _ hB.le (mul_nonneg hu.le hv.le)
    · refine (norm_sub_le ..).trans ?_
      dsimp only [B]
      linarith only [hd₁, hd₂, hM]
    · refine (diff_small hf hX hv).trans ?_
      rw [← mul_assoc B]
      exact mul_le_mul_of_nonneg_right hxB hv.le
  let c := 2*Real.sqrt Real.pi
  have hc : 0 < c := by dsimp only [c]; positivity
  have hInt : (∫ v in Ioi (0:ℝ), (D X t - D (X/(1+v)) t)*((v^(-3/2:ℝ) : ℝ) : ℂ)) =
      (c : ℂ) * W X t := by
    refine (integrate_series hf hx).trans ?_
    apply congrArg ((c : ℂ) * ·)
    apply tsum_congr
    intro n
    simp only [a, f, w, Λ, mul_assoc]
  have hi : Integrable (K u) (volume.restrict (Ioi 0)) := (k_info hu.le).1
  have hle : c * ‖W X t‖ ≤ 2*B * (c * Real.sqrt u) := by
    calc
      _ = ‖(c:ℂ) * W X t‖ := by rw [norm_mul, Complex.norm_of_nonneg hc.le]
      _ = _ := congrArg norm hInt.symm
      _ ≤ ∫ v in Ioi (0:ℝ), 2*B*K u v := by
        refine norm_integral_le_of_norm_le (hi.const_mul (2*B)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv' : 0 < v := hv
        have hp : 0 ≤ v^(-3/2:ℝ) := by positivity
        rw [norm_mul, Complex.norm_of_nonneg hp, K, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hd v hv') hp
      _ = _ := by rw [integral_const_mul, (k_info hu.le).2]
  have hs : Real.sqrt u = (Q:ℝ)^(1/4:ℝ) := by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
    norm_num
  have hdiv : X/u * Real.sqrt u = X/Real.sqrt u := by
    have h' : 0 < Real.sqrt u := by positivity
    field_simp
    rw [Real.sq_sqrt hu.le]
  refine le_of_mul_le_mul_left (hle.trans_eq ?_) hc
  rw [← hs]
  dsimp only [B, M]
  linear_combination (2 * (2*C+64) * c) * hdiv
