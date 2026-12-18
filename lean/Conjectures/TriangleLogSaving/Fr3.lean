import Mathlib
import Conjectures.TriangleLogSaving.SV1
import Conjectures.TriangleLogSaving.Sf9Cut2

namespace FrT
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

lemma coeffTail (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a D : ℕ, 1 ≤ a → 1 ≤ D →
      Summable (fun d : ℕ => Sf9Q.c a d / (d:ℝ)) ∧
      ∀ N : ℕ, (∑ d ∈ Finset.Ioc D N, |Sf9Q.c a d| / (d:ℝ)^(1/4:ℝ)) ≤
        C*(a:ℝ)^(ξ/2)/(D:ℝ)^(1/8:ℝ) := by
  obtain ⟨_, _, hOne⟩ := Conjectures.TriangleLogSaving.SV1.2.1 1 one_pos
  obtain ⟨A, hA, hSeries⟩ :=
    Conjectures.TriangleLogSaving.SV1.2.1 (1/8) (by norm_num)
  obtain ⟨B, hB, hProd⟩ :=
    Conjectures.TriangleLogSaving.SV1.2.2.1 (1/8) (ξ/2) (by norm_num) (by positivity)
  refine ⟨A*B, mul_pos hA hB, ?_⟩
  intro a D ha hD
  constructor
  · have hs : Summable (fun d : ℕ => |Sf9Q.c a d| * (d:ℝ)^(-(1:ℝ))) :=
      (hOne a ha).1
    apply Summable.of_norm
    refine hs.congr fun d => ?_
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, Real.rpow_neg_one, div_eq_mul_inv]
  intro N
  let F (d : ℕ) := |Sf9Q.c a d| * (d:ℝ)^(-(1/8:ℝ))
  let P := ∏ p ∈ a.primeFactors, (1 - (p:ℝ)^(-(1/8:ℝ)))⁻¹
  let r := ∏ p ∈ a.primeFactors, (p:ℝ)
  have hs : Summable F := (hSeries a ha).1
  have ht : (∑' d, F d) ≤ A * P := (hSeries a ha).2.1
  have hp : P ≤ B * r^(ξ/2) := hProd a ha
  have hr : r ≤ (a:ℝ) := by
    unfold r
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a))
  have hr0 : 0 ≤ r := prod_nonneg fun p _ => Nat.cast_nonneg p
  have hd0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  calc
    _ ≤ ∑ d ∈ Ioc D N, F d := by
      refine sum_le_sum fun d hd => ?_
      have hDd := (mem_Ioc.mp hd).1
      have hdR : (D:ℝ) ≤ d := by exact_mod_cast hDd.le
      have hpos := hd0.trans_le hdR
      calc
        _ ≤ |Sf9Q.c a d| / (d:ℝ)^(1/4:ℝ) * (d:ℝ)^(1/8:ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0.le hdR (by norm_num))
            (by positivity)
        _ = F d := by
          unfold F
          rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, mul_assoc, ← Real.rpow_add hpos,
            show -(1/4:ℝ) + 1/8 = -(1/8:ℝ) by norm_num]
    _ ≤ ∑' d, F d := hs.sum_le_tsum _ fun d _ => by unfold F; positivity
    _ ≤ A * P := ht
    _ ≤ A * (B * r^(ξ/2)) := mul_le_mul_of_nonneg_left hp hA.le
    _ ≤ A * B * (a:ℝ)^(ξ/2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 hr (by positivity)) (by positivity)



/- Use the strips of Sf9Cut2.LargePart with the full range of possible indices. -/
private def shortSum (X H d x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊3*X/d⌋₊, Sf9C2.LargePart.strip H d n x

private lemma shortMu (n : ℕ) : (ArithmeticFunction.moebius n : ℝ)^2 ≤ 1 := by
  have ha : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2

private lemma shortMass {u t : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hub : u ≤ 2) :
    0 ≤ Sf9C2.mass u t ∧ Sf9C2.mass u t ≤ 3 := by
  have ht' : (⌊t+u⌋₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) + 3 := by
    linarith [Nat.floor_le (show 0 ≤ t+u by positivity), Nat.lt_floor_add_one t]
  have hk : ⌊t+u⌋₊ ≤ ⌊t⌋₊ + 3 := by exact_mod_cast ht'
  unfold Sf9C2.mass
  refine ⟨Finset.sum_nonneg fun n _ => sq_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+u⌋₊, (1:ℝ) :=
      Finset.sum_le_sum fun n _ => shortMu n
    _ ≤ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
      exact_mod_cast (show ⌊t+u⌋₊ - ⌊t⌋₊ ≤ 3 by omega)

private lemma shortCover {X H d x : ℝ} (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X)
    (hd : 0 < d) (hx : x ∈ Set.Icc X (2*X)) :
    Sf9C2.mass (H/d) (x/d) ≤ shortSum X H d x := by
  have hx0 := hX.trans_le hx.1
  let A := Finset.Ioc ⌊x/d⌋₊ ⌊x/d+H/d⌋₊
  have hs : A ⊆ Finset.Icc 1 ⌊3*X/d⌋₊ := by
    intro n hn
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
    refine Finset.mem_Icc.mpr ⟨by omega, hr.trans (Nat.floor_mono ?_)⟩
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [hx.2]) hd.le
  unfold Sf9C2.mass shortSum
  calc
    _ = ∑ n ∈ A, Sf9C2.LargePart.strip H d n x := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
      have h1 := (div_lt_iff₀ hd).mp ((Nat.floor_lt (show 0 ≤ x/d by positivity)).mp hl)
      have h2 := (Nat.le_floor_iff (show 0 ≤ x/d+H/d by positivity)).mp hr
      rw [← add_div, le_div_iff₀ hd] at h2
      have hm : x ∈ Set.Ico ((n:ℝ)*d-H) ((n:ℝ)*d) := ⟨by linarith, h1⟩
      rw [Sf9C2.LargePart.strip, Set.indicator_of_mem hm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun n _ _ => (Sf9C2.LargePart.strip_bounds H d n x).1)

private lemma shortInt (X H d : ℝ) : Integrable (shortSum X H d) :=
  integrable_finsetSum _ (fun n _ => Sf9C2.LargePart.int_strip H d n)

private lemma shortTotal {X H d : ℝ} (hX : 0 < X) (hH : 0 < H) (hd : 0 < d) :
    (∫ x in Set.Icc X (2*X), shortSum X H d x) ≤ 3*X*(H/d) := by
  have hn : ∀ x, 0 ≤ shortSum X H d x := fun x =>
    Finset.sum_nonneg fun n _ => (Sf9C2.LargePart.strip_bounds H d n x).1
  refine (setIntegral_le_integral (shortInt X H d) (Eventually.of_forall hn)).trans ?_
  unfold shortSum
  rw [integral_finsetSum _ (fun n _ => Sf9C2.LargePart.int_strip H d n)]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊3*X/d⌋₊, H := by
      apply Finset.sum_le_sum
      intro n _
      unfold Sf9C2.LargePart.strip
      rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul,
        sub_sub_cancel, max_eq_left hH.le]
      exact mul_le_of_le_one_right hH.le (shortMu n)
    _ ≤ 3*X*(H/d) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ 3*X/d by positivity))
        hH.le).trans_eq (by ring)

private lemma shortPoint {X H d x : ℝ} (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X)
    (hd : 0 < d) (hu : H/d ≤ 2) (hx : x ∈ Set.Icc X (2*X)) :
    Sf9C2.error H d x ^ 2 ≤ 3 * shortSum X H d x + 2*(H/d) := by
  have hx0 := hX.trans_le hx.1
  have ht : 0 < H/d := by positivity
  have hc : 6*(H/d)/Real.pi^2 ≤ H/d := by
    rw [div_le_iff₀ (by positivity : 0 < Real.pi^2), mul_comm (H/d)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) ht.le
  have hc0 : 0 ≤ 6*(H/d)/Real.pi^2 := by positivity
  obtain ⟨hm,hb⟩ := shortMass (show 0 ≤ x/d by positivity) ht hu
  have hs := shortCover hX hH hHX hd hx
  unfold Sf9C2.error
  nlinarith only [mul_le_mul_of_nonneg_right hb hm, mul_nonneg hm hc0,
    mul_le_mul_of_nonneg_right (hc.trans hu) hc0, hc, hs]

lemma smallBound {X H d : ℝ} (hX : 4 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hd : 1 ≤ d) (hu : H / d ≤ 2) :
    (∫ x in Set.Icc X (2*X), Sf9C2.error H d x ^ 2) ≤ 100*X*Real.sqrt (H/d) := by
  have hx : 0 < X := by linarith
  have hh : 0 < H := by linarith
  have hd0 : 0 < d := by linarith
  have he : IntegrableOn (fun x => Sf9C2.error H d x ^ 2) (Set.Icc X (2*X)) := by
    simpa only [show 2*X/2 = X by ring] using
      Sf9C2.error_sq_integrable (2*X) H d (by linarith) hh hd0
  have hm : IntegrableOn (fun x => 3 * shortSum X H d x) (Set.Icc X (2*X)) :=
    ((shortInt X H d).const_mul _).integrableOn
  have hc : IntegrableOn (fun _ => 2*(H/d)) (Set.Icc X (2*X)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hab : (∫ x in Set.Icc X (2*X), Sf9C2.error H d x ^ 2) ≤
      ∫ x in Set.Icc X (2*X), 3 * shortSum X H d x + 2*(H/d) :=
    setIntegral_mono_on he (hm.add hc) measurableSet_Icc fun _ ha =>
      shortPoint hx hh hHX hd0 hu ha
  rw [integral_add hm hc, integral_const_mul, setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul, max_eq_left (by linarith : 0 ≤ 2*X-X)] at hab
  have hsq := Real.sq_sqrt (show 0 ≤ H/d by positivity)
  have hr : Real.sqrt (H/d) ≤ 2 := by nlinarith only [hu, hsq]
  have ht : H/d ≤ 2 * Real.sqrt (H/d) := by
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (H/d))]
  nlinarith only [hab, shortTotal hx hh hd0, mul_le_mul_of_nonneg_left ht hx.le,
    mul_nonneg hx.le (Real.sqrt_nonneg (H/d))]


lemma fullBound {δ B : ℝ} (hδ : 0 < δ) (hd3 : δ < 3/11) (hB : 0 < B)
    (pre : ∀ Y u : ℝ, 2 ≤ Y → 1 ≤ u → u ≤ Y^(6/11-δ) →
      (∫ x in Set.Icc Y (2*Y), (Sf9C2.mass u x - 6*u/Real.pi^2)^2) ≤ B*Y*Real.sqrt u)
    {X H d : ℝ} (hX : 4 ≤ X) (hH : 1 ≤ H) (hr : H ≤ X^(6/11-δ)) (hd : 1 ≤ d) :
    (∫ x in Set.Icc X (2*X), Sf9C2.error H d x ^ 2) ≤
      X*(Real.sqrt ((B+100)*Real.sqrt H)/d^(1/4:ℝ))^2 := by
  have hx : 0 < X := by linarith
  have hh : 0 < H := by linarith
  have hd0 : 0 < d := by linarith
  have he : 6/11-δ ≤ 1 := by linarith only [hδ,hd3]
  have hp (t : ℝ) (ht : 1 ≤ t) : t^(6/11-δ) ≤ t :=
    (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_one _)
  have hHX : H ≤ X := hr.trans (hp X (by linarith))
  have hpow : (d^(1/4:ℝ))^2 = Real.sqrt d := by
    rw [sq, ← Real.rpow_add hd0, Real.sqrt_eq_rpow]
    norm_num
  have target : X*(Real.sqrt ((B+100)*Real.sqrt H)/d^(1/4:ℝ))^2 =
      (B+100)*X*Real.sqrt (H/d) := by
    rw [div_pow, Real.sq_sqrt (by positivity), hpow, Real.sqrt_div hh.le]
    ring
  rw [target]
  by_cases hu : H/d ≤ 2
  · exact (smallBound hX hH hHX hd hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le)
        (Real.sqrt_nonneg _))
  let Y := X/d
  let u := H/d
  have hy : 2 ≤ Y :=
    (lt_of_not_ge hu).le.trans (div_le_div_of_nonneg_right hHX hd0.le)
  have hu1 : 1 ≤ u := by unfold u; linarith only [hu]
  have hu2 : u ≤ Y^(6/11-δ) := by
    unfold Y u
    rw [Real.div_rpow hx.le hd0.le]
    exact div_le_div₀ (by positivity) hr (by positivity) (hp d hd)
  let f (x : ℝ) := (Sf9C2.mass u x - 6*u/Real.pi^2)^2
  -- Use the interval substitution from Sf9C2.main_d at the present scale.
  have scale : (∫ x in Set.Icc X (2*X), Sf9C2.error H d x ^ 2) =
      d * (∫ y in Set.Icc Y (2*Y), f y) := by
    change (∫ x in Set.Icc X (2*X), f (x/d)) = _
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show X ≤ 2*X by linarith),
      ← intervalIntegral.integral_of_le (show Y ≤ 2*Y by linarith),
      intervalIntegral.integral_comp_div f hd0.ne', smul_eq_mul,
      show 2*Y = 2*X/d by unfold Y; ring]
  rw [scale]
  calc
    _ ≤ d*(B*Y*Real.sqrt u) := mul_le_mul_of_nonneg_left (pre Y u hy hu1 hu2) hd0.le
    _ = B*X*Real.sqrt (H/d) := by unfold Y u; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) hx.le) (Real.sqrt_nonneg _)


-- The finite convolution and integral comparison use kamyururi's Sf9Cut2.
-- Separate the mean remainder only after taking an arbitrary long finite tail.
def err (d : ℕ) (H x : ℝ) :=
  (∑ n ∈ Finset.Ioc ⌊x/d⌋₊ ⌊(x+H)/d⌋₊, (ArithmeticFunction.moebius n:ℝ)^2) -
    6*H/(Real.pi^2*d)

lemma err_eq (d : ℕ) (H x : ℝ) : err d H x = Sf9C2.error H d x := by
  unfold err Sf9C2.error Sf9C2.mass
  rw [add_div]
  congr 1
  ring

def resid (a N : ℕ) (H : ℝ) :=
  H*(6/Real.pi^2)*((∑' d : ℕ, Sf9Q.c a d / (d:ℝ)) -
    ∑ d ∈ Finset.Icc 1 N, Sf9Q.c a d / (d:ℝ))

lemma residual (a : ℕ) (H : ℝ)
    (hs : Summable (fun d : ℕ => Sf9Q.c a d / (d:ℝ))) :
    Tendsto (fun N => resid a N H) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun d => Sf9Q.c a d / (d:ℝ)
  have hsum : Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc 1 N, f d) atTop (𝓝 (∑' d, f d)) := by
    have ht := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht.congr' (Eventually.of_forall ?_)
    intro n
    change (∑ d ∈ range (n+1), f d) = _
    have he : range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [he, sum_insert (by simp), show f 0 = 0 by simp [f], zero_add]
  have hz := (hsum.const_sub (∑' d, f d)).const_mul (H*(6/Real.pi^2))
  rw [sub_self, mul_zero] at hz
  exact hz

def tailE (a D N : ℕ) (H x : ℝ) :=
  ∑ d ∈ Finset.Ioc D N, Sf9Q.c a d * Sf9C2.error H d x

lemma identify (a D N : ℕ) (x H : ℝ) (ha : 1 ≤ a) (hx : 0 ≤ x)
    (hH : 0 ≤ H) (hn : ⌊x+H⌋₊ ≤ N) (hD : D ≤ N) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, FareyCut.v a n) -
        H*(6/Real.pi^2*(∑' d : ℕ, Sf9Q.c a d / (d:ℝ))) -
        (∑ d ∈ Finset.Icc 1 D, Sf9Q.c a d * err d H x) =
      tailE a D N H x - resid a N H := by
  let g := fun d : ℕ => Sf9Q.c a d * Sf9C2.error H d x
  have hsplit : (∑ d ∈ Finset.Icc 1 N, g d) =
      (∑ d ∈ Finset.Icc 1 D, g d) + tailE a D N H x := by
    have h : Finset.Icc 1 N = Finset.Icc 1 D ∪ Finset.Ioc D N := by
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    rw [h, sum_union (by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (not_lt.mpr (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1)]
    rfl
  have hmean : (∑ d ∈ Finset.Icc 1 N, Sf9Q.c a d * (6*(H/d)/Real.pi^2)) =
      H*(6/Real.pi^2)*(∑ d ∈ Finset.Icc 1 N, Sf9Q.c a d / (d:ℝ)) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [Sf9C2.finite_window a N x H ha hx hH hn]
  simp_rw [err_eq]
  unfold resid
  change (∑ d ∈ Finset.Icc 1 N, Sf9Q.c a d * Sf9C2.mass (H/d) (x/d)) -
      _ - (∑ d ∈ Finset.Icc 1 D, g d) = _
  have he : (∑ d ∈ Finset.Icc 1 N, g d) =
      (∑ d ∈ Finset.Icc 1 N, Sf9Q.c a d * Sf9C2.mass (H/d) (x/d)) -
      H*(6/Real.pi^2)*(∑ d ∈ Finset.Icc 1 N, Sf9Q.c a d / (d:ℝ)) := by
    simp only [g,Sf9C2.error,mul_sub,Finset.sum_sub_distrib,hmean]
  rw [hsplit] at he
  linear_combination -he

lemma shiftBound (X P r : ℝ) (e : ℝ → ℝ) (hX : 4 ≤ X)
    (hr : |r| ≤ P) (hi : IntegrableOn (fun x => e x ^ 2) (Set.Icc X (2*X)))
    (he : (∫ x in Set.Icc X (2*X), e x ^ 2) ≤ X*P^2) :
    (∫ x in Set.Icc X (2*X), (e x-r)^2) ≤ 4*X*P^2 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc X (2*X))
  have ha : Integrable (fun x => 2*e x^2) ν := hi.const_mul 2
  have hb : Integrable (fun _ => 2*P^2) ν := by
    change IntegrableOn (fun _ => 2*P^2) (Set.Icc X (2*X))
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hrl : r^2 ≤ P^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  calc
    _ ≤ ∫ x, (2*e x^2 + 2*P^2) ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (ha.add hb)
        (ae_of_all _ fun x => ?_)
      change (e x-r)^2 ≤ 2*e x^2+2*P^2
      nlinarith [sq_nonneg (e x+r)]
    _ = 2*(∫ x in Set.Icc X (2*X), e x^2) + X*(2*P^2) := by
      have hm : ν.real Set.univ = X := by
        simp only [ν, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        rw [← Measure.real, Real.volume_real_Icc_of_le (show X ≤ 2*X by linarith)]
        ring
      rw [integral_add ha hb, integral_const_mul, integral_const, hm, smul_eq_mul]
    _ ≤ _ := by linarith

end
end FrT

open FrT Finset MeasureTheory Filter


theorem Conjectures.TriangleLogSaving.Fr3 : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)

let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let E := fun (d : ℕ) (H x : ℝ) =>
  (∑ n ∈ Finset.Ioc ⌊x/d⌋₊ ⌊(x+H)/d⌋₊, (μ n)^2) - 6*H/(Real.pi^2*d)
∀ δ : ℝ, 0 < δ → δ < 3/11 →
(∃ B : ℝ, 0 < B ∧ ∀ Y u : ℝ, 2 ≤ Y → 1 ≤ u → u ≤ Y^(6/11-δ) →
  (∫ x in Set.Icc Y (2*Y), (E 1 u x)^2) ≤ B*Y*Real.sqrt u) →
∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧
∀ a D : ℕ, 1 ≤ a → 1 ≤ D → Summable (fun d : ℕ => c a d/(d:ℝ)) ∧
∀ X H : ℝ, 4 ≤ X → 1 ≤ H → H ≤ X^(6/11-δ) →
let T := fun x : ℝ =>
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, v a n) - H*m a -
  (∑ d ∈ Finset.Icc 1 D, c a d * E d H x)
(∫ x in Set.Icc X (2*X), (T x)^2) ≤ C*(a:ℝ)^ξ*X*Real.sqrt H/(D:ℝ)^(1/4:ℝ)) := by
  dsimp only
  intro δ hδ hd3 pre ξ hξ
  obtain ⟨B,hB,hyp⟩ := pre
  have hh : ∀ Y u : ℝ, 2 ≤ Y → 1 ≤ u → u ≤ Y^(6/11-δ) →
      (∫ x in Set.Icc Y (2*Y), (Sf9C2.mass u x - 6*u/Real.pi^2)^2) ≤ B*Y*Real.sqrt u := by
    intro Y u hy hu huy
    have ht : (∫ x in Set.Icc Y (2*Y), (err 1 u x)^2) ≤ B*Y*Real.sqrt u :=
      hyp Y u hy hu huy
    simpa only [err_eq,Sf9C2.error,Nat.cast_one,div_one] using ht
  obtain ⟨C,hC,hc⟩ := coeffTail ξ hξ
  refine ⟨4*(B+100)*C^2, by positivity, ?_⟩
  intro a D ha hD
  obtain ⟨hs,ht⟩ := hc a D ha hD
  refine ⟨hs,?_⟩
  intro X H hX hH hr
  let A := C*(a:ℝ)^(ξ/2)/(D:ℝ)^(1/8:ℝ)
  let K := Real.sqrt ((B+100)*Real.sqrt H)
  have hx : 0 < X := by linarith
  have hu : 0 < H := by linarith
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hk : 0 < K := by unfold K; positivity
  have hP : 0 < K*A := by unfold A; positivity
  obtain ⟨N,hN,hNX,hrem⟩ := ((eventually_ge_atTop D).and
    ((eventually_ge_atTop ⌊2*X+H⌋₊).and
      ((residual a H hs).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < K*A by
        rwa [abs_zero]))))).exists
  let S := Finset.Ioc D N
  let ν : Measure ℝ := volume.restrict (Set.Icc X (2*X))
  let q := fun d : ℕ => (d:ℝ)^(1/4:ℝ)
  let E := fun d : ℕ => Sf9C2.error H (d:ℝ)
  have hd (d : ℕ) (hdS : d ∈ S) : 1 ≤ (d:ℝ) := by
    exact_mod_cast (hD.trans (mem_Ioc.mp hdS).1.le)
  have hq (d : ℕ) (h : d ∈ S) : 0 < q d :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hd d h)) _
  have hm (d : ℕ) (_ : d ∈ S) : AEStronglyMeasurable (E d) ν :=
    (Sf9C2.error_measurable H (d:ℝ)).aestronglyMeasurable
  have hi (d : ℕ) (h : d ∈ S) : Integrable (fun x => (E d x)^2) ν := by
    have hr' := Sf9C2.error_sq_integrable (2*X) H (d:ℝ) (by linarith) hu
      (lt_of_lt_of_le zero_lt_one (hd d h))
    rw [show 2*X/2 = X by ring] at hr'
    exact hr'
  have hb (d : ℕ) (h : d ∈ S) : (∫ x, (E d x)^2 ∂ν) ≤ X*(K/q d)^2 :=
    fullBound hδ hd3 hB hh hX hH hr (hd d h)
  obtain ⟨hInt,hbd⟩ := Sf9C2.weighted S (Sf9Q.c a) q E ν X K hq hm hi hb
  have hp : (∫ x in Set.Icc X (2*X), (tailE a D N H x)^2) ≤ X*(K*A)^2 := by
    refine hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_
      (mul_le_mul_of_nonneg_left (ht N) hk.le) 2) hx.le)
    exact mul_nonneg hk.le (sum_nonneg fun d _ => by positivity)
  change |resid a N H| < K*A at hrem
  refine le_trans (b := 4*X*(K*A)^2) ?_ ?_
  · refine le_trans (le_of_eq ?_) (shiftBound X (K*A) (resid a N H) (tailE a D N H)
      hX hrem.le hInt hp)
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro x hxx
    exact congrArg (fun z : ℝ => z^2) (identify a D N x H ha (hx.le.trans hxx.1) hu.le
      ((Nat.floor_mono (add_le_add_left hxx.2 H)).trans hNX) hN)
  · have h1 : ((a:ℝ)^(ξ/2))^2 = (a:ℝ)^ξ := by
      rw [← Real.rpow_mul_natCast ha'.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have h2 : ((D:ℝ)^(1/8:ℝ))^2 = (D:ℝ)^(1/4:ℝ) := by
      rw [← Real.rpow_mul_natCast hd'.le]
      norm_num
    unfold K A
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, h1, h2]
    exact le_of_eq (by ring)
