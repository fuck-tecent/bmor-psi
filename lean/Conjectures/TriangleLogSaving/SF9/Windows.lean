import Conjectures.TriangleLogSaving.Sf9Cut2

/- The real starting point and the final transfer use the definitions
   and lemmas of KamyuRuri, verified module Sf9Cut2, revision 532f1d8d. -/

noncomputable section
open Finset MeasureTheory
namespace SquareWindow

def err (u x : ℝ) := Sf9C2.mass u x - 6*u/Real.pi^2

def budget (X h : ℝ) := X * Real.sqrt h + h^2 * X^(22/100 : ℝ)

lemma errInt {X u : ℝ} (hX : 2 ≤ X) (hu : 0 < u) :
    IntegrableOn (fun x => err u x ^ 2) (Set.Icc X (2*X)) := by
  simpa only [Sf9C2.error, div_one, mul_div_cancel_left₀ X (two_ne_zero : (2:ℝ) ≠ 0),
    err] using Sf9C2.error_sq_integrable (2*X) u 1 (by linarith) hu (by norm_num)

lemma muAbs (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma muSq (n : ℕ) : (ArithmeticFunction.moebius n : ℝ)^2 ≤ 1 := by
  have h := abs_le.mp (muAbs n)
  nlinarith

lemma mean_bound : 0 ≤ 6 / Real.pi^2 ∧ 6 / Real.pi^2 ≤ 1 := by
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < Real.pi^2)).mpr ?_⟩
  nlinarith [Real.pi_gt_three]

lemma near_mass {u h x : ℝ} (hh : 0 ≤ h) (hl : h ≤ u) (hr : u < h+1)
    (hx : 0 ≤ x) : Sf9C2.mass h x ≤ Sf9C2.mass u x ∧
      Sf9C2.mass u x ≤ Sf9C2.mass h x + 1 := by
  have h₁ : ⌊x+h⌋₊ ≤ ⌊x+u⌋₊ := Nat.floor_mono (by linarith)
  have h₂ : ⌊x+u⌋₊ ≤ ⌊x+h⌋₊ + 1 := by
    rw [← Nat.floor_add_one (by linarith : 0 ≤ x+h)]
    exact Nat.floor_mono (by linarith)
  unfold Sf9C2.mass
  refine ⟨sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h₁)
    (fun _ _ _ => sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ (⌊x+h⌋₊+1), (ArithmeticFunction.moebius n : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h₂) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [sum_Ioc_succ_top (Nat.floor_mono (by linarith : x ≤ x+h))]
      exact add_le_add le_rfl (muSq _)

lemma sq_compare {u h x : ℝ} (hh : 0 ≤ h) (hl : h ≤ u) (hr : u < h+1)
    (hx : 0 ≤ x) : err u x ^ 2 ≤ 2 * err h x ^ 2 + 2 := by
  have hdist : |err u x - err h x| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := near_mass hh hl hr hx
    have hc : 0 ≤ 6 / Real.pi^2 * (u-h) := mul_nonneg mean_bound.1 (by linarith)
    have hd := mul_le_mul_of_nonneg_right mean_bound.2 (by linarith : 0 ≤ u-h)
    unfold err
    rw [show 6*u/Real.pi^2 = (6/Real.pi^2)*u by ring,
      show 6*h/Real.pi^2 = (6/Real.pi^2)*h by ring]
    rw [abs_le]
    constructor <;> linarith
  have hpair := abs_le.mp hdist
  nlinarith [sq_nonneg (err u x - 2 * err h x)]

lemma tiny {X u : ℝ} (hX : 2 ≤ X) (hu : 0 < u) (hu1 : u < 1) :
    (∫ x in Set.Icc X (2*X), err u x ^ 2) ≤ 8 * X * Real.sqrt u := by
  let S := Ioc 0 ⌊3*X⌋₊
  let f := fun (n : ℕ) => (Set.Ico ((n:ℝ)-u) (n:ℝ)).indicator (fun _ => (1:ℝ))
  let F := fun x => ∑ n ∈ S, f n x
  have hi (n : ℕ) : Integrable (f n) := by
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  have hf : Integrable F := integrable_finsetSum S (fun i _ => hi i)
  have hn (n : ℕ) (x : ℝ) : 0 ≤ f n x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hF (x : ℝ) : 0 ≤ F x := sum_nonneg (fun i _ => hn i x)
  have hint : (∫ x, F x) ≤ 3*X*u := by
    unfold F
    rw [integral_finsetSum S (fun i _ => hi i)]
    calc
      _ = ∑ _n ∈ S, u := by
        apply sum_congr rfl
        intro n _
        unfold f
        rw [integral_indicator_const 1 measurableSet_Ico, Real.volume_real_Ico,
          smul_eq_mul, mul_one, sub_sub_cancel, max_eq_left hu.le]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        unfold S
        rw [Nat.card_Ioc, Nat.sub_zero]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hu.le
  have hxcmp (x : ℝ) (hx : x ∈ Set.Icc X (2*X)) :
      err u x ^ 2 ≤ 2*F x + 2*u := by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hmass := near_mass le_rfl hu.le (show u < 0+1 by linarith) hx0
    rw [show Sf9C2.mass 0 x = 0 by simp [Sf9C2.mass]] at hmass
    have hm : Sf9C2.mass u x ≤ F x := by
      have hs : Ioc ⌊x⌋₊ ⌊x+u⌋₊ ⊆ S := Ioc_subset_Ioc (Nat.zero_le _)
        (Nat.floor_mono (by linarith [hx.2]))
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f := fun n => f n x)
        (fun i _ _ => hn i x))
      apply sum_le_sum
      intro n hn'
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn'
      have hmem : x ∈ Set.Ico ((n:ℝ)-u) (n:ℝ) :=
        ⟨by linarith [(Nat.le_floor_iff (by linarith : 0 ≤ x+u)).mp h₂],
          (Nat.floor_lt hx0).mp h₁⟩
      unfold f
      rw [Set.indicator_of_mem hmem]
      exact muSq _
    have hv := mul_le_mul_of_nonneg_right mean_bound.2 hu.le
    have hμ : 0 ≤ (6/Real.pi^2)*u := by positivity
    unfold err
    rw [show 6*u/Real.pi^2 = (6/Real.pi^2)*u by ring]
    nlinarith [mul_nonneg hmass.1 hμ]
  have hEi := hf.integrableOn (s := Set.Icc X (2*X))
  have htr := setIntegral_le_integral (s := Set.Icc X (2*X)) hf (Filter.Eventually.of_forall hF)
  have hconst : IntegrableOn (fun _ : ℝ => 2*u) (Set.Icc X (2*X)) :=
    integrableOn_const (by simp)
  apply (setIntegral_mono_on (errInt hX hu) ((hEi.const_mul 2).add hconst)
    measurableSet_Icc hxcmp).trans
  change (∫ x in Set.Icc X (2*X), 2 * F x + 2*u) ≤ _
  rw [integral_add (hEi.const_mul 2) hconst, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  have hsqrt : u ≤ Real.sqrt u := by
    rw [Real.le_sqrt hu.le hu.le]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ X by linarith)]


def IntEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (H : ℕ), 2 ≤ X → 1 ≤ H → (H:ℝ) ≤ X →
    (∫ x in Set.Icc X (2*X), err H x ^ 2) ≤ C * budget X H

def RealEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X u : ℝ), 2 ≤ X → 0 < u → u ≤ X →
    (∫ x in Set.Icc X (2*X), err u x ^ 2) ≤ X * (C * Sf9C2.B X u) ^ 2

lemma from_integers (h : IntEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X u : ℝ), 2 ≤ X → 0 < u → u ≤ X →
    (∫ x in Set.Icc X (2*X), err u x ^ 2) ≤ C * budget X u := by
  obtain ⟨C, hc, hb⟩ := h
  refine ⟨2*C+8, by positivity, ?_⟩
  intro X u hX hu huX
  have hX0 : 0 < X := by linarith
  have hb₀ : X * Real.sqrt u ≤ budget X u := le_add_of_nonneg_right (by positivity)
  have hb₁ : 0 ≤ budget X u := le_trans (by positivity) hb₀
  by_cases hsm : u < 1
  · apply (tiny hX hu hsm).trans
    nlinarith [mul_nonneg hc.le hb₁]
  let H := ⌊u⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa only [Nat.cast_one] using (not_lt.mp hsm))
  have hHr : (H:ℝ) ≤ u := Nat.floor_le hu.le
  have hHi : 0 < (H:ℝ) := by exact_mod_cast hH
  have hB : budget X H ≤ budget X u := by
    unfold budget
    gcongr
  have hU : X ≤ budget X u :=
    le_trans (le_mul_of_one_le_right hX0.le (Real.one_le_sqrt.mpr (not_lt.mp hsm))) hb₀
  have ih := errInt hX hHi
  have hconst : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Set.Icc X (2*X)) :=
    integrableOn_const (by simp)
  apply (setIntegral_mono_on (errInt hX hu) ((ih.const_mul 2).add hconst)
    measurableSet_Icc (fun x hx => sq_compare hHi.le hHr (Nat.lt_floor_add_one u)
      (hX0.le.trans hx.1))).trans
  change (∫ x in Set.Icc X (2*X), 2 * err H x ^ 2 + 2) ≤ _
  rw [integral_add (ih.const_mul 2) hconst, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  linarith [hb X H hX hH (hHr.trans huX), mul_le_mul_of_nonneg_left hB hc.le]

lemma budget_le {X u : ℝ} (hX : 0 < X) (hu : 0 < u) :
    budget X u ≤ X * Sf9C2.B X u ^ 2 := by
  have h1 : Real.sqrt u = (u^(1/4:ℝ))^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu.le]
    norm_num
  have h2 : u^2*X^(22/100:ℝ) = X*(u/X^(39/100:ℝ))^2 := by
    rw [div_pow, ← Real.rpow_mul_natCast hX.le,
      show (22/100:ℝ) = 1 - 39/100*(2:ℕ) by norm_num,
      Real.rpow_sub hX, Real.rpow_one]
    ring
  unfold budget Sf9C2.B
  rw [h1,h2,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hX.le
  nlinarith [show 0 ≤ (u^(1/4:ℝ)) * (u/X^(39/100:ℝ)) by positivity]

lemma real_bound (h : IntEstimate) : RealEstimate := by
  obtain ⟨C,hc,hb⟩ := from_integers h
  refine ⟨Real.sqrt C, by positivity, ?_⟩
  intro X u hX hu huX
  apply (hb X u hX hu huX).trans
  rw [mul_pow,Real.sq_sqrt hc.le,mul_left_comm X C]
  exact mul_le_mul_of_nonneg_left (budget_le (by linarith) hu) hc.le


lemma finish (h : IntEstimate) : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ (Z u : ℝ) (a : ℕ),
 2 ≤ Z → 0 < u → u ≤ Z → 1 ≤ a →
 let J := fun (x : ℝ) => Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊
 let B := u^(1/4:ℝ)+u/Z^(39/100:ℝ)
 Summable (fun d : ℕ => c a d/(d:ℝ)) ∧
 (∫ x in Set.Icc Z (2*Z), ((∑ n ∈ J x, (μ n)^2)-6*u/Real.pi^2)^2) ≤ Z*(C*B)^2 ∧
 (u ≤ Z/4 → (∫ x in Set.Icc (Z/2) Z, ((∑ n ∈ J x, v a n)-u*m a)^2)
    ≤ (Z/2)*(C*(a:ℝ)^ξ*B)^2)) := by
  intro v c m μ
  have hreal := real_bound h
  intro ξ hξ
  obtain ⟨K,hK,ht⟩ := Conjectures.TriangleLogSaving.Sf9Cut2 hreal ξ hξ
  obtain ⟨C,hC,hb⟩ := hreal
  refine ⟨C+K,by positivity,?_⟩
  intro Z u a hz hu huz ha J B
  have hz0 : 0 < Z := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(ht 4 1 a (by norm_num) (by norm_num) (by norm_num) ha).1, ?_, ?_⟩
  · apply (hb Z u hz hu huz).trans
    change Z * (C * B)^2 ≤ Z * ((C+K)*B)^2
    gcongr
    linarith
  · intro h4
    apply (ht Z u a hz hu h4 ha).2.trans
    gcongr
    linarith

end SquareWindow
end
