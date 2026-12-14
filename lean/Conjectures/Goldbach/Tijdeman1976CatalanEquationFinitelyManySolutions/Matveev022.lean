import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev008
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev017
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev019
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.MetricSpace.Bounded

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.GenBinom -/
section
open Polynomial Finset Real

namespace Matveev

variable (R : Type*) [Field R]

noncomputable def mBinom (k : ℕ) : R[X] :=
  C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (i : R))

noncomputable def genBinom (H l : ℕ) : R[X] :=
  mBinom R H ^ (l / H) * mBinom R (l % H)

variable {R}

lemma taylor_mBinom (k : ℕ) (w : R) :
    taylor w (mBinom R k) = C ((k.factorial : R)⁻¹) * ∏ i ∈ range k, (X + C (w + i)) := by
  rw [mBinom, taylor_mul, taylor_C]
  congr 1
  rw [← taylorAlgHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [taylorAlgHom_apply, taylor_apply, add_comp, X_comp, C_comp, add_assoc, ← C_add]

theorem sum_norm_coeff_prod_mul_pow_le (s : Multiset ℂ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∑ n ∈ range N, ‖((s.map fun a ↦ X - C a).prod).coeff n‖ * t ^ n ≤
      (s.map fun a ↦ t + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing N with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    rcases N with _ | N
    · simp
    · rw [sum_range_succ']
      simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    generalize (s.map fun a ↦ X - C a).prod = p at ih ⊢
    have hP0 : 0 ≤ (s.map fun a ↦ t + ‖a‖).prod :=
      Multiset.prod_nonneg (Multiset.forall_mem_map_iff.mpr fun b _ ↦ by positivity)
    
    have hX : ∑ n ∈ range N, ‖((X : ℂ[X]) * p).coeff n‖ * t ^ n ≤
        t * ∑ n ∈ range N, ‖p.coeff n‖ * t ^ n := by
      rcases N with _ | N
      · simp
      · rw [sum_range_succ', coeff_X_mul_zero, norm_zero, zero_mul, add_zero, mul_sum,
          sum_range_succ]
        have h3 : ∀ n ∈ range N, ‖((X : ℂ[X]) * p).coeff (n + 1)‖ * t ^ (n + 1) =
            t * (‖p.coeff n‖ * t ^ n) := fun n _ ↦ by rw [coeff_X_mul, pow_succ]; ring
        rw [sum_congr rfl h3]
        have : 0 ≤ t * (‖p.coeff N‖ * t ^ N) := by positivity
        linarith
    have h1 : ∀ n, ‖(((X : ℂ[X]) - C a) * p).coeff n‖ * t ^ n ≤
        ‖((X : ℂ[X]) * p).coeff n‖ * t ^ n + ‖a‖ * (‖p.coeff n‖ * t ^ n) := by
      intro n
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have h2 := norm_sub_le (((X : ℂ[X]) * p).coeff n) (a * p.coeff n)
      rw [norm_mul] at h2
      have ht' : 0 ≤ t ^ n := by positivity
      have h4 := mul_le_mul_of_nonneg_right h2 ht'
      linarith
    have hsum := sum_le_sum fun n (_ : n ∈ range N) ↦ h1 n
    rw [sum_add_distrib, ← mul_sum] at hsum
    have h5 := hX.trans (mul_le_mul_of_nonneg_left (ih N) ht)
    have h6 := mul_le_mul_of_nonneg_left (ih N) (norm_nonneg a)
    linarith

lemma pow_self_le_exp_mul_factorial (H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ) ^ H ≤ exp ((H : ℝ) - 1) * H.factorial := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((k : ℝ) + 1) / k) ^ k ≤ exp 1 := by
      have := add_one_le_exp (1 / (k : ℝ))
      calc (((k : ℝ) + 1) / k) ^ k = (1 / (k : ℝ) + 1) ^ k := by
            congr 1; field_simp; ring
        _ ≤ exp (1 / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) this k
        _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
    have h2 : ((k : ℝ) + 1) ^ k = (((k : ℝ) + 1) / k) ^ k * (k : ℝ) ^ k := by
      rw [div_pow]; field_simp
    push_cast
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    calc ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1)
        = (((k : ℝ) + 1) / k) ^ k * (k : ℝ) ^ k * ((k : ℝ) + 1) := by rw [h2]
      _ ≤ exp 1 * (exp ((k : ℝ) - 1) * k.factorial) * ((k : ℝ) + 1) := by
          gcongr
      _ = exp ((k : ℝ) + 1 - 1) * (((k : ℝ) + 1) * k.factorial) := by
          rw [show (k : ℝ) + 1 - 1 = 1 + ((k : ℝ) - 1) by ring, exp_add]; ring

def gbRoots (H l : ℕ) (w : ℂ) : Multiset ℂ :=
  (l / H) • (range H).val.map (fun i : ℕ ↦ -(w + i)) +
    (range (l % H)).val.map (fun i : ℕ ↦ -(w + i))

lemma card_gbRoots (H l : ℕ) (w : ℂ) : Multiset.card (gbRoots H l w) = l := by
  simp only [gbRoots, Multiset.card_add, Multiset.card_nsmul, Multiset.card_map, card_val,
    card_range]
  rw [mul_comm]; exact Nat.div_add_mod l H

lemma prod_X_add_C_eq (k : ℕ) (w : ℂ) :
    ∏ i ∈ range k, (X + C (w + i)) =
      (((range k).val.map (fun i : ℕ ↦ -(w + i))).map fun a ↦ X - C a).prod := by
  rw [Multiset.map_map, ← prod_eq_multiset_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [sub_eq_add_neg]

lemma taylor_genBinom (H l : ℕ) (w : ℂ) :
    taylor w (genBinom ℂ H l) =
      C (((H.factorial : ℂ))⁻¹ ^ (l / H) * ((l % H).factorial : ℂ)⁻¹) *
        ((gbRoots H l w).map fun a ↦ X - C a).prod := by
  rw [genBinom, taylor_mul, taylor_pow, taylor_mBinom, taylor_mBinom, gbRoots, Multiset.map_add,
    Multiset.prod_add, Multiset.map_nsmul, Multiset.prod_nsmul, ← prod_X_add_C_eq,
    ← prod_X_add_C_eq, mul_pow, C_mul, C_pow]
  ring

lemma multiset_prod_map_le_pow {s : Multiset ℂ} {f : ℂ → ℝ} {K : ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ f a) (hK : ∀ a ∈ s, f a ≤ K) :
    (s.map f).prod ≤ K ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have h1 := ih (fun b hb ↦ h0 b (Multiset.mem_cons_of_mem hb))
      (fun b hb ↦ hK b (Multiset.mem_cons_of_mem hb))
    have h2 : 0 ≤ (s.map f).prod :=
      Multiset.prod_nonneg (Multiset.forall_mem_map_iff.mpr fun b hb ↦
        h0 b (Multiset.mem_cons_of_mem hb))
    calc f a * (s.map f).prod ≤ K * K ^ Multiset.card s :=
          mul_le_mul (hK a (Multiset.mem_cons_self a s)) h1 h2
            ((h0 a (Multiset.mem_cons_self a s)).trans (hK a (Multiset.mem_cons_self a s)))
      _ = K ^ Multiset.card s * K := by ring

theorem sum_hasse_genBinom_le (H l : ℕ) (hH : 1 ≤ H) (c z : ℂ) :
    ∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖ ≤
      ((H : ℝ) + ‖c‖ * (‖z‖ + 1)) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) := by
  have hcoef : ∀ k, (hasseDeriv k (genBinom ℂ H l)).eval (c * z) =
      ((H.factorial : ℂ))⁻¹ ^ (l / H) * ((l % H).factorial : ℂ)⁻¹ *
        (((gbRoots H l (c * z)).map fun a ↦ X - C a).prod).coeff k := by
    intro k
    rw [← taylor_coeff, taylor_genBinom, coeff_C_mul]
  have hκ : ‖((H.factorial : ℂ))⁻¹ ^ (l / H) * ((l % H).factorial : ℂ)⁻¹‖ =
      1 / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) := by
    rw [norm_mul, norm_pow, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      one_div, mul_inv, inv_pow]
  have ht : (0 : ℝ) ≤ 1 + ‖c‖ := by positivity
  have hsum := sum_norm_coeff_prod_mul_pow_le (gbRoots H l (c * z)) ht (l + 1)
  have hprod : ((gbRoots H l (c * z)).map fun a ↦ (1 + ‖c‖) + ‖a‖).prod ≤
      ((H : ℝ) + ‖c‖ * (‖z‖ + 1)) ^ l := by
    refine (multiset_prod_map_le_pow (K := (H : ℝ) + ‖c‖ * (‖z‖ + 1))
      (fun a _ ↦ add_nonneg ht (norm_nonneg a)) fun a ha ↦ ?_).trans
      (le_of_eq (by rw [card_gbRoots]))
    
    have hi : ∃ i : ℕ, i < H ∧ a = -(c * z + i) := by
      simp only [gbRoots, Multiset.mem_add, Multiset.mem_map, mem_val, mem_range] at ha
      rcases ha with ha | ⟨i, hi, rfl⟩
      · have := Multiset.mem_of_mem_nsmul ha
        simp only [Multiset.mem_map, mem_val, mem_range] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, hi, rfl⟩
      · exact ⟨i, (Nat.mod_lt l (by omega)).trans_le' hi.le, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hi
    have hiR : (i : ℝ) + 1 ≤ H := by exact_mod_cast hi
    have h1 : ‖-(c * z + (i : ℂ))‖ ≤ ‖c‖ * ‖z‖ + i := by
      rw [norm_neg]
      calc ‖c * z + (i : ℂ)‖ ≤ ‖c * z‖ + ‖(i : ℂ)‖ := norm_add_le _ _
        _ = ‖c‖ * ‖z‖ + i := by rw [norm_mul, Complex.norm_natCast]
    nlinarith
  have hP : 0 ≤ ((gbRoots H l (c * z)).map fun a ↦ (1 + ‖c‖) + ‖a‖).prod :=
    Multiset.prod_nonneg (Multiset.forall_mem_map_iff.mpr fun b _ ↦ by positivity)
  have hfac : (0 : ℝ) < (H.factorial : ℝ) ^ (l / H) * (l % H).factorial := by positivity
  calc ∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖
      = (1 / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial)) *
          ∑ k ∈ range (l + 1),
            ‖(((gbRoots H l (c * z)).map fun a ↦ X - C a).prod).coeff k‖ * (1 + ‖c‖) ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hcoef, norm_mul, hκ]; ring
    _ ≤ (1 / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial)) *
          ((H : ℝ) + ‖c‖ * (‖z‖ + 1)) ^ l :=
        mul_le_mul_of_nonneg_left (hsum.trans hprod) (by positivity)
    _ = _ := by ring

lemma sum_range_mul_eq (H n : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ range (H * n), f l = ∑ lam ∈ range n, ∑ h ∈ range H, f (H * lam + h) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

lemma geom_inv_exp_le (n : ℕ) : ∑ i ∈ range n, (exp 1)⁻¹ ^ i ≤ exp 1 / (exp 1 - 1) := by
  have he : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hx : (exp 1)⁻¹ ≠ 1 := by
    intro h; have := inv_eq_one.mp h; linarith
  have hx1 : (exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hx0 : 0 < (exp 1)⁻¹ := by positivity
  rw [geom_sum_eq hx]
  have hpow : 0 ≤ (exp 1)⁻¹ ^ n := by positivity
  have h1 : ((exp 1)⁻¹ ^ n - 1) / ((exp 1)⁻¹ - 1) = (1 - (exp 1)⁻¹ ^ n) / (1 - (exp 1)⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  have h2 : exp 1 / (exp 1 - 1) = 1 / (1 - (exp 1)⁻¹) := by
    field_simp
  rw [h1, h2]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem sum_genBinom_hasse_le (H : ℕ) (hH : 1 ≤ H) (c z : ℂ) (L : ℕ) :
    ∑ l ∈ range (L + 1), (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
        ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖) /
      (exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / H)) ^ l ≤ exp 1 / (exp 1 - 1) * exp (H / exp 1) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have he := exp_pos 1
  set q := ‖c‖ * (‖z‖ + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  set g : ℕ → ℝ := fun l ↦ ((H : ℝ) / exp 1) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial)
    with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l ↦ by simp only [hg]; positivity
  
  have h1 : ∀ l, (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
        ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖) /
      (exp 1 * (1 + q / H)) ^ l ≤ g l := by
    intro l
    have hden : 0 < (exp 1 * (1 + q / H)) ^ l := by positivity
    have hfac : (0 : ℝ) < (H.factorial : ℝ) ^ (l / H) * (l % H).factorial := by positivity
    have hrw : ((H : ℝ) + q) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) /
        (exp 1 * (1 + q / H)) ^ l = g l := by
      have key : ((H : ℝ) + q) ^ l / (exp 1 * (1 + q / H)) ^ l = ((H : ℝ) / exp 1) ^ l := by
        rw [← div_pow]; congr 1; field_simp
      simp only [hg]
      calc ((H : ℝ) + q) ^ l / ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) /
            (exp 1 * (1 + q / H)) ^ l
          = (((H : ℝ) + q) ^ l / (exp 1 * (1 + q / H)) ^ l) /
              ((H.factorial : ℝ) ^ (l / H) * (l % H).factorial) := by ring
        _ = _ := by rw [key]
    rw [← hrw]
    exact div_le_div_of_nonneg_right (sum_hasse_genBinom_le H l hH c z) hden.le
  calc ∑ l ∈ range (L + 1), (∑ k ∈ range (l + 1), (1 + ‖c‖) ^ k *
        ‖(hasseDeriv k (genBinom ℂ H l)).eval (c * z)‖) / (exp 1 * (1 + q / H)) ^ l
      ≤ ∑ l ∈ range (L + 1), g l := sum_le_sum fun l _ ↦ h1 l
    _ ≤ ∑ l ∈ range (H * (L + 1)), g l :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_mul_of_pos_left _ hH))
          fun l _ _ ↦ hg0 l
    _ = ∑ lam ∈ range (L + 1), ∑ h ∈ range H, g (H * lam + h) := sum_range_mul_eq H (L + 1) g
    _ ≤ ∑ lam ∈ range (L + 1), (exp 1)⁻¹ ^ lam * exp (H / exp 1) := by
        refine sum_le_sum fun lam _ ↦ ?_
        have hgl : ∀ h ∈ range H, g (H * lam + h) =
            (((H : ℝ) / exp 1) ^ H / H.factorial) ^ lam * (((H : ℝ) / exp 1) ^ h / h.factorial) := by
          intro h hh
          have hh' : h < H := mem_range.mp hh
          have hdiv : (H * lam + h) / H = lam := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hh', add_zero]
          have hmod : (H * lam + h) % H = h := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hh']
          simp only [hg, hdiv, hmod]
          rw [pow_add, pow_mul, div_pow]
          ring
        rw [sum_congr rfl hgl, ← mul_sum]
        have hb : ((H : ℝ) / exp 1) ^ H / H.factorial ≤ (exp 1)⁻¹ := by
          have := pow_self_le_exp_mul_factorial H hH
          have hf : (0 : ℝ) < H.factorial := by positivity
          rw [div_pow, div_div, div_le_iff₀ (by positivity)]
          calc (H : ℝ) ^ H ≤ exp ((H : ℝ) - 1) * H.factorial := this
            _ = (exp 1)⁻¹ * (exp 1 ^ H * H.factorial) := by
                rw [← exp_nat_mul, mul_one, exp_sub, div_eq_mul_inv]; ring
        have hs : ∑ h ∈ range H, ((H : ℝ) / exp 1) ^ h / h.factorial ≤ exp (H / exp 1) :=
          sum_le_exp_of_nonneg (by positivity) H
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb lam) hs
          (sum_nonneg fun h _ ↦ by positivity) (by positivity)
    _ = (∑ lam ∈ range (L + 1), (exp 1)⁻¹ ^ lam) * exp (H / exp 1) := by rw [sum_mul]
    _ ≤ exp 1 / (exp 1 - 1) * exp (H / exp 1) :=
        mul_le_mul_of_nonneg_right (geom_inv_exp_le _) (by positivity)

end Matveev
end

/- Matveev.Multipowers -/
section
open MeasureTheory Finset

namespace Matveev

variable {ι : Type*} [Fintype ι]

lemma solidW0_measurable (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) : MeasurableSet (solidW0 ℓ A L η) := by
  have h1 : MeasurableSet {w : ι → ℝ | ∀ j, |w j| ≤ L / (2 * A j)} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) measurable_const
  have h2 : MeasurableSet {w : ι → ℝ | ‖∑ j, (w j : ℂ) * ℓ j‖ ≤ L / η} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h1.inter h2

lemma solidW0_bounded (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) :
    Bornology.IsBounded (solidW0 ℓ A L η) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ j, |L / (2 * A j)|, fun w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  exact (hw.1 j).trans ((le_abs_self _).trans
    (single_le_sum (f := fun j ↦ |L / (2 * A j)|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)))

theorem exists_L0 (Λ : AddSubgroup (ι → ℝ)) (hΛ : intLattice ι ≤ Λ)
    (hN : (intLattice ι).relIndex Λ ≠ 0) (ℓ : ι → ℂ) (A : ι → ℝ) (hA : ∀ j, 0 < A j)
    (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) (χ : ℕ) (hχ : χ = 1 ∨ χ = 2) (hreal : χ = 1 → ∀ j, (ℓ j).im = 0)
    {L η : ℝ} (hL : 0 < L) (hη : 2 / (Fintype.card ι : ℝ) ≤ η) (hn : 1 ≤ Fintype.card ι) :
    ∃ (L₀ : Finset (ι → ℝ)) (v₀ : ι → ℝ), v₀ ∈ L₀ ∧
      (∀ l ∈ L₀, l ∈ solidW0 ℓ A L η ∧ l - v₀ ∈ Λ) ∧
      ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ *
          ((intLattice ι).relIndex Λ * L ^ Fintype.card ι / ∏ j, A j) ≤ L₀.card ∧
      (L₀.card : ℝ) ≤ ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ *
          ((intLattice ι).relIndex Λ * L ^ Fintype.card ι / ∏ j, A j) + 1 := by
  classical
  set N := (intLattice ι).relIndex Λ with hNdef
  set V := ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ Fintype.card ι / ∏ j, A j) with hV
  set X := ((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (N * L ^ Fintype.card ι / ∏ j, A j) with hX
  have hXV : X = N * V := by rw [hX, hV]; ring
  have hΩ : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA j
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hη0 : 0 < ((Fintype.card ι : ℝ) / 2 * η)⁻¹ := by positivity
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count Λ hΛ hN (solidW0 ℓ A L η)
    (solidW0_measurable ℓ A L η) (solidW0_bounded ℓ A L η)
  have hvol := matveev1_lemma51 ℓ A hA hℓA χ hχ hreal hL hη
  
  have hXP : X ≤ P.card := by
    have h1 : (N : ENNReal) * ENNReal.ofReal V ≤ P.card :=
      (by gcongr : (N : ENNReal) * ENNReal.ofReal V ≤ N * volume (solidW0 ℓ A L η)).trans hcard
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast P.card, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [hXV]; exact h1
  
  have hX0 : 0 < X := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    rw [hXV]; positivity
  obtain ⟨L₀, hL₀P, hL₀card⟩ := exists_subset_card_eq (s := P) (n := ⌈X⌉₊)
    (Nat.ceil_le.mpr hXP)
  have hne : L₀.Nonempty := by
    rw [← card_pos, hL₀card]; exact Nat.ceil_pos.mpr hX0
  obtain ⟨v₁, hv₁⟩ := hne
  refine ⟨L₀, v₁, hv₁, fun l hl ↦ ⟨hPS (hL₀P hl), ?_⟩, ?_, ?_⟩
  · have h1 := hPΛ l (hL₀P hl)
    have h2 := hPΛ v₁ (hL₀P hv₁)
    have : l - v₁ = (l - v₀) - (v₁ - v₀) := by abel
    rw [this]; exact Λ.sub_mem h1 h2
  · rw [hL₀card]; exact Nat.le_ceil X
  · rw [hL₀card]; exact (Nat.ceil_lt_add_one hX0.le).le

noncomputable def Ls (Λ : AddSubgroup (ι → ℝ)) (L₀ : Finset (ι → ℝ)) (v₀ : ι → ℝ) (s : ℕ) :
    Finset (ι → ℝ) := by
  classical
  exact (L₀.image fun l ↦ ((2 : ℝ) ^ s)⁻¹ • l).filter fun l ↦ l - ((2 : ℝ) ^ s)⁻¹ • v₀ ∈ Λ

lemma mem_Ls {Λ : AddSubgroup (ι → ℝ)} {L₀ : Finset (ι → ℝ)} {v₀ : ι → ℝ} {s : ℕ}
    {l : ι → ℝ} :
    l ∈ Ls Λ L₀ v₀ s ↔ (∃ l₀ ∈ L₀, ((2 : ℝ) ^ s)⁻¹ • l₀ = l) ∧ l - ((2 : ℝ) ^ s)⁻¹ • v₀ ∈ Λ := by
  classical
  simp [Ls]

lemma vs_mem_Ls {Λ : AddSubgroup (ι → ℝ)} {L₀ : Finset (ι → ℝ)} {v₀ : ι → ℝ} (hv₀ : v₀ ∈ L₀)
    (s : ℕ) : ((2 : ℝ) ^ s)⁻¹ • v₀ ∈ Ls Λ L₀ v₀ s :=
  mem_Ls.mpr ⟨⟨v₀, hv₀, rfl⟩, by simp⟩

lemma two_smul_mem_Ls {Λ : AddSubgroup (ι → ℝ)} {L₀ : Finset (ι → ℝ)} {v₀ : ι → ℝ} {s : ℕ}
    {l : ι → ℝ} (hl : l ∈ Ls Λ L₀ v₀ (s + 1)) : (2 : ℝ) • l ∈ Ls Λ L₀ v₀ s := by
  obtain ⟨⟨l₀, hl₀, rfl⟩, hΛ⟩ := mem_Ls.mp hl
  refine mem_Ls.mpr ⟨⟨l₀, hl₀, ?_⟩, ?_⟩
  · rw [smul_smul, pow_succ]; congr 1; field_simp
  · have h2 : (2 : ℝ) • (((2 : ℝ) ^ (s + 1))⁻¹ • l₀) - ((2 : ℝ) ^ s)⁻¹ • v₀ =
        (2 : ℤ) • (((2 : ℝ) ^ (s + 1))⁻¹ • l₀ - ((2 : ℝ) ^ (s + 1))⁻¹ • v₀) := by
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, pow_succ]
      push_cast
      field_simp
    rw [h2]
    exact Λ.zsmul_mem hΛ 2

end Matveev
end

/- Matveev.Num191 -/
section
open Real

namespace Matveev

lemma exp_three_lt : exp 3 < 20.1 := by
  have h := Real.exp_one_lt_d9
  have h0 := exp_pos 1
  have e : exp 3 = exp 1 * exp 1 * exp 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  rw [e]
  have h1 : exp 1 * exp 1 < 2.7182818286 * 2.7182818286 := mul_lt_mul'' h h h0.le h0.le
  have h2 : exp 1 * exp 1 * exp 1 < 2.7182818286 * 2.7182818286 * 2.7182818286 :=
    mul_lt_mul'' h1 h (by positivity) h0.le
  linarith

lemma factorial_le_pow_of_le {k n : ℕ} (h : k ≤ n) : (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : k ^ k ≤ n ^ k := Nat.pow_le_pow_left h k
  exact_mod_cast h1.trans h2

lemma num191_lt {n ν : ℕ} (hn : 2 ≤ n) (hν : ν < n) {C D : ℝ} (hC : 15 ≤ C) (hD : 1 ≤ D) :
    ((ν + 1).factorial : ℝ) ^ 2 * (3 * exp 3) ^ ν * (5 * exp 3 * ((n : ℝ) + 1)) <
      2 ^ (n + 2) * D * C * 6 ^ (ν + 1) * (n : ℝ) ^ (5 * ν + 5) := by
  set t : ℝ := (n : ℝ) with ht
  have ht2 : (2 : ℝ) ≤ t := by rw [ht]; exact_mod_cast hn
  have he := exp_three_lt
  have he0 := exp_pos 3
  have hf : ((ν + 1).factorial : ℝ) ^ 2 ≤ t ^ (2 * ν + 2) := by
    have := factorial_le_pow_of_le (show ν + 1 ≤ n by omega)
    rw [show 2 * ν + 2 = (ν + 1) * 2 by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) this 2
  have h3 : (3 * exp 3) ^ ν ≤ 60.3 ^ ν := pow_le_pow_left₀ (by positivity) (by linarith) ν
  have h5 : 5 * exp 3 * (t + 1) ≤ 100.5 * (t + 1) := by nlinarith
  have h2n : (8 : ℝ) * 2 ^ ν ≤ 2 ^ (n + 2) := by
    calc (8 : ℝ) * 2 ^ ν = 2 ^ (ν + 3) := by ring
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht8 : (8 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht2 3; norm_num at this; linarith
  have ht3 : (8 : ℝ) ^ ν ≤ (t ^ 3) ^ ν := pow_le_pow_left₀ (by norm_num) ht8 ν
  have htt : 8 / 3 * (t + 1) ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 2)]
  have hsplit : t ^ (5 * ν + 5) = t ^ (2 * ν + 2) * (t ^ 3) ^ ν * t ^ 3 := by
    rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hpos : 0 < t ^ (2 * ν + 2) := by positivity
  calc ((ν + 1).factorial : ℝ) ^ 2 * (3 * exp 3) ^ ν * (5 * exp 3 * (t + 1))
      ≤ t ^ (2 * ν + 2) * 60.3 ^ ν * (100.5 * (t + 1)) := by gcongr
    _ < t ^ (2 * ν + 2) * 96 ^ ν * (1920 * (t + 1)) := by
        have h96 : (60.3 : ℝ) ^ ν ≤ 96 ^ ν := pow_le_pow_left₀ (by norm_num) (by norm_num) ν
        have hpos' : (0 : ℝ) < 60.3 ^ ν := by positivity
        have : (100.5 : ℝ) * (t + 1) < 1920 * (t + 1) := by nlinarith
        calc t ^ (2 * ν + 2) * 60.3 ^ ν * (100.5 * (t + 1))
            ≤ t ^ (2 * ν + 2) * 96 ^ ν * (100.5 * (t + 1)) := by gcongr
          _ < t ^ (2 * ν + 2) * 96 ^ ν * (1920 * (t + 1)) := by
              have : 0 < t ^ (2 * ν + 2) * 96 ^ ν := by positivity
              exact mul_lt_mul_of_pos_left (by linarith) this
    _ = (8 * 2 ^ ν) * 1 * 15 * (6 * 6 ^ ν) * (t ^ (2 * ν + 2) * 8 ^ ν * (8 / 3 * (t + 1))) := by
        rw [show (96 : ℝ) ^ ν = 2 ^ ν * 6 ^ ν * 8 ^ ν by
          rw [← mul_pow, ← mul_pow]; norm_num]
        ring
    _ ≤ 2 ^ (n + 2) * D * C * 6 ^ (ν + 1) * (t ^ (2 * ν + 2) * (t ^ 3) ^ ν * t ^ 3) := by
        rw [show (6 : ℝ) ^ (ν + 1) = 6 * 6 ^ ν by ring]
        gcongr
    _ = 2 ^ (n + 2) * D * C * 6 ^ (ν + 1) * t ^ (5 * ν + 5) := by rw [hsplit]

lemma pow_five_le_six_pow : ∀ m : ℕ, (m + 4) ^ 5 ≤ 6 ^ (m + 4) := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : (m + 5) ^ 5 + (5 * m ^ 5 + 95 * m ^ 4 + 710 * m ^ 3 + 2590 * m ^ 2 + 4555 * m + 3019)
        = 6 * (m + 4) ^ 5 := by ring
    have : 6 ^ (m + 1 + 4) = 6 * 6 ^ (m + 4) := by ring
    rw [show m + 1 + 4 = m + 5 by ring, show 6 ^ (m + 5) = 6 * 6 ^ (m + 4) by ring]
    omega

lemma factorial_succ_le (n : ℕ) : ((n + 1).factorial : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) ^ n := by
  rw [Nat.factorial_succ]; push_cast
  have := factorial_le_pow_of_le (le_refl n)
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma num191_eq1 {n : ℕ} (hn : 2 ≤ n) :
    ((n + 1).factorial : ℝ) * n.factorial * (2 * exp 3) ^ (n + 1) <
      2 ^ (n + 2) * 6 ^ n * (n : ℝ) ^ (5 * n + 2) := by
  have he := exp_three_lt
  have he0 := exp_pos 3
  have h2e : (2 * exp 3) ^ (n + 1) ≤ 40.2 ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rcases Nat.lt_or_ge n 3 with h | h
  · have : n = 2 := by omega
    subst this
    have : (2 * exp 3) ^ 3 ≤ 40.2 ^ 3 := h2e
    norm_num [Nat.factorial] at this ⊢
    linarith
  · set t : ℝ := (n : ℝ) with ht
    have ht3 : (3 : ℝ) ≤ t := by rw [ht]; exact_mod_cast h
    have hf1 := factorial_succ_le n
    have hf2 := factorial_le_pow_of_le (le_refl n)
    have h27 : (27 : ℝ) ^ n ≤ (t ^ 3) ^ n := by
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) ht3 3; norm_num at this; linarith
    have h8 : (8 : ℝ) ≤ 8 ^ n := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsplit : t ^ (5 * n + 2) = t ^ n * t ^ n * (t ^ 3) ^ n * t ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    have hpow : (324 : ℝ) ^ n = 8 ^ n * 40.5 ^ n := by rw [← mul_pow]; norm_num
    have h40 : (40.2 : ℝ) ^ n ≤ 40.5 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hA : 0 < t ^ n := by positivity
    calc ((n + 1).factorial : ℝ) * n.factorial * (2 * exp 3) ^ (n + 1)
        ≤ ((t + 1) * t ^ n) * t ^ n * 40.2 ^ (n + 1) := by gcongr
      _ = t ^ n * t ^ n * (40.2 * (t + 1)) * 40.2 ^ n := by ring
      _ < t ^ n * t ^ n * (32 * t ^ 2) * 40.5 ^ n := by
          have h1 : 40.2 * (t + 1) < 32 * t ^ 2 := by nlinarith
          have h2 : 0 < (40.2 : ℝ) ^ n := by positivity
          calc t ^ n * t ^ n * (40.2 * (t + 1)) * 40.2 ^ n
              < t ^ n * t ^ n * (32 * t ^ 2) * 40.2 ^ n := by
                have : 0 < t ^ n * t ^ n := by positivity
                exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 this) h2
            _ ≤ t ^ n * t ^ n * (32 * t ^ 2) * 40.5 ^ n := by gcongr
      _ = (t ^ n * t ^ n * t ^ 2 * 40.5 ^ n) * 32 := by ring
      _ ≤ (t ^ n * t ^ n * t ^ 2 * 40.5 ^ n) * (4 * 8 ^ n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (8 ^ n * 40.5 ^ n) * (t ^ n * t ^ n * t ^ 2) := by ring
      _ = 4 * (2 ^ n * 6 ^ n * 27 ^ n) * (t ^ n * t ^ n * t ^ 2) := by
          rw [show (8 : ℝ) ^ n * 40.5 ^ n = 2 ^ n * 6 ^ n * 27 ^ n by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num]
      _ = 4 * (2 ^ n * 6 ^ n) * (t ^ n * t ^ n * 27 ^ n * t ^ 2) := by ring
      _ ≤ 4 * (2 ^ n * 6 ^ n) * (t ^ n * t ^ n * (t ^ 3) ^ n * t ^ 2) := by gcongr
      _ = 2 ^ (n + 2) * 6 ^ n * t ^ (5 * n + 2) := by rw [hsplit]; ring

lemma xi0_le_sq {n κ : ℕ} (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    xi0 n κ ≤ 3.1 ^ n * (n : ℝ) ^ 2 / 2 := by
  unfold xi0
  rw [if_neg (by omega), if_neg (by omega)]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h31 : (0 : ℝ) < 3.1 ^ n := by positivity
  rcases hκ with rfl | rfl
  · simp only [pow_one, Nat.cast_one, div_one]
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    calc 3.1 ^ n * (n : ℝ) = 3.1 ^ n * n := rfl
      _ ≤ 3.1 ^ n * ((n : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left this h31.le
      _ = _ := by ring
  · norm_num

lemma num191_eq0 {n κ : ℕ} (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) {C : ℝ}
    (hC : 4.4 * (n : ℝ) + 7 ≤ C) :
    ((n + 1).factorial : ℝ) * n.factorial * ((n : ℝ) + 1) * ((n : ℝ) + 4) * (2 * exp 3) ^ n *
      xi0 n κ < 2 ^ (n + 2) * C * 6 ^ n * (n : ℝ) ^ (5 * n) := by
  have he := exp_three_lt
  have he0 := exp_pos 3
  have h2e : (2 * exp 3) ^ n ≤ 40.2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hxi := xi0_le_sq hn hκ
  have hxi0 : 0 ≤ xi0 n κ := (xi0_pos n κ hκ).le
  rcases Nat.lt_or_ge n 4 with h | h
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · have hl : ((2 + 1).factorial : ℝ) * (2 : ℕ).factorial * ((2 : ℕ) + 1 : ℝ) *
          ((2 : ℕ) + 4 : ℝ) * (2 * exp 3) ^ 2 * xi0 2 κ ≤ 216 * 40.2 ^ 2 * (3.1 ^ 2 * 4 / 2) := by
        have : xi0 2 κ ≤ 3.1 ^ 2 * 4 / 2 := by have := hxi; norm_num at this ⊢; linarith
        norm_num [Nat.factorial] at h2e this ⊢
        nlinarith
      have hr : 2 ^ (2 + 2) * 15.8 * 6 ^ 2 * ((2 : ℕ) : ℝ) ^ (5 * 2) ≤
          2 ^ (2 + 2) * C * 6 ^ 2 * ((2 : ℕ) : ℝ) ^ (5 * 2) := by
        have : (15.8 : ℝ) ≤ C := by norm_num at hC ⊢; linarith
        gcongr
      have : (216 : ℝ) * 40.2 ^ 2 * (3.1 ^ 2 * 4 / 2) < 2 ^ (2 + 2) * 15.8 * 6 ^ 2 *
          ((2 : ℕ) : ℝ) ^ (5 * 2) := by norm_num
      exact lt_of_le_of_lt hl (lt_of_lt_of_le this hr)
    · have hl : ((3 + 1).factorial : ℝ) * (3 : ℕ).factorial * ((3 : ℕ) + 1 : ℝ) *
          ((3 : ℕ) + 4 : ℝ) * (2 * exp 3) ^ 3 * xi0 3 κ ≤
          4032 * 40.2 ^ 3 * (3.1 ^ 3 * 9 / 2) := by
        have : xi0 3 κ ≤ 3.1 ^ 3 * 9 / 2 := by have := hxi; norm_num at this ⊢; linarith
        norm_num [Nat.factorial] at h2e this ⊢
        nlinarith
      have hr : 2 ^ (3 + 2) * 20.2 * 6 ^ 3 * ((3 : ℕ) : ℝ) ^ (5 * 3) ≤
          2 ^ (3 + 2) * C * 6 ^ 3 * ((3 : ℕ) : ℝ) ^ (5 * 3) := by
        have : (20.2 : ℝ) ≤ C := by norm_num at hC ⊢; linarith
        gcongr
      have : (4032 : ℝ) * 40.2 ^ 3 * (3.1 ^ 3 * 9 / 2) < 2 ^ (3 + 2) * 20.2 * 6 ^ 3 *
          ((3 : ℕ) : ℝ) ^ (5 * 3) := by norm_num
      exact lt_of_le_of_lt hl (lt_of_lt_of_le this hr)
  · set t : ℝ := (n : ℝ) with ht
    have ht4 : (4 : ℝ) ≤ t := by rw [ht]; exact_mod_cast h
    have hf1 := factorial_succ_le n
    have hf2 := factorial_le_pow_of_le (le_refl n)
    have hC' : (24 : ℝ) ≤ C := by linarith
    have h64 : (64 : ℝ) ^ n ≤ (t ^ 3) ^ n := by
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht4 3; norm_num at this; linarith
    have h5 : t ^ 5 ≤ 6 ^ n := by
      have := pow_five_le_six_pow (n - 4)
      rw [show n - 4 + 4 = n by omega] at this
      rw [ht]; exact_mod_cast this
    have hpoly : (t + 1) * (t + 1) * (t + 4) * t ^ 2 ≤ 4 * t ^ 5 := by
      have a1 : (t + 1) * (t + 1) ≤ 1.5625 * t ^ 2 := by nlinarith
      have a2 : t + 4 ≤ 2 * t := by linarith
      have h0 : 0 ≤ t ^ 2 := sq_nonneg t
      have h5' : 0 ≤ t ^ 5 := by positivity
      calc (t + 1) * (t + 1) * (t + 4) * t ^ 2 ≤ (1.5625 * t ^ 2) * (2 * t) * t ^ 2 := by
            gcongr
        _ = 3.125 * t ^ 5 := by ring
        _ ≤ 4 * t ^ 5 := by linarith
    have hsplit : t ^ (5 * n) = t ^ n * t ^ n * (t ^ 3) ^ n := by
      rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have hA : 0 < t ^ n * t ^ n := by positivity
    have hB : (0 : ℝ) < 124.62 ^ n := by positivity
    calc ((n + 1).factorial : ℝ) * n.factorial * (t + 1) * (t + 4) * (2 * exp 3) ^ n * xi0 n κ
        ≤ ((t + 1) * t ^ n) * t ^ n * (t + 1) * (t + 4) * 40.2 ^ n * (3.1 ^ n * t ^ 2 / 2) := by
          gcongr
      _ = t ^ n * t ^ n * ((t + 1) * (t + 1) * (t + 4) * t ^ 2) * 124.62 ^ n / 2 := by
          rw [show (124.62 : ℝ) ^ n = 40.2 ^ n * 3.1 ^ n by rw [← mul_pow]; norm_num]; ring
      _ ≤ t ^ n * t ^ n * (4 * 6 ^ n) * 124.62 ^ n / 2 := by
          have := mul_le_mul_of_nonneg_left (hpoly.trans (by linarith : 4 * t ^ 5 ≤ 4 * 6 ^ n))
            hA.le
          have := mul_le_mul_of_nonneg_right this hB.le
          linarith
      _ < 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * 64 ^ n) := by
          have e : (2 : ℝ) ^ n * 6 ^ n * 64 ^ n = 768 ^ n := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have h768 : (6 : ℝ) ^ n * 124.62 ^ n ≤ 768 ^ n := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have h6 : (0 : ℝ) < 6 ^ n := by positivity
          have key : t ^ n * t ^ n * (4 * 6 ^ n) * 124.62 ^ n / 2 ≤
              t ^ n * t ^ n * (2 * 768 ^ n) := by
            have : t ^ n * t ^ n * (4 * 6 ^ n) * 124.62 ^ n / 2 =
                t ^ n * t ^ n * (2 * (6 ^ n * 124.62 ^ n)) := by ring
            rw [this]; gcongr
          have key2 : t ^ n * t ^ n * (2 * 768 ^ n) < 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * 64 ^ n) := by
            have : 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * 64 ^ n) =
                t ^ n * t ^ n * (4 * C * 768 ^ n) := by rw [← e]; ring
            rw [this]
            have h7 : (0 : ℝ) < 768 ^ n := by positivity
            have : 2 * 768 ^ n < 4 * C * 768 ^ n := by nlinarith
            exact mul_lt_mul_of_pos_left this hA
          linarith
      _ ≤ 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * (t ^ 3) ^ n) := by
          have : 0 ≤ 4 * 2 ^ n * C * 6 ^ n := by positivity
          gcongr
      _ = 2 ^ (n + 2) * C * 6 ^ n * t ^ (5 * n) := by rw [hsplit]; ring

end Matveev
end

/- Matveev.ParamNumerics -/
section
open Real Finset

namespace Matveev

noncomputable def etaP (n κ : ℕ) : ℝ := exp (1 + ((n : ℝ) + 0.53) / κ)

noncomputable def xiP (n κ : ℕ) : ℝ :=
  8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * ((n : ℝ) + 1)) ^ (n + 1) *
    ((n : ℝ) / 2 * etaP n κ) ^ κ

noncomputable def eps0 (n κ : ℕ) : ℝ := 3 * (n : ℝ) ^ 3 / xiP n κ

noncomputable def eps1 (n κ : ℕ) : ℝ := xi0 n κ / (2 * xiP n κ)

noncomputable def eps2 (n : ℕ) : ℝ := (4 * ((n : ℝ) + 1) * (2.25 * n + 1.5 * log n + 13))⁻¹

noncomputable def xiCore (n : ℕ) : ℝ :=
  8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * ((n : ℝ) + 1)) ^ (n + 1) * exp n

lemma xiCore_pos (n : ℕ) : 0 < xiCore n := by unfold xiCore; positivity

lemma etaP_pos (n κ : ℕ) : 0 < etaP n κ := exp_pos _

lemma xiP_eq (n κ : ℕ) (hκ : κ ≠ 0) :
    xiP n κ = xiCore n * ((n : ℝ) / 2) ^ κ * exp (κ + 0.53) := by
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have h : etaP n κ ^ κ = exp n * exp (κ + 0.53) := by
    rw [etaP, ← exp_nat_mul, ← exp_add]; congr 1; field_simp; ring
  rw [xiP, xiCore, mul_pow ((n : ℝ) / 2) (etaP n κ) κ, h]; ring

lemma xiP_pos (n κ : ℕ) (hn : 1 ≤ n) : 0 < xiP n κ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold xiP; have := etaP_pos n κ; positivity

lemma xiCore_succ (n : ℕ) : 2 * exp 1 ^ 2 * xiCore n ≤ xiCore (n + 1) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfac0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1) with hq
  have hq1 := exp_one_le_pow_succ_div n
  rw [← hq] at hq1
  set X : ℝ := (2 * ((n : ℝ) + 1)) ^ (n + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : xiCore (n + 1) = 8 / (n.factorial : ℝ) * ((n : ℝ) + 3.1) * (2 * X) *
      q ^ (n + 2) * exp n * exp 1 := by
    have h4 : (2 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1) =
        2 * ((n : ℝ) + 1) * X * q ^ (n + 2) := by
      push_cast; rw [hX, hq, div_pow, mul_pow, mul_pow]; field_simp; ring
    rw [xiCore, h4, Nat.factorial_succ]
    push_cast
    rw [exp_add]
    field_simp
    ring
  rw [e1, xiCore, ← hX]
  calc 2 * exp 1 ^ 2 * (8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * X * exp n)
      = 8 / (n.factorial : ℝ) * ((n : ℝ) + 2.1) * (2 * X) * exp 1 * exp n * exp 1 := by ring
    _ ≤ 8 / (n.factorial : ℝ) * ((n : ℝ) + 3.1) * (2 * X) * q ^ (n + 2) * exp n * exp 1 := by
        gcongr; linarith

lemma le_xiCore {f : ℕ → ℝ} (h2 : f 2 ≤ xiCore 2)
    (hs : ∀ n, 2 ≤ n → f (n + 1) ≤ 2 * exp 1 ^ 2 * f n) {n : ℕ} (hn : 2 ≤ n) :
    f n ≤ xiCore n := by
  induction n, hn using Nat.le_induction with
  | base => exact h2
  | succ k hk ih =>
    calc f (k + 1) ≤ 2 * exp 1 ^ 2 * f k := hs k hk
      _ ≤ 2 * exp 1 ^ 2 * xiCore k := by gcongr
      _ ≤ xiCore (k + 1) := xiCore_succ k

lemma exp_one_sq_gt : (7.389 : ℝ) < exp 1 ^ 2 := by
  have := exp_one_gt_d9; nlinarith

lemma xiCore_two : 26000 ≤ xiCore 2 := by
  have h : exp ((2 : ℕ) : ℝ) = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [xiCore, h]
  have := exp_one_sq_gt
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  nlinarith

lemma two_exp_one_sq_ge : (14.7 : ℝ) ≤ 2 * exp 1 ^ 2 := by
  have := exp_one_sq_gt; linarith

lemma exp_053_le : exp 0.53 ≤ 1.77 := by
  have h := exp_bound_div_one_sub_of_interval (x := 0.1325) (by norm_num) (by norm_num)
  have e : exp 0.53 = exp 0.1325 ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [e]
  calc exp 0.1325 ^ 4 ≤ (1 / (1 - 0.1325)) ^ 4 := by gcongr
    _ ≤ 1.77 := by norm_num

lemma exp_153_ge : 4.5 ≤ exp 1.53 := by
  have h := quadratic_le_exp_of_nonneg (x := 0.53) (by norm_num)
  have e : exp 1.53 = exp 1 * exp 0.53 := by rw [← exp_add]; norm_num
  rw [e]
  have := exp_one_gt_d9
  nlinarith

lemma exp_2265_ge : 9 ≤ exp 2.265 := by
  have h := add_one_le_exp (0.265 : ℝ)
  have e : exp 2.265 = exp 1 ^ 2 * exp 0.265 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  rw [e]
  have := exp_one_sq_gt
  nlinarith

lemma etaP_ge (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : 9 ≤ etaP n κ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine exp_2265_ge.trans (exp_le_exp.mpr ?_)
  rcases hκ with rfl | rfl <;> norm_num <;> linarith

lemma xiP_ge (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    xiCore n * ((n : ℝ) / 2) * 4.5 ≤ xiP n κ := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc := xiCore_pos n
  have hκe : 4.5 ≤ exp ((κ : ℝ) + 0.53) :=
    exp_153_ge.trans (exp_le_exp.mpr (by rcases hκ with rfl | rfl <;> norm_num))
  have hpow : (n : ℝ) / 2 ≤ ((n : ℝ) / 2) ^ κ := by
    rcases hκ with rfl | rfl
    · simp
    · nlinarith
  rw [xiP_eq n κ (by rcases hκ with rfl | rfl <;> norm_num)]
  gcongr

lemma xiP_ge_1e5 (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : 100000 ≤ xiP n κ := by
  have h := xiP_ge n κ hn hκ
  have hc : xiCore 2 ≤ xiCore n := le_xiCore (f := fun _ ↦ xiCore 2) le_rfl
    (fun k _ ↦ le_mul_of_one_le_left (xiCore_pos 2).le (by have := two_exp_one_sq_ge; linarith)) hn
  have h2 := xiCore_two
  have hn' : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 26000 ≤ xiCore n * ((n : ℝ) / 2) := by nlinarith
  linarith

lemma eps1_eq (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ ≠ 0) :
    eps1 n κ = 3.1 ^ n * (2 ^ κ / κ) / (2 * xiCore n * exp (κ + 0.53)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have hc := (xiCore_pos n).ne'
  simp only [eps1, xiP_eq n κ hκ, xi0, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte,
    div_pow]
  field_simp

lemma eps1_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    eps1 n κ ≤ 3.1 ^ n / (4.5 * xiCore n) := by
  have hc := xiCore_pos n
  have hκe : 4.5 ≤ exp ((κ : ℝ) + 0.53) :=
    exp_153_ge.trans (exp_le_exp.mpr (by rcases hκ with rfl | rfl <;> norm_num))
  have h2κ : (2 : ℝ) ^ κ / κ = 2 := by rcases hκ with rfl | rfl <;> norm_num
  rw [eps1_eq n κ hn (by rcases hκ with rfl | rfl <;> norm_num), h2κ]
  have e : (3.1 : ℝ) ^ n * 2 / (2 * xiCore n * exp (κ + 0.53)) =
      3.1 ^ n / (exp (κ + 0.53) * xiCore n) := by field_simp
  rw [e]
  gcongr

lemma eps0_pos (n κ : ℕ) (hn : 1 ≤ n) : 0 < eps0 n κ := by
  have := xiP_pos n κ hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold eps0; positivity

lemma eps1_pos (n κ : ℕ) (hn : 1 ≤ n) (hκ : κ = 1 ∨ κ = 2) : 0 < eps1 n κ := by
  have := xiP_pos n κ hn
  have := xi0_pos n κ hκ
  unfold eps1; positivity

lemma eps2_pos (n : ℕ) (hn : 1 ≤ n) : 0 < eps2 n := by
  have : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold eps2; positivity

lemma eps0_decay (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    ((n : ℝ) + 1) * (n + 3) * eps0 n κ ≤ 0.004 := by
  have hf : 334 * (n : ℝ) ^ 2 * (n + 1) * (n + 3) ≤ xiCore n := by
    refine le_xiCore (f := fun n ↦ 334 * (n : ℝ) ^ 2 * (n + 1) * (n + 3)) ?_ ?_ hn
    · have := xiCore_two; norm_num; linarith
    · intro k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 := two_exp_one_sq_ge
      push_cast
      have hp : 0 ≤ 334 * (k : ℝ) ^ 2 * (k + 1) * (k + 3) := by positivity
      have : 334 * ((k : ℝ) + 1) ^ 2 * (k + 1 + 1) * (k + 1 + 3) ≤
          14.7 * (334 * (k : ℝ) ^ 2 * (k + 1) * (k + 3)) := by nlinarith
      nlinarith
  have hx := xiP_ge n κ hn hκ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxp := xiP_pos n κ (by omega)
  rw [eps0, ← mul_div_assoc, div_le_iff₀ hxp]
  have : 0 ≤ (n : ℝ) := by linarith
  nlinarith

lemma eps0_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : eps0 n κ ≤ 0.0003 := by
  have h := eps0_decay n κ hn hκ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := eps0_pos n κ (by omega)
  have h15 : (15 : ℝ) ≤ ((n : ℝ) + 1) * (n + 3) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h15 h0.le]

lemma eps1_decay (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    (n : ℝ) * (n + 1) * (n + 3) * eps1 n κ ≤ 0.012 := by
  have hf : 18.6 * (n : ℝ) * (n + 1) * (n + 3) * 3.1 ^ n ≤ xiCore n := by
    refine le_xiCore (f := fun n ↦ 18.6 * (n : ℝ) * (n + 1) * (n + 3) * 3.1 ^ n) ?_ ?_ hn
    · have := xiCore_two; norm_num; linarith
    · intro k hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 := two_exp_one_sq_ge
      push_cast
      have h31 : (0 : ℝ) < 3.1 ^ k := by positivity
      have hp : 0 ≤ 18.6 * (k : ℝ) * (k + 1) * (k + 3) * 3.1 ^ k := by positivity
      have : 18.6 * ((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 3) * 3.1 ^ (k + 1) ≤
          14.7 * (18.6 * (k : ℝ) * (k + 1) * (k + 3) * 3.1 ^ k) := by
        rw [pow_succ]
        have hq : 3.1 * (((k : ℝ) + 2) * (k + 4)) ≤ 14.7 * ((k : ℝ) * (k + 3)) := by nlinarith
        have : 3.1 * (((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 3)) ≤
            14.7 * ((k : ℝ) * (k + 1) * (k + 3)) := by
          calc 3.1 * (((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 3))
              = ((k : ℝ) + 1) * (3.1 * (((k : ℝ) + 2) * (k + 4))) := by ring
            _ ≤ ((k : ℝ) + 1) * (14.7 * ((k : ℝ) * (k + 3))) := by gcongr
            _ = 14.7 * ((k : ℝ) * (k + 1) * (k + 3)) := by ring
        nlinarith
      nlinarith
  have he := eps1_le n κ hn hκ
  have hc := xiCore_pos n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ (n : ℝ) * (n + 1) * (n + 3) := by positivity
  calc (n : ℝ) * (n + 1) * (n + 3) * eps1 n κ ≤ (n : ℝ) * (n + 1) * (n + 3) *
        (3.1 ^ n / (4.5 * xiCore n)) := mul_le_mul_of_nonneg_left he hp
    _ ≤ 0.012 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

lemma eps1_le_1e4 (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) : eps1 n κ ≤ 0.0001 := by
  have hf : 2223 * (3.1 : ℝ) ^ n ≤ xiCore n := by
    refine le_xiCore (f := fun n ↦ 2223 * (3.1 : ℝ) ^ n) ?_ ?_ hn
    · have := xiCore_two; norm_num; linarith
    · intro k hk
      have h2 := two_exp_one_sq_ge
      have h31 : (0 : ℝ) < 3.1 ^ k := by positivity
      simp only [pow_succ]
      nlinarith
  have he := eps1_le n κ hn hκ
  have hc := xiCore_pos n
  calc eps1 n κ ≤ 3.1 ^ n / (4.5 * xiCore n) := he
    _ ≤ 0.0001 := by rw [div_le_iff₀ (by positivity)]; nlinarith

lemma eps2_le (n : ℕ) (hn : 1 ≤ n) :
    eps2 n ≤ (4 * ((n : ℝ) + 1) * (2.25 * n + 13))⁻¹ := by
  have : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold eps2
  gcongr
  linarith

lemma eps2_mul_le (n : ℕ) (hn : 2 ≤ n) : (4 * (n : ℝ) + 4) * eps2 n ≤ 1 / 17.5 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := eps2_le n (by omega)
  have hp : 0 < 4 * ((n : ℝ) + 1) * (2.25 * n + 13) := by positivity
  calc (4 * (n : ℝ) + 4) * eps2 n ≤ (4 * (n : ℝ) + 4) * (4 * ((n : ℝ) + 1) * (2.25 * n + 13))⁻¹ :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / (2.25 * n + 13) := by field_simp
    _ ≤ 1 / 17.5 := by gcongr; linarith

lemma eps2_le_5e3 (n : ℕ) (hn : 2 ≤ n) : eps2 n ≤ 0.005 := by
  have h := eps2_mul_le n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := eps2_pos n (by omega)
  nlinarith

lemma key_numeric (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ) <
      2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_053_le
  have he0 := exp_pos 0.53
  have h2 := eps2_le_5e3 n hn
  have h20 := eps2_pos n (by omega)
  have h1 := eps1_decay n κ hn hκ
  have h10 := eps1_pos n κ (by omega) hκ
  have hη := etaP_ge n κ hn hκ
  have hηp := etaP_pos n κ
  have hκ1 : (1 : ℝ) ≤ κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκ2 : (κ : ℝ) ≤ 2 := by rcases hκ with rfl | rfl <;> norm_num
  
  have hne : 2 * (n : ℝ) * eps1 n κ ≤ 0.0016 := by
    have h15 : (15 : ℝ) ≤ ((n : ℝ) + 1) * (n + 3) := by nlinarith
    have : (n : ℝ) * eps1 n κ * 15 ≤ (n : ℝ) * (n + 1) * (n + 3) * eps1 n κ := by
      have h0 : (0 : ℝ) ≤ n * eps1 n κ := by positivity
      calc (n : ℝ) * eps1 n κ * 15 ≤ (n : ℝ) * eps1 n κ * (((n : ℝ) + 1) * (n + 3)) :=
            mul_le_mul_of_nonneg_left h15 h0
        _ = _ := by ring
    linarith
  have hkη : (κ : ℝ) / etaP n κ ≤ 2 / 9 := by
    rw [div_le_div_iff₀ hηp (by norm_num)]; nlinarith
  have hY : 2 * (n : ℝ) + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ ≤
      1.033 * (2 * n + 1 + 2 * κ) := by linarith
  have hY0 : 0 ≤ 2 * (n : ℝ) + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ := by positivity
  calc exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ)
      ≤ 1.77 * ((n : ℝ) + 2.1) * 1.01 * (1.033 * (2 * n + 1 + 2 * κ)) := by
        gcongr; linarith
    _ < 2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ) := by nlinarith

theorem eq121a (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    exp 0.53 * ((n : ℝ) + 2.1) * ((2 * n + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) *
        (1 + 2 * eps2 n) < 2 * ((n : ℝ) + 2) * ((2 * n + 1) / κ + 2) := by
  have h := key_numeric n κ hn hκ
  have hκ0 : (0 : ℝ) < κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκ2 : (κ : ℝ) ≤ 2 := by rcases hκ with rfl | rfl <;> norm_num
  have h10 := eps1_pos n κ (by omega) hκ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : κ * ((2 * (n : ℝ) + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) ≤
      2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ := by
    have : (κ : ℝ) * (n * eps1 n κ) ≤ 2 * (n * eps1 n κ) :=
      mul_le_mul_of_nonneg_right hκ2 (by positivity)
    have e : κ * ((2 * (n : ℝ) + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) =
        2 * n + 1 + 2 * κ + κ / etaP n κ + κ * (n * eps1 n κ) := by
      field_simp
    rw [e]; linarith
  have hr : κ * (2 * ((n : ℝ) + 2) * ((2 * n + 1) / κ + 2)) =
      2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ) := by field_simp
  have hp : 0 ≤ exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) := by
    have := eps2_pos n (by omega); positivity
  refine lt_of_mul_lt_mul_left ?_ hκ0.le
  rw [hr]
  calc (κ : ℝ) * (exp 0.53 * ((n : ℝ) + 2.1) *
          ((2 * n + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ) * (1 + 2 * eps2 n))
      = exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
          (κ * ((2 * n + 1) / κ + 2 + 1 / etaP n κ + n * eps1 n κ)) := by ring
    _ ≤ exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
          (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ) :=
        mul_le_mul_of_nonneg_left hm hp
    _ < _ := h

lemma exp_le_one_add_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : exp t ≤ 1 + 2 * t := by
  have h := exp_bound_div_one_sub_of_interval h0 (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem eq121b (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    (1 + 2 * eps2 n) * ((1 + eps0 n κ) * (1 + n * eps1 n κ)) ^ (n + 1) *
        ((n : ℝ) + 2 + 2 * n * eps2 n + 3 * n * eps1 n κ) < (n : ℝ) + 2.1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set e0 := eps0 n κ with he0
  set e1 := eps1 n κ with he1
  set e2 := eps2 n with he2
  have h00 : 0 < e0 := eps0_pos n κ (by omega)
  have h10 : 0 < e1 := eps1_pos n κ (by omega) hκ
  have h20 : 0 < e2 := eps2_pos n (by omega)
  have hd0 := eps0_decay n κ hn hκ
  have hd1 := eps1_decay n κ hn hκ
  have h2m := eps2_mul_le n hn
  have h25 := eps2_le_5e3 n hn
  
  set t := ((n : ℝ) + 1) * (e0 + n * e1) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht3 : t * ((n : ℝ) + 3) ≤ 0.016 := by
    have : t * ((n : ℝ) + 3) = ((n : ℝ) + 1) * (n + 3) * e0 + (n : ℝ) * (n + 1) * (n + 3) * e1 := by
      rw [ht]; ring
    linarith
  have ht1 : t ≤ 0.0032 := by nlinarith
  have hne1 : (n : ℝ) * e1 ≤ t / 3 := by
    have : (n : ℝ) * e1 * 3 ≤ (n : ℝ) * e1 * (n + 1) := by
      have : (0 : ℝ) ≤ n * e1 := by positivity
      nlinarith
    have : (n : ℝ) * e1 * ((n : ℝ) + 1) ≤ t := by rw [ht]; nlinarith
    linarith
  
  have hQ : ((1 + e0) * (1 + n * e1)) ^ (n + 1) ≤ 1 + 2 * t := by
    have h1 : (1 + e0) * (1 + n * e1) ≤ exp (e0 + n * e1) := by
      rw [exp_add]
      have := add_one_le_exp e0
      have := add_one_le_exp ((n : ℝ) * e1)
      have : (0 : ℝ) ≤ n * e1 := by positivity
      gcongr <;> linarith
    calc ((1 + e0) * (1 + n * e1)) ^ (n + 1) ≤ exp (e0 + n * e1) ^ (n + 1) := by
          gcongr
      _ = exp t := by rw [← exp_nat_mul, ht]; push_cast; ring_nf
      _ ≤ 1 + 2 * t := exp_le_one_add_two_mul ht0 (by linarith)
  
  have hP : (1 + 2 * e2) * ((n : ℝ) + 2 + 2 * n * e2) ≤ (n : ℝ) + 2.0575 := by
    have e : (1 + 2 * e2) * ((n : ℝ) + 2 + 2 * n * e2) =
        n + 2 + (4 * n + 4) * e2 + 4 * n * e2 ^ 2 := by ring
    have : 4 * (n : ℝ) * e2 ^ 2 ≤ (4 * n + 4) * e2 * 0.005 := by
      have : 4 * (n : ℝ) * e2 ≤ (4 * n + 4) * e2 := by nlinarith
      nlinarith
    rw [e]; nlinarith
  have hR : (1 + 2 * e2) * (3 * n * e1) ≤ 1.01 * t := by
    have : (0 : ℝ) ≤ n * e1 := by positivity
    nlinarith
  have hQ0 : 0 ≤ ((1 + e0) * (1 + n * e1)) ^ (n + 1) := by positivity
  calc (1 + 2 * e2) * ((1 + e0) * (1 + n * e1)) ^ (n + 1) * ((n : ℝ) + 2 + 2 * n * e2 + 3 * n * e1)
      = ((1 + e0) * (1 + n * e1)) ^ (n + 1) *
          ((1 + 2 * e2) * ((n : ℝ) + 2 + 2 * n * e2) + (1 + 2 * e2) * (3 * n * e1)) := by ring
    _ ≤ (1 + 2 * t) * ((n : ℝ) + 2.0575 + 1.01 * t) := by
        gcongr
    _ < (n : ℝ) + 2.1 := by nlinarith

lemma Cn_mul_eq (n κ : ℕ) (hκ : κ ≠ 0) :
    Cn n κ * (κ * ((n : ℝ) + 2.1) * exp 0.53) =
      2 ^ (n + 2) * (2 * n + 1 + 2 * κ) * (n + 2) * xiP n κ := by
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h4 : (4 * ((n : ℝ) + 1)) ^ (n + 1) = 2 ^ (n + 1) * (2 * ((n : ℝ) + 1)) ^ (n + 1) := by
    rw [← mul_pow]; ring
  have he : exp ((κ : ℝ) + 0.53) = exp 1 ^ κ * exp 0.53 := by
    rw [exp_add, ← exp_nat_mul, mul_one]
  have hen : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_nat_mul, mul_one]
  rw [xiP_eq n κ hκ, Cn, xiCore, h4, he, hen, mul_pow]
  field_simp
  ring

theorem delta2_numeric (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    2 ^ (n + 1) / κ * ((1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * n * eps1 n κ + κ / etaP n κ + 2 * κ)) * xiP n κ < Cn n κ := by
  have hκ0 : (0 : ℝ) < κ := by rcases hκ with rfl | rfl <;> norm_num
  have h := key_numeric n κ hn hκ
  have hC := Cn_mul_eq n κ (by rcases hκ with rfl | rfl <;> norm_num)
  have hx := xiP_pos n κ (by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hF : 0 < κ * ((n : ℝ) + 2.1) * exp 0.53 := by positivity
  rw [← mul_lt_mul_iff_of_pos_right hF, hC]
  have e : 2 ^ (n + 1) / κ * ((1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * n * eps1 n κ + κ / etaP n κ + 2 * κ)) * xiP n κ *
          (κ * ((n : ℝ) + 2.1) * exp 0.53) =
      2 ^ (n + 1) * xiP n κ * (exp 0.53 * ((n : ℝ) + 2.1) * (1 + 2 * eps2 n) *
        (2 * n + 1 + 2 * κ + 2 * n * eps1 n κ + κ / etaP n κ)) := by
    field_simp; ring
  rw [e]
  have e2 : (2 : ℝ) ^ (n + 2) * (2 * n + 1 + 2 * κ) * (n + 2) * xiP n κ =
      2 ^ (n + 1) * xiP n κ * (2 * ((n : ℝ) + 2) * (2 * n + 1 + 2 * κ)) := by ring
  rw [e2]
  exact mul_lt_mul_of_pos_left h (by positivity)

end Matveev
end
