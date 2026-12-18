import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset
open scoped ComplexConjugate

namespace AR.MX6

theorem finite_cauchy_unit {s : Finset ℕ} {u v : ℕ → ℂ}
    (hu : ∑ n ∈ s, ‖u n‖ ^ 2 ≤ 1)
    (hv : ∑ n ∈ s, ‖v n‖ ^ 2 ≤ 1) :
    ∑ n ∈ s, ‖u n * v n‖ ≤ 1 := by
  simp only [norm_mul]
  have h := sum_mul_sq_le_sq_mul_sq s (fun n => ‖u n‖) (fun n => ‖v n‖)
  have hprod : (∑ n ∈ s, ‖u n‖ ^ 2) * (∑ n ∈ s, ‖v n‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = 1 := by ring
  nlinarith


theorem hankel_diagonal_bound {ι : Type*} {J : Finset ι} {c : ℕ → ℂ}
    {u v : ι → ℕ → ℂ} (T : ℕ)
    (hcoeff : ∀ n m, c (n + m + 1) = ∑ j ∈ J, u j n * v j m)
    (hu : ∀ j ∈ J, ∑ n ∈ range T, ‖u j n‖ ^ 2 ≤ 1)
    (hv : ∀ j ∈ J, ∑ n ∈ range T, ‖v j n‖ ^ 2 ≤ 1)
    (hv' : ∀ j ∈ J, ∑ n ∈ range T, ‖v j (n+1)‖ ^ 2 ≤ 1) :
    (∑ n ∈ range T, ‖c (2*n+1)‖) + (∑ n ∈ range T, ‖c (2*n+2)‖)
      ≤ 2 * (J.card : ℝ) := by
  have hodd : (∑ n ∈ range T, ‖c (2*n+1)‖) ≤ (J.card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ range T, ∑ j ∈ J, ‖u j n * v j n‖ := by
        apply sum_le_sum
        intro n _
        rw [show 2*n+1 = n+n+1 by omega, hcoeff]
        exact norm_sum_le _ _
      _ = ∑ j ∈ J, ∑ n ∈ range T, ‖u j n * v j n‖ := sum_comm
      _ ≤ ∑ _j ∈ J, (1 : ℝ) :=
        sum_le_sum fun j hj => finite_cauchy_unit (hu j hj) (hv j hj)
      _ = _ := by simp
  have heven : (∑ n ∈ range T, ‖c (2*n+2)‖) ≤ (J.card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ range T, ∑ j ∈ J, ‖u j n * v j (n+1)‖ := by
        apply sum_le_sum
        intro n _
        rw [show 2*n+2 = n+(n+1)+1 by omega, hcoeff]
        exact norm_sum_le _ _
      _ = ∑ j ∈ J, ∑ n ∈ range T, ‖u j n * v j (n+1)‖ := sum_comm
      _ ≤ ∑ _j ∈ J, (1 : ℝ) :=
        sum_le_sum fun j hj => finite_cauchy_unit (hu j hj) (hv' j hj)
      _ = _ := by simp
  linarith

theorem allpass_energy_identity (a s x : ℂ) :
    Complex.normSq (s - a * (conj a * s + x)) +
      (1 - Complex.normSq a) * Complex.normSq (conj a * s + x) =
    Complex.normSq x + (1 - Complex.normSq a) * Complex.normSq s := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem allpass_partial_energy {a : ℂ} (ha : ‖a‖ ≤ 1)
    {s x y : ℕ → ℂ} (hzero : s 0 = 0)
    (hs : ∀ n, s (n+1) = conj a * s n + x n)
    (hy : ∀ n, y n = s n - a * s (n+1)) (T : ℕ) :
    ∑ n ∈ range T, ‖y n‖ ^ 2 ≤ ∑ n ∈ range T, ‖x n‖ ^ 2 := by
  have hnorm : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have hid (n : ℕ) :
      ‖y n‖ ^ 2 + (1 - Complex.normSq a) * Complex.normSq (s (n+1)) =
      ‖x n‖ ^ 2 + (1 - Complex.normSq a) * Complex.normSq (s n) := by
    rw [hy n, hs n, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact allpass_energy_identity a (s n) (x n)
  have hsum : (∑ n ∈ range T, ‖y n‖ ^ 2) +
      (1 - Complex.normSq a) * Complex.normSq (s T) =
      ∑ n ∈ range T, ‖x n‖ ^ 2 := by
    induction T with
    | zero => simp [hzero]
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith [hid T]
  have hrem : 0 ≤ (1 - Complex.normSq a) * Complex.normSq (s T) :=
    mul_nonneg (sub_nonneg.mpr hnorm) (Complex.normSq_nonneg _)
  linarith

open PowerSeries

noncomputable def geom (a : ℂ) : PowerSeries ℂ := mk fun n => conj a ^ n

noncomputable def blaschke (a : ℂ) : PowerSeries ℂ := (X - C a) * geom a

theorem denom_geom (a : ℂ) :
    (1 - C (conj a) * X) * geom a = 1 := by
  ext n
  cases n with
  | zero => simp [sub_mul, mul_assoc, geom]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul,
      coeff_succ_X_mul, geom, coeff_mk, coeff_one, Nat.succ_ne_zero, ite_false]
    rw [pow_succ]
    ring

theorem blaschke_partial_energy {a : ℂ} (ha : ‖a‖ ≤ 1)
    (p : PowerSeries ℂ) (T : ℕ) :
    ∑ n ∈ range T, ‖coeff n (blaschke a * p)‖ ^ 2 ≤
      ∑ n ∈ range T, ‖coeff n p‖ ^ 2 := by
  let s : ℕ → ℂ := fun n => coeff n (X * (geom a * p))
  have hden : geom a * p - C (conj a) * (X * (geom a * p)) = p := by
    calc
      _ = ((1 - C (conj a) * X) * geom a) * p := by ring
      _ = p := by rw [denom_geom, one_mul]
  have hs (n : ℕ) : s (n+1) = conj a * s n + coeff n p := by
    have h := congrArg (coeff n) hden
    simp only [map_sub, coeff_C_mul] at h
    dsimp [s]
    rw [coeff_succ_X_mul]
    linear_combination h
  have hy (n : ℕ) : coeff n (blaschke a * p) = s n - a * s (n+1) := by
    have h : blaschke a * p = X * (geom a * p) - C a * (geom a * p) := by
      unfold blaschke
      ring
    rw [h, map_sub, coeff_C_mul]
    dsimp [s]
    rw [coeff_succ_X_mul]
  exact allpass_partial_energy ha (by simp [s]) hs hy T

noncomputable def kernel (a : ℂ) : PowerSeries ℂ :=
  C (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) * geom a

theorem kernel_coeff_sq {a : ℂ} (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖coeff n (kernel a)‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖a‖ ^ 2) ^ n := by
  have h : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  simp only [kernel, coeff_C_mul, geom, coeff_mk, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_conj, mul_pow, Real.sq_sqrt h]
  rw [← pow_mul, ← pow_mul]
  congr 2
  omega

theorem kernel_partial_energy {a : ℂ} (ha : ‖a‖ ≤ 1) (T : ℕ) :
    ∑ n ∈ range T, ‖coeff n (kernel a)‖ ^ 2 ≤ 1 := by
  have hid : ∑ n ∈ range T, ‖coeff n (kernel a)‖ ^ 2 = 1 - (‖a‖ ^ 2) ^ T := by
    induction T with
    | zero => simp
    | succ T ih => rw [sum_range_succ, ih, kernel_coeff_sq ha, pow_succ]; ring
  rw [hid]
  exact sub_le_self _ (pow_nonneg (sq_nonneg _) _)

theorem geom_mul_recurrence (a : ℂ) (p : PowerSeries ℂ) (n : ℕ) :
    coeff (n+1) (geom a * p) = conj a * coeff n (geom a * p) + coeff (n+1) p := by
  have h : geom a * p - C (conj a) * (X * (geom a * p)) = p := by
    calc
      _ = ((1 - C (conj a) * X) * geom a) * p := by ring
      _ = p := by rw [denom_geom, one_mul]
  have hh := congrArg (coeff (n+1)) h
  simp only [map_sub, coeff_C_mul, coeff_succ_X_mul] at hh
  linear_combination hh

theorem blaschke_mul_zero (a : ℂ) (p : PowerSeries ℂ) :
    coeff 0 (blaschke a * p) = -a * coeff 0 p := by
  simp [blaschke, sub_mul, mul_assoc, geom]

theorem blaschke_mul_succ (a : ℂ) (p : PowerSeries ℂ) (n : ℕ) :
    coeff (n+1) (blaschke a * p) =
      (1-a*conj a)*coeff n (geom a*p) - a*coeff (n+1) p := by
  simp only [blaschke, sub_mul, mul_assoc, map_sub, coeff_succ_X_mul, coeff_C_mul]
  rw [geom_mul_recurrence]
  ring

theorem blaschke_mul_recurrence (a : ℂ) (p : PowerSeries ℂ) (n : ℕ) :
    coeff (n+1) (blaschke a * p) = conj a * coeff n (blaschke a * p) +
      coeff n p - a * coeff (n+1) p := by
  cases n with
  | zero =>
    rw [blaschke_mul_succ, blaschke_mul_zero]
    simp [geom]
    ring
  | succ n =>
    rw [blaschke_mul_succ, blaschke_mul_succ, geom_mul_recurrence]
    ring

theorem kernel_product {a : ℂ} (ha : ‖a‖ ≤ 1) (p : PowerSeries ℂ) (n m : ℕ) :
    coeff n (kernel a) * coeff m (p * kernel a) =
      (1-a*conj a)*conj a^n*coeff m (geom a*p) := by
  have hh : (Real.sqrt (1-‖a‖^2) : ℂ)^2 = 1-a*conj a := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow,
      Real.sq_sqrt (by nlinarith [norm_nonneg a])]
    simp
  have hp : p * kernel a = C (Real.sqrt (1-‖a‖^2) : ℂ) * (geom a*p) := by
    unfold kernel
    ring
  rw [hp]
  simp only [kernel, coeff_C_mul, geom, coeff_mk]
  calc
    _ = (Real.sqrt (1-‖a‖^2) : ℂ)^2 * conj a^n *
        coeff m (mk (fun n => conj a^n) * p) := by ring
    _ = _ := by rw [hh]

theorem blaschke_shift (a : ℂ) (p : PowerSeries ℂ) (n m : ℕ) :
    coeff (n+m+1) (blaschke a*p) =
      coeff n (blaschke a * mk (fun i => coeff (i+m+1) p)) +
      (1-a*conj a)*conj a^n*coeff m (geom a*p) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_zero, mul_one, blaschke_mul_zero, coeff_mk]
    rw [blaschke_mul_succ]
    ring
  | succ n ih =>
    rw [show n+1+m+1 = (n+m+1)+1 by omega, blaschke_mul_recurrence, ih,
      blaschke_mul_recurrence]
    simp only [coeff_mk, pow_succ]
    rw [show n+1+m+1 = n+m+1+1 by omega]
    ring

theorem blaschke_hankel {a : ℂ} (ha : ‖a‖ ≤ 1) {r : ℕ}
    {p : PowerSeries ℂ} {u v : Fin r → PowerSeries ℂ}
    (h : ∀ n m, coeff (n+m+1) p = ∑ j, coeff n (u j) * coeff m (v j))
    (n m : ℕ) :
    coeff (n+m+1) (blaschke a*p) =
      coeff n (kernel a) * coeff m (p*kernel a) +
      ∑ j, coeff n (blaschke a*u j) * coeff m (v j) := by
  have ht : mk (fun i => coeff (i+m+1) p) = ∑ j, C (coeff m (v j)) * u j := by
    ext i
    simp only [coeff_mk, map_sum, coeff_C_mul]
    rw [h]
    apply sum_congr rfl
    intro j _
    ring
  rw [blaschke_shift, ht, mul_sum, map_sum, kernel_product ha]
  have he : (∑ j, coeff n (blaschke a * (C (coeff m (v j)) * u j))) =
      ∑ j, coeff n (blaschke a*u j) * coeff m (v j) := by
    apply sum_congr rfl
    intro j _
    rw [show blaschke a * (C (coeff m (v j)) * u j) =
      (blaschke a*u j) * C (coeff m (v j)) by ring, coeff_mul_C]
  rw [he, add_comm]

noncomputable def product : List ℂ → PowerSeries ℂ
  | [] => 1
  | a :: l => blaschke a * product l

theorem product_partial_energy (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1)
    (p : PowerSeries ℂ) (T : ℕ) :
    ∑ n ∈ range T, ‖coeff n (product l*p)‖^2 ≤ ∑ n ∈ range T, ‖coeff n p‖^2 := by
  induction l with
  | nil => simp [product]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ b ∈ l, ‖b‖ ≤ 1 := fun b hb => hl b (by simp [hb])
    calc
      _ = ∑ n ∈ range T, ‖coeff n (blaschke a*(product l*p))‖^2 := by
        simp only [product, mul_assoc]
      _ ≤ ∑ n ∈ range T, ‖coeff n (product l*p)‖^2 := blaschke_partial_energy ha _ _
      _ ≤ _ := ih ht

theorem product_hankel (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) :
    ∃ u v : Fin l.length → PowerSeries ℂ,
      (∀ j T, ∑ n ∈ range T, ‖coeff n (u j)‖^2 ≤ 1) ∧
      (∀ j T, ∑ n ∈ range T, ‖coeff n (v j)‖^2 ≤ 1) ∧
      ∀ n m, coeff (n+m+1) (product l) = ∑ j, coeff n (u j)*coeff m (v j) := by
  induction l with
  | nil =>
    refine ⟨Fin.elim0, Fin.elim0, (fun j => Fin.elim0 j), (fun j => Fin.elim0 j), ?_⟩
    intro n m
    simp [product]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ b ∈ l, ‖b‖ ≤ 1 := fun b hb => hl b (by simp [hb])
    obtain ⟨u, v, hu, hv, hc⟩ := ih ht
    refine ⟨Fin.cases (kernel a) (fun j => blaschke a*u j),
      Fin.cases (product l*kernel a) v, ?_, ?_, ?_⟩
    · intro j T
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using kernel_partial_energy ha T
      · exact (blaschke_partial_energy ha (u i) T).trans (hu i T)
    · intro j T
      refine Fin.cases ?_ (fun i => ?_) j
      · exact (product_partial_energy l ht (kernel a) T).trans (kernel_partial_energy ha T)
      · exact hv i T
    · intro n m
      simpa only [List.length_cons, product, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ] using
        blaschke_hankel ha hc n m

theorem product_constant_norm (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) :
    ‖coeff 0 (product l)‖ ≤ 1 := by
  have h := product_partial_energy l hl 1 1
  simp only [mul_one, range_one, sum_singleton, coeff_zero_one, norm_one, one_pow] at h
  nlinarith [norm_nonneg (coeff 0 (product l))]

theorem parity_sum (c : ℕ → ℂ) (T : ℕ) :
    (∑ n ∈ range (2*T+1), ‖c n‖) = ‖c 0‖ +
      (∑ n ∈ range T, ‖c (2*n+1)‖) + (∑ n ∈ range T, ‖c (2*n+2)‖) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2*(T+1)+1 = (2*T+1)+1+1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

theorem product_wiener_bound (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) (T : ℕ) :
    ∑ n ∈ range T, ‖coeff n (product l)‖ ≤ 1 + 2*(l.length : ℝ) := by
  obtain ⟨u, v, hu, hv, hc⟩ := product_hankel l hl
  have hv' (j : Fin l.length) : ∑ n ∈ range T, ‖coeff (n+1) (v j)‖^2 ≤ 1 := by
    have hh := hv j (T+1)
    rw [sum_range_succ'] at hh
    nlinarith [sq_nonneg ‖coeff 0 (v j)‖]
  have hd := hankel_diagonal_bound (J := (univ : Finset (Fin l.length)))
    (c := fun n => coeff n (product l)) T hc
    (fun j _ => hu j T) (fun j _ => hv j T) (fun j _ => hv' j)
  have hsum : ∑ n ∈ range T, ‖coeff n (product l)‖ ≤
      ∑ n ∈ range (2*T+1), ‖coeff n (product l)‖ := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  rw [parity_sum] at hsum
  have hz := product_constant_norm l hl
  simp only [card_univ, Fintype.card_fin] at hd
  linarith

theorem product_coeff_bound (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1)
    (p : PowerSeries ℂ) {M : ℝ} (hM : 0 ≤ M) (hp : ∀ n, ‖coeff n p‖ ≤ M) (n : ℕ) :
    ‖coeff n (product l*p)‖ ≤ (1+2*(l.length : ℝ))*M := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ i ∈ range (n+1), ‖coeff i (product l)*coeff (n-i) p‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n+1), ‖coeff i (product l)‖*M := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)
    _ = (∑ i ∈ range (n+1), ‖coeff i (product l)‖)*M := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (product_wiener_bound l hl (n+1)) hM

theorem product_append (l r : List ℂ) : product (l++r) = product l*product r := by
  induction l with
  | nil => simp [product]
  | cons a l ih => simp [product, ih, mul_assoc]

theorem square_product_coeff_bound (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1)
    (p : PowerSeries ℂ) {M : ℝ} (hM : 0 ≤ M) (hp : ∀ n, ‖coeff n p‖ ≤ M) (n : ℕ) :
    ‖coeff n ((product l)^2*p)‖ ≤ (1+4*(l.length : ℝ))*M := by
  have hh : ∀ a ∈ l++l, ‖a‖ ≤ 1 := by simpa using hl
  have h := product_coeff_bound (l++l) hh p hM hp n
  simp only [product_append, List.length_append, Nat.cast_add] at h
  rw [show (1 : ℝ)+2*((l.length : ℝ)+l.length) = 1+4*l.length by ring] at h
  simpa only [pow_two] using h

theorem product_summable_norm (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) :
    Summable (fun n => ‖coeff n (product l)‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (product_wiener_bound l hl)

theorem product_tsum_bound (l : List ℂ) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) :
    (∑' n, ‖coeff n (product l)‖) ≤ 1+2*(l.length : ℝ) :=
  Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (product_wiener_bound l hl)


end AR.MX6
