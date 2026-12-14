import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev011
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev014
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev015
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.PsiRecurrence -/
section
open Finset Real
open ArithmeticFunction hiding log

namespace Matveev

namespace RS12

open PackedCheck

noncomputable def T (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, log n

lemma T_eq (N : ℕ) : T N = ∑ m ∈ Ioc 0 N, Λ m * ((N / m : ℕ) : ℝ) := by
  rw [T, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  rfl

lemma T_div {N d : ℕ} (hd : 0 < d) :
    T (N / d) = ∑ m ∈ Ioc 0 N, Λ m * ((N / m / d : ℕ) : ℝ) := by
  rw [T_eq]
  have e : ∀ m, N / d / m = N / m / d := fun m ↦ Nat.div_right_comm N d m
  simp only [e]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N d)) fun m hm hm' ↦ ?_
  have hlt : N / d < m := by
    by_contra h
    exact hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, not_lt.mp h⟩)
  rw [← e, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

lemma sum_T (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) (N : ℕ) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum =
      ∑ m ∈ Ioc 0 N, Λ m * ((E l (N / m) : ℤ) : ℝ) := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs),
      T_div (hl t List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [E, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

lemma psi_nat (N : ℕ) : Chebyshev.psi N = ∑ m ∈ Ioc 0 N, Λ m := by
  rw [Chebyshev.psi, Nat.floor_natCast]

lemma weights_spec : (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ 360360) ∧
    ((weights neg pos).map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum = 0 :=
  ⟨(checkAt_sound check_weights).1, (checkAt_sound check_weights).2.1⟩

theorem psi_sub_le (N : ℕ) : 1000000 * (Chebyshev.psi N - Chebyshev.psi (N / 60 : ℕ)) ≤
    ((weights neg pos).map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum := by
  rw [sum_T _ fun t ht ↦ (weights_spec.1 t ht).1, psi_nat, psi_nat,
    ← sum_Ioc_consecutive _ (Nat.zero_le (N / 60)) (Nat.div_le_self N 60), add_sub_cancel_left,
    ← sum_Ioc_consecutive _ (Nat.zero_le (N / 60)) (Nat.div_le_self N 60), mul_sum]
  have h1 : 0 ≤ ∑ m ∈ Ioc 0 (N / 60), Λ m * ((E (weights neg pos) (N / m) : ℤ) : ℝ) :=
    sum_nonneg fun m _ ↦ mul_nonneg vonMangoldt_nonneg (Int.cast_nonneg (E_nonneg _))
  have h2 : ∑ m ∈ Ioc (N / 60) N, 1000000 * Λ m ≤
      ∑ m ∈ Ioc (N / 60) N, Λ m * ((E (weights neg pos) (N / m) : ℤ) : ℝ) := by
    refine sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hlo : 1 ≤ N / m := (Nat.one_le_div_iff hm0).mpr hm2
    have hhi : N / m < 60 := by
      rw [Nat.div_lt_iff_lt_mul hm0, mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mp hm1
    have hE : (1000000 : ℝ) ≤ ((E (weights neg pos) (N / m) : ℤ) : ℝ) := by
      exact_mod_cast le_E hlo hhi
    rw [mul_comm (1000000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hE vonMangoldt_nonneg
  linarith

lemma abs_T_sub_le {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    |T (N / d) - ((N / d : ℝ) * log (N / d) - N / d)| ≤ log N + 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN : (0 : ℝ) < N := hd'.trans_le (Nat.cast_le.mpr hdN)
  have hy : (1 : ℝ) ≤ N / d := (one_le_div hd').mpr (Nat.cast_le.mpr hdN)
  have hT : T (N / d) = ∑ n ∈ Ioc 0 ⌊(N / d : ℝ)⌋₊, log n := by
    rw [T, Nat.floor_div_eq_div]
  have hle : log (N / d : ℝ) ≤ log N :=
    log_le_log (by positivity) (div_le_self hN.le (by exact_mod_cast hd))
  have h1 := sum_log_le hy
  have h2 := le_sum_log hy
  rw [hT, abs_le]
  constructor <;> linarith

lemma sum_main (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) {N : ℕ} (hN : 0 < N) :
    (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum =
      (N * log N - N) * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum -
        N * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  induction l with
  | nil => simp
  | cons t l ih =>
    have hd : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hl t List.mem_cons_self).ne'
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs), log_div hN' hd]
    field_simp
    ring

lemma sum_T_le (l : List (ℕ × ℤ)) {N : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ≤ N) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum ≤
      (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum +
        ((l.map fun t ↦ |t.2|).sum : ℤ) * (log N + 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨hd, hdN⟩ := hl t List.mem_cons_self
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    have h2 := abs_T_sub_le hd hdN
    have h3 : (t.2 : ℝ) * (T (N / t.1) - ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)) ≤
        |(t.2 : ℝ)| * (log N + 1) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs]
    rw [add_mul]
    linarith

def ex (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => if d % p = 0 then ex p k (d / p) + 1 else 0

def smooth (d : ℕ) : ℕ :=
  2 ^ ex 2 16 d * 3 ^ ex 3 16 d * 5 ^ ex 5 16 d * 7 ^ ex 7 16 d * 11 ^ ex 11 16 d * 13 ^ ex 13 16 d

lemma weights_smooth : ∀ t ∈ weights neg pos, smooth t.1 = t.1 := by decide +kernel

lemma log_smooth (d : ℕ) : log (smooth d) = ex 2 16 d * log 2 + ex 3 16 d * log 3 +
    ex 5 16 d * log 5 + ex 7 16 d * log 7 + ex 11 16 d * log 11 + ex 13 16 d * log 13 := by
  unfold smooth
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow]

def coef (p : ℕ) (l : List (ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ) * (ex p 16 t.1 : ℤ)).sum

lemma coefs : coef 2 (weights neg pos) = -139608067328 ∧ coef 3 (weights neg pos) = -84098083725 ∧
    coef 5 (weights neg pos) = -39896746735 ∧ coef 7 (weights neg pos) = -23873004470 ∧
    coef 11 (weights neg pos) = -20353713963 ∧ coef 13 (weights neg pos) = -6744808005 := by
  decide +kernel

lemma abs_sum : ((weights neg pos).map fun t ↦ |t.2|).sum ≤ 169200000 := by decide +kernel

lemma sum_log_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360)
    (hs : ∀ t ∈ l, smooth t.1 = t.1) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum =
      coef 2 l * log 2 + coef 3 l * log 3 + coef 5 l * log 5 + coef 7 l * log 7 +
        coef 11 l * log 11 + coef 13 l * log 13 := by
  induction l with
  | nil => simp [coef]
  | cons t l ih =>
    have h1 := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
      fun s h ↦ hs s (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    have hlog := log_smooth t.1
    rw [hs t List.mem_cons_self] at hlog
    simp only [coef, List.map_cons, List.sum_cons] at h1 ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, h1, hq, hlog]
    ring

lemma sum_inv_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum =
      (((l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, h1, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq]
    ring

lemma log_le_of_pow_le {p k m : ℕ} (hp : 0 < p) (h : p ^ k ≤ 2 ^ m) :
    (k : ℝ) * log p ≤ m * log 2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos hp' k) (by exact_mod_cast h)

lemma slope_le : -((weights neg pos).map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum ≤ 1015600 := by
  have h := sum_log_eq _ weights_spec.1 weights_smooth
  obtain ⟨c2, c3, c5, c7, c11, c13⟩ := coefs
  rw [c2, c3, c5, c7, c11, c13] at h
  push_cast at h
  have l2 := log_two_lt_d9
  have l3 := log_three_lt_d9
  have l5 := log_five_lt_d9
  have l7 : (26 : ℝ) * log 7 ≤ 73 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 7) (k := 26) (m := 73) (by norm_num) (by norm_num)
  have l11 : (37 : ℝ) * log 11 ≤ 128 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 11) (k := 37) (m := 128) (by norm_num) (by norm_num)
  have l13 : (57 : ℝ) * log 13 ≤ 211 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 13) (k := 57) (m := 211) (by norm_num) (by norm_num)
  linarith

theorem psi_recurrence {N : ℕ} (hN : 360360 ≤ N) :
    Chebyshev.psi N ≤ Chebyshev.psi (N / 60 : ℕ) + 1.0156 * N + 169.2 * (log N + 1) := by
  have hN0 : 0 < N := by omega
  have h1 := psi_sub_le N
  have h2 := sum_T_le (weights neg pos) (N := N) fun t ht ↦
    ⟨(weights_spec.1 t ht).1,
      (Nat.le_of_dvd (by norm_num) (weights_spec.1 t ht).2).trans hN⟩
  have h3 := sum_main (weights neg pos) (fun t ht ↦ (weights_spec.1 t ht).1) hN0
  have h4 := sum_inv_eq (weights neg pos) weights_spec.1
  rw [weights_spec.2, Int.cast_zero] at h4
  have h5 : ((weights neg pos).map fun t ↦ (t.2 : ℝ) / t.1).sum = 0 :=
    (mul_eq_zero.mp h4).resolve_left (by norm_num)
  rw [h5, mul_zero, zero_sub] at h3
  have h6 : (N : ℝ) * -((weights neg pos).map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum ≤
      N * 1015600 := mul_le_mul_of_nonneg_left slope_le (Nat.cast_nonneg N)
  have hlog : 0 ≤ log N + 1 := by
    have : 0 ≤ log N := log_natCast_nonneg N
    linarith
  have h7 : ((((weights neg pos).map fun t ↦ |t.2|).sum : ℤ) : ℝ) * (log N + 1) ≤
      169200000 * (log N + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast abs_sum) hlog
  rw [h3] at h2
  linarith

theorem psi_le_of_finite (hfin : ∀ n ≤ 500000, Chebyshev.psi (n : ℕ) ≤ 1.03883 * n) (n : ℕ) :
    Chebyshev.psi n ≤ 1.03883 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 500000 with hn | hn
    · exact hfin n hn
    · have h1 := psi_recurrence (show 360360 ≤ n by omega)
      have h2 := ih (n / 60) (by omega)
      have h3 : ((n / 60 : ℕ) : ℝ) ≤ n / 60 := by
        have := Nat.cast_div_le (α := ℝ) (m := n) (n := 60)
        simpa using this
      have hn' : (500000 : ℝ) < n := by exact_mod_cast hn
      
      have h4 : log n ≤ log 500000 + (n / 500000 - 1) := by
        have hpos : (0 : ℝ) < n / 500000 := by positivity
        have e : log (n / 500000 : ℝ) = log n - log 500000 :=
          log_div (by positivity) (by norm_num)
        have := log_le_sub_one_of_pos hpos
        linarith
      have h5 : log (500000 : ℝ) = 5 * log 2 + 6 * log 5 := by
        rw [show (500000 : ℝ) = 2 ^ 5 * 5 ^ 6 by norm_num, log_mul (by norm_num) (by norm_num),
          log_pow, log_pow]
        norm_num
      have l2 := log_two_lt_d9
      have l5 := log_five_lt_d9
      linarith

end RS12

end Matveev
end

/- Matveev.SiegelWeighted -/
section
open NumberField Module Matrix Finset

namespace Matveev.SiegelBV

variable {K : Type*} [Field K] [NumberField K] {J : Type*} [Fintype J]

lemma wLen_le_pow (q : J → ℝ) (p : J → 𝓞 K) (hp : p ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ σ : K →+* ℂ, ∑ j, ‖σ (p j) / (q j : ℂ)‖ ^ 2 ≤ s ^ 2) :
    wLen (fun j ↦ (q j)⁻¹) (fun j ↦ (p j : K)) ≤ s ^ finrank ℚ K := by
  rw [wLen_eq _ p hp, ← Embeddings.card K ℂ, ← card_univ, ← prod_const]
  have h1 : ∏ σ : K →+* ℂ, √(∑ j, ‖σ (p j) * (((q j)⁻¹ : ℝ) : ℂ)‖ ^ 2) ≤ ∏ _σ : K →+* ℂ, s := by
    refine prod_le_prod₀ (fun σ _ ↦ Real.sqrt_nonneg _) fun σ _ ↦ ?_
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hs)
    refine le_trans (le_of_eq ?_) (h σ)
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  have hne : Ideal.span (Set.range p) ≠ ⊥ := fun h0 ↦ hp <| by
    funext j
    have : p j ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨j, rfl⟩
    rw [h0] at this
    simpa using this
  have h2 : ((Ideal.span (Set.range p)).absNorm : ℝ)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hne)
  calc _ ≤ (∏ σ : K →+* ℂ, √(∑ j, ‖σ (p j) * (((q j)⁻¹ : ℝ) : ℂ)‖ ^ 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left h2 (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h1

lemma exists_integral (a : J → K) :
    ∃ (n : ℕ) (a' : J → 𝓞 K), n ≠ 0 ∧ ∀ j, (a' j : K) = (n : K) * a j := by
  classical
  choose n hn b hb _ using fun j ↦
    exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (a j)
  refine ⟨∏ j, n j, fun j ↦ ((∏ i ∈ univ.erase j, n i : ℕ) : 𝓞 K) * b j,
    prod_ne_zero_iff.mpr fun j _ ↦ hn j, fun j ↦ ?_⟩
  rw [← mul_prod_erase univ n (mem_univ j)]
  have h : ((((∏ i ∈ univ.erase j, n i : ℕ) : 𝓞 K) * b j : 𝓞 K) : K) =
      ((∏ i ∈ univ.erase j, n i : ℕ) : K) * (b j : K) := by
    push_cast
    rfl
  rw [h, ← hb j]
  push_cast
  ring

lemma wLen_pos (q : J → ℝ) (hq : ∀ j, 0 < q j) (a : J → K) (ha : a ≠ 0) : 0 < wLen q a := by
  obtain ⟨n, a', hn, ha'⟩ := exists_integral a
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h0 : a' ≠ 0 := fun h ↦ ha <| by
    funext j
    have := ha' j
    rw [h] at this
    simpa [hnK] using this.symm
  rw [← HeightBaseChange.wLen_smul q hnK a, ← funext ha', wLen_eq q a' h0]
  have hne : Ideal.span (Set.range a') ≠ ⊥ := fun h ↦ h0 <| by
    funext j
    have : a' j ∈ Ideal.span (Set.range a') := Ideal.subset_span ⟨j, rfl⟩
    rw [h] at this
    simpa using this
  refine mul_pos (prod_pos fun σ _ ↦ Real.sqrt_pos.mpr ?_) (inv_pos.mpr ?_)
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
    refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, mem_univ j, ?_⟩
    have h1 : σ ((a' j : 𝓞 K) : K) ≠ 0 := (map_ne_zero σ).mpr (by
      simpa using hj)
    have h2 : (q j : ℂ) ≠ 0 := by exact_mod_cast (hq j).ne'
    have := norm_pos_iff.mpr (mul_ne_zero h1 h2)
    positivity
  · exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)

lemma exists_right_inverse {I : Type*} [Fintype I] [DecidableEq I] (a : I → J → K)
    (ha : LinearIndependent K a) :
    ∃ B : J → I → K, ∀ i i', ∑ j, a i j * B j i' = if i = i' then 1 else 0 := by
  classical
  have hrank : (Matrix.of a).rank = Fintype.card I := LinearIndependent.rank_matrix (M := of a) ha
  have hsurj : Function.Surjective (Matrix.of a).mulVec := by
    have h : LinearMap.range (Matrix.of a).mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_fintype_fun_eq_card]
      
      first
        | exact hrank
        | rw [Matrix.finrank_range_mulVecLin]; exact hrank
    exact LinearMap.range_eq_top.mp h
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hsurj
  refine ⟨B, fun i i' ↦ ?_⟩
  have := congrFun (congrFun hB i) i'
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

lemma rpow_aux {q y : ℝ} (hq : 0 < q) (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0) :
    ((q⁻¹) ^ n * y) ^ (1 / (n : ℝ)) = q⁻¹ * y ^ (1 / (n : ℝ)) := by
  rw [Real.mul_rpow (by positivity) hy, one_div, Real.pow_rpow_inv_natCast (by positivity) hn]

theorem siegel_indep {I : Type*} [Fintype I] [Nonempty I] (a : I → J → K)
    (ha : LinearIndependent K a) (hIJ : Fintype.card I < Fintype.card J) (q : J → ℝ)
    (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, wLen q (a i) ^ (1 / (finrank ℚ K : ℝ))) ^
            (1 / ((Fintype.card J - Fintype.card I : ℕ) : ℝ)) := by
  classical
  obtain ⟨B, hB⟩ := exists_right_inverse a ha
  choose n a' hn ha' using fun i ↦ exists_integral (a i)
  set D := finrank ℚ K with hD
  set M := Fintype.card J - Fintype.card I with hM
  have hD0 : D ≠ 0 := finrank_pos.ne'
  have hM0 : M ≠ 0 := by omega
  have hMJ : (M : ℝ) < Fintype.card J := by
    have : 0 < Fintype.card I := Fintype.card_pos
    exact_mod_cast (by omega : M < Fintype.card J)
  have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let e : J ≃ I ⊕ Fin M := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have hnK : ∀ i, (n i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hn i)
  have hB' : ∀ i i', ∑ j, (a' i j : K) * (B j i' / (n i' : K)) = if i = i' then 1 else 0 := by
    intro i i'
    have h1 : ∀ j, (a' i j : K) * (B j i' / (n i' : K)) =
        (n i : K) / (n i' : K) * (a i j * B j i') := fun j ↦ by
      rw [ha']; ring
    rw [sum_congr rfl fun j _ ↦ h1 j, ← mul_sum, hB]
    split_ifs with h
    · rw [h, div_self (hnK i'), mul_one]
    · rw [mul_zero]
  have hw : ∀ i, wLen q (fun j ↦ (a' i j : K)) = wLen q (a i) := fun i ↦ by
    rw [funext (ha' i), HeightBaseChange.wLen_smul q (hnK i)]
  have ha0 : ∀ i, 0 < wLen q (a i) := fun i ↦ wLen_pos q hq _ (ha.ne_zero i)
  
  set x : I → ℝ := fun i ↦ wLen q (a i) ^ (1 / (D : ℝ)) with hx
  have hx0 : ∀ i, 0 < x i := fun i ↦ Real.rpow_pos_of_pos (ha0 i) _
  set X := (∏ j, q j)⁻¹ * ∏ i, x i with hX
  have hX0 : 0 < X := mul_pos (inv_pos.mpr (prod_pos fun j _ ↦ hq j)) (prod_pos fun i _ ↦ hx0 i)
  have hd0 : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  set r := |(discr K : ℝ)| ^ (1 / (2 * (D : ℝ))) * X ^ (1 / (M : ℝ)) with hr
  have hr0 : 0 < r := mul_pos (Real.rpow_pos_of_pos hd0 _) (Real.rpow_pos_of_pos hX0 _)
  set t := √((Fintype.card J : ℝ) / M) * r with ht
  have hrt : r < t := by
    have : 1 < √((Fintype.card J : ℝ) / M) := by
      rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ hMR, one_mul]
      exact hMJ
    rw [ht]
    exact lt_mul_of_one_lt_left hr0 this
  have ht0 : 0 < t := hr0.trans hrt
  have hrpow : (r ^ D) ^ M = √|(discr K : ℝ)| ^ M * ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (a i) := by
    have h1 : (|(discr K : ℝ)| ^ (1 / (2 * (D : ℝ)))) ^ D = √|(discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
      congr 1
      field_simp
    have h2 : ((X ^ (1 / (M : ℝ))) ^ D) ^ M = X ^ D := by
      rw [← pow_mul, mul_comm D M, pow_mul, one_div, Real.rpow_inv_natCast_pow hX0.le hM0]
    have h3 : X ^ D = ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (a i) := by
      rw [hX, mul_pow, ← prod_pow]
      congr 1
      refine prod_congr rfl fun i _ ↦ ?_
      rw [hx, one_div, Real.rpow_inv_natCast_pow (ha0 i).le hD0]
    rw [hr, mul_pow, mul_pow, h1, h2, h3]
    ring
  have hlt : √|(discr K : ℝ)| ^ M * ((∏ j, q j)⁻¹) ^ D * ∏ i, wLen q (fun j ↦ (a' i j : K)) <
      (t ^ D) ^ M := by
    simp only [hw]
    rw [← hrpow]
    exact pow_lt_pow_left₀ (pow_lt_pow_left₀ hrt hr0.le hD0) (by positivity) hM0
  obtain ⟨p, hp0, hp, hps⟩ := exists_solution e a' _ hB' q hq ht0 hlt
  refine ⟨fun j ↦ (p j : K), fun h ↦ hp0 ?_, fun i ↦ ?_, ?_⟩
  · funext j
    have := congrFun h j
    simpa using this
  · have h1 := congrArg (fun z : 𝓞 K ↦ (z : K)) (hp i)
    simp only [map_sum, map_mul, map_zero, ha'] at h1
    have h2 : (n i : K) * ∑ j, a i j * (p j : K) = 0 := by
      rw [mul_sum, ← h1]
      exact sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    exact (mul_eq_zero.mp h2).resolve_left (hnK i)
  · have hsq : (√(Fintype.card J : ℝ) * r) ^ 2 = M * t ^ 2 := by
      have h1 : √(Fintype.card J : ℝ) ^ 2 = Fintype.card J := Real.sq_sqrt (by positivity)
      have h2 : √((Fintype.card J : ℝ) / M) ^ 2 = (Fintype.card J : ℝ) / M :=
        Real.sq_sqrt (by positivity)
      rw [ht, mul_pow, mul_pow _ r, h1, h2]
      field_simp
    have hlen := wLen_le_pow q p hp0 (s := √(Fintype.card J : ℝ) * r) (by positivity)
      (fun σ ↦ (hps σ).trans_eq hsq.symm)
    calc wLen (fun j ↦ (q j)⁻¹) (fun j ↦ (p j : K)) ^ (1 / (D : ℝ))
        ≤ ((√(Fintype.card J : ℝ) * r) ^ D) ^ (1 / (D : ℝ)) :=
          Real.rpow_le_rpow (wLen_nonneg _ _) hlen (by positivity)
      _ = √(Fintype.card J : ℝ) * r := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hD0]
      _ = _ := by rw [hr, mul_assoc]

theorem siegel_weighted {I : Type*} [Fintype I] (hIJ : Fintype.card I < Fintype.card J)
    (a : I → J → K) (q : J → ℝ) (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, max ((∏ j, q j) ^ (1 / (Fintype.card J : ℝ)))
              (wLen q (a i) ^ (1 / (finrank ℚ K : ℝ)))) ^
            (1 / ((Fintype.card J : ℝ) - Fintype.card I)) := by
  classical
  have hJ0 : Fintype.card J ≠ 0 := by omega
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hD0 : finrank ℚ K ≠ 0 := finrank_pos.ne'
  have hQ : 0 < ∏ j, q j := prod_pos fun j _ ↦ hq j
  set g := (∏ j, q j) ^ (1 / (Fintype.card J : ℝ)) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hQ _
  have hgJ : g ^ Fintype.card J = ∏ j, q j := by
    rw [hg, one_div, Real.rpow_inv_natCast_pow hQ.le hJ0]
  set x : I → ℝ := fun i ↦ wLen q (a i) ^ (1 / (finrank ℚ K : ℝ)) with hx
  set c : I → ℝ := fun i ↦ max g (x i) / g with hc
  have hc1 : ∀ i, 1 ≤ c i := fun i ↦ (one_le_div hg0).mpr (le_max_left _ _)
  have hmax : ∀ i, max g (x i) = g * c i := fun i ↦ by
    rw [hc]; field_simp
  have hxc : ∀ i, x i ≤ g * c i := fun i ↦ (le_max_right _ _).trans_eq (hmax i)
  set C := ∏ i, c i with hC
  have hC1 : 1 ≤ C := by
    rw [hC]
    exact Finset.one_le_prod₀ fun i _ ↦ hc1 i
  have hd1 : 1 ≤ |(discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hdr : 1 ≤ |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K : ℝ))) :=
    Real.one_le_rpow hd1 (by positivity)
  have hJ1 : 1 ≤ √(Fintype.card J : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ0
  
  have hsub : ((Fintype.card J - Fintype.card I : ℕ) : ℝ) =
      (Fintype.card J : ℝ) - Fintype.card I := by
    rw [Nat.cast_sub hIJ.le]
  have hsplit : ∀ m, m ≤ Fintype.card J →
      (∏ j, q j)⁻¹ * g ^ m = (g⁻¹) ^ (Fintype.card J - m) := fun m hm ↦ by
    rw [← hgJ, ← Nat.sub_add_cancel hm, Nat.add_sub_cancel, pow_add, inv_pow]
    field_simp
  have htarget : ((∏ j, q j)⁻¹ * ∏ i, max g (x i)) ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) =
      g⁻¹ * C ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) := by
    simp only [hmax]
    rw [prod_mul_distrib, prod_const, card_univ, ← mul_assoc, hsplit _ hIJ.le, ← hsub,
      rpow_aux hg0 (zero_le_one.trans hC1) (by omega)]
  rw [htarget]
  have hsubpos : (0 : ℝ) < (Fintype.card J : ℝ) - Fintype.card I := by
    rw [sub_pos]; exact_mod_cast hIJ
  
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' K a
  have hκ : Finite κ := Finite.of_injective f hf
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ Fintype.card I := Fintype.card_le_of_injective f hf
  
  have hall : ∀ p : J → K, (∀ k, ∑ j, a (f k) j * p j = 0) → ∀ i, ∑ j, a i j * p j = 0 := by
    intro p hp i
    let φ : (J → K) →ₗ[K] K :=
      { toFun := fun v ↦ ∑ j, v j * p j
        map_add' := fun v w ↦ by simp [add_mul, sum_add_distrib]
        map_smul' := fun r v ↦ by simp [mul_sum, mul_assoc] }
    have hmem : a i ∈ Submodule.span K (Set.range (a ∘ f)) := by
      rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    have hle : Submodule.span K (Set.range (a ∘ f)) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hp k
    exact hle hmem
  rcases isEmpty_or_nonempty κ with hκe | hκn
  · 
    obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ q univ_nonempty
    have hgle : g ≤ q j₀ := by
      refine le_of_pow_le_pow_left₀ hJ0 (hq j₀).le ?_
      rw [hgJ, ← card_univ, ← prod_const]
      exact prod_le_prod₀ (fun j _ ↦ (hq j).le) fun j _ ↦ hj₀ j (mem_univ j)
    let p : J → 𝓞 K := Pi.single j₀ 1
    have hp0 : p ≠ 0 := fun h ↦ by
      have := congrFun h j₀
      simp [p] at this
    refine ⟨fun j ↦ (p j : K), fun h ↦ hp0 ?_, hall _ fun k ↦ (hκe.false k).elim, ?_⟩
    · funext j
      have := congrFun h j
      simpa using this
    have hlen := wLen_le_pow q p hp0 (s := (q j₀)⁻¹) (inv_pos.mpr (hq j₀)).le fun σ ↦ by
      rw [Finset.sum_eq_single j₀]
      · simp [p]
      · intro j _ hj
        simp [p, hj]
      · simp
    calc wLen (fun j ↦ (q j)⁻¹) (fun j ↦ (p j : K)) ^ (1 / (finrank ℚ K : ℝ))
        ≤ ((q j₀)⁻¹ ^ finrank ℚ K) ^ (1 / (finrank ℚ K : ℝ)) :=
          Real.rpow_le_rpow (wLen_nonneg _ _) hlen (by positivity)
      _ = (q j₀)⁻¹ := by
          rw [one_div, Real.pow_rpow_inv_natCast (inv_pos.mpr (hq j₀)).le hD0]
      _ ≤ g⁻¹ := inv_anti₀ hg0 hgle
      _ = 1 * 1 * (g⁻¹ * 1) := by ring
      _ ≤ _ := by
          have hC' : 1 ≤ C ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) :=
            Real.one_le_rpow hC1 (by positivity)
          gcongr
  · obtain ⟨p, hp0, hp, hlen⟩ := siegel_indep (a ∘ f) hli (by omega) q hq
    refine ⟨p, hp0, hall p hp, hlen.trans ?_⟩
    have hκJ : Fintype.card κ < Fintype.card J := by omega
    have hprod : ∏ k, x (f k) ≤ g ^ Fintype.card κ * C := by
      calc ∏ k, x (f k) ≤ ∏ k, (g * c (f k)) :=
            prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (wLen_nonneg _ _) _) fun k _ ↦ hxc _
        _ = g ^ Fintype.card κ * ∏ k, c (f k) := by
            rw [prod_mul_distrib, prod_const, card_univ]
        _ ≤ g ^ Fintype.card κ * C := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : ∏ k, c (f k) = ∏ i ∈ univ.map ⟨f, hf⟩, c i := by
              rw [prod_map]; rfl
            rw [h1, hC]
            exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
              (fun i _ ↦ zero_le_one.trans (hc1 i)) fun i _ _ ↦ hc1 i
    have hstep : ((∏ j, q j)⁻¹ * ∏ k, x (f k)) ^
        (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ)) ≤
          g⁻¹ * C ^ (1 / ((Fintype.card J : ℝ) - Fintype.card I)) := by
      have hC0 : 0 ≤ C := zero_le_one.trans hC1
      calc ((∏ j, q j)⁻¹ * ∏ k, x (f k)) ^ (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ))
          ≤ ((∏ j, q j)⁻¹ * (g ^ Fintype.card κ * C)) ^
              (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow ?_ ?_ (by positivity)
            · exact mul_nonneg (inv_pos.mpr hQ).le
                (prod_nonneg fun k _ ↦ Real.rpow_nonneg (wLen_nonneg _ _) _)
            · exact mul_le_mul_of_nonneg_left hprod (inv_pos.mpr hQ).le
        _ = g⁻¹ * C ^ (1 / ((Fintype.card J - Fintype.card κ : ℕ) : ℝ)) := by
            rw [← mul_assoc, hsplit _ hκJ.le, rpow_aux hg0 hC0 (by omega)]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hg0).le
            refine Real.rpow_le_rpow_of_exponent_le hC1 ?_
            rw [← hsub]
            refine one_div_le_one_div_of_le ?_ ?_
            · rw [hsub]; exact hsubpos
            · exact_mod_cast (by omega :
                Fintype.card J - Fintype.card I ≤ Fintype.card J - Fintype.card κ)
    exact mul_le_mul_of_nonneg_left hstep (by positivity)

end Matveev.SiegelBV
end

/- Matveev.Thm21Irreducible -/
section
open NumberField Height Real

namespace Matveev

def Reducible {ι : Type*} [Fintype ι] (b : ι → ℤ) (A : ι → ℝ) : Prop :=
  ∃ (r : ℕ) (Z : Fin r → ι → ℤ), r < Fintype.card ι ∧ LinearIndependent ℤ Z ∧
    (∃ (m₀ : ℤ) (m : Fin r → ℤ), m₀ ≠ 0 ∧ m₀ • b = ∑ i, m i • Z i) ∧
    ∏ i, (∑ j, |(Z i j : ℝ)| * A j) ≤ 1 / 2 * (4 * exp 1 ^ 2) ^ (Fintype.card ι - r) * ∏ j, A j

end Matveev
end

/- Matveev.Thm21Numerics -/
section
open Real Finset

namespace Matveev

lemma sq_le_two_mul_two_pow (ν : ℕ) : ν ^ 2 ≤ 2 * 2 ^ ν := by
  induction ν with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ 2 * 2 ^ k + 2 * 2 ^ k := by omega
        _ = 2 * 2 ^ (k + 1) := by ring

lemma xi0_pos (ν χ : ℕ) (hχ : χ = 1 ∨ χ = 2) : 0 < xi0 ν χ := by
  unfold xi0
  have : (0 : ℝ) < χ := by rcases hχ with rfl | rfl <;> norm_num
  split_ifs <;> positivity

lemma xi0_le (ν χ : ℕ) (hχ : χ = 1 ∨ χ = 2) : xi0 ν χ ≤ 2 * 6.2 ^ ν := by
  unfold xi0
  split_ifs with h0 h1
  · subst h0; norm_num
  · subst h1; norm_num
  · have hν : (1 : ℝ) ≤ ν := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hsq : (ν : ℝ) ^ 2 ≤ 2 * 2 ^ ν := by exact_mod_cast sq_le_two_mul_two_pow ν
    have hp : (ν : ℝ) ^ χ / χ ≤ (ν : ℝ) ^ 2 := by
      rcases hχ with rfl | rfl <;> norm_num <;> nlinarith
    have h31 : (0 : ℝ) ≤ 3.1 ^ ν := by positivity
    calc 3.1 ^ ν * (ν : ℝ) ^ χ / χ = 3.1 ^ ν * ((ν : ℝ) ^ χ / χ) := by ring
      _ ≤ 3.1 ^ ν * (2 * 2 ^ ν) := mul_le_mul_of_nonneg_left (hp.trans hsq) h31
      _ = 2 * 6.2 ^ ν := by rw [show (6.2 : ℝ) = 3.1 * 2 by norm_num, mul_pow]; ring

lemma Cn_ge_pow (n χ : ℕ) (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) :
    50000 * 29.55 ^ (n - 1) ≤ Cn n χ := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have h1 := Cn_add_ge 1 (n - 1) χ hχ0
  rw [show 1 + (n - 1) = n by omega] at h1
  have h2 : (29.55 : ℝ) ^ (n - 1) ≤ (4 * exp 1 ^ 2) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) four_e_sq_gt.le _
  have h3 := Cn_one_ge χ hχ
  calc 50000 * 29.55 ^ (n - 1) ≤ Cn 1 χ * (4 * exp 1 ^ 2) ^ (n - 1) :=
        mul_le_mul h3 h2 (by positivity) (by linarith)
    _ = (4 * exp 1 ^ 2) ^ (n - 1) * Cn 1 χ := by ring
    _ ≤ _ := h1

lemma four_e_sq_mul_Cn_le (k χ : ℕ) (hk : 1 ≤ k) (hχ : 0 < χ) :
    4 * exp 1 ^ 2 * (((k : ℝ) + 1) / k) * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast hχ
  have he : 0 < exp 1 := exp_pos 1
  set q : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 1) with hq
  have hq1 := exp_one_le_pow_succ_div k
  rw [← hq] at hq1
  set P : ℝ := 16 / ((k.factorial : ℝ) * χ) * exp 1 ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn (k + 1) χ = P * (4 * exp 1 * q ^ (k + 2) * (2 * k + 3 + 2 * χ) *
      (k + 3) * (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * (k + 1) / 2) ^ χ) := by
    have h4 : (4 * (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 1) =
        4 * ((k : ℝ) + 1) * (4 * ((k : ℝ) + 1)) ^ (k + 1) * q ^ (k + 2) := by
      push_cast; rw [hq, div_pow, mul_pow, mul_pow]; field_simp; ring
    rw [Cn, h4, hP, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : 4 * exp 1 ^ 2 * (((k : ℝ) + 1) / k) * Cn k χ = P * (4 * exp 1 * exp 1 *
      (2 * k + 1 + 2 * χ) * (k + 2) * (4 * ((k : ℝ) + 1)) ^ (k + 1) *
      ((exp 1 * k / 2) ^ χ * (((k : ℝ) + 1) / k))) := by
    rw [Cn, hP]; ring
  have hpow : (exp 1 * k / 2) ^ χ * (((k : ℝ) + 1) / k) ≤ (exp 1 * (k + 1) / 2) ^ χ := by
    have hsplit : exp 1 * ((k : ℝ) + 1) / 2 = exp 1 * k / 2 * (((k : ℝ) + 1) / k) := by
      field_simp
    have hq' : (1 : ℝ) ≤ ((k : ℝ) + 1) / k := by rw [le_div_iff₀ hk0]; linarith
    rw [hsplit, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hq' hχ.ne') (by positivity)
  rw [e1, e2]
  gcongr
  all_goals linarith

lemma Cn_add_ge_mul (r j χ : ℕ) (hr : 1 ≤ r) (hχ : 0 < χ) :
    (4 * exp 1 ^ 2) ^ j * (((r + j : ℕ) : ℝ) / r) * Cn r χ ≤ Cn (r + j) χ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  induction j with
  | zero => simp [hr0.ne']
  | succ j ih =>
    have h := four_e_sq_mul_Cn_le (r + j) χ (by omega) hχ
    have hrj : (0 : ℝ) < ((r + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + j by omega)
    have h0 : 0 ≤ 4 * exp 1 ^ 2 * ((((r + j : ℕ) : ℝ) + 1) / ((r + j : ℕ) : ℝ)) := by positivity
    calc (4 * exp 1 ^ 2) ^ (j + 1) * (((r + (j + 1) : ℕ) : ℝ) / r) * Cn r χ
        = 4 * exp 1 ^ 2 * ((((r + j : ℕ) : ℝ) + 1) / ((r + j : ℕ) : ℝ)) *
            ((4 * exp 1 ^ 2) ^ j * (((r + j : ℕ) : ℝ) / r) * Cn r χ) := by
          push_cast; field_simp; ring
      _ ≤ 4 * exp 1 ^ 2 * ((((r + j : ℕ) : ℝ) + 1) / ((r + j : ℕ) : ℝ)) * Cn (r + j) χ :=
          mul_le_mul_of_nonneg_left ih h0
      _ ≤ Cn (r + j + 1) χ := h
      _ = _ := by rw [add_assoc]

lemma log_le_C0 {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : ν ≤ n) {D : ℝ} (hD : 1 ≤ D) :
    log (exp (4 + ν) * D) ≤ C0 n D := by
  have hD0 : 0 < D := by linarith
  rw [log_mul (exp_pos _).ne' hD0.ne', log_exp, C0_eq n hn hD]
  have := log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have := log_nonneg hD
  have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma C0_mul_gt {n χ : ℕ} (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) {D Ω : ℝ} (hD : 1 ≤ D)
    (hΩ : 0 ≤ Ω)
    (h51 : 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D)) :
    1 < C0 n D * D * Ω * xi0 n χ := by
  have hl := log_le_C0 hn (le_refl (n : ℝ)) hD
  have hx := xi0_pos n χ hχ
  have hD0 : 0 ≤ D := by linarith
  have h0 : 0 ≤ Ω * xi0 n χ * D := by positivity
  calc 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D) := h51
    _ ≤ Ω * xi0 n χ * D * C0 n D := mul_le_mul_of_nonneg_left hl h0
    _ = _ := by ring

lemma T21_ge {n χ : ℕ} (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) {D B Ω : ℝ} (hD : 1 ≤ D)
    (hB : 1 ≤ B) (hΩ : 0 ≤ Ω) (h51 : 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D)) :
    100 * (D + 1) * log 2 ≤ Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
  have h1 := C0_mul_gt hn hχ hD hΩ h51
  have hx := xi0_le n χ hχ
  have hx0 := xi0_pos n χ hχ
  have hC := Cn_ge_pow n χ hn hχ
  have hW := W0_ge_one hB hD
  have h62 : (6.2 : ℝ) ^ n = 6.2 * 6.2 ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have h29 : (6.2 : ℝ) ^ (n - 1) ≤ 29.55 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hCx : 280 * xi0 n χ ≤ Cn n χ := by nlinarith
  have hl2 := log_two_lt_d9
  have hC0 : 0 ≤ C0 n D * D * Ω := by
    have := xi0_pos n χ hχ; nlinarith
  
  have h2 : 280 ≤ Cn n χ * (C0 n D * D * Ω) := by
    calc (280 : ℝ) = 280 * 1 := by ring
      _ ≤ 280 * (C0 n D * D * Ω * xi0 n χ) := by nlinarith
      _ = 280 * xi0 n χ * (C0 n D * D * Ω) := by ring
      _ ≤ Cn n χ * (C0 n D * D * Ω) := mul_le_mul_of_nonneg_right hCx hC0
  have h3 : Cn n χ * (C0 n D * D * Ω) * D ≤ Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
    have : 0 ≤ Cn n χ * (C0 n D * D * Ω) * D := by
      have := Cn_nonneg n χ; have : (0 : ℝ) ≤ D := by linarith
      positivity
    calc Cn n χ * (C0 n D * D * Ω) * D = 1 * (Cn n χ * (C0 n D * D * Ω) * D) := by ring
      _ ≤ W0 B D * (Cn n χ * (C0 n D * D * Ω) * D) := mul_le_mul_of_nonneg_right hW this
      _ = _ := by ring
  nlinarith

lemma n_one_numeric {χ : ℕ} (hχ : χ = 1 ∨ χ = 2) {D B A₀ : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    (h51 : 1 < A₀ * xi0 1 χ * D * log (exp (4 + ((1 : ℕ) : ℝ)) * D)) :
    (D + 1) * log 2 + A₀ < Cn 1 χ * C0 1 D * W0 B D * D ^ 2 * A₀ := by
  have hD0 : 0 < D := by linarith
  have hlog : 0 < log (exp (4 + ((1 : ℕ) : ℝ)) * D) := by
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp]; have := log_nonneg hD; push_cast; linarith
  have hx1 : xi0 1 χ = 1.5 := by simp [xi0]
  have hA₀ : 0 < A₀ := by
    by_contra h
    push Not at h
    have : A₀ * xi0 1 χ * D * log (exp (4 + ((1 : ℕ) : ℝ)) * D) ≤ 0 := by
      rw [hx1]
      have : A₀ * 1.5 * D ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg this hlog.le
    linarith
  have h1 := C0_mul_gt le_rfl hχ hD hA₀.le h51
  rw [hx1] at h1
  have hC := Cn_one_ge χ hχ
  have hW := W0_ge_one hB hD
  have hC01 : 1 ≤ C0 1 D := by
    rw [C0_eq 1 le_rfl hD]
    have := log_nonneg hD
    have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
    norm_num
    linarith
  have hl2 := log_two_lt_d9
  
  have hX : 0 ≤ C0 1 D * D * A₀ := by positivity
  have hT1 : 50000 * (C0 1 D * D * A₀) * D ≤ Cn 1 χ * C0 1 D * W0 B D * D ^ 2 * A₀ := by
    have h0 : 0 ≤ C0 1 D * D * A₀ * D := by positivity
    calc 50000 * (C0 1 D * D * A₀) * D = 50000 * 1 * (C0 1 D * D * A₀ * D) := by ring
      _ ≤ Cn 1 χ * W0 B D * (C0 1 D * D * A₀ * D) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC hW (by norm_num) (by linarith)) h0
      _ = _ := by ring
  have hT2 : 50000 * A₀ ≤ Cn 1 χ * C0 1 D * W0 B D * D ^ 2 * A₀ := by
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
    have h0 : (1 : ℝ) ≤ C0 1 D * W0 B D * D ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC01 hW) hD2
    calc 50000 * A₀ = 50000 * 1 * A₀ := by ring
      _ ≤ Cn 1 χ * (C0 1 D * W0 B D * D ^ 2) * A₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC h0 (by norm_num) (by linarith)) hA₀.le
      _ = _ := by ring
  have h3 : 50000 / 1.5 * D ≤ 50000 * (C0 1 D * D * A₀) * D := by
    have : 1 / 1.5 ≤ C0 1 D * D * A₀ := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    nlinarith
  nlinarith

set_option maxHeartbeats 400000 in

lemma lemma71_numeric {n r k χ : ℕ} (hχ : χ = 1 ∨ χ = 2) (hn : n = r + k) (hr : 1 ≤ r)
    (hk : 1 ≤ k) {D B A₀ Ω ΩJ P c₀ B' : ℝ} (hD : 1 ≤ D) (hB : 1 ≤ B) (hA₀ : 0 < A₀)
    (hΩJ : 0 < ΩJ) (hP0 : 0 ≤ P) (hΩ : 0 ≤ Ω)
    (h1 : P ≤ 1 / 2 * (4 * exp 1 ^ 2) ^ k * Ω)
    (h2 : 1 < ΩJ * xi0 (r - 1) χ * D * log (exp (4 + ((r - 1 : ℕ) : ℝ)) * D))
    (h3 : 1 < Ω * xi0 n χ * D * log (exp (4 + n) * D))
    (h4 : Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω ≤ 2 * n * (B * A₀))
    (hc₀ : 1 ≤ c₀) (h5 : c₀ * (A₀ * ΩJ) ≤ P)
    (hB'1 : 1 ≤ B') (hB' : B' ≤ max 1 (r * B * P / (A₀ * ΩJ))) :
    Cn r χ * C0 r D * W0 B' D * D ^ 2 * P + log c₀ ≤ Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have hn1 : 1 ≤ n := by omega
  have hD0 : 0 < D := by linarith
  have hB0 : 0 < B := by linarith
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (n : ℝ) = r + k := by rw [hn]; push_cast; ring
  set C₀ := C0 n D with hC₀
  set W := W0 B D with hWdef
  have hW := W0_ge_one hB hD
  have hC00 : 0 < C₀ := by
    have h := log_le_C0 hn1 (ν := 0) (by positivity) hD
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp] at h
    have := log_nonneg hD
    linarith
  set ξ' := xi0 (r - 1) χ with hξ'
  have hξ'0 := xi0_pos (r - 1) χ hχ
  
  have hJ : 1 < ΩJ * ξ' * D * C₀ := by
    have hl := log_le_C0 hn1 (ν := ((r - 1 : ℕ) : ℝ))
      (by have : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
          linarith) hD
    have h0 : 0 ≤ ΩJ * ξ' * D := by positivity
    calc 1 < _ := h2
      _ ≤ ΩJ * ξ' * D * C₀ := mul_le_mul_of_nonneg_left hl h0
  
  have hCnr : (4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * Cn r χ ≤ Cn n χ := by
    have := Cn_add_ge_mul r k χ hr hχ0
    rw [← hn] at this; exact this
  have hCr_big : (r : ℝ) ^ 2 * ξ' ≤ Cn r χ := by
    have hsq : ((r : ℝ)) ^ 2 ≤ 2 * 2 ^ r := by exact_mod_cast sq_le_two_mul_two_pow r
    have hx := xi0_le (r - 1) χ hχ
    have hC := Cn_ge_pow r χ hr hχ
    have h2r : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    have h12 : (2 : ℝ) ^ (r - 1) * 6.2 ^ (r - 1) ≤ 29.55 ^ (r - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h0 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
    calc (r : ℝ) ^ 2 * ξ' ≤ (2 * 2 ^ r) * (2 * 6.2 ^ (r - 1)) :=
          mul_le_mul hsq hx hξ'0.le (by positivity)
      _ = 8 * (2 ^ (r - 1) * 6.2 ^ (r - 1)) := by rw [h2r]; ring
      _ ≤ 8 * 29.55 ^ (r - 1) := by linarith
      _ ≤ 50000 * 29.55 ^ (r - 1) := by
          have : (0 : ℝ) ≤ 29.55 ^ (r - 1) := by positivity
          linarith
      _ ≤ _ := hC
  have hE0 : 0 ≤ (4 * exp 1 ^ 2) ^ k := by positivity
  have hkey : r * n * (4 * exp 1 ^ 2) ^ k * ξ' ≤ Cn n χ := by
    have hr0 : (0 : ℝ) < r := by linarith
    calc r * n * (4 * exp 1 ^ 2) ^ k * ξ' = (4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * (r ^ 2 * ξ') := by
          field_simp
      _ ≤ (4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * Cn r χ :=
          mul_le_mul_of_nonneg_left hCr_big (by positivity)
      _ ≤ _ := hCnr
  
  set G := Cn n χ * C₀ * W * D ^ 2 with hG
  have hCn0 : 0 < Cn n χ := lt_of_lt_of_le (by positivity) (Cn_ge_pow n χ hn1 hχ)
  have hG0 : 0 < G := by positivity
  have e1 : r * B * P * G ≤ r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k := by
    have h4' : G * Ω ≤ 2 * n * (B * A₀) := by rw [hG]; linarith
    calc r * B * P * G ≤ r * B * (1 / 2 * (4 * exp 1 ^ 2) ^ k * Ω) * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hG0.le
      _ = r * B * (1 / 2) * (4 * exp 1 ^ 2) ^ k * (G * Ω) := by ring
      _ ≤ r * B * (1 / 2) * (4 * exp 1 ^ 2) ^ k * (2 * n * (B * A₀)) :=
          mul_le_mul_of_nonneg_left h4' (by positivity)
      _ = r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k := by ring
  have e2 : r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k * ξ' ≤ B ^ 2 * A₀ * Cn n χ := by
    calc r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k * ξ' =
          B ^ 2 * A₀ * (r * n * (4 * exp 1 ^ 2) ^ k * ξ') := by ring
      _ ≤ B ^ 2 * A₀ * Cn n χ := mul_le_mul_of_nonneg_left hkey (by positivity)
  have e3 : B ^ 2 * A₀ * Cn n χ ≤ B ^ 2 * A₀ * ΩJ * G * ξ' := by
    have hWD : 1 ≤ W * D := one_le_mul_of_one_le_of_one_le hW hD
    have h0 : 0 ≤ B ^ 2 * A₀ * Cn n χ := by positivity
    calc B ^ 2 * A₀ * Cn n χ = B ^ 2 * A₀ * Cn n χ * (1 * 1) := by ring
      _ ≤ B ^ 2 * A₀ * Cn n χ * ((W * D) * (ΩJ * ξ' * D * C₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hWD hJ.le (by norm_num) (by linarith)) h0
      _ = _ := by rw [hG]; ring
  have hrBP : r * B * P ≤ B ^ 2 * (A₀ * ΩJ) := by
    have h6 : r * B * P * (G * ξ') ≤ B ^ 2 * (A₀ * ΩJ) * (G * ξ') := by
      have := mul_le_mul_of_nonneg_right e1 hξ'0.le
      calc r * B * P * (G * ξ') = r * B * P * G * ξ' := by ring
        _ ≤ r * n * B ^ 2 * A₀ * (4 * exp 1 ^ 2) ^ k * ξ' := this
        _ ≤ B ^ 2 * A₀ * Cn n χ := e2
        _ ≤ B ^ 2 * A₀ * ΩJ * G * ξ' := e3
        _ = B ^ 2 * (A₀ * ΩJ) * (G * ξ') := by ring
    exact le_of_mul_le_mul_right h6 (by positivity)
  
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hB'B : B' ≤ B ^ 2 := by
    refine hB'.trans (max_le hB2 ?_)
    rw [div_le_iff₀ (by positivity)]; exact hrBP
  have hlogB : log B ≤ W := by
    have h := W0_mul_left (c := B) (B := 1) hB0 one_pos hD
    rw [mul_one] at h
    have := W0_ge_one (le_refl 1) hD
    rw [hWdef, h]; linarith
  have hW' : W0 B' D ≤ 2 * W := by
    have h1' := W0_mono (by linarith) hB'B hD
    rw [sq, W0_mul_left hB0 hB0 hD] at h1'
    linarith
  have hc₀B : c₀ ≤ B := by
    have h6 : c₀ * r * B * (A₀ * ΩJ) ≤ B ^ 2 * (A₀ * ΩJ) := by
      calc c₀ * r * B * (A₀ * ΩJ) = r * B * (c₀ * (A₀ * ΩJ)) := by ring
        _ ≤ r * B * P := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := hrBP
    have h7 : c₀ * r * B ≤ B ^ 2 := le_of_mul_le_mul_right h6 (by positivity)
    have h8 : c₀ * B ≤ c₀ * r * B := by
      have : c₀ * B * 1 ≤ c₀ * B * r := mul_le_mul_of_nonneg_left hrR (by positivity)
      linarith
    have h9 : c₀ * B ≤ B * B := by rw [← sq]; linarith
    exact le_of_mul_le_mul_right h9 hB0
  have hlogc : log c₀ ≤ W := (log_le_log (by linarith) hc₀B).trans hlogB
  
  have hC0r : C0 r D ≤ C₀ := by
    rw [hC₀, C0_eq r hr hD, C0_eq n hn1 hD]
    have : log (r : ℝ) ≤ log n := log_le_log (by linarith) (by rw [hnR]; linarith)
    linarith
  have hC0r0 : 0 ≤ C0 r D := (C0_nonneg r hr hD)
  have hCr0 : 0 ≤ Cn r χ := Cn_nonneg r χ
  have hW'0 : 0 ≤ W0 B' D := zero_le_one.trans (W0_ge_one hB'1 hD)
  have hmain : Cn r χ * C0 r D * W0 B' D * D ^ 2 * P ≤
      (4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω := by
    have hA : Cn r χ * C0 r D * W0 B' D ≤ Cn r χ * C₀ * (2 * W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hC0r hCr0) hW' hW'0
        (mul_nonneg hCr0 hC00.le)
    calc Cn r χ * C0 r D * W0 B' D * D ^ 2 * P
        = (Cn r χ * C0 r D * W0 B' D) * (D ^ 2 * P) := by ring
      _ ≤ (Cn r χ * C₀ * (2 * W)) * (D ^ 2 * (1 / 2 * (4 * exp 1 ^ 2) ^ k * Ω)) :=
          mul_le_mul hA (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring
  
  set X := Cn n χ * C₀ * W * D ^ 2 * Ω with hX
  have hnW : (n : ℝ) * W ≤ X := by
    have h1' := C0_mul_gt hn1 hχ hD hΩ h3
    have hCn_big : (n : ℝ) * xi0 n χ ≤ Cn n χ := by
      have hn2 : ((n : ℝ)) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
      have hx := xi0_le n χ hχ
      have hC := Cn_ge_pow n χ hn1 hχ
      have h12 : (2 : ℝ) ^ n * 6.2 ^ n = 12.4 * (2 ^ (n - 1) * 6.2 ^ (n - 1)) := by
        rw [← mul_pow, ← mul_pow, show (2 : ℝ) * 6.2 = 12.4 by norm_num, ← pow_succ',
          show n - 1 + 1 = n by omega]
      have h29 : (2 : ℝ) ^ (n - 1) * 6.2 ^ (n - 1) ≤ 29.55 ^ (n - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hx0 := xi0_pos n χ hχ
      calc (n : ℝ) * xi0 n χ ≤ 2 ^ n * (2 * 6.2 ^ n) := mul_le_mul hn2 hx hx0.le (by positivity)
        _ = 2 * (2 ^ n * 6.2 ^ n) := by ring
        _ ≤ 2 * (12.4 * 29.55 ^ (n - 1)) := by rw [h12]; linarith
        _ ≤ 50000 * 29.55 ^ (n - 1) := by
            have : (0 : ℝ) ≤ 29.55 ^ (n - 1) := by positivity
            linarith
        _ ≤ _ := hC
    
    have h2' : (n : ℝ) ≤ Cn n χ * (C₀ * D * Ω) := by
      have h0 : 0 ≤ C₀ * D * Ω := by positivity
      calc (n : ℝ) = n * 1 := by ring
        _ ≤ n * (C₀ * D * Ω * xi0 n χ) := mul_le_mul_of_nonneg_left h1'.le (by positivity)
        _ = (n * xi0 n χ) * (C₀ * D * Ω) := by ring
        _ ≤ Cn n χ * (C₀ * D * Ω) := mul_le_mul_of_nonneg_right hCn_big h0
    have h3' : Cn n χ * (C₀ * D * Ω) ≤ Cn n χ * C₀ * D ^ 2 * Ω := by
      have h0 : 0 ≤ Cn n χ * (C₀ * D * Ω) := by positivity
      calc Cn n χ * (C₀ * D * Ω) = Cn n χ * (C₀ * D * Ω) * 1 := by ring
        _ ≤ Cn n χ * (C₀ * D * Ω) * D := mul_le_mul_of_nonneg_left hD h0
        _ = _ := by ring
    calc (n : ℝ) * W ≤ (Cn n χ * C₀ * D ^ 2 * Ω) * W :=
          mul_le_mul_of_nonneg_right (h2'.trans h3') (by linarith)
      _ = X := by rw [hX]; ring
  have hnmain : (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) ≤ r * Cn n χ := by
    have hr0 : (0 : ℝ) < r := by linarith
    have := mul_le_mul_of_nonneg_left hCnr hr0.le
    calc (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) =
          r * ((4 * exp 1 ^ 2) ^ k * ((n : ℝ) / r) * Cn r χ) := by field_simp
      _ ≤ _ := this
  have hX0 : 0 ≤ X := by positivity
  have hfin : (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω + W) ≤ n * X := by
    have hY0 : 0 ≤ C₀ * W * D ^ 2 * Ω := by positivity
    have h6 : (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) * (C₀ * W * D ^ 2 * Ω) ≤
        r * Cn n χ * (C₀ * W * D ^ 2 * Ω) := mul_le_mul_of_nonneg_right hnmain hY0
    have h7 : X ≤ (k : ℝ) * X := le_mul_of_one_le_left hX0 hkR
    calc (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω + W)
        = (n : ℝ) * ((4 * exp 1 ^ 2) ^ k * Cn r χ) * (C₀ * W * D ^ 2 * Ω) + n * W := by ring
      _ ≤ r * Cn n χ * (C₀ * W * D ^ 2 * Ω) + X := add_le_add h6 hnW
      _ ≤ r * X + k * X := by
          have : r * Cn n χ * (C₀ * W * D ^ 2 * Ω) = r * X := by rw [hX]; ring
          linarith
      _ = n * X := by rw [hnR]; ring
  have hfin' : (4 * exp 1 ^ 2) ^ k * Cn r χ * C₀ * W * D ^ 2 * Ω + W ≤ X :=
    le_of_mul_le_mul_left hfin (by linarith)
  linarith

end Matveev
end
