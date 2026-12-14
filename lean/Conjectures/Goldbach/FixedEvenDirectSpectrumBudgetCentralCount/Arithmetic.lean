import Mathlib
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Window
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Mellin
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Model

open MeasureTheory Real Filter Set Topology
open FixedEvenDirectSpectrumBudgetCentralCount.Window
open FixedEvenDirectSpectrumBudgetCentralCount.Mellin

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic

/-!
### Core arithmetic definitions matching the frozen theorem statement
-/

def C₀ : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def S (X : ℕ) : ℝ :=
  2 * C₀ * (∏ p ∈ X.primeFactors.filter (fun p => 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2))

def A (N k : ℕ) (B v : ℝ) : ℝ :=
  let X := k * N
  let P := fun r : ℝ => W B (1 / 2) (v * r) * W B (1 / 2) (v * (1 - r))
  v * ((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
    (∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
        P ((m : ℝ) / X))
    - (N.totient : ℝ) / (N : ℝ) * S X * (∫ r in Set.Icc (0 : ℝ) 1, P r))

def f (N : ℕ) (B u : ℝ) : ℂ :=
  (∫ τ : ℝ, (((Real.exp ((101 / 100 : ℝ) * τ) *
    (∑' k : ℕ, (A N (k + 1) B (((k + 1 : ℕ) : ℝ) * Real.exp τ) -
      A N (k + 1) B (2 * ((k + 1 : ℕ) : ℝ) * Real.exp τ)))) : ℝ) : ℂ) *
    Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)) / (2 * (Real.pi : ℂ))

def actualC (N k : ℕ) (B u : ℝ) : ℂ :=
  (((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) : ℝ) : ℂ) *
    ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
      ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) : ℝ) : ℂ) *
        Hc B ((m : ℝ) / ((k * N : ℕ) : ℝ)) u

def cCoeff (N k : ℕ) (B u : ℝ) : ℂ :=
  actualC N k B u - (((N.totient : ℝ) / (N : ℝ) * S (k * N) : ℝ) : ℂ) * ModC B u

def oddPrimeProd (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-!
### Singular series `C₀`, `S`, and totient ratio estimates
-/

private lemma finset_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma finset_prod_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma finset_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hsle := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, (f x) ^ r = (∏ x ∈ s, f x) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx)),
      Real.mul_rpow (h0 a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx))]

private def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private lemma twinFactor_bounds (p : ℕ) :
    3 / 4 ≤ twinFactor p ∧ twinFactor p ≤ 1 := by
  unfold twinFactor
  by_cases hp : p.Prime ∧ 2 < p
  · rw [ite_eq_left hp]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hpm : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    have hpos : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right hp]
    norm_num

private lemma summable_log_twinFactor :
    Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  have hsum_inv : Summable (fun p : ℕ => (8 : ℝ) / (p : ℝ) ^ 2) := by
    have h2 : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    simpa only [div_eq_mul_inv] using h2.mul_left 8
  refine Summable.of_norm_bounded hsum_inv fun p => ?_
  have ⟨hlo, hhi⟩ := twinFactor_bounds p
  have htpos : 0 < twinFactor p := by linarith
  have hlog_le : Real.log (twinFactor p) ≤ 0 := Real.log_nonpos htpos.le hhi
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_le]
  unfold twinFactor at hlo hhi htpos hlog_le ⊢
  by_cases hp : p.Prime ∧ 2 < p
  · rw [ite_eq_left hp] at hlo htpos ⊢
    have h1 : -Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        Real.log ((1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹) := by
      rw [Real.log_inv]
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    have h3 : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
      have hne : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≠ 0 := htpos.ne'
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hsq_pos : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos (by linarith) 2
      have heq : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 =
          (1 / ((p : ℝ) - 1) ^ 2) / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        field_simp [hne, hsq_pos.ne']; ring
      rw [heq, div_le_iff₀ htpos]
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 2 / ((p : ℝ) - 1) ^ 2 * (3 / 4) := by
        have hpos : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith [show 2 / ((p : ℝ) - 1) ^ 2 * (3 / 4) = (3 / 2) * (1 / ((p : ℝ) - 1) ^ 2) by ring]
      nlinarith [show 0 ≤ 2 / ((p : ℝ) - 1) ^ 2 by positivity]
    have h4 : 2 / ((p : ℝ) - 1) ^ 2 ≤ 8 / (p : ℝ) ^ 2 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
      nlinarith
    linarith
  · rw [ite_eq_right hp, Real.log_one, neg_zero]
    positivity

private lemma C₀_eq_exp_tsum :
    C₀ = Real.exp (∑' p : ℕ, Real.log (twinFactor p)) := by
  have hhasSum := summable_log_twinFactor.hasSum
  have hhasProd : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) := by
    rw [HasProd]
    have hcomp := (Real.continuous_exp.continuousAt.tendsto).comp hhasSum
    refine hcomp.congr fun s => ?_
    dsimp only [Function.comp_def]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Real.exp_log (by linarith [(twinFactor_bounds p).1])
  exact hhasProd.tprod_eq

lemma C₀_pos : 0 < C₀ := by
  rw [C₀_eq_exp_tsum]
  exact Real.exp_pos _

lemma C₀_le_one : C₀ ≤ 1 := by
  rw [C₀_eq_exp_tsum, Real.exp_le_one_iff]
  have hle : ∀ p : ℕ, Real.log (twinFactor p) ≤ 0 := fun p =>
    Real.log_nonpos (by linarith [(twinFactor_bounds p).1]) (twinFactor_bounds p).2
  simpa using summable_log_twinFactor.tsum_le_tsum hle summable_zero

lemma C₀_le_finset_prod (s : Finset ℕ) :
    C₀ ≤ ∏ p ∈ s, twinFactor p := by
  rw [C₀_eq_exp_tsum]
  have hprod : ∏ p ∈ s, twinFactor p = Real.exp (∑ p ∈ s, Real.log (twinFactor p)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => (Real.exp_log (by linarith [(twinFactor_bounds p).1])).symm
  rw [hprod, Real.exp_le_exp]
  have hneg : ∀ p : ℕ, 0 ≤ -Real.log (twinFactor p) := fun p =>
    neg_nonneg.mpr (Real.log_nonpos (by linarith [(twinFactor_bounds p).1]) (twinFactor_bounds p).2)
  have hsum := Summable.sum_le_tsum s (fun p _ => hneg p) summable_log_twinFactor.neg
  rw [Finset.sum_neg_distrib, tsum_neg] at hsum
  linarith

lemma S_nonneg (X : ℕ) : 0 ≤ S X := by
  unfold S
  refine mul_nonneg (mul_nonneg (by norm_num) C₀_pos.le) (Finset.prod_nonneg fun p hp => ?_)
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  exact div_nonneg (by linarith) (by linarith)

lemma totient_div_eq_prod {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have ht : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [ht, mul_div_cancel_left₀ _ hn0]
  refine Finset.prod_congr rfl fun p _ => by rw [one_div]

lemma totient_div_even_eq {N : ℕ} (hN : 2 ≤ N) (he : Even N) :
    (N.totient : ℝ) / (N : ℝ) =
      (1 / 2 : ℝ) * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / (p : ℝ) := by
  have hN0 : 0 < N := by omega
  rw [totient_div_eq_prod hN0]
  have h2mem : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hN0.ne'⟩
  rw [← Finset.mul_prod_erase N.primeFactors _ h2mem]
  have h2val : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [h2val]
  congr 1
  have hfilt : N.primeFactors.erase 2 = N.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpne, hp, hdvd, h0⟩
      have hge := hp.two_le
      exact ⟨⟨hp, hdvd, h0⟩, by omega⟩
    · rintro ⟨⟨hp, hdvd, h0⟩, hgt⟩
      exact ⟨by omega, hp, hdvd, h0⟩
  rw [hfilt]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by
    have : 2 < p := (Finset.mem_filter.mp hp).2
    positivity
  field_simp [hp0]

lemma totient_mul_S_eq {N k : ℕ} (hN : 2 ≤ N) (he : Even N) (hk : 1 ≤ k) :
    (N.totient : ℝ) / (N : ℝ) * S (k * N) =
      C₀ * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (twinFactor p)⁻¹) *
        (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hN0 : 0 < N := by omega
  have hX0 : 0 < k * N := Nat.mul_pos (by omega) hN0
  rw [totient_div_even_eq hN he, S]
  have hsub : N.primeFactors.filter (fun p => 2 < p) ⊆ (k * N).primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.1.trans (dvd_mul_left N k), hX0.ne'⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have hcomb :
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / (p : ℝ)) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (twinFactor p)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    unfold twinFactor
    rw [ite_eq_left ⟨hpP, hp2⟩]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hne1 : (p : ℝ) ≠ 0 := by linarith
    have hne2 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hne3 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hmul_one : (((p : ℝ) - 1) / (p : ℝ) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (1 - 1 / ((p : ℝ) - 1) ^ 2) = 1 := by
      field_simp [hne1, hne2, hne3]; ring
    exact eq_inv_of_mul_eq_one_left hmul_one
  calc (1 / 2 : ℝ) * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / (p : ℝ)) *
          (2 * C₀ * ((∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \
              N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))))
      = C₀ * ((∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / (p : ℝ)) *
          (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \
            N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by ring
    _ = _ := by rw [hcomb]

lemma C₀_le_totient_mul_S {N k : ℕ} (hN : 2 ≤ N) (he : Even N) (hk : 1 ≤ k) :
    C₀ ≤ (N.totient : ℝ) / (N : ℝ) * S (k * N) := by
  rw [totient_mul_S_eq hN he hk]
  have h1 : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (twinFactor p)⁻¹ := by
    refine finset_one_le_prod _ _ fun p _ => ?_
    have ⟨hlo, hhi⟩ := twinFactor_bounds p
    exact (one_le_inv₀ (by linarith)).mpr hhi
  have h2 : 1 ≤ ∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \
      N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine finset_one_le_prod _ _ fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [one_le_div (by linarith)]; linarith
  have hC0 := C₀_pos.le
  have h12 : 1 ≤ (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (twinFactor p)⁻¹) *
      (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \
        N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by nlinarith
  have hassoc : C₀ * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (twinFactor p)⁻¹) *
      (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \
        N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      C₀ * ((∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (twinFactor p)⁻¹) *
        (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \
          N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by ring
  rw [hassoc]; nlinarith

lemma totient_mul_S_le_oddPrimeProd {N k : ℕ} (hN : 2 ≤ N) (he : Even N) (hk : 1 ≤ k) :
    (N.totient : ℝ) / (N : ℝ) * S (k * N) ≤ oddPrimeProd k := by
  rw [totient_mul_S_eq hN he hk]
  set sN := N.primeFactors.filter (fun p => 2 < p)
  have hC_cancel : C₀ * (∏ p ∈ sN, (twinFactor p)⁻¹) ≤ 1 := by
    have hprod_pos : 0 < ∏ p ∈ sN, twinFactor p :=
      Finset.prod_pos fun p _ => by linarith [(twinFactor_bounds p).1]
    have hinv : (∏ p ∈ sN, (twinFactor p)⁻¹) = (∏ p ∈ sN, twinFactor p)⁻¹ :=
      Finset.prod_inv_distrib twinFactor
    rw [hinv, ← div_eq_mul_inv, div_le_one hprod_pos]
    exact C₀_le_finset_prod sN
  have hsub_k : (k * N).primeFactors.filter (fun p => 2 < p) \ sN ⊆
      k.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpX, hp2⟩ := Finset.mem_filter.mp h1
    have ⟨hpP, hdvd, _⟩ := Nat.mem_primeFactors.mp hpX
    have hnotN : ¬ p ∣ N := by
      intro hdN
      exact h2 (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpP, hdN, by omega⟩, hp2⟩)
    have hdk : p ∣ k := (hpP.dvd_mul.mp hdvd).resolve_right hnotN
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpP, hdk, by omega⟩, hp2⟩
  have hprod_le : (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ sN,
      ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ oddPrimeProd k := by
    unfold oddPrimeProd
    rw [← Finset.prod_sdiff hsub_k]
    have hge1 : 1 ≤ ∏ p ∈ k.primeFactors.filter (fun p => 2 < p) \
        ((k * N).primeFactors.filter (fun p => 2 < p) \ sN), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine finset_one_le_prod _ _ fun p hp => ?_
      have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      rw [one_le_div (by linarith)]; linarith
    have hnn : 0 ≤ ∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ sN,
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hodd_nn : 0 ≤ oddPrimeProd k := by
    unfold oddPrimeProd
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hdiff_nn : 0 ≤ ∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ sN,
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  calc C₀ * (∏ p ∈ sN, (twinFactor p)⁻¹) *
        (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ sN, ((p : ℝ) - 1) / ((p : ℝ) - 2))
      ≤ 1 * (∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ sN, ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_right hC_cancel hdiff_nn
    _ = ∏ p ∈ (k * N).primeFactors.filter (fun p => 2 < p) \ sN, ((p : ℝ) - 1) / ((p : ℝ) - 2) := one_mul _
    _ ≤ oddPrimeProd k := hprod_le

lemma totient_ratio_le_two_oddPrimeProd {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (N.totient : ℝ) / (N : ℝ) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) ≤
      2 * oddPrimeProd k := by
  have hN0 : 0 < N := by omega
  have hk0 : 0 < k := by omega
  have hX0 : 0 < k * N := Nat.mul_pos hk0 hN0
  have htotX_pos : (0 : ℝ) < ((k * N).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hX0
  have htotk_pos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk0
  have hstep1 : (N.totient : ℝ) / (N : ℝ) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) ≤
      (k : ℝ) / (k.totient : ℝ) := by
    have hprod_le : (N.totient : ℝ) / (N : ℝ) * ((k.totient : ℝ) / (k : ℝ)) ≤
        ((k * N).totient : ℝ) / ((k * N : ℕ) : ℝ) := by
      rw [totient_div_eq_prod hN0, totient_div_eq_prod hk0, totient_div_eq_prod hX0]
      have hsubN : N.primeFactors ⊆ (k * N).primeFactors := by
        intro p hp
        have ⟨hpP, hd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hpP, hd.trans (dvd_mul_left N k), hX0.ne'⟩
      rw [← Finset.prod_sdiff hsubN, mul_comm (∏ p ∈ _ \ _, _)]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p hp => ?_)
      · have hsubk : (k * N).primeFactors \ N.primeFactors ⊆ k.primeFactors := by
          intro p hp
          have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
          have ⟨hpP, hd, _⟩ := Nat.mem_primeFactors.mp h1
          have hnotN : ¬ p ∣ N := fun hdN => h2 (Nat.mem_primeFactors.mpr ⟨hpP, hdN, hN0.ne'⟩)
          exact Nat.mem_primeFactors.mpr ⟨hpP, (hpP.dvd_mul.mp hd).resolve_right hnotN, hk0.ne'⟩
        have hfac_bounds : ∀ p ∈ k.primeFactors, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
          exact ⟨by rw [sub_nonneg, div_le_one (by linarith)]; linarith, by linarith [show 0 < 1 / (p : ℝ) by positivity]⟩
        rw [← Finset.prod_sdiff hsubk]
        have hle1 : ∏ p ∈ k.primeFactors \ ((k * N).primeFactors \ N.primeFactors), (1 - 1 / (p : ℝ)) ≤ 1 :=
          finset_prod_le_one _ _ (fun p hp => (hfac_bounds p (Finset.mem_sdiff.mp hp).1).1)
            (fun p hp => (hfac_bounds p (Finset.mem_sdiff.mp hp).1).2)
        have hnn : 0 ≤ ∏ p ∈ (k * N).primeFactors \ N.primeFactors, (1 - 1 / (p : ℝ)) :=
          Finset.prod_nonneg fun p hp => (hfac_bounds p (hsubk hp)).1
        nlinarith
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hXR : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hprod_le (div_nonneg hXR.le htotX_pos.le)
    rw [div_mul_div_cancel₀ hXR.ne', div_self htotX_pos.ne'] at h1
    have h2 : (N.totient : ℝ) / (N : ℝ) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        ((k.totient : ℝ) / (k : ℝ)) ≤ 1 := by linarith
    rw [le_div_iff₀ htotk_pos]
    have h3 := mul_le_mul_of_nonneg_right h2 hkR.le
    have h4 : (N.totient : ℝ) / (N : ℝ) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        ((k.totient : ℝ) / (k : ℝ)) * (k : ℝ) =
        (N.totient : ℝ) / (N : ℝ) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) * (k.totient : ℝ) := by
      field_simp [hkR.ne']
    linarith
  have hstep2 : (k : ℝ) / (k.totient : ℝ) ≤ 2 * oddPrimeProd k := by
    have hinv : (k : ℝ) / (k.totient : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      have hdiv := totient_div_eq_prod hk0
      rw [show (k : ℝ) / (k.totient : ℝ) = ((k.totient : ℝ) / (k : ℝ))⁻¹ by field_simp, hdiv,
        ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    rw [hinv]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => 2 < p)
      (fun p => (p : ℝ) / ((p : ℝ) - 1))).symm
    rw [hsplit]
    have hodd_le : (∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1)) ≤
        oddPrimeProd k := by
      unfold oddPrimeProd
      refine finset_prod_le_prod _ _ _ (fun p hp => ?_) (fun p hp => ?_)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
        exact div_nonneg (by linarith) (by linarith)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have heven_le : (∏ p ∈ k.primeFactors.filter (fun p => ¬ 2 < p), (p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
      by_cases h2 : 2 ∈ k.primeFactors
      · have hfilt2 : k.primeFactors.filter (fun p => ¬ 2 < p) = {2} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hp, hle⟩
            have hge := (Nat.mem_primeFactors.mp hp).1.two_le
            omega
          · rintro rfl; exact ⟨h2, by omega⟩
        rw [hfilt2, Finset.prod_singleton]; norm_num
      · have hfilt0 : k.primeFactors.filter (fun p => ¬ 2 < p) = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hp hle
          have hge := (Nat.mem_primeFactors.mp hp).1.two_le
          have : p = 2 := by omega
          subst this; exact h2 hp
        rw [hfilt0, Finset.prod_empty]; norm_num
    have hodd_nn : 0 ≤ ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  exact hstep1.trans hstep2

lemma oddPrimeProd_le (k : ℕ) (hk : 1 ≤ k) :
    oddPrimeProd k ≤ (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) := by
  unfold oddPrimeProd
  set s := k.primeFactors.filter (fun p => 2 < p)
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun p => p < 205)]
  have hsmall : (∏ p ∈ s.filter (fun p => p < 205), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (2 : ℝ) ^ 205 := by
    have h1 : (∏ p ∈ s.filter (fun p => p < 205), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        ∏ _p ∈ s.filter (fun p => p < 205), (2 : ℝ) := by
      refine finset_prod_le_prod _ _ _ (fun p hp => ?_) (fun p hp => ?_)
      · have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
      · have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        rw [div_le_iff₀ (by linarith)]; linarith
    rw [Finset.prod_const] at h1
    have hcard : (s.filter (fun p => p < 205)).card ≤ 205 := by
      have hsub : s.filter (fun p => p < 205) ⊆ Finset.range 205 := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range 205)
    exact h1.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard)
  have hbig : (∏ p ∈ s.filter (fun p => ¬ p < 205), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      (k : ℝ) ^ (1 / 200 : ℝ) := by
    have hterm : ∀ p ∈ s.filter (fun p => ¬ p < 205),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (p : ℝ) ^ (1 / 200 : ℝ) := by
      intro p hp
      have hp205 : 205 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hpR : (205 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp205
      have hexp1 : Real.exp 1 ≤ (p : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      have hlog1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 1) hexp1
        simpa [Real.log_exp] using this
      have hfrac : 1 / ((p : ℝ) - 2) ≤ (1 / 200 : ℝ) * Real.log (p : ℝ) := by
        have h1 : 1 / ((p : ℝ) - 2) ≤ 1 / 200 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      calc ((p : ℝ) - 1) / ((p : ℝ) - 2)
          = 1 / ((p : ℝ) - 2) + 1 := by field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring
        _ ≤ Real.exp (1 / ((p : ℝ) - 2)) := Real.add_one_le_exp _
        _ ≤ Real.exp ((1 / 200 : ℝ) * Real.log (p : ℝ)) := Real.exp_le_exp.mpr hfrac
        _ = (p : ℝ) ^ (1 / 200 : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
    have h1 : (∏ p ∈ s.filter (fun p => ¬ p < 205), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        ∏ p ∈ s.filter (fun p => ¬ p < 205), (p : ℝ) ^ (1 / 200 : ℝ) :=
      finset_prod_le_prod _ _ _ (fun p hp => by
        have hp205 : 205 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
        have hpR : (205 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp205
        exact div_nonneg (by linarith) (by linarith)) hterm
    have h2 : (∏ p ∈ s.filter (fun p => ¬ p < 205), (p : ℝ) ^ (1 / 200 : ℝ)) =
        (∏ p ∈ s.filter (fun p => ¬ p < 205), (p : ℝ)) ^ (1 / 200 : ℝ) :=
      finset_prod_rpow _ _ _ fun p _ => Nat.cast_nonneg p
    have hsub_pf : s.filter (fun p => ¬ p < 205) ⊆ k.primeFactors := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hprod_nat_le : (∏ p ∈ s.filter (fun p => ¬ p < 205), p) ≤ k := by
      have hd1 : (∏ p ∈ s.filter (fun p => ¬ p < 205), p) ∣ (∏ p ∈ k.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf
      have hd2 : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
      exact Nat.le_of_dvd (by omega) (hd1.trans hd2)
    have hprod_R_le : (∏ p ∈ s.filter (fun p => ¬ p < 205), (p : ℝ)) ≤ (k : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast hprod_nat_le
    refine h1.trans ?_
    rw [h2]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hprod_R_le (by norm_num)
  have hbig_nn : 0 ≤ ∏ p ∈ s.filter (fun p => ¬ p < 205), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp205 : 205 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hpR : (205 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp205
      exact div_nonneg (by linarith) (by linarith)
  exact mul_le_mul hsmall hbig hbig_nn (by positivity)

lemma totient_mul_S_rpow_le {N k : ℕ} (hN : 2 ≤ N) (he : Even N) (hk : 1 ≤ k) :
    (N.totient : ℝ) / (N : ℝ) * S (k * N) ≤ (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) :=
  (totient_mul_S_le_oddPrimeProd hN he hk).trans (oddPrimeProd_le k hk)

lemma totient_ratio_rpow_le {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (N.totient : ℝ) / (N : ℝ) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) ≤
      2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) :=
  (totient_ratio_le_two_oddPrimeProd hN hk).trans (by
    have := oddPrimeProd_le k hk; linarith)

/-!
### Proper prime powers count and `vonMangoldt` elementary bounds
-/

lemma proper_prime_power_card_le (X : ℕ) (hX : 2 ≤ X) :
    (((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by
  have hnat : ((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.sqrt X * Nat.log 2 X := by
    let Pset := (Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))
    have hsub : (Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
        Pset.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      obtain ⟨⟨_, hmX⟩, hpp, hnp⟩ := hm
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, e, hp, hepos, rfl⟩ := hpp
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1; rw [pow_one] at hnp; exact hnp hp
      have hp2 : 2 ≤ p := hp.two_le
      have hp_sq : p * p ≤ X := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
          _ ≤ X := hmX.le
      have hp_sqrt : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
      have h2e : 2 ^ e ≤ X := by
        calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
          _ ≤ X := hmX.le
      have he_log : e ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h2e
      exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp2, hp_sqrt⟩, Finset.mem_Icc.mpr ⟨he2, he_log⟩⟩, rfl⟩
    calc ((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card
        ≤ (Pset.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ Pset.card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt X * Nat.log 2 X := by
          apply Nat.mul_le_mul <;> (rw [Nat.card_Icc]; omega)
  have hsqrt : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le X
  have hlog : (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 X)) hpow
    rw [Real.log_pow] at hl
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl
  calc (((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ)
      ≤ ((Nat.sqrt X * Nat.log 2 X : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := by push_cast; rfl
    _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) :=
        mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

lemma nonprime_pair_card_le (X : ℕ) (hX : 2 ≤ X) :
    (((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ IsPrimePow (X - m) ∧
      ¬ (m.Prime ∧ (X - m).Prime))).card : ℝ) ≤
      2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by
  let S1 := (Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  let S2 := (Finset.Ico 1 X).filter (fun m => IsPrimePow (X - m) ∧ ¬ (X - m).Prime)
  have hsub : (Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ IsPrimePow (X - m) ∧
      ¬ (m.Prime ∧ (X - m).Prime)) ⊆ S1 ∪ S2 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_union, S1, S2] at hm ⊢
    rcases not_and_or.mp hm.2.2.2 with h1 | h2
    · exact Or.inl ⟨hm.1, hm.2.1, h1⟩
    · exact Or.inr ⟨hm.1, hm.2.2.1, h2⟩
  have hcard2 : S2.card = S1.card := by
    refine Finset.card_bij (fun m _ => X - m) ?_ ?_ ?_
    · intro m hm
      simp only [S2, S1, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, hm.2⟩
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [S2, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
      omega
    · intro m hm
      simp only [S2, S1, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      refine ⟨X - m, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have heq : X - (X - m) = m := by omega
      rw [heq]; exact hm.2
  have hle : ((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ IsPrimePow (X - m) ∧
      ¬ (m.Prime ∧ (X - m).Prime))).card ≤ 2 * S1.card := by
    calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ = 2 * S1.card := by omega
  have hR : (((Finset.Ico 1 X).filter (fun m => IsPrimePow m ∧ IsPrimePow (X - m) ∧
      ¬ (m.Prime ∧ (X - m).Prime))).card : ℝ) ≤ 2 * (S1.card : ℝ) := by
    exact_mod_cast hle
  have hpp := proper_prime_power_card_le X hX
  linarith

lemma vonMangoldt_mul_le_sq_log {X m : ℕ} (hm1 : 1 ≤ m) (hmX : m < X) :
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) ≤
      (Real.log (X : ℝ)) ^ 2 := by
  have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (X : ℝ) :=
    (ArithmeticFunction.vonMangoldt_le_log).trans
      (Real.log_le_log (by positivity) (by exact_mod_cast hmX.le))
  have h2 : ArithmeticFunction.vonMangoldt (X - m) ≤ Real.log (X : ℝ) :=
    (ArithmeticFunction.vonMangoldt_le_log).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < X - m by omega))
        (by exact_mod_cast Nat.sub_le X m))
  have hnn1 := ArithmeticFunction.vonMangoldt_nonneg (n := m)
  have hnn2 := ArithmeticFunction.vonMangoldt_nonneg (n := X - m)
  rw [sq]
  exact mul_le_mul h1 h2 hnn2 (hnn1.trans h1)

/-!
### Elementary log / rpow / summability helpers
-/

lemma real_log_le_rpow_quarter (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 400 * x ^ (1 / 400 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 400 : ℝ))
  rw [Real.log_rpow hx0] at h
  linarith

lemma summable_nat_add_one_rpow (p : ℝ) (hp : 1 < p) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p)) := by
  have h := Real.summable_nat_rpow_inv.mpr hp
  have h' : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact (summable_nat_add_iff 1).mpr h'

/-!
### Integrability of `A`, Mellin transform `cCoeff`, and Dirichlet series for `f`
-/

lemma measurable_Mod (B : ℝ) : Measurable (Mellin.Mod B) := by
  unfold Mellin.Mod
  have hP := measurable_Pwin B
  have hint : Measurable (fun v : ℝ => ∫ r in Icc (0 : ℝ) 1, Pwin B v r) :=
    hP.stronglyMeasurable.integral_prod_right.measurable
  exact measurable_id.mul hint

lemma A_eq_split (N k : ℕ) (B v : ℝ) :
    A N k B v =
      (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
            (v * Pwin B v ((m : ℝ) / ((k * N : ℕ) : ℝ)))) -
      (N.totient : ℝ) / (N : ℝ) * S (k * N) * Mellin.Mod B v := by
  unfold A Mellin.Mod Pwin
  rw [mul_sub, Finset.mul_sum]
  have h1 : v * ((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
          (W B (1 / 2) (v * ((m : ℝ) / ((k * N : ℕ) : ℝ))) *
            W B (1 / 2) (v * (1 - (m : ℝ) / ((k * N : ℕ) : ℝ))))) =
      (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
            (v * (W B (1 / 2) (v * ((m : ℝ) / ((k * N : ℕ) : ℝ))) *
              W B (1 / 2) (v * (1 - (m : ℝ) / ((k * N : ℕ) : ℝ))))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.mul_sum] at h1
  rw [← h1]; ring

lemma measurable_A (N k : ℕ) (B : ℝ) : Measurable (A N k B) := by
  have hfun : A N k B = fun v : ℝ =>
      (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        (∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
            (v * Pwin B v ((m : ℝ) / ((k * N : ℕ) : ℝ)))) -
      (N.totient : ℝ) / (N : ℝ) * S (k * N) * Mellin.Mod B v :=
    funext (A_eq_split N k B)
  rw [hfun]
  have hsum : Measurable (fun v : ℝ =>
      ∑ m ∈ (Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k * N - m) *
          (v * Pwin B v ((m : ℝ) / ((k * N : ℕ) : ℝ)))) := by
    refine Finset.measurable_sum ((Finset.Ico 1 (k * N)).filter (fun m => (m * (k * N - m)).Coprime N))
      fun m _ => ?_
    have hPm : Measurable (fun v : ℝ => Pwin B v ((m : ℝ) / ((k * N : ℕ) : ℝ))) :=
      (measurable_Pwin B).comp (measurable_id.prodMk measurable_const)
    exact measurable_const.mul (measurable_id.mul hPm)
  exact (measurable_const.mul hsum).sub (measurable_const.mul (measurable_Mod B))

private lemma finset_integrable_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_integral_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (finset_integrable_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma A_integrable_and_mellin {N k : ℕ} {B C_W : ℝ}
    (hN : 2 ≤ N) (he : Even N) (hk : 1 ≤ k) (hB : 1 ≤ B) (hCW : 0 < C_W)
    (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2) :
    IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * |A N k B v|) (Ioi (0 : ℝ)) ∧
    (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |A N k B v|) ≤
      4 * C_W ^ 2 * B * (Real.log ((k * N : ℕ) : ℝ)) ^ 2 +
        4 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) ∧
    (∀ u : ℝ,
      let z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * (A N k B v : ℂ)) = cCoeff N k B u) := by
  have hMod := Mellin.Mod_bounds hB hCW hM hW
  set X := k * N
  have hX2 : 2 ≤ X := by
    have : 1 * 2 ≤ k * N := Nat.mul_le_mul hk hN
    omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let F := (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N)
  have hr_mem : ∀ m ∈ F, 0 < (m : ℝ) / (X : ℝ) ∧ (m : ℝ) / (X : ℝ) < 1 := by
    intro m hm
    have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    exact ⟨div_pos (by exact_mod_cast hmI.1) hXpos,
      (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)⟩
  have hH0_m : ∀ m ∈ F,
      IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * Pwin B v ((m : ℝ) / (X : ℝ))) (Ioi (0 : ℝ)) ∧
      H0 B ((m : ℝ) / (X : ℝ)) ≤ 4 * C_W ^ 2 * B := by
    intro m hm
    have ⟨hr0, hr1⟩ := hr_mem m hm
    have h := H0_integrable_and_bound hB hCW hM hW hr0 hr1
    refine ⟨h.1, h.2.trans ?_⟩
    have hden : 1 ≤ (1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2|) ^ 2 := by
      have : 1 ≤ 1 + 2 * B * |(m : ℝ) / (X : ℝ) - 1 / 2| := by
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg ((m : ℝ) / (X : ℝ) - 1 / 2))]
      nlinarith
    exact div_le_self (by positivity) hden
  -- Pointwise domination of v^(1/100) * |A N k B v|
  let dom : ℝ → ℝ := fun v =>
    (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
      (∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
        (v ^ (101 / 100 : ℝ) * Pwin B v ((m : ℝ) / (X : ℝ)))) +
    (N.totient : ℝ) / (N : ℝ) * S X * (v ^ (1 / 100 : ℝ) * Mellin.Mod B v)
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) := by
    refine Integrable.add ?_ ?_
    · refine Integrable.const_mul ?_ _
      refine finset_integrable_sum F fun m hm => ?_
      exact (hH0_m m hm).1.const_mul _
    · exact hMod.1.const_mul _
  have hpt_le : ∀ v ∈ Ioi (0 : ℝ), ‖v ^ (1 / 100 : ℝ) * |A N k B v|‖ ≤ dom v := by
    intro v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hpow : v ^ (1 / 100 : ℝ) * v = v ^ (101 / 100 : ℝ) := by
      rw [← Real.rpow_add_one hv0.ne']; norm_num
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (abs_nonneg _))]
    rw [A_eq_split]
    have htri := abs_sub
      ((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        ∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          (v * Pwin B v ((m : ℝ) / (X : ℝ))))
      ((N.totient : ℝ) / (N : ℝ) * S X * Mellin.Mod B v)
    have h1nn : 0 ≤ (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        ∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          (v * Pwin B v ((m : ℝ) / (X : ℝ))) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
        mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          (mul_nonneg hv0.le (Pwin_nonneg hM _ _)))
    have h2nn : 0 ≤ (N.totient : ℝ) / (N : ℝ) * S X * Mellin.Mod B v :=
      mul_nonneg (mul_nonneg (by positivity) (S_nonneg X)) (Mellin.Mod_nonneg hM v hv0.le)
    rw [abs_of_nonneg h1nn, abs_of_nonneg h2nn] at htri
    calc v ^ (1 / 100 : ℝ) * |((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
              ∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
                (v * Pwin B v ((m : ℝ) / (X : ℝ)))) -
            (N.totient : ℝ) / (N : ℝ) * S X * Mellin.Mod B v|
        ≤ v ^ (1 / 100 : ℝ) * (((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
              ∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
                (v * Pwin B v ((m : ℝ) / (X : ℝ)))) +
            (N.totient : ℝ) / (N : ℝ) * S X * Mellin.Mod B v) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hv0.le _)
      _ = dom v := by
          unfold dom
          rw [mul_add, show v ^ (1 / 100 : ℝ) * ((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
              ∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
                (v * Pwin B v ((m : ℝ) / (X : ℝ)))) =
              (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
                ∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
                  ((v ^ (1 / 100 : ℝ) * v) * Pwin B v ((m : ℝ) / (X : ℝ))) by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring]
          rw [hpow]; ring
  have hmeas_A : AEStronglyMeasurable (fun v : ℝ => v ^ (1 / 100 : ℝ) * |A N k B v|)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((measurable_id.pow_const _).mul (measurable_A N k B).abs).aestronglyMeasurable
  have hint_A : IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * |A N k B v|) (Ioi (0 : ℝ)) :=
    hdom_int.mono' hmeas_A ((ae_restrict_mem measurableSet_Ioi).mono hpt_le)
  have hbound_A : (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |A N k B v|) ≤
      4 * C_W ^ 2 * B * (Real.log (X : ℝ)) ^ 2 +
        4 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) := by
    have hmono : (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |A N k B v|) ≤ ∫ v in Ioi (0 : ℝ), dom v :=
      setIntegral_mono_on hint_A hdom_int measurableSet_Ioi fun v hv => by
        have h := hpt_le v hv
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (abs_nonneg _))] at h
        exact h
    have hdom_eq : (∫ v in Ioi (0 : ℝ), dom v) =
        (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
          (∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
            H0 B ((m : ℝ) / (X : ℝ))) +
        (N.totient : ℝ) / (N : ℝ) * S X * (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mellin.Mod B v) := by
      unfold dom
      rw [integral_add
        ((finset_integrable_sum F fun m hm => (hH0_m m hm).1.const_mul _).const_mul _)
        (hMod.1.const_mul _),
        integral_const_mul, integral_const_mul,
        finset_integral_sum F fun m hm => (hH0_m m hm).1.const_mul _]
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul]; rfl
    have hterm1 : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
        (∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          H0 B ((m : ℝ) / (X : ℝ))) ≤
        4 * C_W ^ 2 * B * (Real.log (X : ℝ)) ^ 2 := by
      have hsum_le : (∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
          H0 B ((m : ℝ) / (X : ℝ))) ≤ (F.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B)) := by
        calc (∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
                H0 B ((m : ℝ) / (X : ℝ)))
            ≤ ∑ _m ∈ F, ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
              have hvm := vonMangoldt_mul_le_sq_log hmI.1 hmI.2
              have hH0_nn : 0 ≤ H0 B ((m : ℝ) / (X : ℝ)) :=
                setIntegral_nonneg measurableSet_Ioi fun v hv =>
                  mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Pwin_nonneg hM _ _)
              exact mul_le_mul hvm (hH0_m m hm).2 hH0_nn (sq_nonneg _)
          _ = (F.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (F.card : ℝ) ≤ (X : ℝ) := by
        have h1 : F.card ≤ (Finset.Ico 1 X).card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Ico] at h1
        exact_mod_cast (h1.trans (Nat.sub_le X 1))
      have htot_le : (N.totient : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.totient_le N
      have hpref_le : (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) * (X : ℝ) ≤ 1 := by
        have hXeq : (X : ℝ) = (k : ℝ) * (N : ℝ) := by unfold X; push_cast; rfl
        rw [hXeq]
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        rw [show (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) * ((k : ℝ) * (N : ℝ)) =
            (N.totient : ℝ) / (N : ℝ) by field_simp [hkpos.ne', hNpos.ne']]
        exact (div_le_one hNpos).mpr htot_le
      calc (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
              (∑ m ∈ F, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) *
                H0 B ((m : ℝ) / (X : ℝ)))
          ≤ (N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) *
              ((X : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (4 * C_W ^ 2 * B))) :=
            mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))) (by positivity)
        _ = ((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) * (X : ℝ)) *
              (4 * C_W ^ 2 * B * (Real.log (X : ℝ)) ^ 2) := by ring
        _ ≤ 1 * (4 * C_W ^ 2 * B * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hpref_le (by positivity)
        _ = 4 * C_W ^ 2 * B * (Real.log (X : ℝ)) ^ 2 := one_mul _
    have hterm2 : (N.totient : ℝ) / (N : ℝ) * S X *
        (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mellin.Mod B v) ≤
        4 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) := by
      have hS := totient_mul_S_rpow_le hN he hk
      have hMod_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mellin.Mod B v :=
        setIntegral_nonneg measurableSet_Ioi fun v hv =>
          mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Mellin.Mod_nonneg hM v (mem_Ioi.mp hv).le)
      calc (N.totient : ℝ) / (N : ℝ) * S X *
              (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * Mellin.Mod B v)
          ≤ ((2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ)) * (4 * C_W ^ 2) :=
            mul_le_mul hS hMod.2.1 hMod_nn (by positivity)
        _ = 4 * C_W ^ 2 * (2 : ℝ) ^ 205 * (k : ℝ) ^ (1 / 200 : ℝ) := by ring
    linarith
  have hmellin : ∀ u : ℝ,
      let z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * (A N k B v : ℂ)) = cCoeff N k B u := by
    intro u z
    have hrew : ∀ v : ℝ, (v : ℂ) ^ (z - 1) * (A N k B v : ℂ) =
        (((N.totient : ℝ) / ((k : ℝ) * (N : ℝ) ^ 2) : ℝ) : ℂ) *
          (∑ m ∈ F, ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
            ((v : ℂ) ^ (z - 1) * ((v * Pwin B v ((m : ℝ) / (X : ℝ)) : ℝ) : ℂ))) -
        (((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) *
          ((v : ℂ) ^ (z - 1) * ((Mellin.Mod B v : ℝ) : ℂ)) := by
      intro v
      rw [A_eq_split]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => by ring
      · ring
    have hint_m : ∀ m ∈ F, IntegrableOn (fun v : ℝ =>
        ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
          ((v : ℂ) ^ (z - 1) * ((v * Pwin B v ((m : ℝ) / (X : ℝ)) : ℝ) : ℂ))) (Ioi (0 : ℝ)) := by
      intro m hm
      have ⟨hr0, hr1⟩ := hr_mem m hm
      exact (Hc_integrableOn hM hr0 hr1 (hH0_m m hm).1 u).const_mul _
    have hint_mod : IntegrableOn (fun v : ℝ =>
        (v : ℂ) ^ (z - 1) * ((Mellin.Mod B v : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun v : ℝ =>
          (v : ℂ) ^ (z - 1) * ((Mellin.Mod B v : ℝ) : ℂ)) (volume.restrict (Ioi (0 : ℝ))) :=
        (((Complex.continuous_ofReal.measurable.pow_const _).mul
          (Complex.continuous_ofReal.measurable.comp (measurable_Mod B)))).aestronglyMeasurable
      refine hMod.1.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
      have hv0 : 0 < v := mem_Ioi.mp hv
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
        Real.norm_of_nonneg (Mellin.Mod_nonneg hM v hv0.le)]
      have hre : (z - 1).re = 1 / 100 := by unfold z; simp; norm_num
      rw [hre]
    simp_rw [hrew]
    rw [integral_sub
      ((finset_integrable_sum F hint_m).const_mul _)
      (hint_mod.const_mul _),
      integral_const_mul, integral_const_mul,
      finset_integral_sum F hint_m]
    unfold cCoeff actualC ModC
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]; rfl
  exact ⟨hint_A, hbound_A, hmellin⟩

lemma cCoeff_lower_bound {N k : ℕ} {B u : ℝ} (hN : 2 ≤ N) (he : Even N) (hk : 1 ≤ k) :
    C₀ * ‖ModC B u‖ - ‖actualC N k B u‖ ≤ ‖cCoeff N k B u‖ := by
  have h1 : ‖(((N.totient : ℝ) / (N : ℝ) * S (k * N) : ℝ) : ℂ) * ModC B u‖ - ‖actualC N k B u‖ ≤
      ‖cCoeff N k B u‖ := by
    have htri := norm_sub_le ((((N.totient : ℝ) / (N : ℝ) * S (k * N) : ℝ) : ℂ) * ModC B u)
      (actualC N k B u)
    have hcomm : ‖(((N.totient : ℝ) / (N : ℝ) * S (k * N) : ℝ) : ℂ) * ModC B u - actualC N k B u‖ =
        ‖cCoeff N k B u‖ := by
      unfold cCoeff; rw [norm_sub_rev]
    have hrev := norm_sub_norm_le ((((N.totient : ℝ) / (N : ℝ) * S (k * N) : ℝ) : ℂ) * ModC B u)
      (actualC N k B u)
    rw [hcomm] at hrev
    exact hrev
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (S_nonneg (k * N)))] at h1
  have hS := C₀_le_totient_mul_S hN he hk
  have h2 := mul_le_mul_of_nonneg_right hS (norm_nonneg (ModC B u))
  linarith

end FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic
end
