import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharDecompZ

/-!
# Principal-Character Evaluation Tools for Type I and Type II Bottom Strip

Provides the elementary analytic bounds connecting `CharDecompZ` and `PrincipalRoughBounds`:
1. `pow_div_factorial_le_inv_pow_mul_exp`: `S^m / m! ≤ t^(-m) * exp(t * S)`
2. `bonf_inv_totient_approx_E1`: `∑_{s ∈ S1, u ⊥ ∏ s} (-1)^|s| / φ(∏ s) = E1 z (N * u) + O(exp(2 S) (2 S)^(2R)/(2R)!)`
3. `inv_E1_le_exp` and `sum_bonf_inv_totient_le_exp`
4. `rough_div_totient_le_three`: for `z`-rough `q ≤ N` with `2 log N ≤ z`, `q / φ(q) ≤ 3`
5. Principal-character evaluation lemmas for `T₁`, `T₂`, and `S_bot`.
-/

namespace KcOmegaTargetModmV2.TypeIPrincipalZ

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.CharDecompZ
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-- Elementary factorial tail bound: for `S ≥ 0`, `t > 0`, `m : ℕ`,
`S^m / m! ≤ t⁻¹ ^ m * exp (t * S)`. -/
lemma pow_div_factorial_le_inv_pow_mul_exp {S t : ℝ} (hS : 0 ≤ S) (ht : 0 < t) (m : ℕ) :
    S ^ m / (Nat.factorial m : ℝ) ≤ t⁻¹ ^ m * Real.exp (t * S) := by
  have h1 : (t * S) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (t * S) :=
    Real.pow_div_factorial_le_exp (t * S) (mul_nonneg ht.le hS) m
  have hrew : S ^ m / (Nat.factorial m : ℝ) = t⁻¹ ^ m * ((t * S) ^ m / (Nat.factorial m : ℝ)) := by
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr ht.le) m)

/-- Product of `1 + f p` over a finset bounded by `exp (∑ f p)` when `f p ≥ 0`. -/
lemma prod_one_add_le_exp_sum {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) :
    ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have h2 : ∏ p ∈ u, (1 + f p) ≤ ∏ p ∈ u, Real.exp (f p) :=
      ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hnn : 0 ≤ ∏ p ∈ u, (1 + f p) :=
      Finset.prod_nonneg fun p hp => by linarith [hf p (Finset.mem_insert_of_mem hp)]
    exact mul_le_mul h1 h2 hnn (Real.exp_nonneg _)

/-- For `Even M`, `E1 z M ≤ 1`. -/
lemma E1_le_one {z M : ℕ} (hMeven : Even M) : E1 z M ≤ 1 := by
  unfold E1
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) ∧ 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1) →
      ∏ p ∈ s, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha]
      have ha_b := hs a (Finset.mem_insert_self a u)
      have hu_nn : 0 ≤ ∏ p ∈ u, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun p hp => (hs p (Finset.mem_insert_of_mem hp)).1
      have hu_le : ∏ p ∈ u, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 :=
        ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      nlinarith
  refine hgen _ fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨_, hpr, hcop⟩
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ M := even_iff_two_dvd.mp hMeven
    have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) h2
    omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
  have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h0 : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- For even `M` with `N ∣ M`, `(E1 z M)⁻¹ ≤ exp (3 * ∑_{p ∈ P1_odd z N} 1 / p)`. -/
lemma inv_E1_le_exp {z N M : ℕ} (hMeven : Even M) (hNM : N ∣ M) :
    (E1 z M)⁻¹ ≤ Real.exp (3 * ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)) := by
  rw [E1_inv_eq_prod hMeven]
  have hsub : P1 z M ⊆ P1_odd z N := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hcop⟩
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ M := even_iff_two_dvd.mp hMeven
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) h2
      omega
    exact Finset.mem_filter.mpr ⟨hI, hpr, by have := hpr.two_le; omega, hcop.coprime_dvd_right hNM⟩
  have h1 : ∏ p ∈ P1 z M, (1 + (1 : ℝ) / ((p : ℝ) - 2)) ≤
      Real.exp (∑ p ∈ P1 z M, (1 : ℝ) / ((p : ℝ) - 2)) := by
    refine prod_one_add_le_exp_sum fun p hp => ?_
    have hgt2 : 2 < p := (Finset.mem_filter.mp (hsub hp)).2.2.1
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt2
    exact div_nonneg zero_le_one (by linarith)
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  calc ∑ p ∈ P1 z M, (1 : ℝ) / ((p : ℝ) - 2)
      ≤ ∑ p ∈ P1 z M, 3 * ((1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt2 : 2 < p := (Finset.mem_filter.mp (hsub hp)).2.2.1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt2
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
    _ = 3 * ∑ p ∈ P1 z M, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)

/-- Sum of `1 / φ(∏ s)` over any subset `S1 ⊆ (P1_odd z N).powerset` is bounded by `exp (2 * ∑_{p ∈ P1_odd z N} 1 / p)`. -/
lemma sum_bonf_inv_totient_le_exp {z N R₁ : ℕ} :
    ∑ s ∈ (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁),
        (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) ≤
      Real.exp (2 * ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)) := by
  have hrew : ∀ s ∈ (P1_odd z N).powerset,
      (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) := by
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    have hsqf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hpr
    rw [totient_eq_prod_primeFactors_sub_one hsqf, primeFactors_prod_primes hpr,
      Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hpr p hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one, one_div]
  calc ∑ s ∈ (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁),
          (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)
      ≤ ∑ s ∈ (P1_odd z N).powerset, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = ∑ s ∈ (P1_odd z N).powerset, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) :=
        Finset.sum_congr rfl hrew
    _ = ∏ p ∈ P1_odd z N, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
        have hgen : ∀ (U : Finset ℕ) (f : ℕ → ℝ), ∑ s ∈ U.powerset, ∏ p ∈ s, f p = ∏ p ∈ U, (1 + f p) := by
          intro U f
          induction U using Finset.induction_on with
          | empty => simp
          | @insert a u ha ih =>
            rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.prod_insert ha, ← ih]
            · trans (∑ s ∈ u.powerset, ∏ p ∈ s, f p) + f a * (∑ s ∈ u.powerset, ∏ p ∈ s, f p)
              · congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s hs => Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hs h))
              · ring
            · intro s₁ hs₁ s₂ hs₂ heq
              have h1 : a ∉ s₁ := fun h => ha (Finset.mem_powerset.mp hs₁ h)
              have h2 : a ∉ s₂ := fun h => ha (Finset.mem_powerset.mp hs₂ h)
              have := congrArg (fun t => t.erase a) heq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
            · rw [Finset.disjoint_left]
              intro s hs1 hs2
              rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
              exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))
        exact hgen (P1_odd z N) (fun p => (1 : ℝ) / ((p : ℝ) - 1))
    _ ≤ Real.exp (∑ p ∈ P1_odd z N, (1 : ℝ) / ((p : ℝ) - 1)) := by
        refine prod_one_add_le_exp_sum fun p hp => ?_
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
        exact div_nonneg zero_le_one (by linarith)
    _ ≤ Real.exp (2 * ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith

/-- For any `z`-rough `q` with `1 ≤ q ≤ N`, `8 ≤ z`, and `2 * log N ≤ z`, `q / φ(q) ≤ 3`. -/
lemma rough_div_totient_le_three {z N q : ℕ} (hz : 8 ≤ z) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hrough : ∀ p ∈ q.primeFactors, z < p) (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) ≤ 3 := by
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr hq1
  have hinv := totient_div_eq_prod hq1
  have heq : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [← inv_div, hinv, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [one_sub_div h1, inv_div]; field_simp [h1, h2]; ring
  rw [heq]
  have h1 : ∏ p ∈ q.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine prod_one_add_le_exp_sum fun p hp => ?_
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  -- Bound `#q.primeFactors ≤ 2 * log N` via `2 ^ #q.primeFactors ≤ q ≤ N`
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2pow : 2 ^ q.primeFactors.card ≤ N := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd hq1 (Nat.prod_primeFactors_dvd q)
        _ ≤ N := hqN
    have h2R : (2 : ℝ) ^ q.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h2pow
    have hlog2 := Real.log_le_log (by positivity) h2R
    rw [Real.log_pow] at hlog2
    have hlt2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]
  have hsum_le : ∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    have hzR : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    calc ∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ _p ∈ q.primeFactors, (1 : ℝ) / (z : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : z < p := hrough p hp
          have hle : (z : ℝ) ≤ (p : ℝ) - 1 := by
            have : z + 1 ≤ p := hgt
            have : (z : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
            linarith
          exact one_div_le_one_div_of_le (by linarith) hle
      _ = (q.primeFactors.card : ℝ) / (z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (2 * Real.log (N : ℝ)) / (z : ℝ) := div_le_div_of_nonneg_right hcard_le (by linarith)
      _ ≤ 1 := (div_le_one (by linarith)).mpr hlog
  exact h1.trans ((Real.exp_le_exp.mpr hsum_le).trans (by linarith [Real.exp_one_lt_d9]))

/-- Bonferroni approximation to `E1 z (N * u)`:
`∑_{s ∈ S1, u ⊥ ∏ s} (-1)^|s| / φ(∏ s) = E1 z (N * u) + O(exp(2 S) * (2 S)^(2 R₁) / (2 R₁)!)`. -/
lemma bonf_inv_totient_approx_E1 {z N u R₁ : ℕ} (_hz : 8 ≤ z) (_hN : 2 ≤ N) (_hu : 1 ≤ u)
    (_huN : u.Coprime N) (hEv : Even (N * u)) :
    let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    |(∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
        (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) - E1 z (N * u)| ≤
      Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) := by
  intro S1 S_P1
  set P_u := P1 z (N * u)
  have hPu_eq : P_u = (P1_odd z N).filter (fun p => p.Coprime u) := by
    ext p
    simp only [P_u, P1, P1_odd, Finset.mem_filter]
    constructor
    · rintro ⟨hI, hpr, hcop⟩
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        have h2 : 2 ∣ N * u := even_iff_two_dvd.mp hEv
        have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) h2
        omega
      have hc := Nat.coprime_mul_iff_right.mp hcop
      exact ⟨⟨hI, hpr, by have := hpr.two_le; omega, hc.1⟩, hc.2⟩
    · rintro ⟨⟨hI, hpr, _, hcN⟩, hcu⟩
      exact ⟨hI, hpr, hcN.mul_right hcu⟩
  have hPu_sub : P_u ⊆ P1_odd z N := hPu_eq ▸ Finset.filter_subset _ _
  have hS1_eq : S1.filter (fun s => u.Coprime (∏ p ∈ s, p)) =
      P_u.powerset.filter (fun s => s.card ≤ 2 * R₁) := by
    ext s
    simp only [S1, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsP1, hcard⟩, hucop⟩
      refine ⟨fun p hp => ?_, hcard⟩
      rw [hPu_eq]
      exact Finset.mem_filter.mpr ⟨hsP1 hp, (hucop.coprime_dvd_right (Finset.dvd_prod_of_mem id hp)).symm⟩
    · rintro ⟨hsPu, hcard⟩
      refine ⟨⟨hsPu.trans hPu_sub, hcard⟩, Nat.Coprime.prod_right fun p hp => ?_⟩
      exact (Finset.mem_filter.mp (hPu_eq ▸ hsPu hp)).2.symm
  have hterm_eq : ∀ s ∈ P_u.powerset,
      (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) =
        ∏ p ∈ s, (-(1 : ℝ) / ((p : ℝ) - 1)) := by
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    have hsqf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hpr
    rw [totient_eq_prod_primeFactors_sub_one hsqf, primeFactors_prod_primes hpr,
      Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hpr p hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]; ring
  have hE1_sum : E1 z (N * u) = ∑ s ∈ P_u.powerset, (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := by
    unfold E1
    have h1 : ∏ p ∈ P_u, (1 - (1 : ℝ) / ((p : ℝ) - 1)) = ∏ p ∈ P_u, (1 + (-(1 : ℝ) / ((p : ℝ) - 1))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, Finset.prod_one_add]
    exact (Finset.sum_congr rfl hterm_eq).symm
  rw [hS1_eq, hE1_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not P_u.powerset (fun s => s.card ≤ 2 * R₁)
    (fun s => (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ))).symm
  have hdiff : (∑ s ∈ P_u.powerset.filter (fun s => s.card ≤ 2 * R₁), (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) -
      (∑ s ∈ P_u.powerset, (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) =
      -(∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁), (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) := by
    linarith
  rw [hdiff, abs_neg]
  set S_phi := ∑ p ∈ P_u, (1 : ℝ) / ((p : ℝ) - 1)
  have hSphi_le : S_phi ≤ 2 * S_P1 := by
    calc S_phi = ∑ p ∈ P_u, (1 : ℝ) / ((p : ℝ) - 1) := rfl
      _ ≤ ∑ p ∈ P_u, 2 * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hPu_sub hp)).2.2.1
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ p ∈ P_u, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * S_P1 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hPu_sub fun _ _ _ => by positivity) (by norm_num)
  have hSphi_nn : 0 ≤ S_phi := Finset.sum_nonneg fun p hp => by
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hPu_sub hp)).2.2.1
    exact div_nonneg zero_le_one (by linarith)
  have hSP1_nn : 0 ≤ 2 * S_P1 := hSphi_nn.trans hSphi_le
  -- Group `s ∈ P_u.powerset` with `s.card > 2 * R₁` by `k = s.card ∈ Ioc (2 * R₁) P_u.card`
  have hgroup : (∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁),
        |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)|) =
      ∑ k ∈ Finset.Ioc (2 * R₁) P_u.card,
        ∑ s ∈ P_u.powersetCard k, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) := by
    have hbiu : P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁) =
        (Finset.Ioc (2 * R₁) P_u.card).biUnion (fun k => P_u.powersetCard k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hs, hgt⟩
        exact ⟨s.card, ⟨by omega, Finset.card_le_card hs⟩, hs, rfl⟩
      · rintro ⟨k, ⟨hgt, _⟩, hs, rfl⟩
        exact ⟨hs, by omega⟩
    rw [hbiu, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s hs => ?_
      have hsP := (Finset.mem_powersetCard.mp hs).1
      rw [hterm_eq s (Finset.mem_powerset.mpr hsP), Finset.abs_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hPu_sub (hsP hp))).2.2.1
      rw [abs_div, abs_neg, abs_one, abs_of_nonneg (by linarith)]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  calc |∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁), (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)|
      ≤ ∑ s ∈ P_u.powerset.filter (fun s => ¬ s.card ≤ 2 * R₁),
          |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.Ioc (2 * R₁) P_u.card,
          ∑ s ∈ P_u.powersetCard k, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) := hgroup
    _ ≤ ∑ k ∈ Finset.Ioc (2 * R₁) P_u.card, (2 * S_P1) ^ k / (Nat.factorial k : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (Nat.factorial k : ℝ) * ∑ s ∈ P_u.powersetCard k, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ S_phi ^ k :=
          sum_powersetCard_prod_le (fun p hp => by
            have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hPu_sub hp)).2.2.1
            exact div_nonneg zero_le_one (by linarith)) k
        have h2 : ∑ s ∈ P_u.powersetCard k, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ S_phi ^ k / (Nat.factorial k : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm]; exact h1
        exact h2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hSphi_nn hSphi_le k) (Nat.cast_nonneg _))
    _ ≤ ∑ j ∈ Finset.range (P_u.card + 1),
          ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) * ((2 * S_P1) ^ j / (Nat.factorial j : ℝ)) := by
        -- Re-index `k = 2 * R₁ + j` via injection `k ↦ k - 2 * R₁`
        have hstep : ∑ k ∈ Finset.Ioc (2 * R₁) P_u.card, (2 * S_P1) ^ k / (Nat.factorial k : ℝ) ≤
            ∑ k ∈ Finset.Ioc (2 * R₁) P_u.card,
              ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
                ((2 * S_P1) ^ (k - 2 * R₁) / (Nat.factorial (k - 2 * R₁) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hgt : 2 * R₁ < k := (Finset.mem_Ioc.mp hk).1
          have hadd : 2 * R₁ + (k - 2 * R₁) = k := by omega
          have hfac : Nat.factorial (2 * R₁) * Nat.factorial (k - 2 * R₁) ≤ Nat.factorial k := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * R₁ ≤ k by omega)
            have hch : 1 ≤ k.choose (2 * R₁) := Nat.choose_pos (by omega)
            nlinarith
          have hfacR : (Nat.factorial (2 * R₁) : ℝ) * (Nat.factorial (k - 2 * R₁) : ℝ) ≤ (Nat.factorial k : ℝ) := by
            exact_mod_cast hfac
          rw [← mul_div_mul_comm, ← pow_add, hadd]
          exact div_le_div_of_nonneg_left (pow_nonneg hSP1_nn k)
            (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hfacR
        refine hstep.trans ?_
        have hinj : ∀ k₁ ∈ Finset.Ioc (2 * R₁) P_u.card, ∀ k₂ ∈ Finset.Ioc (2 * R₁) P_u.card,
            k₁ - 2 * R₁ = k₂ - 2 * R₁ → k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ heq => by
          have := (Finset.mem_Ioc.mp hk₁).1; have := (Finset.mem_Ioc.mp hk₂).1; omega
        have himg : (∑ k ∈ Finset.Ioc (2 * R₁) P_u.card,
              ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
                ((2 * S_P1) ^ (k - 2 * R₁) / (Nat.factorial (k - 2 * R₁) : ℝ))) =
            ∑ j ∈ (Finset.Ioc (2 * R₁) P_u.card).image (fun k => k - 2 * R₁),
              ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) * ((2 * S_P1) ^ j / (Nat.factorial j : ℝ)) :=
          (Finset.sum_image (f := fun j => ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
            ((2 * S_P1) ^ j / (Nat.factorial j : ℝ))) hinj).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have := (Finset.mem_Ioc.mp hk).2
        exact Finset.mem_range.mpr (by omega)
    _ = ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) *
          ∑ j ∈ Finset.range (P_u.card + 1), (2 * S_P1) ^ j / (Nat.factorial j : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) * Real.exp (2 * S_P1) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hSP1_nn _) (by positivity)
    _ = _ := mul_comm _ _

/-- Elementary bound `∑_{r ∈ Icc 1 W, rough_z r} 1 / φ(r) ≤ 3 * (1 + log W)` for `2 log N ≤ z`, `W ≤ N`. -/
lemma sum_rough_inv_totient_le {z N W : ℕ} (hz : 8 ≤ z) (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ)) :
    ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), (1 : ℝ) / (r.totient : ℝ) ≤
      3 * (1 + Real.log (W : ℝ)) := by
  calc _ ≤ ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), 3 * ((1 : ℝ) / (r : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rcases Finset.mem_filter.mp hr with ⟨hrI, hr1, hr_rough⟩
        have hrN : r ≤ N := (Finset.mem_Icc.mp hrI).2.trans hWN
        have hratio := rough_div_totient_le_three hz hr1 hrN hr_rough hlog
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        have hphi_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
        rw [mul_one_div, div_le_div_iff₀ hphi_pos hr_pos, one_mul]
        exact (div_le_iff₀ hphi_pos).mp hratio
    _ = 3 * ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), (1 : ℝ) / (r : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ r ∈ Finset.Icc 1 W, (1 : ℝ) / (r : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 3 * (1 + Real.log (W : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        simpa only [Nat.max_eq_right hW1] using PrincipalMuPhiRough.sum_Icc_inv_le W

/-- Principal-character evaluation for the Vaughan Type I log sum `T₁`.
Shifts the `u`-interval `Ioc A_d B_d` to the fixed interval `Ioc 0 (N - W - 1)`, swaps `u` outside
`(d, s)`, and uses `bonf_inv_totient_approx_E1` + `z_rough_moebius_totient_bounds` so `E1 z (N * u)`
cancels identically, leaving the exact main term `∑_{u < N - W, u ⊥ N, Even (N*u)} S0 (N * u) * F u`. -/
lemma principal_T1_eval {z N W R₁ : ℕ} {E_r S0_max : ℝ}
    (hz : 8 ≤ z) (hW : 16 ≤ W) (h2WN : 2 * W ≤ N)
    (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ))
    (hEr_nn : 0 ≤ E_r) (hS0_nn : 0 ≤ S0_max)
    (hS0_bd : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ N * N → S0 M ≤ S0_max)
    (hRough : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ N * N →
      |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ E_r ∧
      |(∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) - S0 M / E1 z M| ≤
        (1 + S0 M) * E_r)
    (F : ℕ → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) :
    let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    let L := Real.log (N : ℝ)
    let E_bonf := Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ))
    ‖(∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ z d),
        (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1)).filter
            (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
            ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
      ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (S0 (N * u) : ℂ) * F u‖ ≤
      6 * (W : ℝ) * L * Real.exp (2 * S_P1) +
      (N : ℝ) * (L * Real.exp (2 * S_P1) * E_r +
        Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
        S0_max * Real.exp (3 * S_P1) * E_bonf) := by
  intro S1 S_P1 L E_bonf
  have hN2 : 2 ≤ N := by omega
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set D_set := (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ z d)
  set U_fix := (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u))
  -- Fixed-interval principal sum `P_fix`
  let P_fix : ℂ := ∑ d ∈ D_set,
      (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
          ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u
  -- Helper: `d.Coprime (∏ p ∈ s, p)` for `d ∈ D_set` and `s ∈ S1`
  have hd_cop_s : ∀ d ∈ D_set, ∀ s ∈ S1, d.Coprime (∏ p ∈ s, p) := by
    intro d hd s hs
    have hd_rough := (Finset.mem_filter.mp hd).2.2
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpr := (Finset.mem_filter.mp (hsP hp)).2.1
    have hpz := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2
    refine (hpr.coprime_iff_not_dvd.mpr fun hpd => ?_).symm
    have hgt := hd_rough.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by have := hd_rough.1; omega⟩)
    omega
  -- Step 1: Bound the endpoint shift `‖P_raw - P_fix‖ ≤ 6 * W * L * exp (2 * S_P1)`
  have hshift :
      ‖(∑ d ∈ D_set, (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1)).filter
            (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
            ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) - P_fix‖ ≤
      6 * (W : ℝ) * L * Real.exp (2 * S_P1) := by
    dsimp only [P_fix]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ D_set, ‖(μ d : ℂ) * _ - (μ d : ℂ) * _‖
        ≤ ∑ _d ∈ D_set, 6 * L * Real.exp (2 * S_P1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.mp hd with ⟨hdI, _, hd1, hd_rough⟩
          have hdW : d ≤ W := (Finset.mem_Icc.mp hdI).2
          have hd_pos : 0 < d := by omega
          rw [← mul_sub, norm_mul]
          have hmu1 : ‖(μ d : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
          rw [one_mul, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          set Ad := N - d * ((N - 1) / d) - 1
          set Bd := N - d * (W / d) - 1
          have hAd_lt : Ad < d := by
            have h1 : N - 1 < ((N - 1) / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := N - 1) hd_pos; linarith
            have h2 : d * ((N - 1) / d) ≤ N - 1 := Nat.mul_div_le (N - 1) d
            have h3 : ((N - 1) / d + 1) * d = d * ((N - 1) / d) + d := by ring
            dsimp only [Ad]; omega
          have hBd_ge : N - W - 1 ≤ Bd := by
            have h1 : d * (W / d) ≤ W := Nat.mul_div_le W d
            dsimp only [Bd]; omega
          have hBd_le : Bd ≤ N - W - 1 + d := by
            have h1 : W < (W / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := W) hd_pos; linarith
            have h2 : (W / d + 1) * d = d * (W / d) + d := by ring
            have h3 : 1 ≤ W / d := Nat.div_pos hdW hd_pos
            dsimp only [Bd]; omega
          have hBd_ltN : Bd < N := by
            have h3 : 1 ≤ W / d := Nat.div_pos hdW hd_pos
            have h4 : 1 ≤ d * (W / d) := Nat.mul_pos hd_pos h3
            dsimp only [Bd]; omega
          have hdiff_s : ∀ s ∈ S1,
              ‖((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                  (∑ u ∈ (Finset.Ioc Ad Bd).filter (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
                    ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
                ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                  (∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
                    ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u)‖ ≤
              (6 * L) * ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) := by
            intro s hs
            rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
            set q := ∏ p ∈ s, p
            have hcop_dq : d.Coprime q := hd_cop_s d hd s hs
            have hphi_eq : ((d * q).totient : ℝ) = (d.totient : ℝ) * (q.totient : ℝ) := by
              exact_mod_cast Nat.totient_mul hcop_dq
            -- Re-express both filters with the same predicate `P_u`
            let P_u : ℕ → Prop := fun u => u.Coprime (N * d * q) ∧ Even (N * u)
            have hUfix_eq : U_fix.filter (fun u => u.Coprime (d * q)) = (Finset.Ioc 0 (N - W - 1)).filter P_u := by
              ext u; simp only [U_fix, P_u, Finset.mem_filter, mul_assoc, Nat.coprime_mul_iff_right]; tauto
            rw [hUfix_eq]
            let g : ℕ → ℂ := fun u =>
              if P_u u then ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u else 0
            have hsub_eq : (∑ u ∈ (Finset.Ioc Ad Bd).filter P_u, ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
                (∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter P_u, ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) =
                (∑ u ∈ Finset.Ioc (N - W - 1) Bd, g u) - (∑ u ∈ Finset.Ioc 0 Ad, g u) := by
              rw [Finset.sum_filter, Finset.sum_filter]
              have h1 : Finset.Ioc 0 Bd = Finset.Ioc 0 Ad ∪ Finset.Ioc Ad Bd := by
                ext u; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
              have h2 : Finset.Ioc 0 Bd = Finset.Ioc 0 (N - W - 1) ∪ Finset.Ioc (N - W - 1) Bd := by
                ext u; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
              have hd1 : Disjoint (Finset.Ioc 0 Ad) (Finset.Ioc Ad Bd) :=
                Finset.disjoint_left.mpr fun u hu1 hu2 => by
                  have := (Finset.mem_Ioc.mp hu1).2; have := (Finset.mem_Ioc.mp hu2).1; omega
              have hd2 : Disjoint (Finset.Ioc 0 (N - W - 1)) (Finset.Ioc (N - W - 1) Bd) :=
                Finset.disjoint_left.mpr fun u hu1 hu2 => by
                  have := (Finset.mem_Ioc.mp hu1).2; have := (Finset.mem_Ioc.mp hu2).1; omega
              have hs1 : ∑ u ∈ Finset.Ioc 0 Bd, g u = (∑ u ∈ Finset.Ioc 0 Ad, g u) + ∑ u ∈ Finset.Ioc Ad Bd, g u := by
                rw [h1, Finset.sum_union hd1]
              have hs2 : ∑ u ∈ Finset.Ioc 0 Bd, g u =
                  (∑ u ∈ Finset.Ioc 0 (N - W - 1), g u) + ∑ u ∈ Finset.Ioc (N - W - 1) Bd, g u := by
                rw [h2, Finset.sum_union hd2]
              dsimp only [g] at hs1 hs2 ⊢
              linear_combination hs2 - hs1
            have hg_bd : ∀ u, u ≤ Bd → ‖g u‖ ≤ L := by
              intro u hu
              dsimp only [g]; split_ifs
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have h1 : 0 ≤ Real.log ((N - u : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - u))
                have h2 : Real.log ((N - u : ℕ) : ℝ) ≤ L :=
                  Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (Nat.sub_le N u))
                have h3 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
                have h4 : Real.log (d : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr hd_pos) (by exact_mod_cast (by omega : d ≤ N))
                have habs : |Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ)| ≤ L :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                exact (mul_le_mul habs (hF u) (norm_nonneg _) hL_nn).trans_eq (mul_one L)
              · simp [hL_nn]
            have hsum_diff_bd : ‖(∑ u ∈ Finset.Ioc (N - W - 1) Bd, g u) - (∑ u ∈ Finset.Ioc 0 Ad, g u)‖ ≤
                2 * (d : ℝ) * L := by
              have hA_bd : ‖∑ u ∈ Finset.Ioc 0 Ad, g u‖ ≤ (d : ℝ) * L := by
                calc _ ≤ ∑ u ∈ Finset.Ioc 0 Ad, ‖g u‖ := norm_sum_le _ _
                  _ ≤ ∑ _u ∈ Finset.Ioc 0 Ad, L := Finset.sum_le_sum fun u hu =>
                      hg_bd u ((Finset.mem_Ioc.mp hu).2.trans (by omega))
                  _ = ((Finset.Ioc 0 Ad).card : ℝ) * L := by simp
                  _ ≤ (d : ℝ) * L := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast (by omega : Ad - 0 ≤ d)) hL_nn
              have hB_bd : ‖∑ u ∈ Finset.Ioc (N - W - 1) Bd, g u‖ ≤ (d : ℝ) * L := by
                calc _ ≤ ∑ u ∈ Finset.Ioc (N - W - 1) Bd, ‖g u‖ := norm_sum_le _ _
                  _ ≤ ∑ _u ∈ Finset.Ioc (N - W - 1) Bd, L := Finset.sum_le_sum fun u hu =>
                      hg_bd u (Finset.mem_Ioc.mp hu).2
                  _ = ((Finset.Ioc (N - W - 1) Bd).card : ℝ) * L := by simp
                  _ ≤ (d : ℝ) * L := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast (by omega : Bd - (N - W - 1) ≤ d)) hL_nn
              exact (norm_sub_le _ _).trans (by linarith)
            rw [hsub_eq, hphi_eq]
            have hratio := rough_div_totient_le_three hz hd1 (by omega : d ≤ N) hd_rough hlog
            calc (1 / ((d.totient : ℝ) * (q.totient : ℝ))) * ‖_‖
                ≤ (1 / ((d.totient : ℝ) * (q.totient : ℝ))) * (2 * (d : ℝ) * L) :=
                  mul_le_mul_of_nonneg_left hsum_diff_bd (by positivity)
              _ = (2 * ((d : ℝ) / (d.totient : ℝ)) * L) * ((1 : ℝ) / (q.totient : ℝ)) := by ring
              _ ≤ (6 * L) * ((1 : ℝ) / (q.totient : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          calc ∑ s ∈ S1, ‖_‖ ≤ ∑ s ∈ S1, (6 * L) * ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) :=
                Finset.sum_le_sum hdiff_s
            _ = (6 * L) * ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ (6 * L) * Real.exp (2 * S_P1) := mul_le_mul_of_nonneg_left sum_bonf_inv_totient_le_exp (by positivity)
      _ = (D_set.card : ℝ) * (6 * L * Real.exp (2 * S_P1)) := by simp
      _ ≤ (W : ℝ) * (6 * L * Real.exp (2 * S_P1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      _ = 6 * (W : ℝ) * L * Real.exp (2 * S_P1) := by ring
  -- Step 2: Swap `u ∈ U_fix` outside `(d, s)` in `P_fix` and evaluate each `u`-fiber
  have hPfix_swap : P_fix = ∑ u ∈ U_fix,
      ((∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
          (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ) *
      (((Real.log ((N - u : ℕ) : ℝ) *
          (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d), (μ d : ℝ) / (Nat.totient d : ℝ)) +
        ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ) * F u := by
    dsimp only [P_fix]
    -- Expand `d * ∏ s` totient and push `μ d` and `(-1)^#s / φ(∏ s)` inside `∑ u ∈ U_fix`
    have h1 : ∀ d ∈ D_set,
        (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
            ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u =
        ∑ u ∈ U_fix, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ))) : ℂ) * F u
          else 0 := by
      intro d hd
      rw [Finset.mul_sum]
      have hs_rew : ∀ s ∈ S1,
          (μ d : ℂ) * (((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ U_fix.filter (fun u => u.Coprime (d * ∏ p ∈ s, p)),
              ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) =
          ∑ u ∈ U_fix, if u.Coprime d ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ))) : ℂ) * F u
          else 0 := by
        intro s hs
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := U_fix)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hcop_dq := hd_cop_s d hd s hs
        have hphi : ((d * ∏ p ∈ s, p).totient : ℂ) = (d.totient : ℂ) * (((∏ p ∈ s, p).totient : ℕ) : ℂ) := by
          exact_mod_cast Nat.totient_mul hcop_dq
        simp only [Nat.coprime_mul_iff_right]
        split_ifs
        · rw [hphi]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hs_rew, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huN : u.Coprime N := (Finset.mem_filter.mp hu).2.1
    have hD_filt : (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d) =
        D_set.filter (fun d => u.Coprime d) := by
      ext d; simp only [D_set, Finset.mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_comm]; tauto
    rw [hD_filt]
    have hpull_s : (∑ d ∈ D_set, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ))) : ℂ) * F u
          else 0) =
        (∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
          (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ)) *
        (∑ d ∈ D_set.filter (fun d => u.Coprime d),
          ((((μ d : ℝ) / (Nat.totient d : ℝ)) * (Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ)) : ℝ) : ℂ)) * F u := by
      rw [Finset.sum_comm, Finset.sum_filter (s := S1), Finset.sum_filter (s := D_set), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hvs : u.Coprime (∏ p ∈ s, p)
      · rw [ite_eq_left hvs, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by
          by_cases hvd : u.Coprime d
          · rw [ite_eq_left ⟨hvd, hvs⟩, ite_eq_left hvd]; push_cast; ring
          · rw [ite_eq_right (fun h => hvd h.1), ite_eq_right hvd]; ring
      · rw [ite_eq_right hvs, zero_mul, zero_mul]
        exact Finset.sum_eq_zero fun d _ => by simp only [hvs, and_false, ite_false]
    rw [hpull_s]
    congr 1; congr 1
    · rw [Complex.ofReal_sum]
    · rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  -- Step 3: Bound `‖P_fix - Main‖` pointwise on `u ∈ U_fix`
  have hmain_err : ‖P_fix - ∑ u ∈ U_fix, (S0 (N * u) : ℂ) * F u‖ ≤
      (N : ℝ) * (L * Real.exp (2 * S_P1) * E_r +
        Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
        S0_max * Real.exp (3 * S_P1) * E_bonf) := by
    rw [hPfix_swap, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ U_fix, ‖_‖
        ≤ ∑ _u ∈ U_fix, (L * Real.exp (2 * S_P1) * E_r +
            Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
            S0_max * Real.exp (3 * S_P1) * E_bonf) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨huI, huN, huEv⟩
          rcases Finset.mem_Ioc.mp huI with ⟨hu_pos, hu_le⟩
          have hNu2 : 2 ≤ N * u := by nlinarith
          have hNu_le : N * u ≤ N * N := Nat.mul_le_mul_left N (by omega)
          have hR := hRough (N * u) hNu2 huEv hNu_le
          have hS0u_le : S0 (N * u) ≤ S0_max := hS0_bd (N * u) hNu2 huEv hNu_le
          have hS0u_nn : 0 ≤ S0 (N * u) := by
            unfold S0
            refine mul_nonneg (mul_nonneg (by norm_num) PrincipalMuPhiRough.C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            exact div_nonneg (by linarith) (by linarith)
          set E_app := ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
              (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)
          set D1 := ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d),
              (μ d : ℝ) / (Nat.totient d : ℝ)
          set Dlog := ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d),
              -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)
          have hEapp_bd : |E_app| ≤ Real.exp (2 * S_P1) := by
            calc |E_app| ≤ ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                    |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                    (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := by
                  refine Finset.sum_congr rfl fun s _ => by
                    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
              _ ≤ ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ ≤ Real.exp (2 * S_P1) := sum_bonf_inv_totient_le_exp
          have hEapp_diff : |E_app - E1 z (N * u)| ≤ E_bonf := bonf_inv_totient_approx_E1 hz hN2 hu_pos huN huEv
          have hE1_pos : 0 < E1 z (N * u) := E1_pos huEv
          have hE1_inv : (E1 z (N * u))⁻¹ ≤ Real.exp (3 * S_P1) := inv_E1_le_exp huEv (dvd_mul_right N u)
          have hrew : (E_app : ℂ) * ((Real.log ((N - u : ℕ) : ℝ) * D1 + Dlog : ℝ) : ℂ) * F u -
                (S0 (N * u) : ℂ) * F u =
              ((E_app * (Real.log ((N - u : ℕ) : ℝ) * D1) +
                E_app * (Dlog - S0 (N * u) / E1 z (N * u)) +
                (E_app - E1 z (N * u)) * (S0 (N * u) / E1 z (N * u)) : ℝ) : ℂ) * F u := by
            have hne : E1 z (N * u) ≠ 0 := hE1_pos.ne'
            have hreal : E_app * (Real.log ((N - u : ℕ) : ℝ) * D1 + Dlog) - S0 (N * u) =
                E_app * (Real.log ((N - u : ℕ) : ℝ) * D1) +
                E_app * (Dlog - S0 (N * u) / E1 z (N * u)) +
                (E_app - E1 z (N * u)) * (S0 (N * u) / E1 z (N * u)) := by field_simp [hne]; ring
            calc _ = ((E_app * (Real.log ((N - u : ℕ) : ℝ) * D1 + Dlog) - S0 (N * u) : ℝ) : ℂ) * F u := by
                  push_cast; ring
              _ = _ := by rw [hreal]
          rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left (hF u) (abs_nonneg _)).trans ?_
          rw [mul_one]
          have ht1 : |E_app * (Real.log ((N - u : ℕ) : ℝ) * D1)| ≤ L * Real.exp (2 * S_P1) * E_r := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - u)))]
            have hlog_le : Real.log ((N - u : ℕ) : ℝ) ≤ L :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (Nat.sub_le N u))
            calc |E_app| * (Real.log ((N - u : ℕ) : ℝ) * |D1|)
                ≤ Real.exp (2 * S_P1) * (L * E_r) :=
                  mul_le_mul hEapp_bd (mul_le_mul hlog_le hR.1 (abs_nonneg _) hL_nn) (by positivity) (Real.exp_nonneg _)
              _ = _ := by ring
          have ht2 : |E_app * (Dlog - S0 (N * u) / E1 z (N * u))| ≤ Real.exp (2 * S_P1) * (1 + S0_max) * E_r := by
            rw [abs_mul]
            have h1 : |Dlog - S0 (N * u) / E1 z (N * u)| ≤ (1 + S0_max) * E_r :=
              hR.2.trans (mul_le_mul_of_nonneg_right (by linarith) hEr_nn)
            calc |E_app| * |Dlog - S0 (N * u) / E1 z (N * u)|
                ≤ Real.exp (2 * S_P1) * ((1 + S0_max) * E_r) :=
                  mul_le_mul hEapp_bd h1 (abs_nonneg _) (Real.exp_nonneg _)
              _ = _ := by ring
          have ht3 : |(E_app - E1 z (N * u)) * (S0 (N * u) / E1 z (N * u))| ≤ S0_max * Real.exp (3 * S_P1) * E_bonf := by
            rw [abs_mul, abs_of_nonneg (div_nonneg hS0u_nn hE1_pos.le), div_eq_mul_inv]
            have h2 : S0 (N * u) * (E1 z (N * u))⁻¹ ≤ S0_max * Real.exp (3 * S_P1) :=
              mul_le_mul hS0u_le hE1_inv (inv_nonneg.mpr hE1_pos.le) hS0_nn
            calc |E_app - E1 z (N * u)| * (S0 (N * u) * (E1 z (N * u))⁻¹)
                ≤ E_bonf * (S0_max * Real.exp (3 * S_P1)) :=
                  mul_le_mul hEapp_diff h2 (by positivity) (by dsimp only [E_bonf]; positivity)
              _ = _ := by ring
          have htri := (abs_add_le
            (E_app * (Real.log ((N - u : ℕ) : ℝ) * D1) + E_app * (Dlog - S0 (N * u) / E1 z (N * u)))
            ((E_app - E1 z (N * u)) * (S0 (N * u) / E1 z (N * u)))).trans
            (add_le_add (abs_add_le (E_app * (Real.log ((N - u : ℕ) : ℝ) * D1))
              (E_app * (Dlog - S0 (N * u) / E1 z (N * u)))) le_rfl)
          linarith only [htri, ht1, ht2, ht3]
      _ = (U_fix.card : ℝ) * (L * Real.exp (2 * S_P1) * E_r +
            Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
            S0_max * Real.exp (3 * S_P1) * E_bonf) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (L * Real.exp (2 * S_P1) * E_r +
            Real.exp (2 * S_P1) * (1 + S0_max) * E_r +
            S0_max * Real.exp (3 * S_P1) * E_bonf) := by
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [E_bonf]; positivity)
          have hcard : U_fix.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
          exact_mod_cast hcard
  have htri : (∑ d ∈ D_set, (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1)).filter
          (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
          ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) -
      ∑ u ∈ U_fix, (S0 (N * u) : ℂ) * F u =
      ((∑ d ∈ D_set, (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc (N - d * ((N - 1) / d) - 1) (N - d * (W / d) - 1)).filter
          (fun u => u.Coprime (N * d * ∏ p ∈ s, p) ∧ Even (N * u)),
          ((Real.log ((N - u : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F u) - P_fix) +
      (P_fix - ∑ u ∈ U_fix, (S0 (N * u) : ℂ) * F u) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hshift hmain_err)

/-- Helper: for `r = p^k` (`p` prime, `k ≥ 1`, `z < p`), `z`-rough coprime `d`-sum weighted by
`μ(d) / φ(d * r)` splits into off-diagonal (`d ⊥ r`) plus a `3 * (1 + log W) / z` diagonal bound. -/
lemma rough_moebius_div_totient_mul_primePow_le {z N W M r : ℕ} {E_r : ℝ}
    (hz : 8 ≤ z) (hW1 : 1 ≤ W) (hWN : W ≤ N) (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ))
    (hr_pp : IsPrimePow r) (hr_rough : isRoughZ z r)
    (_hEr_nn : 0 ≤ E_r)
    (hOff : |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (M * r) ∧ isRoughZ z d),
        (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ E_r) :
    |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
        (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ)| ≤
      (1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
  rw [isPrimePow_nat_iff] at hr_pp
  obtain ⟨p, k, hpr, hk_pos, rfl⟩ := hr_pp
  have hp_gtz : z < p := hr_rough.2 p (Nat.mem_primeFactors.mpr ⟨hpr, dvd_pow_self p hk_pos.ne', (pow_pos hpr.pos k).ne'⟩)
  have hpk_pos : 0 < p ^ k := pow_pos hpr.pos k
  have hphi_r_pos : (0 : ℝ) < ((p ^ k).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpk_pos)
  set D_M := (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d)
  rw [← Finset.sum_filter_add_sum_filter_not D_M (fun d => d.Coprime (p ^ k))]
  -- Off-diagonal (`d ⊥ p^k`): `φ(d * p^k) = φ(d) * φ(p^k)`
  have hoff_eq : (∑ d ∈ D_M.filter (fun d => d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) =
      (1 / ((p ^ k).totient : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (M * p ^ k) ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ) := by
    rw [Finset.mul_sum]
    have hset : D_M.filter (fun d => d.Coprime (p ^ k)) =
        (Finset.Icc 1 W).filter (fun d => d.Coprime (M * p ^ k) ∧ isRoughZ z d) := by
      ext d; simp only [D_M, Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
    rw [hset]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hcop : d.Coprime (p ^ k) := (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd).2.1).2
    rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
  have hoff_bd : |∑ d ∈ D_M.filter (fun d => d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| ≤
      (1 / ((p ^ k).totient : ℝ)) * E_r := by
    rw [hoff_eq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hOff (by positivity)
  -- Diagonal (`¬ d ⊥ p^k`, i.e., `p ∣ d`): only squarefree `d = p * d'` (`p ∤ d'`) contribute
  have hdiag_bd : |∑ d ∈ D_M.filter (fun d => ¬ d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| ≤
      (1 / ((p ^ k).totient : ℝ)) * (3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
    set D_diag := (D_M.filter (fun d => ¬ d.Coprime (p ^ k))).filter (fun d => Squarefree d)
    have hsqf_eq : (∑ d ∈ D_M.filter (fun d => ¬ d.Coprime (p ^ k)), (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)) =
        ∑ d ∈ D_diag, (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ) := by
      dsimp only [D_diag]; rw [Finset.sum_filter (s := D_M.filter (fun d => ¬ d.Coprime (p ^ k)))]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsq : Squarefree d
      · rw [ite_eq_left hsq]
      · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_div]
    rw [hsqf_eq]
    have hterm_le : ∀ d ∈ D_diag,
        |(μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| ≤
          (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (1 / ((d / p).totient : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd1, hd_sqf⟩
      rcases Finset.mem_filter.mp hd1 with ⟨hdM, hncop⟩
      have hpd : p ∣ d := by
        by_contra hnp
        exact hncop ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
      have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hnpd' : ¬ p ∣ d / p := by
        intro hp2
        have hpp : p * p ∣ d := by rw [← hmul]; exact mul_dvd_mul_left p hp2
        exact hpr.ne_one (Nat.isUnit_iff.mp (hd_sqf p hpp))
      have hcop_d' : (d / p).Coprime (p ^ (k + 1)) := (hpr.coprime_iff_not_dvd.mpr hnpd').symm.pow_right (k + 1)
      have hphi_eq : (d * p ^ k).totient = p * (p ^ k).totient * (d / p).totient := by
        have hrew : d * p ^ k = (d / p) * p ^ (k + 1) := by
          conv_lhs => rw [← hmul]
          rw [pow_succ]; ring
        rw [hrew, Nat.totient_mul hcop_d', Nat.totient_prime_pow hpr (Nat.succ_pos k),
          Nat.totient_prime_pow hpr hk_pos]
        have hpow : p ^ k = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]; ring
        rw [show k.succ - 1 = k by omega, hpow]; ring
      rw [abs_div, show |(((d * p ^ k).totient : ℕ) : ℝ)| = (((d * p ^ k).totient : ℕ) : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _), hphi_eq, Nat.cast_mul, Nat.cast_mul]
      have hmu1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hz_le_p : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gtz.le
      have hd'_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hdM).1).1 hpd) hpr.pos
      have hphi_d'_pos : (0 : ℝ) < ((d / p).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd'_pos)
      calc |(μ d : ℝ)| / ((p : ℝ) * ((p ^ k).totient : ℝ) * ((d / p).totient : ℝ))
          ≤ 1 / ((p : ℝ) * ((p ^ k).totient : ℝ) * ((d / p).totient : ℝ)) :=
            div_le_div_of_nonneg_right hmu1 (by positivity)
        _ ≤ 1 / ((z : ℝ) * ((p ^ k).totient : ℝ) * ((d / p).totient : ℝ)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz_le_p hphi_r_pos.le) hphi_d'_pos.le)
        _ = (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (1 / ((d / p).totient : ℝ)) := by ring
    calc |∑ d ∈ D_diag, (μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)|
        ≤ ∑ d ∈ D_diag, |(μ d : ℝ) / (((d * p ^ k).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D_diag, (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (1 / ((d / p).totient : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * ∑ d ∈ D_diag, (1 : ℝ) / ((d / p).totient : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) *
            ∑ d' ∈ (Finset.Icc 1 W).filter (fun d' => isRoughZ z d'), (1 : ℝ) / (d'.totient : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hinj : ∀ d₁ ∈ D_diag, ∀ d₂ ∈ D_diag, d₁ / p = d₂ / p → d₁ = d₂ := by
            intro d₁ hd₁ d₂ hd₂ heq
            have hpd₁ : p ∣ d₁ := by
              by_contra hnp
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
                ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
            have hpd₂ : p ∣ d₂ := by
              by_contra hnp
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
                ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
            rw [← Nat.mul_div_cancel' hpd₁, ← Nat.mul_div_cancel' hpd₂, heq]
          have himg : ∑ d ∈ D_diag, (1 : ℝ) / ((d / p).totient : ℝ) =
              ∑ d' ∈ D_diag.image (fun d => d / p), (1 : ℝ) / (d'.totient : ℝ) :=
            (Finset.sum_image (f := fun d' => (1 : ℝ) / (d'.totient : ℝ)) hinj).symm
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d' hd'
          rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
          have hdM := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
          rcases Finset.mem_filter.mp hdM with ⟨hdI, _, hd1, hd_rough⟩
          have hpd : p ∣ d := by
            by_contra hnp
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
              ((hpr.coprime_iff_not_dvd.mpr hnp).symm.pow_right k)
          have hd'_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hpr.pos
          have hd'_le : d / p ≤ W := (Nat.div_le_self d p).trans (Finset.mem_Icc.mp hdI).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'_pos, hd'_le⟩, hd'_pos, fun q hq => ?_⟩
          have hqd : q ∣ d := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpd)
          exact hd_rough q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩)
      _ ≤ (1 / ((p ^ k).totient : ℝ)) * (1 / (z : ℝ)) * (3 * (1 + Real.log (W : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rough_inv_totient_le hz hW1 hWN hlog) (by positivity)
      _ = (1 / ((p ^ k).totient : ℝ)) * (3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by ring
  exact (abs_add_le _ _).trans ((add_le_add hoff_bd hdiag_bd).trans_eq (by ring))

/-- Principal-character evaluation for the Vaughan Type I bilinear sum `T₂`. -/
lemma principal_T2_eval {z N W R₁ : ℕ} {E_r : ℝ}
    (hz : 8 ≤ z) (hW : 16 ≤ W) (h2W2N : 2 * W * W ≤ N)
    (hlog : 2 * Real.log (N : ℝ) ≤ (z : ℝ)) (hEr_nn : 0 ≤ E_r)
    (hRough1 : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ N * N * N →
      |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ E_r)
    (F : ℕ → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) :
    let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R₁)
    let S_P1 := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
    let L := Real.log (N : ℝ)
    ‖∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ z d),
      ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ isRoughZ z r),
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ (Finset.Ioc (N - (d * r) * ((N - 1) / (d * r)) - 1) (N - (d * r) * (W / (d * r)) - 1)).filter
              (fun u => u.Coprime (N * (d * r) * ∏ p ∈ s, p) ∧ Even (N * u)), F u‖ ≤
      6 * (W : ℝ) ^ 2 * L * Real.exp (2 * S_P1) +
      (N : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
        (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
  intro S1 S_P1 L
  have hWN : W ≤ N := by nlinarith
  have hW2N : W * W ≤ N := by nlinarith
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set D_set := (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ z d)
  set U_fix := (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u))
  have hdr_rough : ∀ d ∈ D_set, ∀ r ∈ D_set, isRoughZ z (d * r) := by
    intro d hd r hr
    rcases (Finset.mem_filter.mp hd).2.2 with ⟨hd1, hd_r⟩
    rcases (Finset.mem_filter.mp hr).2.2 with ⟨hr1, hr_r⟩
    refine ⟨Nat.mul_pos hd1 hr1, fun p hp => ?_⟩
    rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact hd_r p h1
    · exact hr_r p h2
  have hdr_cop_s : ∀ d ∈ D_set, ∀ r ∈ D_set, ∀ s ∈ S1, (d * r).Coprime (∏ p ∈ s, p) := by
    intro d hd r hr s hs
    have hrough := hdr_rough d hd r hr
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpr := (Finset.mem_filter.mp (hsP hp)).2.1
    have hpz := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsP hp)).1).2
    refine (hpr.coprime_iff_not_dvd.mpr fun hpd => ?_).symm
    have hgt := hrough.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by have := hrough.1; omega⟩)
    omega
  -- Fixed-interval sum `P_fix`
  let P_fix : ℂ := ∑ d ∈ D_set, ∑ r ∈ D_set,
      (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u
  -- Step 1: Shift `Ioc A_{d,r} B_{d,r}` to `Ioc 0 (N - W - 1)`
  have hshift :
      ‖(∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ (Finset.Ioc (N - (d * r) * ((N - 1) / (d * r)) - 1) (N - (d * r) * (W / (d * r)) - 1)).filter
              (fun u => u.Coprime (N * (d * r) * ∏ p ∈ s, p) ∧ Even (N * u)), F u) - P_fix‖ ≤
      6 * (W : ℝ) ^ 2 * L * Real.exp (2 * S_P1) := by
    dsimp only [P_fix]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ _d ∈ D_set, (W : ℝ) * (6 * L * Real.exp (2 * S_P1)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ r ∈ D_set, ‖_‖
              ≤ ∑ _r ∈ D_set, 6 * L * Real.exp (2 * S_P1) := by
                refine Finset.sum_le_sum fun r hr => ?_
                rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
                have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
                have hmuL : |(μ d : ℝ)| * ArithmeticFunction.vonMangoldt r ≤ L := by
                  have hmu1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
                  have hLr : ArithmeticFunction.vonMangoldt r ≤ L :=
                    ArithmeticFunction.vonMangoldt_le_log.trans
                      (Real.log_le_log (Nat.cast_pos.mpr hrI.1) (by exact_mod_cast (hrI.2.trans hWN)))
                  exact (mul_le_mul hmu1 hLr ArithmeticFunction.vonMangoldt_nonneg zero_le_one).trans_eq (one_mul L)
                set q := d * r
                have hq1 : 1 ≤ q := Nat.mul_pos hdI.1 hrI.1
                have hq_le_W2 : q ≤ W * W := Nat.mul_le_mul hdI.2 hrI.2
                have hq_le_N : q ≤ N := hq_le_W2.trans hW2N
                have hq_rough := hdr_rough d hd r hr
                have hratio := rough_div_totient_le_three hz hq1 hq_le_N hq_rough.2 hlog
                set Aq := N - q * ((N - 1) / q) - 1
                set Bq := N - q * (W / q) - 1
                have hAq_lt : Aq < q := by
                  have h1 : N - 1 < ((N - 1) / q + 1) * q := by
                    have := Nat.lt_div_mul_add (a := N - 1) hq1; linarith
                  have h2 : q * ((N - 1) / q) ≤ N - 1 := Nat.mul_div_le (N - 1) q
                  have h3 : ((N - 1) / q + 1) * q = q * ((N - 1) / q) + q := by ring
                  dsimp only [Aq]; omega
                have hBq_ge : N - W - 1 ≤ Bq := by
                  have h1 : q * (W / q) ≤ W := Nat.mul_div_le W q
                  dsimp only [Bq]; omega
                have hBq_le : Bq ≤ N - W - 1 + q := by
                  have h1 : W < (W / q + 1) * q := by
                    have := Nat.lt_div_mul_add (a := W) hq1; linarith
                  have h2 : (W / q + 1) * q = q * (W / q) + q := by ring
                  dsimp only [Bq]; omega
                have hinner_s : ‖(∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                      ∑ u ∈ (Finset.Ioc Aq Bq).filter (fun u => u.Coprime (N * q * ∏ p ∈ s, p) ∧ Even (N * u)), F u) -
                    (∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
                      ∑ u ∈ U_fix.filter (fun u => u.Coprime (q * ∏ p ∈ s, p)), F u)‖ ≤
                    6 * Real.exp (2 * S_P1) := by
                  rw [← Finset.sum_sub_distrib]
                  refine (norm_sum_le _ _).trans ?_
                  calc ∑ s ∈ S1, ‖_‖
                      ≤ ∑ s ∈ S1, 6 * ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) := by
                        refine Finset.sum_le_sum fun s hs => ?_
                        rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
                        set t := ∏ p ∈ s, p
                        have hphi_eq : ((q * t).totient : ℝ) = (q.totient : ℝ) * (t.totient : ℝ) := by
                          exact_mod_cast Nat.totient_mul (hdr_cop_s d hd r hr s hs)
                        let P_u : ℕ → Prop := fun u => u.Coprime (N * q * t) ∧ Even (N * u)
                        have hUfix_eq : U_fix.filter (fun u => u.Coprime (q * t)) = (Finset.Ioc 0 (N - W - 1)).filter P_u := by
                          ext u; simp only [U_fix, P_u, Finset.mem_filter, mul_assoc, Nat.coprime_mul_iff_right]; tauto
                        rw [hUfix_eq]
                        let g : ℕ → ℂ := fun u => if P_u u then F u else 0
                        have hsub_eq : (∑ u ∈ (Finset.Ioc Aq Bq).filter P_u, F u) -
                            (∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter P_u, F u) =
                            (∑ u ∈ Finset.Ioc (N - W - 1) Bq, g u) - (∑ u ∈ Finset.Ioc 0 Aq, g u) := by
                          rw [Finset.sum_filter, Finset.sum_filter]
                          have hAq_le_Bq : Aq ≤ Bq := by
                            have hW_lt_N : W ≤ N - 1 := by
                              have : W + 1 ≤ N := by nlinarith only [hW, h2W2N]
                              omega
                            have hdiv : W / q ≤ (N - 1) / q := Nat.div_le_div_right hW_lt_N
                            have hmul : q * (W / q) ≤ q * ((N - 1) / q) := Nat.mul_le_mul_left q hdiv
                            dsimp only [Aq, Bq]; omega
                          have h1 : Finset.Ioc 0 Bq = Finset.Ioc 0 Aq ∪ Finset.Ioc Aq Bq := by
                            ext u; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
                          have h2 : Finset.Ioc 0 Bq = Finset.Ioc 0 (N - W - 1) ∪ Finset.Ioc (N - W - 1) Bq := by
                            ext u; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
                          have hd1 : Disjoint (Finset.Ioc 0 Aq) (Finset.Ioc Aq Bq) :=
                            Finset.disjoint_left.mpr fun u h1 h2 => by
                              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
                          have hd2 : Disjoint (Finset.Ioc 0 (N - W - 1)) (Finset.Ioc (N - W - 1) Bq) :=
                            Finset.disjoint_left.mpr fun u h1 h2 => by
                              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
                          have hs1 : ∑ u ∈ Finset.Ioc 0 Bq, g u = (∑ u ∈ Finset.Ioc 0 Aq, g u) + ∑ u ∈ Finset.Ioc Aq Bq, g u := by
                            rw [h1, Finset.sum_union hd1]
                          have hs2 : ∑ u ∈ Finset.Ioc 0 Bq, g u =
                              (∑ u ∈ Finset.Ioc 0 (N - W - 1), g u) + ∑ u ∈ Finset.Ioc (N - W - 1) Bq, g u := by
                            rw [h2, Finset.sum_union hd2]
                          dsimp only [g] at hs1 hs2 ⊢; linear_combination hs2 - hs1
                        have hdiff_bd : ‖(∑ u ∈ Finset.Ioc (N - W - 1) Bq, g u) - (∑ u ∈ Finset.Ioc 0 Aq, g u)‖ ≤
                            2 * (q : ℝ) := by
                          have hg1 : ∀ u, ‖g u‖ ≤ 1 := fun u => by dsimp only [g]; split_ifs; exact hF u; simp
                          have hA : ‖∑ u ∈ Finset.Ioc 0 Aq, g u‖ ≤ (q : ℝ) := by
                            calc _ ≤ ∑ u ∈ Finset.Ioc 0 Aq, ‖g u‖ := norm_sum_le _ _
                              _ ≤ ∑ _u ∈ Finset.Ioc 0 Aq, (1 : ℝ) := Finset.sum_le_sum fun u _ => hg1 u
                              _ = ((Finset.Ioc 0 Aq).card : ℝ) := by simp
                              _ ≤ (q : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : Aq - 0 ≤ q)
                          have hB : ‖∑ u ∈ Finset.Ioc (N - W - 1) Bq, g u‖ ≤ (q : ℝ) := by
                            calc _ ≤ ∑ u ∈ Finset.Ioc (N - W - 1) Bq, ‖g u‖ := norm_sum_le _ _
                              _ ≤ ∑ _u ∈ Finset.Ioc (N - W - 1) Bq, (1 : ℝ) := Finset.sum_le_sum fun u _ => hg1 u
                              _ = ((Finset.Ioc (N - W - 1) Bq).card : ℝ) := by simp
                              _ ≤ (q : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : Bq - (N - W - 1) ≤ q)
                          exact (norm_sub_le _ _).trans (by linarith)
                        rw [hsub_eq, hphi_eq]
                        calc (1 / ((q.totient : ℝ) * (t.totient : ℝ))) * ‖_‖
                            ≤ (1 / ((q.totient : ℝ) * (t.totient : ℝ))) * (2 * (q : ℝ)) :=
                              mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
                          _ = (2 * ((q : ℝ) / (q.totient : ℝ))) * ((1 : ℝ) / (t.totient : ℝ)) := by ring
                          _ ≤ 6 * ((1 : ℝ) / (t.totient : ℝ)) :=
                              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                    _ = 6 * ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
                    _ ≤ 6 * Real.exp (2 * S_P1) := mul_le_mul_of_nonneg_left sum_bonf_inv_totient_le_exp (by norm_num)
                calc _ ≤ L * (6 * Real.exp (2 * S_P1)) := mul_le_mul hmuL hinner_s (norm_nonneg _) hL_nn
                  _ = 6 * L * Real.exp (2 * S_P1) := by ring
            _ = (D_set.card : ℝ) * (6 * L * Real.exp (2 * S_P1)) := by simp
            _ ≤ (W : ℝ) * (6 * L * Real.exp (2 * S_P1)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
                  (by positivity)
      _ = (D_set.card : ℝ) * ((W : ℝ) * (6 * L * Real.exp (2 * S_P1))) := by simp
      _ ≤ (W : ℝ) * ((W : ℝ) * (6 * L * Real.exp (2 * S_P1))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
            (by positivity)
      _ = 6 * (W : ℝ) ^ 2 * L * Real.exp (2 * S_P1) := by ring
  -- Step 2: Bound `‖P_fix‖` by swapping `u ∈ U_fix` and `r ∈ D_set` outside `(d, s)`
  have hPfix_swap : P_fix = ∑ u ∈ U_fix,
      ((∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
          (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ) : ℝ) : ℂ) *
      ((∑ r ∈ D_set.filter (fun r => u.Coprime r),
          ArithmeticFunction.vonMangoldt r *
            ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d),
              (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ) : ℝ) : ℂ) * F u := by
    dsimp only [P_fix]
    have h1 : ∀ d ∈ D_set, ∀ r ∈ D_set,
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u =
        ∑ u ∈ U_fix, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
      intro d hd r hr
      rw [Finset.mul_sum]
      have hs_rew : ∀ s ∈ S1,
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            (((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u) =
          ∑ u ∈ U_fix, if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
        intro s hs
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := U_fix)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hphi : (((d * r) * ∏ p ∈ s, p).totient : ℂ) =
            ((d * r).totient : ℂ) * (((∏ p ∈ s, p).totient : ℕ) : ℂ) := by
          exact_mod_cast Nat.totient_mul (hdr_cop_s d hd r hr s hs)
        have hiff : u.Coprime ((d * r) * ∏ p ∈ s, p) ↔ u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) := by
          simp only [Nat.coprime_mul_iff_right, and_assoc]
        simp only [hiff]
        split_ifs
        · rw [hphi]; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hs_rew, Finset.sum_comm]
    have h2 : ∑ d ∈ D_set, ∑ r ∈ D_set,
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ u ∈ U_fix.filter (fun u => u.Coprime ((d * r) * ∏ p ∈ s, p)), F u =
        ∑ d ∈ D_set, ∑ u ∈ U_fix, ∑ r ∈ D_set, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_congr rfl (fun r hr => h1 d hd r hr), Finset.sum_comm]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huN : u.Coprime N := (Finset.mem_filter.mp hu).2.1
    have hD_filt : (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d) =
        D_set.filter (fun d => u.Coprime d) := by
      ext d; simp only [D_set, Finset.mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_comm]; tauto
    rw [hD_filt]
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_filter (s := S1), Finset.sum_filter (s := D_set)]
    have hr_swap : (∑ d ∈ D_set, ∑ r ∈ D_set, ∑ s ∈ S1,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0) =
        ∑ s ∈ S1, ∑ r ∈ D_set, ∑ d ∈ D_set,
          if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
            (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
          else 0 := by
      rw [Finset.sum_comm]
      have hmid : ∀ r ∈ D_set, (∑ d ∈ D_set, ∑ s ∈ S1,
            if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
            else 0) =
          ∑ s ∈ S1, ∑ d ∈ D_set,
            if u.Coprime d ∧ u.Coprime r ∧ u.Coprime (∏ p ∈ s, p) then
              (((-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                (ArithmeticFunction.vonMangoldt r * ((μ d : ℝ) / (((d * r).totient : ℕ) : ℝ))) : ℂ) * F u
            else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hmid, Finset.sum_comm]
    rw [hr_swap]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hvs : u.Coprime (∏ p ∈ s, p)
    · rw [ite_eq_left hvs, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hvr : u.Coprime r
      · rw [ite_eq_left hvr, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_filter (s := D_set),
          Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by
          by_cases hvd : u.Coprime d
          · rw [ite_eq_left ⟨hvd, hvr, hvs⟩, ite_eq_left hvd]; push_cast; ring
          · rw [ite_eq_right (fun h => hvd h.1), ite_eq_right hvd]; ring
      · rw [ite_eq_right hvr, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun d _ => by simp only [hvr, false_and, and_false, ite_false]
    · rw [ite_eq_right hvs]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun d _ => by simp [hvs]
  have hPfix_bd : ‖P_fix‖ ≤
      (N : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
        (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
    rw [hPfix_swap]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ U_fix, ‖_‖
        ≤ ∑ _u ∈ U_fix, Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
            (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨huI, _, huEv⟩
          rcases Finset.mem_Ioc.mp huI with ⟨hu_pos, hu_le⟩
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left (hF u) (by positivity)).trans ?_
          rw [mul_one]
          have hEapp : |∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
              (-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| ≤ Real.exp (2 * S_P1) := by
            calc _ ≤ ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                    |(-1 : ℝ) ^ s.card / (((∏ p ∈ s, p).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s ∈ S1.filter (fun s => u.Coprime (∏ p ∈ s, p)),
                    (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_congr rfl fun s _ => by
                    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
              _ ≤ ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ ≤ Real.exp (2 * S_P1) := sum_bonf_inv_totient_le_exp
          have hr_sum : |∑ r ∈ D_set.filter (fun r => u.Coprime r),
              ArithmeticFunction.vonMangoldt r *
                ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d),
                  (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ)| ≤
              (3 * L * (1 + Real.log (W : ℝ))) * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ)) := by
            calc _ ≤ ∑ r ∈ D_set.filter (fun r => u.Coprime r),
                    |ArithmeticFunction.vonMangoldt r *
                      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime (N * u) ∧ isRoughZ z d),
                        (μ d : ℝ) / (((d * r).totient : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ r ∈ D_set.filter (fun r => u.Coprime r),
                    (L * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) * ((1 : ℝ) / (r.totient : ℝ)) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hrD := (Finset.mem_filter.mp hr).1
                  rcases Finset.mem_filter.mp hrD with ⟨hrI, _, hr_rough⟩
                  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  by_cases hLr0 : ArithmeticFunction.vonMangoldt r = 0
                  · rw [hLr0, zero_mul]
                    have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
                    positivity
                  · have hpp : IsPrimePow r := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLr0
                    have hLr_le : ArithmeticFunction.vonMangoldt r ≤ L :=
                      ArithmeticFunction.vonMangoldt_le_log.trans
                        (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hrI).1)
                          (by exact_mod_cast ((Finset.mem_Icc.mp hrI).2.trans hWN)))
                    have hNur_ge2 : 2 ≤ N * u * r := by
                      have hN2 : 2 ≤ N := by nlinarith only [hW, h2W2N]
                      have hr1 := (Finset.mem_Icc.mp hrI).1
                      have hNu : 2 ≤ N * u := by nlinarith only [hN2, hu_pos]
                      nlinarith only [hNu, hr1]
                    have hNur_le : N * u * r ≤ N * N * N := by
                      have h1 : N * u ≤ N * N := Nat.mul_le_mul_left N (by omega)
                      exact Nat.mul_le_mul h1 ((Finset.mem_Icc.mp hrI).2.trans hWN)
                    have hOff := hRough1 (N * u * r) hNur_ge2 (huEv.mul_right r) hNur_le
                    have hd_bd := rough_moebius_div_totient_mul_primePow_le hz (by omega) hWN hlog hpp hr_rough hEr_nn hOff
                    calc ArithmeticFunction.vonMangoldt r * |∑ d ∈ _, _|
                        ≤ L * ((1 / (r.totient : ℝ)) * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) :=
                          mul_le_mul hLr_le hd_bd (abs_nonneg _) hL_nn
                      _ = _ := by ring
              _ = (L * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) *
                    ∑ r ∈ D_set.filter (fun r => u.Coprime r), (1 : ℝ) / (r.totient : ℝ) := (Finset.mul_sum _ _ _).symm
              _ ≤ (L * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) *
                    ∑ r ∈ (Finset.Icc 1 W).filter (fun r => isRoughZ z r), (1 : ℝ) / (r.totient : ℝ) := by
                  have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
                    (by positivity)
                  intro r hr
                  have hrD := (Finset.mem_filter.mp hr).1
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrD).1, (Finset.mem_filter.mp hrD).2.2⟩
              _ ≤ (L * (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) * (3 * (1 + Real.log (W : ℝ))) := by
                  have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
                  exact mul_le_mul_of_nonneg_left (sum_rough_inv_totient_le hz (by omega) hWN hlog) (by positivity)
              _ = _ := by ring
          calc _ ≤ Real.exp (2 * S_P1) * ((3 * L * (1 + Real.log (W : ℝ))) *
                (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) :=
                mul_le_mul hEapp hr_sum (abs_nonneg _) (Real.exp_nonneg _)
            _ = _ := by ring
      _ = (U_fix.card : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
            (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) := by simp
      _ ≤ (N : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (W : ℝ))) *
            (E_r + 3 * (1 + Real.log (W : ℝ)) / (z : ℝ))) := by
          have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
      _ = _ := by ring
  have htri : (∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - (d * r) * ((N - 1) / (d * r)) - 1) (N - (d * r) * (W / (d * r)) - 1)).filter
            (fun u => u.Coprime (N * (d * r) * ∏ p ∈ s, p) ∧ Even (N * u)), F u) =
      ((∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - (d * r) * ((N - 1) / (d * r)) - 1) (N - (d * r) * (W / (d * r)) - 1)).filter
            (fun u => u.Coprime (N * (d * r) * ∏ p ∈ s, p) ∧ Even (N * u)), F u) - P_fix) + P_fix := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hshift hPfix_bd)

end

end KcOmegaTargetModmV2.TypeIPrincipalZ
