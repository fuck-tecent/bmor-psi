import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcOmegaTargetModmV2PrincipalMuPhi
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcOmegaTargetModmV2PrincipalMuPhiRough

-- Adapted from lean/Conjectures/Goldbach/KcOmegaTargetModmV2/PrincipalRoughBounds.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-!
# `z`-rough Principal Character Bounds for `μ(d)/φ(d)` and `-μ(d) log d / φ(d)`

Applies Möbius inversion on `z`-smooth divisors, `sum_moebius_div_totient_coprime_bounds`
(`PrincipalMuPhiRough`), and Rankin's smooth-number tail bound (`GoldbachQuasiRh.qiz`)
to establish quantitative asymptotic bounds for the `z`-rough sums:
1. `|∑_{d ≤ W, d ⊥ M, z-rough d} μ(d) / φ(d)|`
2. `|(-∑_{d ≤ W, d ⊥ M, z-rough d} μ(d) log d / φ(d)) - S0 M / E1 z M|`
for even `M ≥ 2`, `z ≥ 8`, `W ≥ 16`.
-/

namespace KcOmegaTargetModmV2.PrincipalRoughBounds

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-- Primes up to `z` coprime to `M`. -/
def P1 (z M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun p => Nat.Prime p ∧ p.Coprime M)

/-- Small-prime Euler product `∏_{p ≤ z, p ∤ M} (1 - 1 / (p - 1))`. -/
def E1 (z M : ℕ) : ℝ :=
  ∏ p ∈ P1 z M, (1 - (1 : ℝ) / ((p : ℝ) - 1))

/-- Predicate that every prime factor of `d` exceeds `z` (and `1 ≤ d`). -/
def isRoughZ (z d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ p ∈ d.primeFactors, z < p

/-- Predicate that `t` is squarefree and `z`-smooth (`1 ≤ t`, every prime factor `≤ z`). -/
def isSqfSmooth (z t : ℕ) : Prop :=
  Squarefree t ∧ ∀ p ∈ t.primeFactors, p ≤ z

lemma E1_pos {z M : ℕ} (hMeven : Even M) : 0 < E1 z M := by
  unfold E1
  refine Finset.prod_pos fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨_, hpr, hcop⟩
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ M := even_iff_two_dvd.mp hMeven
    have h21 : 2 ∣ 1 := by
      have hg : Nat.gcd 2 M = 1 := hcop
      exact hg ▸ Nat.dvd_gcd (dvd_refl 2) h2
    omega
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlt : (1 : ℝ) / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

lemma E1_inv_eq_prod {z M : ℕ} (hMeven : Even M) :
    (E1 z M)⁻¹ = ∏ p ∈ P1 z M, (1 + (1 : ℝ) / ((p : ℝ) - 2)) := by
  unfold E1
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨_, hpr, hcop⟩
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ M := even_iff_two_dvd.mp hMeven
    have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) h2
    omega
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  rw [one_sub_div h1, inv_div]
  have hsub : (p : ℝ) - 1 - 1 = (p : ℝ) - 2 := by ring
  rw [hsub]; field_simp [h2]; ring

/-- Telescoping bound `∏_{n ∈ Icc 2 z} (n / (n - 1)) = z` for `z ≥ 2`. -/
lemma prod_Icc_div_sub_one {z : ℕ} (hz : 2 ≤ z) :
    ∏ n ∈ Finset.Icc 2 z, ((n : ℝ) / ((n : ℝ) - 1)) = (z : ℝ) := by
  induction z with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hset : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
      rw [hset, Finset.prod_insert hnot, ih hm2]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; rw [add_sub_cancel_right]; field_simp [hmR]

/-- Telescoping bound `∏_{n ∈ Icc 3 z} (n / (n - 2)) = z * (z - 1) / 2` for `z ≥ 3`. -/
lemma prod_Icc_div_sub_two {z : ℕ} (hz : 3 ≤ z) :
    ∏ n ∈ Finset.Icc 3 z, ((n : ℝ) / ((n : ℝ) - 2)) = (z : ℝ) * ((z : ℝ) - 1) / 2 := by
  induction z with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; norm_num
    · have hm3 : 3 ≤ m := by omega
      have hset : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 3 m := by simp
      rw [hset, Finset.prod_insert hnot, ih hm3]
      have hmR : (m : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      push_cast
      have hsub : (m : ℝ) + 1 - 2 = (m : ℝ) - 1 := by ring
      rw [hsub]; field_simp [hmR]; ring

private lemma prod_le_prod_of_subset_real {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hone : ∀ u : Finset ℕ, (∀ x ∈ u, 1 ≤ f x) → 1 ≤ ∏ x ∈ u, f x := by
    intro u hu
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a b ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ f a := hu a (Finset.mem_insert_self a b)
      have h2 : 1 ≤ ∏ x ∈ b, f x := ih fun x hx => hu x (Finset.mem_insert_of_mem hx)
      nlinarith
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (hf x (hst hx)))
    (hone (t \ s) fun x hx => hf x (Finset.mem_sdiff.mp hx).1)

/-- For any squarefree `z`-smooth `t` (`z ≥ 2`), `1 / φ(t) ≤ z / t`. -/
lemma inv_totient_le_z_div {z t : ℕ} (hz : 2 ≤ z) (ht : isSqfSmooth z t) :
    (1 : ℝ) / (Nat.totient t : ℝ) ≤ (z : ℝ) / (t : ℝ) := by
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht.1.ne_zero
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hphi_pos : (0 : ℝ) < (Nat.totient t : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ht_pos)
  rw [div_le_div_iff₀ hphi_pos htR, one_mul]
  have hratio : (t : ℝ) / (Nat.totient t : ℝ) ≤ (z : ℝ) := by
    have h1 : (t : ℝ) = ∏ p ∈ t.primeFactors, (p : ℝ) := by
      conv_lhs => rw [squarefree_eq_prod_primeFactors ht.1]
      exact Nat.cast_prod _ _
    have h2 : (Nat.totient t : ℝ) = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [totient_eq_prod_primeFactors_sub_one ht.1]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [h1, h2, ← Finset.prod_div_distrib, ← prod_Icc_div_sub_one hz]
    refine prod_le_prod_of_subset_real ?_ fun n hn => ?_
    · intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, ht.2 p hp⟩
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [one_le_div (by linarith)]; linarith
  exact (div_le_iff₀ hphi_pos).mp hratio

/-- For any odd squarefree `z`-smooth `t` (`z ≥ 3`), `∏_{p ∣ t} 1/(p - 2) ≤ z^2 / t`. -/
lemma prod_inv_sub_two_le_z_sq_div {z t : ℕ} (hz : 3 ≤ z) (ht : isSqfSmooth z t)
    (hodd : ¬ 2 ∣ t) :
    ∏ p ∈ t.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2)) ≤ (z : ℝ) ^ 2 / (t : ℝ) := by
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht.1.ne_zero
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have h1 : (t : ℝ) = ∏ p ∈ t.primeFactors, (p : ℝ) := by
    conv_lhs => rw [squarefree_eq_prod_primeFactors ht.1]
    exact Nat.cast_prod _ _
  rw [le_div_iff₀ htR, h1, ← Finset.prod_mul_distrib]
  have hrew : ∏ p ∈ t.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2) * (p : ℝ)) =
      ∏ p ∈ t.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [hrew]
  have hle : ∏ p ∈ t.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) ≤
      ∏ n ∈ Finset.Icc 3 z, ((n : ℝ) / ((n : ℝ) - 2)) := by
    refine prod_le_prod_of_subset_real ?_ fun n hn => ?_
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega, ht.2 p hp⟩
    · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [one_le_div (by linarith)]; linarith
  refine hle.trans ?_
  rw [prod_Icc_div_sub_two hz]
  have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  nlinarith

/-- Multiplicativity of `S0` under coprime odd factor: for even `M ≥ 2` and `t.Coprime M`,
`S0 (M * t) = S0 M * ∏ p ∈ t.primeFactors, ((p - 1) / (p - 2))`. -/
lemma S0_mul_coprime {M t : ℕ} (hM : 2 ≤ M) (hMeven : Even M) (ht : 1 ≤ t) (hcop : t.Coprime M) :
    S0 (M * t) = S0 M * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  unfold S0
  rw [mul_assoc (2 * C2)]
  congr 1
  rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union]
  have hdisj : Disjoint (M.primeFactors.filter (fun p => 2 < p))
      (t.primeFactors.filter (fun p => 2 < p)) := by
    rw [Finset.disjoint_left]
    intro p hpM hpt
    have h1 : p ∣ M := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpM).1
    have h2 : p ∣ t := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpt).1
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpM).1
    have hd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd h2 h1
    exact hpr.ne_one (Nat.dvd_one.mp hd1)
  rw [Finset.prod_union hdisj]
  congr 1
  have hfilt : t.primeFactors.filter (fun p => 2 < p) = t.primeFactors := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2M : 2 ∣ M := even_iff_two_dvd.mp hMeven
      have h2t : 2 ∣ t := Nat.dvd_of_mem_primeFactors hp
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2t h2M
      omega
    have := hpr.two_le; omega
  rw [hfilt]

/-- Exact finite sum identity: summing `(1 / φ(t)) * S0 (M * t)` over all squarefree `z`-smooth
`t ⊥ M` equals `S0 M / E1 z M`. -/
lemma sum_smooth_inv_totient_S0_eq {z M : ℕ} (hM : 2 ≤ M) (hMeven : Even M) :
    ∑ s ∈ (P1 z M).powerset,
      (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) = S0 M / E1 z M := by
  rw [div_eq_mul_inv, E1_inv_eq_prod hMeven, Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsub := Finset.mem_powerset.mp hs
  set t := ∏ p ∈ s, p
  have ht_pos : 1 ≤ t := Finset.one_le_prod fun p hp =>
    (Finset.mem_filter.mp (hsub hp)).2.1.one_le
  have ht_cop : t.Coprime M := Nat.Coprime.prod_left fun p hp =>
    (Finset.mem_filter.mp (hsub hp)).2.2
  have ht_sqf : Squarefree t := by
    have hgen : ∀ u : Finset ℕ, (∀ p ∈ u, Nat.Prime p) → Squarefree (∏ p ∈ u, p) := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | @insert a u ha ih =>
        intro hall
        rw [Finset.prod_insert ha]
        have ha_pr := hall a (Finset.mem_insert_self a u)
        have hcop_au : a.Coprime (∏ p ∈ u, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_pr (hall p (Finset.mem_insert_of_mem hp))).mpr
            (fun heq => ha (heq ▸ hp))
        exact (Nat.squarefree_mul hcop_au).mpr ⟨ha_pr.squarefree,
          ih fun p hp => hall p (Finset.mem_insert_of_mem hp)⟩
    exact hgen s fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
  have ht_pf : t.primeFactors = s := by
    have hprime_dvd_prod : ∀ (u : Finset ℕ) (p : ℕ), p.Prime → p ∣ ∏ q ∈ u, q → ∃ q ∈ u, p ∣ q := by
      intro u p hpr
      induction u using Finset.induction_on with
      | empty => intro h; simp at h; exact absurd h hpr.ne_one
      | insert a u ha ih =>
        rw [Finset.prod_insert ha]; intro hd
        rcases hpr.dvd_mul.mp hd with hpa | hpu
        · exact ⟨a, Finset.mem_insert_self a u, hpa⟩
        · obtain ⟨q, hqu, hpq⟩ := ih hpu; exact ⟨q, Finset.mem_insert_of_mem hqu, hpq⟩
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpr, hdvd, _⟩
      obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod s p hpr hdvd
      have hqpr := (Finset.mem_filter.mp (hsub hq)).2.1
      rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq]
    · intro hp
      exact ⟨(Finset.mem_filter.mp (hsub hp)).2.1, Finset.dvd_prod_of_mem id hp, ht_sqf.ne_zero⟩
  rw [S0_mul_coprime hM hMeven ht_pos ht_cop, totient_eq_prod_primeFactors_sub_one ht_sqf,
    ht_pf, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  have hmul : (∏ p ∈ s, (((p - 1 : ℕ) : ℝ))⁻¹) * (S0 M * ∏ p ∈ s, (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
      S0 M * ∏ p ∈ s, ((((p - 1 : ℕ) : ℝ))⁻¹ * (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [hmul]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp (hsub hp)).2.1
  have hp1 : 1 ≤ p := hpr.one_le
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
  have hne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    linarith
  rw [hp_sub]; field_simp [hne]

/-- Helper: a prime dividing a finite product divides one of the factors. -/
private lemma prime_dvd_finset_prod {u : Finset ℕ} {p : ℕ} (hpr : p.Prime)
    (hd : p ∣ ∏ q ∈ u, q) : ∃ q ∈ u, p ∣ q := by
  induction u using Finset.induction_on with
  | empty => simp at hd; exact absurd hd hpr.ne_one
  | insert a u ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hpr.dvd_mul.mp hd with hpa | hpu
    · exact ⟨a, Finset.mem_insert_self a u, hpa⟩
    · obtain ⟨q, hqu, hpq⟩ := ih hpu
      exact ⟨q, Finset.mem_insert_of_mem hqu, hpq⟩

/-- Prime factors of a product of distinct primes. -/
lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).primeFactors = s := by
  have hne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hpr, hdvd, _⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hpr hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hpr (hs q hq)).mp hpq]
  · intro hp
    exact ⟨hs p hp, Finset.dvd_prod_of_mem id hp, hne⟩

/-- Product of distinct primes is squarefree. -/
lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hs a (Finset.mem_insert_self a u)
    have hcop : a.Coprime (∏ p ∈ u, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha_pr (hs p (Finset.mem_insert_of_mem hp))).mpr
        (fun heq => ha (heq ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree,
      ih fun p hp => hs p (Finset.mem_insert_of_mem hp)⟩

/-- Möbius function on a product of distinct primes equals `(-1)^s.card`. -/
lemma moebius_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (μ (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha_pr := hs a (Finset.mem_insert_self a u)
    have hcop : a.Coprime (∏ p ∈ u, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha_pr (hs p (Finset.mem_insert_of_mem hp))).mpr
        (fun heq => ha (heq ▸ hp))
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime ha_pr, Int.cast_mul,
      ih fun p hp => hs p (Finset.mem_insert_of_mem hp)]
    push_cast; ring

/-- Möbius inversion on `z`-smooth divisors: `1_{isRoughZ z d} = ∑_{t ∣ d, isSqfSmooth z t} μ(t)`. -/
lemma rough_indicator_eq_sum_smooth_moebius {z d : ℕ} (hd : 1 ≤ d) :
    (if isRoughZ z d then (1 : ℝ) else 0) =
      ∑ t ∈ d.divisors.filter (fun t => isSqfSmooth z t), (μ t : ℝ) := by
  set S := d.primeFactors.filter (fun p => p ≤ z)
  have hrough_iff : isRoughZ z d ↔ S = ∅ := by
    unfold isRoughZ
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · rintro ⟨_, hr⟩ p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
      have := hr p hpf; omega
    · intro hempty
      refine ⟨hd, fun p hp => ?_⟩
      by_contra hle
      exact hempty p (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have hsum_pow : ∑ s ∈ S.powerset, (-1 : ℝ) ^ s.card = if S = ∅ then 1 else 0 := by
    have h1 : ∏ _p ∈ S, (1 + (-1 : ℝ)) = ∑ s ∈ S.powerset, ∏ _p ∈ s, (-1 : ℝ) :=
      Finset.prod_one_add (f := fun _ => (-1 : ℝ)) S
    have h2 : ∑ s ∈ S.powerset, (-1 : ℝ) ^ s.card = ∏ _p ∈ S, (1 + (-1 : ℝ)) := by
      rw [h1]
      exact Finset.sum_congr rfl fun s _ => by simp
    rw [h2]
    by_cases hS : S = ∅
    · rw [hS]; simp
    · rw [ite_eq_right hS]
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact Finset.prod_eq_zero hp (by norm_num)
  rw [show (if isRoughZ z d then (1 : ℝ) else 0) = if S = ∅ then 1 else 0 from by
      by_cases h : isRoughZ z d
      · rw [ite_eq_left h, ite_eq_left (hrough_iff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hrough_iff.mpr h)],
    ← hsum_pow]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hsub hp)).1
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
      squarefree_prod_primes hpr, fun p hp => ?_⟩
    · calc ∏ p ∈ s, p ∣ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset s d.primeFactors id
              (fun p hp => (Finset.mem_filter.mp (hsub hp)).1)
        _ ∣ d := Nat.prod_primeFactors_dvd d
    · rw [primeFactors_prod_primes hpr] at hp
      exact (Finset.mem_filter.mp (hsub hp)).2
  · intro s₁ hs₁ s₂ hs₂ heq
    have hpr₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hs₁ hp)).1
    have hpr₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hs₂ hp)).1
    have h1 := primeFactors_prod_primes hpr₁
    have h2 := primeFactors_prod_primes hpr₂
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_div, ht_sqf, ht_sm⟩
    have ht_dvd := (Nat.mem_divisors.mp ht_div).1
    refine ⟨t.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
      (squarefree_eq_prod_primeFactors ht_sqf).symm⟩
    exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ht_dvd (by omega) hp, ht_sm p hp⟩
  · intro s hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).1
    exact (moebius_prod_primes hpr).symm

/-- Re-indexing double sum over `d ∈ Icc 1 W, d ⊥ M` and coprime `z`-smooth squarefree `t ∣ d`. -/
lemma rough_smooth_factor_bij (z M W : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M),
      ∑ t ∈ d.divisors.filter (fun t => isSqfSmooth z t ∧ t.Coprime (d / t)), g t (d / t) =
    ∑ t ∈ (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M),
      ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)), g t k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hd, ht⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdM⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
    rcases Finset.mem_filter.mp ht with ⟨ht_div, ht_sm, ht_cop⟩
    have htdvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp ht_div).1
    have ht1 : 1 ≤ x.2 := Nat.pos_of_ne_zero ht_sm.1.ne_zero
    have htk : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' htdvd
    have htW : x.2 ≤ W := (Nat.le_of_dvd (by omega) htdvd).trans hdW
    have hk1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) htdvd) ht1
    have hkW : x.1 / x.2 ≤ W / x.2 := Nat.div_le_div_right hdW
    have hcop_pair := Nat.coprime_mul_iff_left.mp (htk.symm ▸ hdM)
    refine Finset.mem_sigma.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htW⟩, ht_sm, hcop_pair.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkW⟩, hcop_pair.2.mul_right ht_cop.symm⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
    have h2 : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
    rcases x₁ with ⟨d₁, t₁⟩; rcases x₂ with ⟨d₂, t₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hk⟩
    dsimp only at h1 h2 hk
    have hd : d₁ = d₂ := (Nat.mul_div_cancel' h1).symm.trans (hk ▸ Nat.mul_div_cancel' h2)
    subst hd; rfl
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨ht, hk⟩
    rcases Finset.mem_filter.mp ht with ⟨htI, ht_sm, htM⟩
    rcases Finset.mem_Icc.mp htI with ⟨ht1, _⟩
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkMt⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkW⟩
    have hcop_split := Nat.coprime_mul_iff_right.mp hkMt
    have hmul_pos : 1 ≤ y.1 * y.2 := Nat.mul_pos ht1 hk1
    have hmul_le : y.1 * y.2 ≤ W := by
      calc y.1 * y.2 ≤ y.1 * (W / y.1) := Nat.mul_le_mul_left y.1 hkW
        _ ≤ W := Nat.mul_div_le W y.1
    refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩, htM.mul_left hcop_split.1⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos ht1 hk1).ne'⟩,
        ht_sm, by rw [Nat.mul_div_cancel_left y.2 ht1]; exact hcop_split.2.symm⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left y.2 ht1]
  · intro _ _; rfl

/-- Smooth reciprocal tail bound over `(Ioc T W).filter (isSqfSmooth z)` via `GoldbachQuasiRh.qiz`. -/
lemma sum_smooth_Ioc_inv_le {z T W : ℕ} (hz : 8 ≤ z) (hT : 1 ≤ T) :
    ∑ t ∈ (Finset.Ioc T W).filter (fun t => isSqfSmooth z t), (1 : ℝ) / (t : ℝ) ≤
      64 * Real.exp 6 * (z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
    (GoldbachQuasiRh.qiz (Z := z) (T := T) (N := W) hz hT)
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨htI, ht_sqf, ht_sm⟩
  rcases Finset.mem_Ioc.mp htI with ⟨htT, htW⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨htT, htW⟩, ht_sqf.ne_zero, ht_sm⟩

/-- Smooth reciprocal tail bound over subsets of `P1 z M` whose product exceeds `T`. -/
lemma sum_powerset_smooth_tail_inv_le {z M T : ℕ} (hz : 8 ≤ z) (hT : 1 ≤ T) :
    ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      64 * Real.exp 6 * (z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
  set U := ∏ p ∈ P1 z M, p
  have h1 : ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      ∑ t ∈ (Finset.Ioc T U).filter (GoldbachQuasiRh.q3i z), (1 : ℝ) / (t : ℝ) := by
    have hinj : ∀ s₁ ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
        ∀ s₂ ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
        ∏ p ∈ s₁, p = ∏ p ∈ s₂, p → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hpr₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1 hp)).2.1
      have hpr₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1 hp)).2.1
      have h1 := primeFactors_prod_primes hpr₁
      have h2 := primeFactors_prod_primes hpr₂
      rw [heq] at h1; exact h1.symm.trans h2
    have himg : ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) =
        ∑ t ∈ ((P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p)).image (fun s => ∏ p ∈ s, p),
          (1 : ℝ) / (t : ℝ) :=
      (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ)) hinj).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.mp hs with ⟨hsp, hTlt⟩
    have hsub := Finset.mem_powerset.mp hsp
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    have hUpos : 0 < U := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
    have hleU : ∏ p ∈ s, p ≤ U := Nat.le_of_dvd hUpos (Finset.prod_dvd_prod_of_subset s (P1 z M) id hsub)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hTlt, hleU⟩,
      (squarefree_prod_primes hpr).ne_zero, fun p hp => ?_⟩
    rw [primeFactors_prod_primes hpr] at hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2
  exact h1.trans (GoldbachQuasiRh.qiz (Z := z) (T := T) (N := U) hz hT)

/-- Unconditional bound `∑_{k ∈ Icc 1 X} |μ(k)| / φ(k) ≤ 24 * (1 + log X)` for `X ≥ 1`. -/
lemma sum_Icc_abs_moebius_div_totient_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Icc 1 X, |(μ k : ℝ)| / (Nat.totient k : ℝ) ≤ 24 * (1 + Real.log (X : ℝ)) := by
  have hterm : ∀ k ∈ Finset.Icc 1 X,
      |(μ k : ℝ)| / (Nat.totient k : ℝ) ≤
        ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)),
          (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * ((1 : ℝ) / ((k / a : ℕ) : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hphi_nn : (0 : ℝ) ≤ (Nat.totient k : ℝ) := Nat.cast_nonneg _
    rw [← abs_of_nonneg hphi_nn, ← abs_div, moebius_div_totient_eq_sum hk1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ)),
      abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((k / a : ℕ) : ℝ) by positivity)]
    have h1 := abs_moebius_div_mul_totient_le a
    have h2 : |(μ (k / a) : ℝ)| / ((k / a : ℕ) : ℝ) ≤ 1 / ((k / a : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k / a))
        (Nat.cast_nonneg _)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hbij := coprime_factor_bij 1 X
    (fun a b => (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * ((1 : ℝ) / (b : ℝ)))
  have hstep1 : ∑ k ∈ Finset.Icc 1 X, |(μ k : ℝ)| / (Nat.totient k : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 X, (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) *
        ∑ b ∈ Finset.Icc 1 (X / a), (1 : ℝ) / (b : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 X, ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)),
            (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * ((1 : ℝ) / ((k / a : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X / a),
            if b.Coprime (1 * a) then (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * ((1 : ℝ) / (b : ℝ)) else 0 := by
          simpa using hbij
      _ ≤ ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X / a),
            (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * ((1 : ℝ) / (b : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · exact le_rfl
          · positivity
      _ = _ := Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hsum_a : ∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 6 := by
    have hsplit : Finset.Icc 1 X = insert 1 (Finset.Ioc 1 X) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_Ioc_rpow_neg_seven_quarters_le 1 X (le_refl 1)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail ⊢
    linarith
  calc ∑ k ∈ Finset.Icc 1 X, |(μ k : ℝ)| / (Nat.totient k : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 X, (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (1 + Real.log (X : ℝ)) := by
        refine hstep1.trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc ∑ b ∈ Finset.Icc 1 (X / a), (1 : ℝ) / (b : ℝ)
            ≤ ∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self X a))
                (fun _ _ _ => by positivity)
          _ ≤ 1 + Real.log ((max 1 X : ℕ) : ℝ) := sum_Icc_inv_le X
          _ = 1 + Real.log (X : ℝ) := by rw [Nat.max_eq_right hX]
    _ = 4 * (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-(7 / 4 : ℝ))) * (1 + Real.log (X : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 4 * 6 * (1 + Real.log (X : ℝ)) := by nlinarith
    _ = 24 * (1 + Real.log (X : ℝ)) := by ring

/-- Exact Möbius-inversion expansion of `∑_{d ≤ W, d ⊥ M, z-rough d} μ(d) / φ(d)`. -/
lemma rough_moebius_div_totient_eq (z M W : ℕ) :
    (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
      (μ d : ℝ) / (Nat.totient d : ℝ)) =
    ∑ t ∈ (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M),
      (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ) := by
  have h1 : (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
      (μ d : ℝ) / (Nat.totient d : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M),
        ∑ t ∈ d.divisors.filter (fun t => isSqfSmooth z t ∧ t.Coprime (d / t)),
          (1 / (Nat.totient t : ℝ)) * ((μ (d / t) : ℝ) / (Nat.totient (d / t) : ℝ)) := by
    have hfilt : (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d) =
        ((Finset.Icc 1 W).filter (fun d => d.Coprime M)).filter (fun d => isRoughZ z d) := by
      ext d; simp [and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hmul : (if isRoughZ z d then (μ d : ℝ) / (Nat.totient d : ℝ) else 0) =
        (if isRoughZ z d then (1 : ℝ) else 0) * ((μ d : ℝ) / (Nat.totient d : ℝ)) := by
      split_ifs <;> ring
    rw [hmul, rough_indicator_eq_sum_smooth_moebius hd1, Finset.sum_mul]
    have hsub : (d.divisors.filter (fun t => isSqfSmooth z t ∧ t.Coprime (d / t))) =
        (d.divisors.filter (fun t => isSqfSmooth z t)).filter (fun t => t.Coprime (d / t)) := by
      ext t; simp [and_assoc]
    rw [hsub, Finset.sum_filter (s := d.divisors.filter (fun t => isSqfSmooth z t))]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_filter.mp ht with ⟨ht_div, ht_sm⟩
    have htdvd : t ∣ d := (Nat.mem_divisors.mp ht_div).1
    have htk : t * (d / t) = d := Nat.mul_div_cancel' htdvd
    by_cases hcop : t.Coprime (d / t)
    · rw [ite_eq_left hcop]
      have hmu_d : (μ d : ℝ) = (μ t : ℝ) * (μ (d / t) : ℝ) := by
        conv_lhs => rw [← htk]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
      have hphi_d : (Nat.totient d : ℝ) = (Nat.totient t : ℝ) * (Nat.totient (d / t) : ℝ) := by
        conv_lhs => rw [← htk]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
      have hmu_sq : (μ t : ℝ) * (μ t : ℝ) = 1 := by
        have h1 : (μ t : ℤ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree ht_sm.1]
          have : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors t) ^ 2 =
              ((-1 : ℤ) ^ 2) ^ ArithmeticFunction.cardFactors t := by
            rw [← pow_mul, mul_comm, pow_mul]
          rw [this]; norm_num
        have h2 : ((μ t : ℝ)) ^ 2 = 1 := by exact_mod_cast h1
        linarith [sq (μ t : ℝ)]
      rw [hmu_d, hphi_d]
      calc (μ t : ℝ) * ((μ t : ℝ) * (μ (d / t) : ℝ) / ((Nat.totient t : ℝ) * (Nat.totient (d / t) : ℝ)))
          = ((μ t : ℝ) * (μ t : ℝ)) * ((μ (d / t) : ℝ) / ((Nat.totient t : ℝ) * (Nat.totient (d / t) : ℝ))) := by ring
        _ = 1 * ((μ (d / t) : ℝ) / ((Nat.totient t : ℝ) * (Nat.totient (d / t) : ℝ))) := by rw [hmu_sq]
        _ = (1 / (Nat.totient t : ℝ)) * ((μ (d / t) : ℝ) / (Nat.totient (d / t) : ℝ)) := by ring
    · rw [ite_eq_right hcop]
      have hnsq : ¬ Squarefree d := by
        intro hsq
        have h1 := htk ▸ hsq
        exact hcop (Nat.squarefree_mul_iff.mp h1).1
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_div, mul_zero]
  rw [h1, rough_smooth_factor_bij z M W (fun t k => (1 / (Nat.totient t : ℝ)) * ((μ k : ℝ) / (Nat.totient k : ℝ)))]
  refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

/-- Exact Möbius-inversion expansion of `∑_{d ≤ W, d ⊥ M, z-rough d} -μ(d) log d / φ(d)`. -/
lemma rough_moebius_log_div_totient_eq (z M W : ℕ) :
    (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
      -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
    (∑ t ∈ (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M),
      (-Real.log (t : ℝ) / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)) +
    (∑ t ∈ (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M),
      (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) := by
  have h1 : (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
      -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M),
        ∑ t ∈ d.divisors.filter (fun t => isSqfSmooth z t ∧ t.Coprime (d / t)),
          ((-Real.log (t : ℝ) / (Nat.totient t : ℝ)) * ((μ (d / t) : ℝ) / (Nat.totient (d / t) : ℝ)) +
           (1 / (Nat.totient t : ℝ)) * (-(μ (d / t) : ℝ) * Real.log ((d / t : ℕ) : ℝ) / (Nat.totient (d / t) : ℝ))) := by
    have hfilt : (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d) =
        ((Finset.Icc 1 W).filter (fun d => d.Coprime M)).filter (fun d => isRoughZ z d) := by
      ext d; simp [and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hmul : (if isRoughZ z d then -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) else 0) =
        (if isRoughZ z d then (1 : ℝ) else 0) * (-(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) := by
      split_ifs <;> ring
    rw [hmul, rough_indicator_eq_sum_smooth_moebius hd1, Finset.sum_mul]
    have hsub : (d.divisors.filter (fun t => isSqfSmooth z t ∧ t.Coprime (d / t))) =
        (d.divisors.filter (fun t => isSqfSmooth z t)).filter (fun t => t.Coprime (d / t)) := by
      ext t; simp [and_assoc]
    rw [hsub, Finset.sum_filter (s := d.divisors.filter (fun t => isSqfSmooth z t))]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_filter.mp ht with ⟨ht_div, ht_sm⟩
    have htdvd : t ∣ d := (Nat.mem_divisors.mp ht_div).1
    have htk : t * (d / t) = d := Nat.mul_div_cancel' htdvd
    have ht0 : t ≠ 0 := ht_sm.1.ne_zero
    have hk0 : d / t ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) htdvd) (Nat.pos_of_ne_zero ht0)).ne'
    by_cases hcop : t.Coprime (d / t)
    · rw [ite_eq_left hcop]
      have hmu_d : (μ d : ℝ) = (μ t : ℝ) * (μ (d / t) : ℝ) := by
        conv_lhs => rw [← htk]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
      have hphi_d : (Nat.totient d : ℝ) = (Nat.totient t : ℝ) * (Nat.totient (d / t) : ℝ) := by
        conv_lhs => rw [← htk]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
      have hlog_d : Real.log (d : ℝ) = Real.log (t : ℝ) + Real.log ((d / t : ℕ) : ℝ) := by
        conv_lhs => rw [← htk]
        rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ht0) (Nat.cast_ne_zero.mpr hk0)]
      have hmu_sq : (μ t : ℝ) * (μ t : ℝ) = 1 := by
        have h1 : (μ t : ℤ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree ht_sm.1]
          have : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors t) ^ 2 =
              ((-1 : ℤ) ^ 2) ^ ArithmeticFunction.cardFactors t := by
            rw [← pow_mul, mul_comm, pow_mul]
          rw [this]; norm_num
        have h2 : ((μ t : ℝ)) ^ 2 = 1 := by exact_mod_cast h1
        linarith [sq (μ t : ℝ)]
      rw [hmu_d, hphi_d, hlog_d]
      calc (μ t : ℝ) * (-((μ t : ℝ) * (μ (d / t) : ℝ)) * (Real.log (t : ℝ) + Real.log ((d / t : ℕ) : ℝ)) /
              ((Nat.totient t : ℝ) * (Nat.totient (d / t) : ℝ)))
          = ((μ t : ℝ) * (μ t : ℝ)) *
              ((-Real.log (t : ℝ) / (Nat.totient t : ℝ)) * ((μ (d / t) : ℝ) / (Nat.totient (d / t) : ℝ)) +
               (1 / (Nat.totient t : ℝ)) * (-(μ (d / t) : ℝ) * Real.log ((d / t : ℕ) : ℝ) / (Nat.totient (d / t) : ℝ))) := by ring
        _ = _ := by rw [hmu_sq, one_mul]
    · rw [ite_eq_right hcop]
      have hnsq : ¬ Squarefree d := by
        intro hsq
        rw [← htk] at hsq
        exact hcop (Nat.squarefree_mul_iff.mp hsq).1
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, neg_zero, zero_mul, zero_div, mul_zero]
  rw [h1, rough_smooth_factor_bij z M W (fun t k =>
    (-Real.log (t : ℝ) / (Nat.totient t : ℝ)) * ((μ k : ℝ) / (Nat.totient k : ℝ)) +
    (1 / (Nat.totient t : ℝ)) * (-(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)))]
  simp_rw [Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

/-- Main-term tail bound: `|∑_{t ≤ T, sqf smooth, t ⊥ M} S0 (M*t) / φ(t) - S0 M / E1 z M|`. -/
private lemma rough_main_term_tail_bound {z M W : ℕ} (hz : 8 ≤ z) (hM : 2 ≤ M)
    (hMeven : Even M) (hW : 16 ≤ W) :
    let T : ℕ := ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let T_set := (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M)
    |(∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)) - S0 M / E1 z M| ≤
      64 * Real.exp 6 * S0 M * (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
  intro T T_set
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hW1
  have hT_pos : 1 ≤ T := Nat.le_floor (Real.one_le_rpow hW1 (by norm_num))
  have hT_le_W : T ≤ W := by
    have h1 : (T : ℝ) ≤ (W : ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast h1
  have hS0_nn : 0 ≤ S0 M := by
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hM_bij : (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)) =
      ∑ s ∈ (P1 z M).powerset.filter (fun s => ∏ p ∈ s, p ≤ T),
        (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) := by
    symm
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsp, hleT⟩
      have hsub := Finset.mem_powerset.mp hsp
      have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
      have ht1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hpr p hp).one_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, hleT.trans hT_le_W⟩,
        ⟨squarefree_prod_primes hpr, fun p hp => by
          rw [primeFactors_prod_primes hpr] at hp
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2⟩,
        Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsub hp)).2.2⟩, hleT⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have hpr₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1 hp)).2.1
      have hpr₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1 hp)).2.1
      have h1 := primeFactors_prod_primes hpr₁
      have h2 := primeFactors_prod_primes hpr₂
      rw [heq] at h1; exact h1.symm.trans h2
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, htT⟩
      rcases Finset.mem_filter.mp htS with ⟨_, ⟨ht_sqf, ht_sm⟩, htM⟩
      refine ⟨t.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, ?_⟩,
        (squarefree_eq_prod_primeFactors ht_sqf).symm⟩
      · have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, ht_sm p hp⟩, hpr,
          htM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩
      · rw [← squarefree_eq_prod_primeFactors ht_sqf]; exact htT
    · intro _ _; rfl
  have htot_split := (Finset.sum_filter_add_sum_filter_not (P1 z M).powerset
    (fun s => ∏ p ∈ s, p ≤ T)
    (fun s => (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p))).symm
  rw [sum_smooth_inv_totient_S0_eq hM hMeven, ← hM_bij] at htot_split
  have hdiff_eq : (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)) - S0 M / E1 z M =
      -(∑ s ∈ (P1 z M).powerset.filter (fun s => ¬ ∏ p ∈ s, p ≤ T),
        (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p)) := by linarith
  rw [hdiff_eq, abs_neg]
  have hfilt_eq : (P1 z M).powerset.filter (fun s => ¬ ∏ p ∈ s, p ≤ T) =
      (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p) := by
    ext s; simp only [Finset.mem_filter, not_le]
  rw [hfilt_eq]
  have hterm_le : ∀ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) ≤
        S0 M * (z : ℝ) ^ 2 * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
    intro s hs
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    set t := ∏ p ∈ s, p
    have ht1 : 1 ≤ t := Finset.one_le_prod fun p hp => (hpr p hp).one_le
    have ht_cop : t.Coprime M := Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsub hp)).2.2
    have ht_sqf : Squarefree t := squarefree_prod_primes hpr
    have ht_pf : t.primeFactors = s := primeFactors_prod_primes hpr
    have ht_sm : isSqfSmooth z t := ⟨ht_sqf, fun p hp => by
      rw [ht_pf] at hp; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2⟩
    have ht_odd : ¬ 2 ∣ t := by
      intro h2t
      have h2M : 2 ∣ M := even_iff_two_dvd.mp hMeven
      have h21 : 2 ∣ 1 := ht_cop ▸ Nat.dvd_gcd h2t h2M
      omega
    have hrew : (1 / (Nat.totient t : ℝ)) * S0 (M * t) =
        S0 M * ∏ p ∈ t.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2)) := by
      rw [S0_mul_coprime hM hMeven ht1 ht_cop, totient_eq_prod_primeFactors_sub_one ht_sqf,
        Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      have hm : (∏ p ∈ t.primeFactors, (((p - 1 : ℕ) : ℝ))⁻¹) *
          (S0 M * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
          S0 M * ∏ p ∈ t.primeFactors, ((((p - 1 : ℕ) : ℝ))⁻¹ * (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
        rw [Finset.prod_mul_distrib]; ring
      rw [hm]; congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprp := Nat.prime_of_mem_primeFactors hp
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hprp.one_le, Nat.cast_one]
      have hne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprp.two_le
        linarith
      rw [hp_sub]; field_simp [hne]
    rw [hrew]
    have hbd := prod_inv_sub_two_le_z_sq_div (by omega) ht_sm ht_odd
    calc S0 M * ∏ p ∈ t.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2))
        ≤ S0 M * ((z : ℝ) ^ 2 / (t : ℝ)) := mul_le_mul_of_nonneg_left hbd hS0_nn
      _ = S0 M * (z : ℝ) ^ 2 * ((1 : ℝ) / (t : ℝ)) := by ring
  have hnonneg : 0 ≤ ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) := by
    refine Finset.sum_nonneg fun s hs => mul_nonneg (by positivity) ?_
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  rw [abs_of_nonneg hnonneg]
  calc _ ≤ ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
          S0 M * (z : ℝ) ^ 2 * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := Finset.sum_le_sum hterm_le
    _ = (S0 M * (z : ℝ) ^ 2) * ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
          ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (S0 M * (z : ℝ) ^ 2) * (64 * Real.exp 6 * (z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) :=
        mul_le_mul_of_nonneg_left (sum_powerset_smooth_tail_inv_le hz hT_pos) (by positivity)
    _ = 64 * Real.exp 6 * S0 M * (z : ℝ) ^ 8 * 1 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by ring
    _ ≤ 64 * Real.exp 6 * S0 M * (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
        have h1 : (1 : ℝ) ≤ (1 + Real.log (W : ℝ)) ^ 2 := by nlinarith
        have hnn : 0 ≤ 64 * Real.exp 6 * S0 M * (z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by positivity
        nlinarith

/-- Per-`t` head exponent bound for `1 ≤ t ≤ ⌊W^(1/4)⌋₊`. -/
private lemma rough_head_factor {M W t : ℕ} (hW : 16 ≤ W) (ht1 : 1 ≤ t)
    (htT : t ≤ ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊) :
    ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_le_W14 : ((⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have ht_le_W : t ≤ W := htT.trans (by
    exact_mod_cast hT_le_W14.trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  have hWt_pos : 1 ≤ W / t := Nat.div_pos ht_le_W (by omega)
  have hWt_lo : (1 / 2 : ℝ) * (W : ℝ) ^ (3 / 4 : ℝ) ≤ ((W / t : ℕ) : ℝ) := by
    have hdiv_gt : W < (W / t + 1) * t := by
      have := Nat.lt_div_mul_add (a := W) (by omega : 0 < t); linarith
    have h2Wt : W ≤ 2 * (W / t) * t := by
      have : W / t + 1 ≤ 2 * (W / t) := by omega
      nlinarith
    have h2WtR : (W : ℝ) ≤ 2 * ((W / t : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast h2Wt
    have ht_le_W14 : (t : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := (Nat.cast_le.mpr htT).trans hT_le_W14
    have hW_split : (W : ℝ) = (W : ℝ) ^ (3 / 4 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hW_pos]; norm_num
    have h1 : (W : ℝ) ^ (3 / 4 : ℝ) * (t : ℝ) ≤ 2 * ((W / t : ℕ) : ℝ) * (t : ℝ) := by
      calc (W : ℝ) ^ (3 / 4 : ℝ) * (t : ℝ)
          ≤ (W : ℝ) ^ (3 / 4 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left ht_le_W14 (by positivity)
        _ = (W : ℝ) := hW_split.symm
        _ ≤ 2 * ((W / t : ℕ) : ℝ) * (t : ℝ) := h2WtR
    have h2 : (W : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * ((W / t : ℕ) : ℝ) := le_of_mul_le_mul_right h1 ht_pos
    linarith
  have hWt_rpow : ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * (W : ℝ) ^ (-(3 / 32 : ℝ)) := by
    have h1 : ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ((1 / 2 : ℝ) * (W : ℝ) ^ (3 / 4 : ℝ)) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hWt_lo (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hW_pos.le] at h1
    have h2p : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(-(1 / 8 : ℝ)) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hmul : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) * (W : ℝ) ^ ((3 / 4 : ℝ) * -(1 / 8 : ℝ)) ≤
        2 * (W : ℝ) ^ (-(3 / 32 : ℝ)) := by
      convert mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hW_pos.le (-(3 / 32 : ℝ))) using 2
      norm_num
    exact h1.trans hmul
  have hMt_rpow : ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) ≤
      (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (1 / 40000 : ℝ) := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg t)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht_le_W14 : (t : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := (Nat.cast_le.mpr htT).trans hT_le_W14
    calc (t : ℝ) ^ (1 / 10000 : ℝ) ≤ ((W : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 10000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg t) ht_le_W14 (by norm_num)
      _ = (W : ℝ) ^ (1 / 40000 : ℝ) := by rw [← Real.rpow_mul hW_pos.le]; norm_num
  have hW_comb : (W : ℝ) ^ (1 / 40000 : ℝ) * (W : ℝ) ^ (-(3 / 32 : ℝ)) ≤ (W : ℝ) ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hW_pos]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
  calc ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
      ≤ ((M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (1 / 40000 : ℝ)) * (2 * (W : ℝ) ^ (-(3 / 32 : ℝ))) :=
        mul_le_mul hMt_rpow hWt_rpow (by positivity) (by positivity)
    _ = 2 * (M : ℝ) ^ (1 / 10000 : ℝ) * ((W : ℝ) ^ (1 / 40000 : ℝ) * (W : ℝ) ^ (-(3 / 32 : ℝ))) := by ring
    _ ≤ 2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_comb (by positivity)

/-- Weighted `z`-smooth convolution bound for `∑_{t ∈ T_set} (w t / φ(t)) * ∑_{k ≤ W/t, k ⊥ M*t} μ(k) / φ(k)`. -/
private lemma rough_weighted_mu_bound {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hMain1 : ∀ (K X : ℕ), 1 ≤ K → 1 ≤ X →
      |∑ k ∈ Finset.Icc 1 X, if k.Coprime K then (μ k : ℝ) / (Nat.totient k : ℝ) else 0| ≤
        C₀ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)))
    {z M W : ℕ} (hz : 8 ≤ z) (hM : 2 ≤ M) (hW : 16 ≤ W)
    {w : ℕ → ℝ} {W_max : ℝ} (hWmax_nn : 0 ≤ W_max) (hw : ∀ t ∈ Finset.Icc 1 W, |w t| ≤ W_max) :
    let T : ℕ := ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let T_set := (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M)
    |∑ t ∈ T_set, (w t / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
      W_max * (2 * C₀ * (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 +
        24 * 64 * Real.exp 6 * (z : ℝ) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) := by
  intro T T_set
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hW1
  have hT_pos : 1 ≤ T := Nat.le_floor (Real.one_le_rpow hW1 (by norm_num))
  have hT_le_W : T ≤ W := by
    exact_mod_cast (Nat.floor_le (by positivity) : (T : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ)).trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hsum_inv_phi_head : ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ) ≤
      (z : ℝ) * (1 + Real.log (W : ℝ)) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T), (z : ℝ) / (t : ℝ) :=
          Finset.sum_le_sum fun t ht =>
            inv_totient_le_z_div (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      _ = (z : ℝ) * ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (z : ℝ) * ∑ t ∈ Finset.Icc 1 W, (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1) (fun _ _ _ => by positivity))
            (Nat.cast_nonneg z)
      _ ≤ (z : ℝ) * (1 + Real.log (W : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg z)
          simpa only [Nat.max_eq_right (by omega : 1 ≤ W)] using sum_Icc_inv_le W
  rw [← Finset.sum_filter_add_sum_filter_not T_set (fun t => t ≤ T)]
  have hhead : |∑ t ∈ T_set.filter (fun t => t ≤ T), (w t / (Nat.totient t : ℝ)) *
      ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
        (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
      W_max * (2 * C₀ * (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) *
        (1 + Real.log (W : ℝ)) ^ 2) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
          |(w t / (Nat.totient t : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
              (μ k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
          ((1 : ℝ) / (Nat.totient t : ℝ)) *
            (W_max * (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_filter.mp ht with ⟨htT_set, htT⟩
          have htI := (Finset.mem_filter.mp htT_set).1
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htI).1
          have hWt1 : 1 ≤ W / t := Nat.div_pos (htT.trans hT_le_W) (by omega)
          have hinner := hMain1 (M * t) (W / t) (Nat.mul_pos (by omega) (by omega)) hWt1
          rw [Finset.sum_filter]
          have hlog_le : 1 + Real.log ((W / t : ℕ) : ℝ) ≤ 1 + Real.log (W : ℝ) := by
            have hle : ((W / t : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.div_le_self W t
            linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < W / t)) hle]
          have hinner2 : |∑ k ∈ Finset.Icc 1 (W / t), if k.Coprime (M * t) then (μ k : ℝ) / (Nat.totient k : ℝ) else 0| ≤
              2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) := by
            calc _ ≤ C₀ * (((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
                    (1 + Real.log ((W / t : ℕ) : ℝ)) := by convert hinner using 1; ring
              _ ≤ C₀ * (2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ))) *
                    (1 + Real.log (W : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (rough_head_factor hW ht1 htT) hC₀.le) hlog_le
                    (by linarith [Real.log_nonneg (by exact_mod_cast hWt1 : (1 : ℝ) ≤ ((W / t : ℕ) : ℝ))])
                    (by positivity)
              _ = _ := by ring
          rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient t : ℝ) by positivity)]
          have hwt : |w t| / (Nat.totient t : ℝ) ≤ ((1 : ℝ) / (Nat.totient t : ℝ)) * W_max := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (hw t htI) (Nat.cast_nonneg _)
          calc (|w t| / (Nat.totient t : ℝ)) * _
              ≤ (((1 : ℝ) / (Nat.totient t : ℝ)) * W_max) *
                  (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ))) :=
                mul_le_mul hwt hinner2 (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ)) *
            (W_max * (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((z : ℝ) * (1 + Real.log (W : ℝ))) *
            (W_max * (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)))) :=
          mul_le_mul_of_nonneg_right hsum_inv_phi_head (by positivity)
      _ = _ := by ring
  have htail : |∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (w t / (Nat.totient t : ℝ)) *
      ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
        (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
      W_max * (24 * 64 * Real.exp 6 * (z : ℝ) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
          |(w t / (Nat.totient t : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
              (μ k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
          ((1 : ℝ) / (t : ℝ)) * (W_max * (z : ℝ) * (24 * (1 + Real.log (W : ℝ)))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htT_set := (Finset.mem_filter.mp ht).1
          have htI := (Finset.mem_filter.mp htT_set).1
          have ht_sm := (Finset.mem_filter.mp htT_set).2.1
          have hphi : (1 : ℝ) / (Nat.totient t : ℝ) ≤ (z : ℝ) / (t : ℝ) := inv_totient_le_z_div (by omega) ht_sm
          have hinner : |∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
              (μ k : ℝ) / (Nat.totient k : ℝ)| ≤ 24 * (1 + Real.log (W : ℝ)) := by
            calc _ ≤ ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                    |(μ k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ Finset.Icc 1 W, |(μ k : ℝ)| / (Nat.totient k : ℝ) := by
                  refine (Finset.sum_le_sum fun k _ => by
                    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient k : ℝ) by positivity)]).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
                  intro k hk
                  exact Finset.Icc_subset_Icc_right (Nat.div_le_self W t) (Finset.mem_filter.mp hk).1
              _ ≤ 24 * (1 + Real.log (W : ℝ)) := sum_Icc_abs_moebius_div_totient_le (by omega)
          rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient t : ℝ) by positivity)]
          have hwt : |w t| / (Nat.totient t : ℝ) ≤ ((1 : ℝ) / (t : ℝ)) * (W_max * (z : ℝ)) := by
            calc |w t| / (Nat.totient t : ℝ) ≤ W_max * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
                  rw [mul_one_div]; exact div_le_div_of_nonneg_right (hw t htI) (Nat.cast_nonneg _)
              _ ≤ W_max * ((z : ℝ) / (t : ℝ)) := mul_le_mul_of_nonneg_left hphi hWmax_nn
              _ = ((1 : ℝ) / (t : ℝ)) * (W_max * (z : ℝ)) := by ring
          calc _ ≤ (((1 : ℝ) / (t : ℝ)) * (W_max * (z : ℝ))) * (24 * (1 + Real.log (W : ℝ))) :=
                mul_le_mul hwt hinner (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 : ℝ) / (t : ℝ)) *
            (W_max * (z : ℝ) * (24 * (1 + Real.log (W : ℝ)))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ t ∈ (Finset.Ioc T W).filter (fun t => isSqfSmooth z t), (1 : ℝ) / (t : ℝ)) *
            (W_max * (z : ℝ) * (24 * (1 + Real.log (W : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htS, hnt⟩
          rcases Finset.mem_filter.mp htS with ⟨htI, ht_sm, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp htI).2⟩, ht_sm⟩
      _ ≤ (64 * Real.exp 6 * (z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) *
            (W_max * (z : ℝ) * (24 * (1 + Real.log (W : ℝ)))) :=
          mul_le_mul_of_nonneg_right (sum_smooth_Ioc_inv_le hz hT_pos) (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))

/-- Under GRH, quantitative `z`-rough bounds for `∑_{d ≤ W, d ⊥ M, z-rough d} μ(d) / φ(d)` and
`∑_{d ≤ W, d ⊥ M, z-rough d} -μ(d) log d / φ(d) - S0 M / E1 z M` for even `M ≥ 2`, `z ≥ 8`, `W ≥ 16`. -/
theorem z_rough_moebius_totient_bounds (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z M W : ℕ), 8 ≤ z → 2 ≤ M → Even M → 16 ≤ W →
      let T : ℕ := ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let Err : ℝ :=
        (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 +
        (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
      |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ C * Err ∧
      |(∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) - S0 M / E1 z M| ≤
        C * (1 + S0 M) * Err := by
  obtain ⟨C₀, hC₀, hMain⟩ := sum_moebius_div_totient_coprime_bounds hGRH
  let C_tot : ℝ := 10 * C₀ + 5000 * Real.exp 6
  refine ⟨C_tot, by positivity, fun z M W hz hM hMeven hW => ?_⟩
  intro T Err
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hW1
  have hlogW1 : 1 ≤ 1 + Real.log (W : ℝ) := by linarith
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hT_ge2 : 2 ≤ T := by
    refine Nat.le_floor ?_
    have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ (W : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      rw [this]; exact_mod_cast hW
    have hpow := Real.rpow_le_rpow (by positivity) h16 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  have hT_pos : 1 ≤ T := by omega
  have hT_le_W14 : (T : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hT_le_W : T ≤ W := by
    have h1 : (T : ℝ) ≤ (W : ℝ) := hT_le_W14.trans (by
      calc (W : ℝ) ^ (1 / 4 : ℝ) ≤ (W : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
        _ = (W : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hT_rpow_nn : 0 ≤ (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg T) _
  have hhead_factor : ∀ t : ℕ, 1 ≤ t → t ≤ T →
      ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) := fun t ht1 htT =>
    rough_head_factor hW ht1 htT
  set T_set := (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M)
  have hsum_inv_phi_head : ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ) ≤
      (z : ℝ) * (1 + Real.log (W : ℝ)) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T), (z : ℝ) / (t : ℝ) :=
          Finset.sum_le_sum fun t ht =>
            inv_totient_le_z_div (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      _ = (z : ℝ) * ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (z : ℝ) * ∑ t ∈ Finset.Icc 1 W, (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1) (fun _ _ _ => by positivity))
            (Nat.cast_nonneg z)
      _ ≤ (z : ℝ) * (1 + Real.log (W : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg z)
          simpa only [Nat.max_eq_right (by omega : 1 ≤ W)] using sum_Icc_inv_le W
  have hweighted_mu : ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
      (∀ t ∈ Finset.Icc 1 W, |w t| ≤ W_max) →
      |∑ t ∈ T_set, (w t / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
        W_max * (2 * C₀ * (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 +
          24 * 64 * Real.exp 6 * (z : ℝ) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) :=
    fun w W_max hWmax_nn hw => rough_weighted_mu_bound hC₀ (fun K X hK hX => (hMain K X hK hX).1) hz hM hW hWmax_nn hw
  have hz7_le_z8 : (z : ℝ) ^ 7 ≤ (z : ℝ) ^ 8 := by
    have : (z : ℝ) ^ 7 * 1 ≤ (z : ℝ) ^ 7 * (z : ℝ) := mul_le_mul_of_nonneg_left hz1 (by positivity)
    linarith [show (z : ℝ) ^ 7 * (z : ℝ) = (z : ℝ) ^ 8 by ring]
  have hL_le_L2 : 1 + Real.log (W : ℝ) ≤ (1 + Real.log (W : ℝ)) ^ 2 := by nlinarith
  have hL2_le_L3 : (1 + Real.log (W : ℝ)) ^ 2 ≤ (1 + Real.log (W : ℝ)) ^ 3 := by nlinarith
  have hS0_nn : 0 ≤ S0 M := by
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  constructor
  · -- Part 1: `|∑_{d ≤ W, d ⊥ M, isRoughZ z d} μ(d) / φ(d)| ≤ C_tot * Err`
    rw [rough_moebius_div_totient_eq z M W]
    have h1 := hweighted_mu (fun _ => 1) 1 zero_le_one (fun _ _ => by norm_num)
    rw [one_mul] at h1
    have hA : (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 ≤
        (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hL2_le_L3 (by positivity)
    have hB : (z : ℝ) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) ≤
        (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz7_le_z8 hL_le_L2 (by positivity) (by positivity)) hT_rpow_nn
    refine h1.trans ?_
    dsimp only [C_tot, Err]
    have h1nn : 0 ≤ (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 := by positivity
    have h2nn : 0 ≤ (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by positivity
    have hexp : 0 < Real.exp 6 := Real.exp_pos 6
    nlinarith
  · -- Part 2: `|(-∑_{d ≤ W, d ⊥ M, isRoughZ z d} μ(d) log d / φ(d)) - S0 M / E1 z M| ≤ C_tot * (1 + S0 M) * Err`
    rw [rough_moebius_log_div_totient_eq z M W]
    have hP1 : |∑ t ∈ T_set, (-Real.log (t : ℝ) / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
        2 * C₀ * (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 +
        24 * 64 * Real.exp 6 * (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
      have h1 := hweighted_mu (fun t => -Real.log (t : ℝ)) (1 + Real.log (W : ℝ)) (by linarith) fun t ht => by
        rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp ht).1))]
        have htW : (t : ℝ) ≤ (W : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        linarith [Real.log_le_log (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)) htW]
      refine h1.trans ?_
      have hB : (z : ℝ) ^ 7 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) ≤
          (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz7_le_z8 (by positivity)) hT_rpow_nn
      have hexp : 0 < Real.exp 6 := Real.exp_pos 6
      nlinarith
    -- Split second sum `P2` at `t ≤ T`
    set P2 := ∑ t ∈ T_set, (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)
    set M_head := ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)
    have hP2_split : P2 =
        (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) +
        (∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not T_set (fun t => t ≤ T) _).symm
    have hP2_head : |(∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) - M_head| ≤
        2 * C₀ * (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
            |(1 / (Nat.totient t : ℝ)) *
              ((∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                  -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) - S0 (M * t))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
        _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
            ((1 : ℝ) / (Nat.totient t : ℝ)) *
              (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rcases Finset.mem_filter.mp ht with ⟨htS, htT⟩
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp htS).1).1
            have hWt1 : 1 ≤ W / t := Nat.div_pos (htT.trans hT_le_W) (by omega)
            have hMt2 : 2 ≤ M * t := by nlinarith
            have hMt_even : Even (M * t) := hMeven.mul_right t
            have hinner := (hMain (M * t) (W / t) (by omega) hWt1).2 hMt2 hMt_even
            rw [Finset.sum_filter, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient t : ℝ))]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlog_le : (1 + Real.log ((W / t : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log (W : ℝ)) ^ 2 := by
              have h1 : 1 + Real.log ((W / t : ℕ) : ℝ) ≤ 1 + Real.log (W : ℝ) := by
                have hle : ((W / t : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.div_le_self W t
                linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < W / t)) hle]
              have h0 : 0 ≤ 1 + Real.log ((W / t : ℕ) : ℝ) := by
                linarith [Real.log_nonneg (by exact_mod_cast hWt1 : (1 : ℝ) ≤ ((W / t : ℕ) : ℝ))]
              nlinarith
            calc _ ≤ C₀ * (((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
                    (1 + Real.log ((W / t : ℕ) : ℝ)) ^ 2 := by convert hinner using 1; ring
              _ ≤ C₀ * (2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ))) *
                    (1 + Real.log (W : ℝ)) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hhead_factor t ht1 htT) hC₀.le) hlog_le (by positivity) (by positivity)
              _ = _ := by ring
        _ = (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ)) *
              (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((z : ℝ) * (1 + Real.log (W : ℝ))) *
              (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_inv_phi_head (by positivity)
        _ = _ := by ring
    have hP2_tail : |∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| ≤
        24 * 64 * Real.exp 6 * (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
      calc _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
            |(1 / (Nat.totient t : ℝ)) *
              ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
            ((1 : ℝ) / (t : ℝ)) * ((z : ℝ) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htS := (Finset.mem_filter.mp ht).1
            have hphi := inv_totient_le_z_div (by omega) (Finset.mem_filter.mp htS).2.1
            have hinner : |∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| ≤ 24 * (1 + Real.log (W : ℝ)) ^ 2 := by
              calc _ ≤ ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                      |-(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ k ∈ Finset.Icc 1 W, (1 + Real.log (W : ℝ)) * (|(μ k : ℝ)| / (Nat.totient k : ℝ)) := by
                    refine (Finset.sum_le_sum fun k hk => ?_).trans
                      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                        Finset.Icc_subset_Icc_right (Nat.div_le_self W t) (Finset.mem_filter.mp hk).1)
                        (fun _ _ _ => by positivity))
                    have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
                    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkI.1
                    have hkW : (k : ℝ) ≤ (W : ℝ) := by exact_mod_cast hkI.2.trans (Nat.div_le_self W t)
                    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg hk1),
                      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient k : ℝ) by positivity), mul_div_assoc]
                    have hlogk : Real.log (k : ℝ) ≤ 1 + Real.log (W : ℝ) := by
                      linarith [Real.log_le_log (by linarith) hkW]
                    calc |(μ k : ℝ)| * (Real.log (k : ℝ) / (Nat.totient k : ℝ))
                        ≤ |(μ k : ℝ)| * ((1 + Real.log (W : ℝ)) / (Nat.totient k : ℝ)) :=
                          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogk (Nat.cast_nonneg _)) (abs_nonneg _)
                      _ = _ := by ring
                _ = (1 + Real.log (W : ℝ)) * ∑ k ∈ Finset.Icc 1 W, |(μ k : ℝ)| / (Nat.totient k : ℝ) :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ (1 + Real.log (W : ℝ)) * (24 * (1 + Real.log (W : ℝ))) :=
                    mul_le_mul_of_nonneg_left (sum_Icc_abs_moebius_div_totient_le (by omega)) (by linarith)
                _ = 24 * (1 + Real.log (W : ℝ)) ^ 2 := by ring
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient t : ℝ))]
            calc _ ≤ ((z : ℝ) / (t : ℝ)) * (24 * (1 + Real.log (W : ℝ)) ^ 2) :=
                  mul_le_mul hphi hinner (abs_nonneg _) (by positivity)
              _ = _ := by ring
        _ = (∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 : ℝ) / (t : ℝ)) *
              ((z : ℝ) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ t ∈ (Finset.Ioc T W).filter (fun t => isSqfSmooth z t), (1 : ℝ) / (t : ℝ)) *
              ((z : ℝ) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htS, hnt⟩
            rcases Finset.mem_filter.mp htS with ⟨htI, ht_sm, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp htI).2⟩, ht_sm⟩
        _ ≤ (64 * Real.exp 6 * (z : ℝ) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) *
              ((z : ℝ) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_right (sum_smooth_Ioc_inv_le hz hT_pos) (by positivity)
        _ ≤ 24 * 64 * Real.exp 6 * (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by
            have hexp : 0 < Real.exp 6 := Real.exp_pos 6
            have h1 : (z : ℝ) ^ 7 ≤ (z : ℝ) ^ 8 := hz7_le_z8
            have hnn : 0 ≤ 24 * 64 * Real.exp 6 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) := by positivity
            calc _ = (z : ℝ) ^ 7 * (24 * 64 * Real.exp 6 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) := by ring
              _ ≤ (z : ℝ) ^ 8 * (24 * 64 * Real.exp 6 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))) :=
                  mul_le_mul_of_nonneg_right h1 hnn
              _ = _ := by ring
    -- Main-term tail: `|M_head - S0 M / E1 z M| ≤ 64 * exp 6 * S0 M * z^8 * (1 + log W)^2 * T^(-1 / log z)`
    have hM_diff : |M_head - S0 M / E1 z M| ≤
        64 * Real.exp 6 * S0 M * (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) :=
      rough_main_term_tail_bound hz hM hMeven hW
    -- Combine `hP1`, `hP2_head`, `hP2_tail`, `hM_diff`
    set P1_val := ∑ t ∈ T_set, (-Real.log (t : ℝ) / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)
    set P2_h := ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)
    set P2_t := ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)
    change |P1_val + P2 - S0 M / E1 z M| ≤ C_tot * (1 + S0 M) * Err
    have hrew : P1_val + P2 - S0 M / E1 z M = P1_val + (P2_h - M_head) + P2_t + (M_head - S0 M / E1 z M) := by
      rw [hP2_split]; ring
    rw [hrew]
    have htri : |P1_val + (P2_h - M_head) + P2_t + (M_head - S0 M / E1 z M)| ≤
        |P1_val| + |P2_h - M_head| + |P2_t| + |M_head - S0 M / E1 z M| := by
      have h1 := abs_add_le (P1_val + (P2_h - M_head) + P2_t) (M_head - S0 M / E1 z M)
      have h2 := abs_add_le (P1_val + (P2_h - M_head)) P2_t
      have h3 := abs_add_le P1_val (P2_h - M_head)
      linarith
    set A1 : ℝ := (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3
    set A2 : ℝ := (z : ℝ) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
    have h1nn : 0 ≤ A1 := by dsimp only [A1]; positivity
    have h2nn : 0 ≤ A2 := by dsimp only [A2]; positivity
    have hexp : 0 < Real.exp 6 := Real.exp_pos 6
    have hb1 : |P1_val| ≤ 2 * C₀ * A1 + 24 * 64 * Real.exp 6 * A2 := by
      calc |P1_val| ≤ _ := hP1
        _ = 2 * C₀ * A1 + 24 * 64 * Real.exp 6 * A2 := by dsimp only [A1, A2]; ring
    have hb2 : |P2_h - M_head| ≤ 2 * C₀ * A1 := by
      calc |P2_h - M_head| ≤ _ := hP2_head
        _ = 2 * C₀ * A1 := by dsimp only [A1]; ring
    have hb3 : |P2_t| ≤ 24 * 64 * Real.exp 6 * A2 := by
      calc |P2_t| ≤ _ := hP2_tail
        _ = 24 * 64 * Real.exp 6 * A2 := by dsimp only [A2]; ring
    have hb4 : |M_head - S0 M / E1 z M| ≤ 64 * Real.exp 6 * S0 M * A2 := by
      calc |M_head - S0 M / E1 z M| ≤ _ := hM_diff
        _ = 64 * Real.exp 6 * S0 M * A2 := by dsimp only [A2]; ring
    have hsum_le : |P1_val| + |P2_h - M_head| + |P2_t| + |M_head - S0 M / E1 z M| ≤
        (4 * C₀) * A1 + (48 * 64 * Real.exp 6 + 64 * Real.exp 6 * S0 M) * A2 := by
      linarith only [hb1, hb2, hb3, hb4]
    refine htri.trans (hsum_le.trans ?_)
    have hE_eq : Err = A1 + A2 := rfl
    rw [hE_eq]
    dsimp only [C_tot]
    have h1 : 4 * C₀ * A1 ≤ (10 * C₀ + 5000 * Real.exp 6) * (1 + S0 M) * A1 := by
      refine mul_le_mul_of_nonneg_right ?_ h1nn
      nlinarith only [hC₀, hS0_nn, hexp]
    have h2 : (48 * 64 * Real.exp 6 + 64 * Real.exp 6 * S0 M) * A2 ≤
        (10 * C₀ + 5000 * Real.exp 6) * (1 + S0 M) * A2 := by
      refine mul_le_mul_of_nonneg_right ?_ h2nn
      nlinarith only [hC₀, hS0_nn, hexp]
    linarith only [h1, h2]

end

end KcOmegaTargetModmV2.PrincipalRoughBounds
