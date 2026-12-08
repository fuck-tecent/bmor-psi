import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5

/-!
# Two-Sided Primitive Chen: Arithmetic Reduction and Small-Prime Brun Sieve

This module provides:
1. The exact arithmetic reduction of the two-sided coprimality constraints
   `Nat.Coprime ((p - 1) / 2) ((m - 1) / 2)` and `Nat.Coprime ((p + 1) / 2) ((m + 1) / 2)`
   for `12 ∣ N`, `p ∈ [N/3, 2N/3]` prime, `m = N - p`.
2. The exact Chen weighted sieve inequality on `[N/3, 2N/3]` with small-prime avoidance
   `U₁`, medium-prime sifting `U₂`, large-prime tail `L_lg`, and squareful tail `B_sq`.
3. The Brun pure sieve (Bonferroni) weights on `P₁(K₀, N) = {3 ≤ q ≤ K₀ log N, q prime, q ∤ N}`,
   CRT residue class enumeration, pointwise product-sieve inequalities, main-term accuracy,
   modulus/class-count bounds, and lower bound on `V₁(K₀, N)`.
-/

namespace TwoSidedPrimitiveChen

open scoped BigOperators
open Finset Filter Topology
open Classical

/-- Helper: product of a finset of distinct primes is squarefree. -/
lemma squarefree_prod_of_primes (S : Finset ℕ) (hP : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction with
  | empty => simp [squarefree_one]
  | @insert q S hqS ih =>
    have hqP : q.Prime := hP q (Finset.mem_insert_self q S)
    have hSP : ∀ r ∈ S, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ S, r) := by
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      exact (Nat.coprime_primes hqP (hSP r hr)).mpr (fun e => hqS (e ▸ hr))
    rw [Finset.prod_insert hqS]
    exact (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, ih hSP⟩

/-- Helper: primeFactors of a product of distinct primes equals the finset itself. -/
lemma primeFactors_prod_of_primes (S : Finset ℕ) (hP : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  induction S using Finset.induction with
  | empty => simp
  | @insert q S hqS ih =>
    have hqP : q.Prime := hP q (Finset.mem_insert_self q S)
    have hSP : ∀ r ∈ S, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ S, r) ≠ 0 :=
      (Finset.prod_pos fun r hr => (hSP r hr).pos).ne'
    rw [Finset.prod_insert hqS, Nat.primeFactors_mul hqP.ne_zero hprod_ne,
      hqP.primeFactors, ih hSP]
    ext r; simp

/-- Helper: shrinking the index set of a product with factors in `[0, 1]` increases the product. -/
lemma prod_subset_ge_of_mem_Icc01 {α : Type*} [DecidableEq α] {s t : Finset α}
    (hsub : s ⊆ t) {f : α → ℝ} (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ x ∈ t \ s, f x ≤ 1 := by
    have hgen : ∀ u : Finset α, (∀ x ∈ u, 0 ≤ f x) → (∀ x ∈ u, f x ≤ 1) → ∏ x ∈ u, f x ≤ 1 := by
      intro u
      induction u using Finset.induction with
      | empty => intro _ _; simp
      | @insert a u ha ih =>
        intro hu0 hu1
        rw [Finset.prod_insert ha]
        have ha0 := hu0 a (Finset.mem_insert_self a u)
        have ha1 := hu1 a (Finset.mem_insert_self a u)
        have hu_le := ih (fun x hx => hu0 x (Finset.mem_insert_of_mem hx))
          (fun x hx => hu1 x (Finset.mem_insert_of_mem hx))
        have hu_nn : 0 ≤ ∏ x ∈ u, f x :=
          Finset.prod_nonneg fun x hx => hu0 x (Finset.mem_insert_of_mem hx)
        nlinarith
    exact hgen (t \ s) (fun x hx => h0 x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (hsub hx)
  exact (mul_le_mul_of_nonneg_right hle1 hnn).trans_eq (one_mul _)

/-! ### Section 1: Arithmetic Reduction for `12 ∣ N` -/

/-- Prime factors of `(N - 2) / 2`. -/
def Qminus (N : ℕ) : Finset ℕ := ((N - 2) / 2).primeFactors

/-- Prime factors of `(N + 2) / 2`. -/
def Qplus (N : ℕ) : Finset ℕ := ((N + 2) / 2).primeFactors

/-- Combined forbidden prime set `Q₀(N) = Q₋(N) ∪ Q₊(N)`. -/
def Q0 (N : ℕ) : Finset ℕ := Qminus N ∪ Qplus N

/-- Forbidden residue class mod `q` for `q ∈ Q₀(N)`: `1` for `Q₋(N)` and `q - 1` for `Q₊(N)`. -/
def forbRes (N q : ℕ) : ℕ := if q ∈ Qminus N then 1 else q - 1

lemma half_sub_two_coprime_six {N : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) :
    Nat.Coprime ((N - 2) / 2) 6 ∧ Nat.Coprime ((N + 2) / 2) 6 := by
  obtain ⟨k, rfl⟩ := h12
  have hk : 1 ≤ k := by omega
  have h1 : (12 * k - 2) / 2 = 6 * k - 1 := by omega
  have h2 : (12 * k + 2) / 2 = 6 * k + 1 := by omega
  rw [h1, h2]
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd : ∀ p : ℕ, p.Prime → ¬ (p ∣ 6 * k - 1 ∧ p ∣ 6) := by
      intro p hp ⟨hpa, hpb⟩
      have h6k : p ∣ 6 * k := dvd_mul_of_dvd_left hpb k
      have hsub : p ∣ (6 * k) - (6 * k - 1) := Nat.dvd_sub h6k hpa
      have heq : 6 * k - (6 * k - 1) = 1 := by omega
      rw [heq] at hsub
      exact hp.not_dvd_one hsub
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact hd p hp ⟨hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hd : ∀ p : ℕ, p.Prime → ¬ (p ∣ 6 * k + 1 ∧ p ∣ 6) := by
      intro p hp ⟨hpa, hpb⟩
      have h6k : p ∣ 6 * k := dvd_mul_of_dvd_left hpb k
      have hsub : p ∣ (6 * k + 1) - 6 * k := Nat.dvd_sub hpa h6k
      have heq : 6 * k + 1 - 6 * k = 1 := by omega
      rw [heq] at hsub
      exact hp.not_dvd_one hsub
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact hd p hp ⟨hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

lemma Qminus_Qplus_disjoint {N : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) :
    Disjoint (Qminus N) (Qplus N) := by
  rw [Finset.disjoint_left]
  intro q hqm hqp
  have hqP : q.Prime := (Nat.mem_primeFactors.mp hqm).1
  have hdm : q ∣ (N - 2) / 2 := (Nat.mem_primeFactors.mp hqm).2.1
  have hdp : q ∣ (N + 2) / 2 := (Nat.mem_primeFactors.mp hqp).2.1
  have hsub : q ∣ (N + 2) / 2 - (N - 2) / 2 := Nat.dvd_sub hdp hdm
  have heq : (N + 2) / 2 - (N - 2) / 2 = 2 := by
    obtain ⟨k, rfl⟩ := h12; omega
  rw [heq] at hsub
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp hsub
  have hcop := (half_sub_two_coprime_six h12 hN).1
  have h2dvd : 2 ∣ Nat.gcd ((N - 2) / 2) 6 := Nat.dvd_gcd (hq2 ▸ hdm) (by decide)
  rw [hcop.gcd_eq_one] at h2dvd
  omega

lemma Q0_props {N q : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) (hq : q ∈ Q0 N) :
    q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ N := by
  have hcop := half_sub_two_coprime_six h12 hN
  have hmem : q.Prime ∧ (q ∣ (N - 2) / 2 ∨ q ∣ (N + 2) / 2) := by
    rcases Finset.mem_union.mp hq with hm | hp
    · exact ⟨(Nat.mem_primeFactors.mp hm).1, Or.inl (Nat.mem_primeFactors.mp hm).2.1⟩
    · exact ⟨(Nat.mem_primeFactors.mp hp).1, Or.inr (Nat.mem_primeFactors.mp hp).2.1⟩
  obtain ⟨hqP, hdvd⟩ := hmem
  have hnot6 : ¬ q ∣ 6 := by
    intro h6
    rcases hdvd with hdm | hdp
    · have := Nat.dvd_gcd hdm h6
      rw [hcop.1.gcd_eq_one] at this
      exact hqP.not_dvd_one this
    · have := Nat.dvd_gcd hdp h6
      rw [hcop.2.gcd_eq_one] at this
      exact hqP.not_dvd_one this
  have hq5 : 5 ≤ q := by
    have h2 : 2 ≤ q := hqP.two_le
    by_contra hlt
    have hcases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hnot6 (by decide)
    · exact hnot6 (by decide)
    · exact absurd hqP (by decide)
  have hnotN : ¬ q ∣ N := by
    intro hN_dvd
    obtain ⟨k, rfl⟩ := h12
    rcases hdvd with hdm | hdp
    · have h2m : q ∣ 2 * ((12 * k - 2) / 2) := dvd_mul_of_dvd_right hdm 2
      have heq : 2 * ((12 * k - 2) / 2) = 12 * k - 2 := by omega
      rw [heq] at h2m
      have h2 : q ∣ 12 * k - (12 * k - 2) := Nat.dvd_sub hN_dvd h2m
      have heq2 : 12 * k - (12 * k - 2) = 2 := by omega
      rw [heq2] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have h2p : q ∣ 2 * ((12 * k + 2) / 2) := dvd_mul_of_dvd_right hdp 2
      have heq : 2 * ((12 * k + 2) / 2) = 12 * k + 2 := by omega
      rw [heq] at h2p
      have h2 : q ∣ (12 * k + 2) - 12 * k := Nat.dvd_sub h2p hN_dvd
      have heq2 : (12 * k + 2) - 12 * k = 2 := by omega
      rw [heq2] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
  exact ⟨hqP, hq5, hnotN⟩

lemma forbRes_props {N q : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) (hq : q ∈ Q0 N) :
    forbRes N q < q ∧ Nat.Coprime (forbRes N q) q ∧
      HMod.hMod (forbRes N q) q ≠ HMod.hMod N q := by
  obtain ⟨hqP, hq5, _⟩ := Q0_props h12 hN hq
  unfold forbRes
  split_ifs with hqm
  · have hdm : q ∣ (N - 2) / 2 := (Nat.mem_primeFactors.mp hqm).2.1
    have h2 : q ∣ N - 2 := by
      have : 2 * ((N - 2) / 2) = N - 2 := by obtain ⟨k, rfl⟩ := h12; omega
      rw [← this]; exact dvd_mul_of_dvd_right hdm 2
    have hNmod : HMod.hMod N q = 2 := by
      obtain ⟨c, hc⟩ := h2
      have hNeq : N = q * c + 2 := by omega
      rw [hNeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, Nat.coprime_one_left q, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), hNmod]
    omega
  · have hqp : q ∈ Qplus N := by
      rcases Finset.mem_union.mp hq with hm | hp
      · exact False.elim (hqm hm)
      · exact hp
    have hdp : q ∣ (N + 2) / 2 := (Nat.mem_primeFactors.mp hqp).2.1
    have h2 : q ∣ N + 2 := by
      have : 2 * ((N + 2) / 2) = N + 2 := by obtain ⟨k, rfl⟩ := h12; omega
      rw [← this]; exact dvd_mul_of_dvd_right hdp 2
    have hNmod : HMod.hMod N q = q - 2 := by
      obtain ⟨c, hc⟩ := h2
      have hc1 : 1 ≤ c := by
        by_contra hc0; push_neg at hc0
        have : c = 0 := by omega
        rw [this] at hc; omega
      have hNeq : N = q * (c - 1) + (q - 2) := by
        have : q * c = q * (c - 1) + q := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [hNeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hcop : Nat.Coprime (q - 1) q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (q - 1) q ∣ q - (q - 1) :=
        Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have : q - (q - 1) = 1 := by omega
      rw [this] at h1
      exact Nat.eq_one_of_dvd_one h1
    refine ⟨by omega, hcop, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), hNmod]
    omega

lemma forbRes_symm {N q p : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) (hq : q ∈ Q0 N) (hpN : p ≤ N) :
    HMod.hMod p q = forbRes N q ↔ HMod.hMod (N - p) q = forbRes N q := by
  obtain ⟨hqP, hq5, _⟩ := Q0_props h12 hN hq
  have hmodN : HMod.hMod N q = if q ∈ Qminus N then 2 else q - 2 := by
    split_ifs with hqm
    · have hdm : q ∣ (N - 2) / 2 := (Nat.mem_primeFactors.mp hqm).2.1
      have h2 : q ∣ N - 2 := by
        have : 2 * ((N - 2) / 2) = N - 2 := by obtain ⟨k, rfl⟩ := h12; omega
        rw [← this]; exact dvd_mul_of_dvd_right hdm 2
      obtain ⟨c, hc⟩ := h2
      have hNeq : N = q * c + 2 := by omega
      rw [hNeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · have hqp : q ∈ Qplus N := (Finset.mem_union.mp hq).resolve_left hqm
      have hdp : q ∣ (N + 2) / 2 := (Nat.mem_primeFactors.mp hqp).2.1
      have h2 : q ∣ N + 2 := by
        have : 2 * ((N + 2) / 2) = N + 2 := by obtain ⟨k, rfl⟩ := h12; omega
        rw [← this]; exact dvd_mul_of_dvd_right hdp 2
      obtain ⟨c, hc⟩ := h2
      have hc1 : 1 ≤ c := by
        by_contra hc0; push_neg at hc0
        have : c = 0 := by omega
        rw [this] at hc; omega
      have hNeq : N = q * (c - 1) + (q - 2) := by
        have : q * c = q * (c - 1) + q := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [hNeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsum : HMod.hMod (HMod.hMod p q + HMod.hMod (N - p) q) q = HMod.hMod N q := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' hpN]
  have hp_lt : HMod.hMod p q < q := Nat.mod_lt p (by omega)
  have hm_lt : HMod.hMod (N - p) q < q := Nat.mod_lt (N - p) (by omega)
  unfold forbRes
  split_ifs at hmodN ⊢ with hqm
  · rw [hmodN] at hsum
    constructor
    · intro hp1
      rw [hp1] at hsum
      have : HMod.hMod (1 + HMod.hMod (N - p) q) q = 1 + HMod.hMod (N - p) q ∨
          1 + HMod.hMod (N - p) q = q := by
        by_cases hlt : 1 + HMod.hMod (N - p) q < q
        · exact Or.inl (Nat.mod_eq_of_lt hlt)
        · exact Or.inr (by omega)
      rcases this with heq | heq
      · omega
      · rw [heq, Nat.mod_self] at hsum; omega
    · intro hm1
      rw [hm1] at hsum
      have : HMod.hMod (HMod.hMod p q + 1) q = HMod.hMod p q + 1 ∨ HMod.hMod p q + 1 = q := by
        by_cases hlt : HMod.hMod p q + 1 < q
        · exact Or.inl (Nat.mod_eq_of_lt hlt)
        · exact Or.inr (by omega)
      rcases this with heq | heq
      · omega
      · rw [heq, Nat.mod_self] at hsum; omega
  · rw [hmodN] at hsum
    constructor
    · intro hp1
      rw [hp1] at hsum
      by_cases hlt : q - 1 + HMod.hMod (N - p) q < q
      · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
      · have hsub : HMod.hMod (q - 1 + HMod.hMod (N - p) q) q = q - 1 + HMod.hMod (N - p) q - q := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hsum; omega
    · intro hm1
      rw [hm1] at hsum
      by_cases hlt : HMod.hMod p q + (q - 1) < q
      · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
      · have hsub : HMod.hMod (HMod.hMod p q + (q - 1)) q = HMod.hMod p q + (q - 1) - q := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hsum; omega

/-- Exact coprimality reduction for odd `p < N` with `12 ∣ N`. -/
theorem two_sided_coprime_iff {N p : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hp_odd : Odd p) (hp_lt : p < N) :
    (Nat.Coprime ((p - 1) / 2) ((N - p - 1) / 2) ∧
      Nat.Coprime ((p + 1) / 2) ((N - p + 1) / 2)) ↔
      ∀ q ∈ Q0 N, HMod.hMod p q ≠ forbRes N q := by
  obtain ⟨k, rfl⟩ := h12
  obtain ⟨j, rfl⟩ := hp_odd
  have hj1 : (2 * j + 1 - 1) / 2 = j := by omega
  have hj2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have hm1 : (12 * k - (2 * j + 1) - 1) / 2 = (12 * k - 2) / 2 - j := by omega
  have hm2 : (12 * k - (2 * j + 1) + 1) / 2 = (12 * k + 2) / 2 - (j + 1) := by omega
  have hj_le1 : j ≤ (12 * k - 2) / 2 := by omega
  have hj_le2 : j + 1 ≤ (12 * k + 2) / 2 := by omega
  rw [hj1, hj2, hm1, hm2]
  have hcop1 : Nat.Coprime j ((12 * k - 2) / 2 - j) ↔ Nat.Coprime j ((12 * k - 2) / 2) := by
    have heq : (12 * k - 2) / 2 = ((12 * k - 2) / 2 - j) + j := by omega
    conv_rhs => rw [heq]
    exact Nat.coprime_add_self_right.symm
  have hcop2 : Nat.Coprime (j + 1) ((12 * k + 2) / 2 - (j + 1)) ↔
      Nat.Coprime (j + 1) ((12 * k + 2) / 2) := by
    have heq : (12 * k + 2) / 2 = ((12 * k + 2) / 2 - (j + 1)) + (j + 1) := by omega
    conv_rhs => rw [heq]
    exact Nat.coprime_add_self_right.symm
  rw [hcop1, hcop2]
  have hN12 : 12 ∣ 12 * k := dvd_mul_right 12 k
  have hdisj := Qminus_Qplus_disjoint hN12 hN
  have hiff1 : Nat.Coprime j ((12 * k - 2) / 2) ↔ ∀ q ∈ Qminus (12 * k), ¬ q ∣ j := by
    constructor
    · intro hcop q hq hqj
      have hqP := (Nat.mem_primeFactors.mp hq).1
      have hqd := (Nat.mem_primeFactors.mp hq).2.1
      have hg := Nat.dvd_gcd hqj hqd
      rw [hcop.gcd_eq_one] at hg
      exact hqP.not_dvd_one hg
    · intro hall
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hqP, hqg⟩ := Nat.exists_prime_and_dvd hne
      have hqm : q ∈ Qminus (12 * k) :=
        Nat.mem_primeFactors.mpr ⟨hqP, hqg.trans (Nat.gcd_dvd_right _ _), by omega⟩
      exact hall q hqm (hqg.trans (Nat.gcd_dvd_left _ _))
  have hiff2 : Nat.Coprime (j + 1) ((12 * k + 2) / 2) ↔ ∀ q ∈ Qplus (12 * k), ¬ q ∣ (j + 1) := by
    constructor
    · intro hcop q hq hqj
      have hqP := (Nat.mem_primeFactors.mp hq).1
      have hqd := (Nat.mem_primeFactors.mp hq).2.1
      have hg := Nat.dvd_gcd hqj hqd
      rw [hcop.gcd_eq_one] at hg
      exact hqP.not_dvd_one hg
    · intro hall
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hqP, hqg⟩ := Nat.exists_prime_and_dvd hne
      have hqp : q ∈ Qplus (12 * k) :=
        Nat.mem_primeFactors.mpr ⟨hqP, hqg.trans (Nat.gcd_dvd_right _ _), by omega⟩
      exact hall q hqp (hqg.trans (Nat.gcd_dvd_left _ _))
  rw [hiff1, hiff2]
  constructor
  · rintro ⟨hm, hp⟩ q hq hmod
    have hqP5 := Q0_props hN12 hN hq
    have hqodd : Nat.Coprime q 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2q
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP5.1).mp h2q
      omega
    rcases Finset.mem_union.mp hq with hqm | hqp
    · unfold forbRes at hmod
      rw [ite_eq_left hqm] at hmod
      have hd2j : q ∣ 2 * j := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have hlt : HMod.hMod (2 * j) q < q := Nat.mod_lt _ (by omega)
        have hadd : HMod.hMod (2 * j + 1) q = HMod.hMod (HMod.hMod (2 * j) q + 1) q := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
        rw [hadd] at hmod
        by_cases hlt1 : HMod.hMod (2 * j) q + 1 < q
        · rw [Nat.mod_eq_of_lt hlt1] at hmod; omega
        · have heq : HMod.hMod (2 * j) q + 1 = q := by omega
          rw [heq, Nat.mod_self] at hmod; omega
      exact hm q hqm (hqodd.dvd_of_dvd_mul_left hd2j)
    · have hnotm : q ∉ Qminus (12 * k) := Finset.disjoint_right.mp hdisj hqp
      unfold forbRes at hmod
      rw [ite_eq_right hnotm] at hmod
      have hd2j : q ∣ 2 * (j + 1) := by
        have hsum : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [hsum, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod,
          Nat.mod_eq_of_lt (by omega : 1 < q), show q - 1 + 1 = q by omega, Nat.mod_self]
      exact hp q hqp (hqodd.dvd_of_dvd_mul_left hd2j)
  · intro hall
    constructor
    · intro q hqm hqj
      have hq0 : q ∈ Q0 (12 * k) := Finset.mem_union_left _ hqm
      have hq5 := (Q0_props hN12 hN hq0).2.1
      have hne := hall q hq0
      unfold forbRes at hne
      rw [ite_eq_left hqm] at hne
      apply hne
      obtain ⟨c, rfl⟩ := hqj
      rw [show 2 * (q * c) + 1 = q * (2 * c) + 1 by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro q hqp hqj
      have hq0 : q ∈ Q0 (12 * k) := Finset.mem_union_right _ hqp
      have hq5 := (Q0_props hN12 hN hq0).2.1
      have hnotm : q ∉ Qminus (12 * k) := Finset.disjoint_right.mp hdisj hqp
      have hne := hall q hq0
      unfold forbRes at hne
      rw [ite_eq_right hnotm] at hne
      apply hne
      obtain ⟨c, hc⟩ := hqj
      have hc1 : 1 ≤ c := by
        by_contra hc0; push_neg at hc0
        have : c = 0 := by omega
        rw [this] at hc; omega
      have heq : 2 * j + 1 = q * (2 * c - 1) + (q - 1) := by
        have : 2 * (j + 1) = q * (2 * c) := by linarith
        have : q * (2 * c) = q * (2 * c - 1) + q := by
          conv_lhs => rw [show 2 * c = (2 * c - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ### Section 2: Cutoff Scales, Prime Sets, and Chen Weighted Inequality -/

/-- Rescaled central upper endpoint `M = 2N / 3`, so `Ioc (M/2) M = Ioc (N/3) (2N/3)`. -/
def Mof (N : ℕ) : ℕ := 2 * N / 3

/-- Chen lower prime cutoff `z = ⌈M^(1/8)⌉₊`. -/
noncomputable def zM (N : ℕ) : ℕ := Taske724d7d203de1af512de02c5_z (Mof N)

/-- Chen cube-root cutoff `y = ⌊M^(1/3)⌋₊`. -/
noncomputable def yM (N : ℕ) : ℕ := Taske724d7d203de1af512de02c5_root (Mof N)

/-- Small-prime splitting cutoff `y₀(K₀, N) = ⌈K₀ log N⌉₊`. -/
noncomputable def y0 (K0 : ℝ) (N : ℕ) : ℕ := ⌈K0 * Real.log (N : ℝ)⌉₊

/-- Small primes `P₁(K₀, N) = {q ∈ [3, y₀] : q.Prime ∧ ¬ q ∣ N}`. -/
noncomputable def P1 (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (y0 K0 N)).filter fun q => q.Prime ∧ ¬ q ∣ N

/-- Product of small primes `P₁`. -/
noncomputable def P1Prod (K0 : ℝ) (N : ℕ) : ℕ := ∏ q ∈ P1 K0 N, q

/-- Small forbidden primes `Q_sm = Q₀(N) ∩ P₁(K₀, N)`. -/
noncomputable def Qsm (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Q0 N).filter fun q => q ≤ y0 K0 N

/-- Large forbidden primes `Q_lg = {q ∈ Q₀(N) : y₀ < q}`. -/
noncomputable def Qlg (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Q0 N).filter fun q => y0 K0 N < q

/-- Medium primes `P₂(K₀, N, u) = {q ∈ (y₀, u) : q.Prime ∧ ¬ q ∣ N}`. -/
noncomputable def P2 (K0 : ℝ) (N u : ℕ) : Finset ℕ :=
  (Finset.Ioo (y0 K0 N) u).filter fun q => q.Prime ∧ ¬ q ∣ N

/-- Product of medium primes `P₂`. -/
noncomputable def P2Prod (K0 : ℝ) (N u : ℕ) : ℕ := ∏ q ∈ P2 K0 N u, q

/-- Target good prime count matching the frozen statement. -/
noncomputable def goodSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc (N / 3) (2 * N / 3)).filter fun p =>
    let m := N - p
    p.Prime ∧ (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r) ∧
      Nat.Coprime ((p - 1) / 2) ((m - 1) / 2) ∧
      Nat.Coprime ((p + 1) / 2) ((m + 1) / 2)

/-- Small-prime bad congruence event `badSmall K0 N q x` (identical for `x = p` and `x = N - p`). -/
def badSmall (K0 : ℝ) (N q x : ℕ) : Prop :=
  HMod.hMod x q = HMod.hMod N q ∨ (q ∈ Qsm K0 N ∧ HMod.hMod x q = forbRes N q)

/-- Small-prime sifted condition `U₁(x)`. -/
def U1 (K0 : ℝ) (N x : ℕ) : Prop :=
  ∀ q ∈ P1 K0 N, ¬ badSmall K0 N q x

/-- Medium-prime sifted condition `U₂(u, x)`: no `q ∈ P₂(u)` divides `N - x`. -/
def U2 (K0 : ℝ) (N u x : ℕ) : Prop :=
  ∀ q ∈ P2 K0 N u, ¬ q ∣ (N - x)

/-- Rough + small-coprime primes `R(K₀, N)`. -/
noncomputable def roughSet (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc (N / 3) (2 * N / 3)).filter fun p =>
    p.Prime ∧ U1 K0 N p ∧ U2 K0 N (zM N) p

/-- Divisible slice `S_q(K₀, N)` for `q ∈ [zM, yM]`. -/
noncomputable def sliceSet (K0 : ℝ) (N q : ℕ) : Finset ℕ :=
  (roughSet K0 N).filter fun p => q ∣ (N - p)

/-- Triple-prime bad set `T₃(K₀, N)` (indexed by `m = N - p ∈ tripleRaw (Mof N)`). -/
noncomputable def tripleSet (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Taske724d7d203de1af512de02c5_tripleRaw (Mof N)).filter fun m =>
    (N - m).Prime ∧ U1 K0 N m

/-- Large forbidden-prime tail `L_lg(K₀, N)`. -/
noncomputable def largeTailSet (K0 : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc (N / 3) (2 * N / 3)).filter fun p =>
    p.Prime ∧ U2 K0 N (zM N) p ∧ ∃ q ∈ Qlg K0 N, HMod.hMod p q = forbRes N q

/-- Squareful complement tail `B_sq(N)`. -/
noncomputable def sqBadSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc (N / 3) (2 * N / 3)).filter fun p =>
    ∃ q : ℕ, zM N ≤ q ∧ q * q ∣ (N - p)

lemma Qsm_subset_P1 {K0 : ℝ} {N : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N) :
    Qsm K0 N ⊆ P1 K0 N := by
  intro q hq
  obtain ⟨hq0, hqle⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqP, hq5, hqnotN⟩ := Q0_props h12 hN hq0
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqle⟩, hqP, hqnotN⟩

lemma P1Prod_squarefree (K0 : ℝ) (N : ℕ) : Squarefree (P1Prod K0 N) :=
  squarefree_prod_of_primes (P1 K0 N) (fun q hq => (Finset.mem_filter.mp hq).2.1)

lemma P1Prod_primeFactors (K0 : ℝ) (N : ℕ) : (P1Prod K0 N).primeFactors = P1 K0 N :=
  primeFactors_prod_of_primes (P1 K0 N) (fun q hq => (Finset.mem_filter.mp hq).2.1)

lemma P2Prod_squarefree (K0 : ℝ) (N u : ℕ) : Squarefree (P2Prod K0 N u) :=
  squarefree_prod_of_primes (P2 K0 N u) (fun q hq => (Finset.mem_filter.mp hq).2.1)

lemma P2Prod_primeFactors (K0 : ℝ) (N u : ℕ) : (P2Prod K0 N u).primeFactors = P2 K0 N u :=
  primeFactors_prod_of_primes (P2 K0 N u) (fun q hq => (Finset.mem_filter.mp hq).2.1)

lemma P1_P2_disjoint (K0 : ℝ) (N u : ℕ) : Disjoint (P1 K0 N) (P2 K0 N u) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  have hle : q ≤ y0 K0 N := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
  have hgt : y0 K0 N < q := (Finset.mem_Ioo.mp (Finset.mem_filter.mp h2).1).1
  omega

lemma P1Prod_coprime_P2Prod (K0 : ℝ) (N u : ℕ) : Nat.Coprime (P1Prod K0 N) (P2Prod K0 N u) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hqP, hqg⟩ := Nat.exists_prime_and_dvd hne
  have h1 : q ∈ P1 K0 N := by
    rw [← P1Prod_primeFactors]
    exact Nat.mem_primeFactors.mpr
      ⟨hqP, hqg.trans (Nat.gcd_dvd_left _ _), (P1Prod_squarefree K0 N).ne_zero⟩
  have h2 : q ∈ P2 K0 N u := by
    rw [← P2Prod_primeFactors]
    exact Nat.mem_primeFactors.mpr
      ⟨hqP, hqg.trans (Nat.gcd_dvd_right _ _), (P2Prod_squarefree K0 N u).ne_zero⟩
  exact Finset.disjoint_left.mp (P1_P2_disjoint K0 N u) h1 h2

lemma P1Prod_coprime_N (K0 : ℝ) (N : ℕ) : Nat.Coprime (P1Prod K0 N) N := by
  unfold P1Prod
  rw [Nat.coprime_prod_left_iff]
  intro q hq
  obtain ⟨_, hqP, hqnotN⟩ := Finset.mem_filter.mp hq
  exact hqP.coprime_iff_not_dvd.mpr hqnotN

lemma P2Prod_coprime_N (K0 : ℝ) (N u : ℕ) : Nat.Coprime (P2Prod K0 N u) N := by
  unfold P2Prod
  rw [Nat.coprime_prod_left_iff]
  intro q hq
  obtain ⟨_, hqP, hqnotN⟩ := Finset.mem_filter.mp hq
  exact hqP.coprime_iff_not_dvd.mpr hqnotN

/-- Helper: every `p ∈ roughSet` has complement `m = N - p` in `Ioc (M/2) M` with no prime
factor `< zM N`. -/
lemma roughSet_complement_props {K0 : ℝ} {N p : ℕ} (h12 : 12 ∣ N) (hN : 1000 ≤ N)
    (hz : zM N < N / 3) (hp : p ∈ roughSet K0 N) :
    let m := N - p
    m ∈ Finset.Ioc (Mof N / 2) (Mof N) ∧
      (∀ q ∈ m.primeFactors, zM N ≤ q) ∧
      (∀ q ∈ Qsm K0 N, HMod.hMod p q ≠ forbRes N q) := by
  obtain ⟨hpI, hpP, hU1, hU2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpLo, hpHi⟩ := Finset.mem_Icc.mp hpI
  obtain ⟨k, rfl⟩ := h12
  have hk : 84 ≤ k := by omega
  have hM : Mof (12 * k) = 8 * k := by unfold Mof; omega
  have hp_ne_hi : p ≠ 8 * k := by
    intro heq
    have h2 : 2 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp h2
    omega
  have hmI : 12 * k - p ∈ Finset.Ioc (Mof (12 * k) / 2) (Mof (12 * k)) := by
    rw [hM, Finset.mem_Ioc]; omega
  have hp_odd : Odd p := hpP.odd_of_ne_two (by omega)
  have hm_odd : Odd (12 * k - p) := by
    obtain ⟨j, hj⟩ := hp_odd
    exact ⟨6 * k - j - 1, by omega⟩
  have hrough : ∀ q ∈ (12 * k - p).primeFactors, zM (12 * k) ≤ q := by
    intro q hq
    obtain ⟨hqP, hqm, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra hlt
    have hqlt : q < zM (12 * k) := by omega
    have hqne2 : q ≠ 2 := by
      intro hq2
      rw [hq2] at hqm
      have := even_iff_two_dvd.mpr hqm
      exact (Nat.not_even_iff_odd.mpr hm_odd) this
    have hq3 : 3 ≤ q := by have := hqP.two_le; omega
    have hqnotN : ¬ q ∣ 12 * k := by
      intro hqN
      have hqp : q ∣ p := by
        have hsub := Nat.dvd_sub hqN hqm
        have : 12 * k - (12 * k - p) = p := by omega
        rwa [this] at hsub
      have := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
      omega
    by_cases hqy : q ≤ y0 K0 (12 * k)
    · have hqP1 : q ∈ P1 K0 (12 * k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hqy⟩, hqP, hqnotN⟩
      apply hU1 q hqP1
      left
      exact (Nat.modEq_iff_dvd' (by omega)).mpr hqm
    · have hqP2 : q ∈ P2 K0 (12 * k) (zM (12 * k)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hqlt⟩, hqP, hqnotN⟩
      exact hU2 q hqP2 hqm
  have hqsm : ∀ q ∈ Qsm K0 (12 * k), HMod.hMod p q ≠ forbRes (12 * k) q := by
    intro q hq heq
    have hqP1 : q ∈ P1 K0 (12 * k) := Qsm_subset_P1 (dvd_mul_right 12 k) (by omega) hq
    exact hU1 q hqP1 (Or.inr ⟨hq, heq⟩)
  exact ⟨hmI, hrough, hqsm⟩

/-- Pointwise Chen weighted sieve inequality on `Icc (N/3) (2N/3)`. -/
theorem chen_weighted_inequality {K0 : ℝ} {N : ℕ} (h12 : 12 ∣ N) (hN : 1000 ≤ N)
    (hy0 : y0 K0 N < zM N) (hz : zM N < N / 3) :
    ((roughSet K0 N).card : ℝ) -
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N),
        ((sliceSet K0 N q).card : ℝ)) -
      (1 / 2 : ℝ) * ((tripleSet K0 N).card : ℝ) -
      ((largeTailSet K0 N).card : ℝ) -
      ((sqBadSet N).card : ℝ) ≤
    ((goodSet N).card : ℝ) := by
  classical
  let Qmid := (Finset.Icc (zM N) (yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N)
  have hsum_swap :
      (∑ q ∈ Qmid, ((sliceSet K0 N q).card : ℝ)) =
        ∑ p ∈ roughSet K0 N, (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by
    simp only [sliceSet, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  -- Map `tripleSet` via `m ↦ N - m` into `roughSet`
  let T3p := (roughSet K0 N).filter fun p => N - p ∈ tripleSet K0 N
  have hT3_le : T3p.card ≤ (tripleSet K0 N).card := by
    refine Finset.card_le_card_of_injOn (fun p => N - p)
      (fun p hp => (Finset.mem_filter.mp hp).2) ?_
    intro p1 hp1 p2 hp2 heq
    have hsub_eq : N - p1 = N - p2 := heq
    have h1 : p1 ≤ N := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2
      omega
    have h2 : p2 ≤ N := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2
      omega
    omega
  -- Pointwise bound over `p ∈ roughSet K0 N`
  have hpt : ∀ p ∈ roughSet K0 N,
      (1 : ℝ) - (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) -
        (if p ∈ T3p then (1 / 2 : ℝ) else 0) -
        (if p ∈ largeTailSet K0 N then (1 : ℝ) else 0) -
        (if p ∈ sqBadSet N then (1 : ℝ) else 0) ≤
      (if p ∈ goodSet N then (1 : ℝ) else 0) := by
    intro p hp
    by_cases hgood : p ∈ goodSet N
    · rw [ite_eq_left hgood]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by
        positivity
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if p ∈ largeTailSet K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    rw [ite_eq_right hgood]
    by_cases hlg : p ∈ largeTailSet K0 N
    · rw [ite_eq_left hlg]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by
        positivity
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    by_cases hsq : p ∈ sqBadSet N
    · rw [ite_eq_left hsq]
      have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (((Qmid.filter (fun q => q ∣ N - p)).card : ℕ) : ℝ) := by
        positivity
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if p ∈ largeTailSet K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    -- Now `p ∈ roughSet`, `p ∉ largeTailSet`, `p ∉ sqBadSet`, `p ∉ goodSet`
    obtain ⟨hpI, hpP, hU1, hU2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmI, hmRough, hqsm⟩ := roughSet_complement_props h12 hN hz hp
    set m := N - p
    have hp_lt : p < N := by
      have := (Finset.mem_Icc.mp hpI).2; omega
    have hp_odd : Odd p := hpP.odd_of_ne_two (by
      have := (Finset.mem_Icc.mp hpI).1; omega)
    have hcop_all : ∀ q ∈ Q0 N, HMod.hMod p q ≠ forbRes N q := by
      intro q hq
      by_cases hle : q ≤ y0 K0 N
      · exact hqsm q (Finset.mem_filter.mpr ⟨hq, hle⟩)
      · intro heq
        exact hlg (Finset.mem_filter.mpr ⟨hpI, hpP, hU2, q,
          Finset.mem_filter.mpr ⟨hq, by omega⟩, heq⟩)
    have htwo := (two_sided_coprime_iff h12 (by omega) hp_odd hp_lt).mpr hcop_all
    -- So `m` is NOT prime and NOT a product of two distinct primes
    have hm_not_good : ¬ (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r) := by
      intro hok
      exact hgood (Finset.mem_filter.mpr ⟨hpI, hpP, hok, htwo.1, htwo.2⟩)
    -- `m` is squarefree and `m > 1`
    have hm_pos : 0 < m := by
      have := (Finset.mem_Ioc.mp hmI).1; unfold Mof at this; omega
    have hm_gt1 : 1 < m := by
      have := (Finset.mem_Ioc.mp hmI).1; unfold Mof at this; omega
    have hm_sf : Squarefree m := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hqP hq2
      have hqm : q ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans (dvd_mul_left q q) hq2, hm_pos.ne'⟩
      have hqz : zM N ≤ q := hmRough q hqm
      exact hsq (Finset.mem_filter.mpr ⟨hpI, q, hqz, hq2⟩)
    -- `m` is the product of its prime factors, so `3 ≤ m.primeFactors.card`
    have hm_prod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hm_sf
    have hcard_ge3 : 3 ≤ m.primeFactors.card := by
      by_contra hlt
      have hcases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by
        omega
      rcases hcases with h0 | h1 | h2
      · rw [Finset.card_eq_zero] at h0
        rw [h0, Finset.prod_empty] at hm_prod; omega
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
        rw [hq, Finset.prod_singleton] at hm_prod
        have hqP : q.Prime := (Nat.mem_primeFactors.mp (hq ▸ Finset.mem_singleton_self q)).1
        exact hm_not_good (Or.inl (hm_prod ▸ hqP))
      · obtain ⟨q, r, hqr, heq⟩ := Finset.card_eq_two.mp h2
        rw [heq, Finset.prod_pair hqr] at hm_prod
        have hqP : q.Prime := (Nat.mem_primeFactors.mp (heq ▸ Finset.mem_insert_self q {r})).1
        have hrP : r.Prime := (Nat.mem_primeFactors.mp
          (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r))).1
        rcases lt_or_gt_of_ne hqr with hlt' | hgt'
        · exact hm_not_good (Or.inr ⟨q, r, hqP, hrP, hlt', hm_prod.symm⟩)
        · exact hm_not_good (Or.inr ⟨r, q, hrP, hqP, hgt', by linarith [mul_comm q r]⟩)
    -- Also `m < (yM N + 1)^3`
    have hm_lt_cube : m < (yM N + 1) ^ 3 := by
      have hmM : (m : ℝ) ≤ (Mof N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hmI).2
      have hy : (Mof N : ℝ) ^ (1 / 3 : ℝ) < ((yM N : ℕ) : ℝ) + 1 := by
        unfold yM Taske724d7d203de1af512de02c5_root
        exact Nat.lt_floor_add_one _
      have hM_nonneg : (0 : ℝ) ≤ (Mof N : ℝ) := by positivity
      have hcube : (Mof N : ℝ) < (((yM N : ℕ) : ℝ) + 1) ^ 3 := by
        have h := pow_lt_pow_left₀ hy (Real.rpow_nonneg hM_nonneg _) (by norm_num : 3 ≠ 0)
        have h3 : ((Mof N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (Mof N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg]; norm_num
        rwa [h3] at h
      have hreal : (m : ℝ) < (((yM N + 1 : ℕ) : ℝ)) ^ 3 := by
        push_cast; linarith
      exact_mod_cast hreal
    -- Every prime factor of `m` in `[zM N, yM N]` automatically does not divide `N`
    have hmid_eq : Qmid.filter (fun q => q ∣ m) = m.primeFactors.filter (fun q => q ≤ yM N) := by
      ext q
      simp only [Qmid, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨⟨_, hqy⟩, hqP, _⟩, hqm⟩
        exact ⟨⟨hqP, hqm, hm_pos.ne'⟩, hqy⟩
      · rintro ⟨⟨hqP, hqm, _⟩, hqy⟩
        have hqz : zM N ≤ q := hmRough q (Nat.mem_primeFactors.mpr ⟨hqP, hqm, hm_pos.ne'⟩)
        have hqnotN : ¬ q ∣ N := by
          intro hqN
          have hqp : q ∣ p := by
            have := Nat.dvd_sub hqN hqm
            rwa [show N - (N - p) = p by omega] at this
          have hqp_eq := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
          -- `yM N < N / 3 ≤ p = q ≤ yM N`
          have hy_lt : yM N < N / 3 := by
            have hMle : Mof N ≤ N := by unfold Mof; omega
            have hyR : (yM N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
              unfold yM Taske724d7d203de1af512de02c5_root
              exact (Nat.floor_le (by positivity)).trans
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMle) (by norm_num))
            have hcube : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            have hlt3 : (N : ℝ) < ((N / 3 : ℕ) : ℝ) ^ (3 : ℕ) := by
              have h3 : (300 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 300 ≤ N / 3)
              have hN3 : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by
                have : N ≤ 3 * (N / 3) + 2 := by omega
                exact_mod_cast this
              have hsq : (90000 : ℝ) ≤ ((N / 3 : ℕ) : ℝ) * ((N / 3 : ℕ) : ℝ) := by nlinarith
              have hcub : ((N / 3 : ℕ) : ℝ) ^ (3 : ℕ) =
                  ((N / 3 : ℕ) : ℝ) * ((N / 3 : ℕ) : ℝ) * ((N / 3 : ℕ) : ℝ) := by ring
              nlinarith
            have hy3 : (yM N : ℝ) ^ (3 : ℕ) < ((N / 3 : ℕ) : ℝ) ^ (3 : ℕ) := by
              calc (yM N : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
                    pow_le_pow_left₀ (by positivity) hyR 3
                _ = (N : ℝ) := hcube
                _ < ((N / 3 : ℕ) : ℝ) ^ (3 : ℕ) := hlt3
            by_contra hge; push_neg at hge
            have : ((N / 3 : ℕ) : ℝ) ^ (3 : ℕ) ≤ (yM N : ℝ) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hge) 3
            linarith
          have := (Finset.mem_Icc.mp hpI).1
          omega
        exact ⟨⟨⟨hqz, hqy⟩, hqP, hqnotN⟩, hqm⟩
    let Ssmall := m.primeFactors.filter (fun q => q ≤ yM N)
    let Slarge := m.primeFactors.filter (fun q => yM N < q)
    have hpart : Ssmall.card + Slarge.card = m.primeFactors.card := by
      have hdisj : Disjoint Ssmall Slarge := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : Ssmall ∪ Slarge = m.primeFactors := by
        ext q
        simp only [Ssmall, Slarge, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : q ≤ yM N <;> [exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hSlarge_le2 : Slarge.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ Slarge.card := by omega
      have hprod_ge : (yM N + 1) ^ Slarge.card ≤ ∏ q ∈ Slarge, q := by
        calc (yM N + 1) ^ Slarge.card
            = ∏ _q ∈ Slarge, (yM N + 1) := by rw [Finset.prod_const]
          _ ≤ ∏ q ∈ Slarge, q := by
                gcongr with q hq
                have := (Finset.mem_filter.mp hq).2; omega
      have hprod_le : ∏ q ∈ Slarge, q ≤ m := by
        rw [← hm_prod]
        exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun q hq _ => (Nat.mem_primeFactors.mp hq).1.one_le)
      have hpow_ge : (yM N + 1) ^ 3 ≤ (yM N + 1) ^ Slarge.card :=
        Nat.pow_le_pow_right (by omega) h3
      omega
    rw [hmid_eq]
    by_cases hge2 : 2 ≤ Ssmall.card
    · have hge2R : (2 : ℝ) ≤ (Ssmall.card : ℝ) := by exact_mod_cast hge2
      have h2 : (0 : ℝ) ≤ if p ∈ T3p then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if p ∈ largeTailSet K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · -- `Ssmall.card = 1` and `Slarge.card = 2`, so `p ∈ T3p`!
      have hS1 : Ssmall.card = 1 := by omega
      have hL2 : Slarge.card = 2 := by omega
      obtain ⟨p1, hp1⟩ := Finset.card_eq_one.mp hS1
      obtain ⟨a, b, hab, hLab⟩ := Finset.card_eq_two.mp hL2
      set p2 := min a b
      set p3 := max a b
      have hp1_mem : p1 ∈ Ssmall := hp1 ▸ Finset.mem_singleton_self p1
      have hp1P : p1.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp1_mem).1).1
      have hp1z : zM N ≤ p1 := hmRough p1 (Finset.mem_filter.mp hp1_mem).1
      have hp1y : p1 ≤ yM N := (Finset.mem_filter.mp hp1_mem).2
      have ha_mem : a ∈ Slarge := hLab ▸ Finset.mem_insert_self a {b}
      have hb_mem : b ∈ Slarge := hLab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hp2_mem : p2 ∈ Slarge := by
        dsimp [p2]; rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
      have hp3_mem : p3 ∈ Slarge := by
        dsimp [p3]; rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
      have hp2P : p2.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp2_mem).1).1
      have hp3P : p3.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp3_mem).1).1
      have hp2y : yM N < p2 := (Finset.mem_filter.mp hp2_mem).2
      have hp23 : p2 ≤ p3 := min_le_max
      have hm_eq : m = p1 * p2 * p3 := by
        have hdisj : Disjoint Ssmall Slarge := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : Ssmall ∪ Slarge = m.primeFactors := by
          ext q; simp only [Ssmall, Slarge, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hle : q ≤ yM N <;> [exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩]
        have hprod : m = (∏ q ∈ Ssmall, q) * (∏ q ∈ Slarge, q) := by
          rw [← Finset.prod_union hdisj, hunion, hm_prod]
        rw [hp1, Finset.prod_singleton, hLab, Finset.prod_pair hab] at hprod
        have hmul : a * b = p2 * p3 := by
          dsimp [p2, p3]
          rcases le_total a b with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h, mul_comm]
        rw [hmul] at hprod; linarith [mul_assoc p1 p2 p3]
      have hm_in_tripleRaw : m ∈ Taske724d7d203de1af512de02c5_tripleRaw (Mof N) := by
        unfold Taske724d7d203de1af512de02c5_tripleRaw
        exact Finset.mem_filter.mpr ⟨hmI, p1, p2, p3, hp1P, hp2P, hp3P, hp1z, hp1y, hp2y, hp23, hm_eq⟩
      have hm_U1 : U1 K0 N m := by
        intro q hq hbad
        rcases hbad with hmodN | ⟨hqsm', hmodr⟩
        · -- `m ≡ N (mod q) ↔ q ∣ N - m = p`, impossible since `q ≤ y0 < zM < N/3 ≤ p`
          have hqP := (Finset.mem_filter.mp hq).2.1
          have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
          have hqp : q ∣ p := by
            have := (Nat.modEq_iff_dvd' (show m ≤ N by omega)).mp hmodN
            rwa [show N - m = p by omega] at this
          have hpeq := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
          have := (Finset.mem_Icc.mp hpI).1
          omega
        · have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hqsm').1
          have hpmod := (forbRes_symm h12 (by omega) hq0 (by omega)).mpr hmodr
          exact hU1 q hq (Or.inr ⟨hqsm', hpmod⟩)
      have hp_T3 : p ∈ T3p := by
        refine Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hm_in_tripleRaw, ?_, hm_U1⟩⟩
        rwa [show N - m = p by omega]
      rw [ite_eq_left hp_T3, hS1]
      push_cast
      have h3 : (0 : ℝ) ≤ if p ∈ largeTailSet K0 N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if p ∈ sqBadSet N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum
  rw [← hsum_swap] at hsum
  have hT3_sum : (∑ p ∈ roughSet K0 N, if p ∈ T3p then (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (T3p.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlg_sum : (∑ p ∈ roughSet K0 N, if p ∈ largeTailSet K0 N then (1 : ℝ) else 0) ≤
      ((largeTailSet K0 N).card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hsq_sum : (∑ p ∈ roughSet K0 N, if p ∈ sqBadSet N then (1 : ℝ) else 0) ≤
      ((sqBadSet N).card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hgd_sum : (∑ p ∈ roughSet K0 N, if p ∈ goodSet N then (1 : ℝ) else 0) ≤
      ((goodSet N).card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hT3R : (T3p.card : ℝ) ≤ ((tripleSet K0 N).card : ℝ) := by exact_mod_cast hT3_le
  linarith

/-- Elementary upper bound on the squareful complement set `sqBadSet N`. -/
theorem sqBadSet_card_le {N : ℕ} (hN : 1000 ≤ N) :
    ((sqBadSet N).card : ℝ) ≤ 3 * (N : ℝ) ^ (7 / 8 : ℝ) := by
  classical
  have hM : 666 ≤ Mof N := by unfold Mof; omega
  have hz2 : 2 ≤ zM N := by
    unfold zM Taske724d7d203de1af512de02c5_z
    have h1 : ((1 : ℕ) : ℝ) < (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
      simpa using Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Mof N)) (by norm_num)
    have hgt : 1 < ⌈(Mof N : ℝ) ^ (1 / 8 : ℝ)⌉₊ := Nat.lt_ceil.mpr h1
    omega
  have hsub : sqBadSet N ⊆ (Finset.Icc (zM N) N).biUnion fun q =>
      (Finset.Icc (N / 3) (2 * N / 3)).filter fun p => q * q ∣ (N - p) := by
    intro p hp
    obtain ⟨hpI, q, hqz, hq2⟩ := Finset.mem_filter.mp hp
    have hqN : q ≤ N := by
      have hm_pos : 0 < N - p := by have := (Finset.mem_Icc.mp hpI).2; omega
      have hle := Nat.le_of_dvd hm_pos hq2
      have hsq : q ≤ q * q := Nat.le_mul_self q
      omega
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hqz, hqN⟩,
      Finset.mem_filter.mpr ⟨hpI, hq2⟩⟩
  have hcard1 : (sqBadSet N).card ≤ ∑ q ∈ Finset.Icc (zM N) N, N / (q * q) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : 0 < q * q := by
      have hq2 : 2 ≤ q := le_trans hz2 (Finset.mem_Icc.mp hq).1
      positivity
    -- Map `p ↦ (N - p) / (q * q)` injectively into `Icc 1 (N / (q * q))`
    have hinj : ((Finset.Icc (N / 3) (2 * N / 3)).filter fun p => q * q ∣ (N - p)).card ≤
        (Finset.Icc 1 (N / (q * q))).card := by
      refine Finset.card_le_card_of_injOn (fun p => (N - p) / (q * q)) ?_ ?_
      · intro p hp
        obtain ⟨hpI, hqd⟩ := Finset.mem_filter.mp hp
        have hm_pos : 0 < N - p := by have := (Finset.mem_Icc.mp hpI).2; omega
        obtain ⟨c, hc⟩ := hqd
        have hc1 : 1 ≤ c := by
          by_contra h0; push_neg at h0
          have : c = 0 := by omega
          rw [this] at hc; omega
        have hdiv : (N - p) / (q * q) = c := by rw [hc, Nat.mul_div_right c hq_pos]
        rw [Finset.mem_coe, Finset.mem_Icc]
        dsimp only
        exact ⟨by rw [hdiv]; exact hc1, Nat.div_le_div_right (Nat.sub_le N p)⟩
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        obtain ⟨hp1I, h1d⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2I, h2d⟩ := Finset.mem_filter.mp hp2
        have h1 : q * q * ((N - p1) / (q * q)) = N - p1 := Nat.mul_div_cancel' h1d
        have h2 : q * q * ((N - p2) / (q * q)) = N - p2 := Nat.mul_div_cancel' h2d
        have hsub_eq : N - p1 = N - p2 := by rw [← h1, ← h2, heq]
        have hN1 : p1 ≤ N := by have := (Finset.mem_Icc.mp hp1I).2; omega
        have hN2 : p2 ≤ N := by have := (Finset.mem_Icc.mp hp2I).2; omega
        omega
    simpa [Nat.card_Icc] using hinj
  have htel := Taske724d7d203de1af512de02c5_chen_weight_sum_aux_telescope (zM N) N hz2
  have hreal : ((sqBadSet N).card : ℝ) ≤ (N : ℝ) / ((zM N : ℝ) - 1) := by
    calc ((sqBadSet N).card : ℝ)
        ≤ ∑ q ∈ Finset.Icc (zM N) N, ((N / (q * q) : ℕ) : ℝ) := by exact_mod_cast hcard1
      _ ≤ ∑ q ∈ Finset.Icc (zM N) N, (N : ℝ) / ((q : ℝ) * (q : ℝ)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have h1 : ((N / (q * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((q * q : ℕ) : ℝ) := Nat.cast_div_le
          simpa [Nat.cast_mul] using h1
      _ = (N : ℝ) * ∑ q ∈ Finset.Icc (zM N) N, (1 : ℝ) / ((q : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (N : ℝ) * (1 / ((zM N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
      _ = (N : ℝ) / ((zM N : ℝ) - 1) := by ring
  -- `(zM N : ℝ) - 1 ≥ (1/3) * N^(1/8)` for `N ≥ 1000`
  have hz_low : (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) - 1 := by
    have hMge : (N : ℝ) / 2 ≤ (Mof N : ℝ) := by
      unfold Mof
      have : N ≤ 2 * (2 * N / 3) := by omega
      have hR : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpow : ((N : ℝ) / 2) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := by
      unfold zM Taske724d7d203de1af512de02c5_z
      exact (Real.rpow_le_rpow (by positivity) hMge (by norm_num)).trans (Nat.le_ceil _)
    have hsplit : ((N : ℝ) / 2) ^ (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [show (N : ℝ) / 2 = (1 / 2 : ℝ) * (N : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have h2_8 : (9 / 10 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := by
      have h : (9 / 10 : ℝ) ^ (8 : ℕ) ≤ 1 / 2 := by norm_num
      have h' := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h'
    have hN18 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h : (2 : ℝ) ^ (8 : ℕ) ≤ (1000 : ℝ) := by norm_num
      have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h' := Real.rpow_le_rpow (by positivity) (h.trans h1000) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h'
    nlinarith
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by positivity
  calc ((sqBadSet N).card : ℝ)
      ≤ (N : ℝ) / ((zM N : ℝ) - 1) := hreal
    _ ≤ (N : ℝ) / ((1 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hz_low
    _ = 3 * (N : ℝ) ^ (7 / 8 : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hN_split : (N : ℝ) = (N : ℝ) ^ (7 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        rw [div_eq_iff hpos.ne']
        calc (N : ℝ) = (N : ℝ) ^ (7 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := hN_split
          _ = 3 * (N : ℝ) ^ (7 / 8 : ℝ) * ((1 / 3 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring

/-! ### Section 3: CRT Residue Sets and Brun Pure Sieve (Bonferroni) on `P₁` -/

/-- Combined small-prime divisibility/congruence predicate for a divisor `d1 ∣ P1Prod`. -/
def badDiv (K0 : ℝ) (N d1 x : ℕ) : Prop :=
  ∀ q ∈ d1.primeFactors, badSmall K0 N q x

/-- Residue classes modulo `d1` satisfying `badDiv K0 N d1 a`. -/
noncomputable def resSet (K0 : ℝ) (N d1 : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range d1).filter fun a => badDiv K0 N d1 a

/-- Local forbidden class count `c₁(q) ∈ {1, 2}` for `q ∈ P₁`. -/
noncomputable def localCount (K0 : ℝ) (N q : ℕ) : ℕ :=
  if q ∈ Qsm K0 N then 2 else 1

lemma badSmall_mod_iff {K0 : ℝ} {N q x : ℕ} :
    badSmall K0 N q (HMod.hMod x q) ↔ badSmall K0 N q x := by
  unfold badSmall
  rw [Nat.mod_mod]

lemma badDiv_mod_iff {K0 : ℝ} {N d1 x : ℕ} :
    badDiv K0 N d1 (HMod.hMod x d1) ↔ badDiv K0 N d1 x := by
  constructor
  · intro h q hq
    have hqd : q ∣ d1 := (Nat.mem_primeFactors.mp hq).2.1
    have hmod : HMod.hMod (HMod.hMod x d1) q = HMod.hMod x q := Nat.mod_mod_of_dvd x hqd
    have h1 := h q hq
    unfold badSmall at h1 ⊢
    rwa [hmod] at h1
  · intro h q hq
    have hqd : q ∣ d1 := (Nat.mem_primeFactors.mp hq).2.1
    have hmod : HMod.hMod (HMod.hMod x d1) q = HMod.hMod x q := Nat.mod_mod_of_dvd x hqd
    have h1 := h q hq
    unfold badSmall at h1 ⊢
    rwa [hmod]

lemma badDiv_iff_mem_resSet {K0 : ℝ} {N d1 x : ℕ} (hd1 : 0 < d1) :
    badDiv K0 N d1 x ↔ HMod.hMod x d1 ∈ resSet K0 N d1 := by
  classical
  unfold resSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨Nat.mod_lt x hd1, badDiv_mod_iff.mpr h⟩,
    fun h => badDiv_mod_iff.mp h.2⟩

lemma resSet_coprime {K0 : ℝ} {N d1 a : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hd1 : d1 ∣ P1Prod K0 N) (ha : a ∈ resSet K0 N d1) :
    a < d1 ∧ Nat.Coprime a d1 := by
  classical
  obtain ⟨ha_lt, hbad⟩ := Finset.mem_filter.mp ha
  refine ⟨Finset.mem_range.mp ha_lt, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hqP, hqg⟩ := Nat.exists_prime_and_dvd hne
  have hqd1 : q ∣ d1 := hqg.trans (Nat.gcd_dvd_right _ _)
  have hqa : q ∣ a := hqg.trans (Nat.gcd_dvd_left _ _)
  have hd1_pos : d1 ≠ 0 := fun h0 => (P1Prod_squarefree K0 N).ne_zero (by rw [h0] at hd1; exact zero_dvd_iff.mp hd1)
  have hq_mem : q ∈ d1.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqd1, hd1_pos⟩
  have hqP1 : q ∈ P1 K0 N := by
    rw [← P1Prod_primeFactors]
    exact Nat.mem_primeFactors.mpr ⟨hqP, hqd1.trans hd1, (P1Prod_squarefree K0 N).ne_zero⟩
  have hmod0 : HMod.hMod a q = 0 := Nat.dvd_iff_mod_eq_zero.mp hqa
  rcases hbad q hq_mem with hNmod | ⟨hqsm, hrmod⟩
  · have hqN : q ∣ N := Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hNmod, hmod0])
    exact (Finset.mem_filter.mp hqP1).2.2 hqN
  · have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hqsm).1
    obtain ⟨hflt, hfcop, _⟩ := forbRes_props h12 hN hq0
    have hf0 : forbRes N q = 0 := by
      have : HMod.hMod (forbRes N q) q = forbRes N q := Nat.mod_eq_of_lt hflt
      omega
    rw [hf0] at hfcop
    have hq1 : q = 1 := by simpa [Nat.coprime_zero_left] using hfcop
    have := hqP.two_le
    omega

/-- Exact cardinality of `resSet K0 N d1` via CRT multiplicativity. -/
theorem resSet_card {K0 : ℝ} {N d1 : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hd1 : d1 ∣ P1Prod K0 N) :
    (resSet K0 N d1).card = ∏ q ∈ d1.primeFactors, localCount K0 N q := by
  classical
  have hsf : Squarefree d1 := (P1Prod_squarefree K0 N).squarefree_of_dvd hd1
  have hsub : d1.primeFactors ⊆ P1 K0 N := by
    rw [← P1Prod_primeFactors]
    exact Nat.primeFactors_mono hd1 (P1Prod_squarefree K0 N).ne_zero
  -- Prove by induction on `S ⊆ P1 K0 N` for `d = ∏ q ∈ S, q`
  have hgen : ∀ S : Finset ℕ, S ⊆ P1 K0 N →
      (resSet K0 N (∏ q ∈ S, q)).card = ∏ q ∈ S, localCount K0 N q := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      have h1 : resSet K0 N 1 = {0} := by
        unfold resSet
        ext a
        simp [badDiv]
      rw [h1, Finset.card_singleton]
    | @insert q S hqS ih =>
      intro hS
      have hqP1 : q ∈ P1 K0 N := hS (Finset.mem_insert_self q S)
      have hSsub : S ⊆ P1 K0 N := fun r hr => hS (Finset.mem_insert_of_mem hr)
      have hqP : q.Prime := (Finset.mem_filter.mp hqP1).2.1
      set m := ∏ r ∈ S, r
      have hm_pos : 0 < m := Finset.prod_pos fun r hr => (Finset.mem_filter.mp (hSsub hr)).2.1.pos
      have hm_pf : m.primeFactors = S :=
        primeFactors_prod_of_primes S (fun r hr => (Finset.mem_filter.mp (hSsub hr)).2.1)
      have hcop : Nat.Coprime q m := by
        dsimp [m]
        rw [Nat.coprime_prod_right_iff]
        intro r hr
        have hrP : r.Prime := (Finset.mem_filter.mp (hSsub hr)).2.1
        have hne : q ≠ r := fun e => hqS (e ▸ hr)
        exact (Nat.coprime_primes hqP hrP).mpr hne
      rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
      -- Bijection between `resSet (q * m)` and `resSet q ×ˢ resSet m` via `a ↦ (a mod q, a mod m)`
      have hqm_pf : (q * m).primeFactors = insert q S := by
        rw [Nat.primeFactors_mul hqP.ne_zero hm_pos.ne', hqP.primeFactors, hm_pf]
        ext r; simp
      have hbij : (resSet K0 N (q * m)).card = (resSet K0 N q).card * (resSet K0 N m).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun a _ => (HMod.hMod a q, HMod.hMod a m)) ?_ ?_ ?_
        · intro a ha
          obtain ⟨_, hbad⟩ := Finset.mem_filter.mp ha
          rw [Finset.mem_product]
          constructor
          · rw [← badDiv_iff_mem_resSet hqP.pos]
            intro r hr
            rw [hqP.primeFactors, Finset.mem_singleton] at hr
            rw [hr]
            exact hbad q (hqm_pf ▸ Finset.mem_insert_self q S)
          · rw [← badDiv_iff_mem_resSet hm_pos]
            intro r hr
            rw [hm_pf] at hr
            exact hbad r (hqm_pf ▸ Finset.mem_insert_of_mem hr)
        · intro a1 ha1 a2 ha2 heq
          have ha1_lt : a1 < q * m := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
          have ha2_lt : a2 < q * m := Finset.mem_range.mp (Finset.mem_filter.mp ha2).1
          have h1 : a1 ≡ a2 [MOD q] := congrArg Prod.fst heq
          have h2 : a1 ≡ a2 [MOD m] := congrArg Prod.snd heq
          have hqm : a1 ≡ a2 [MOD q * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
          change HMod.hMod a1 (q * m) = HMod.hMod a2 (q * m) at hqm
          rwa [Nat.mod_eq_of_lt ha1_lt, Nat.mod_eq_of_lt ha2_lt] at hqm
        · intro ⟨b1, b2⟩ hb
          rw [Finset.mem_product] at hb
          obtain ⟨hb1_lt, hb1_bad⟩ := Finset.mem_filter.mp hb.1
          obtain ⟨hb2_lt, hb2_bad⟩ := Finset.mem_filter.mp hb.2
          have hb1_r : b1 < q := Finset.mem_range.mp hb1_lt
          have hb2_r : b2 < m := Finset.mem_range.mp hb2_lt
          let x := (Nat.chineseRemainder hcop b1 b2).1
          let a := HMod.hMod x (q * m)
          have hax1 : HMod.hMod a q = b1 := by
            have h1 : HMod.hMod x q = HMod.hMod b1 q := (Nat.chineseRemainder hcop b1 b2).2.1
            dsimp [a]
            rw [Nat.mod_mod_of_dvd x (dvd_mul_right q m), h1, Nat.mod_eq_of_lt hb1_r]
          have hax2 : HMod.hMod a m = b2 := by
            have h2 : HMod.hMod x m = HMod.hMod b2 m := (Nat.chineseRemainder hcop b1 b2).2.2
            dsimp [a]
            rw [Nat.mod_mod_of_dvd x (dvd_mul_left m q), h2, Nat.mod_eq_of_lt hb2_r]
          refine ⟨a, ?_, Prod.ext hax1 hax2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x (mul_pos hqP.pos hm_pos)), ?_⟩
          intro r hr
          rw [hqm_pf, Finset.mem_insert] at hr
          rcases hr with rfl | hrS
          · have hb1_q : badSmall K0 N r b1 := hb1_bad r (by rw [hqP.primeFactors]; simp)
            rw [← badSmall_mod_iff, hax1]
            exact hb1_q
          · have hb2_r' : badSmall K0 N r b2 := hb2_bad r (hm_pf ▸ hrS)
            have hrm : r ∣ m := (Nat.mem_primeFactors.mp (hm_pf ▸ hrS)).2.1
            have hmod : HMod.hMod a r = HMod.hMod b2 r := by
              rw [← hax2, Nat.mod_mod_of_dvd a hrm]
            unfold badSmall at hb2_r' ⊢
            rwa [hmod]
      -- Base step: `(resSet K0 N q).card = localCount K0 N q`
      have hbase : (resSet K0 N q).card = localCount K0 N q := by
        unfold resSet localCount
        have hpfq : q.primeFactors = {q} := hqP.primeFactors
        have hfilt : (Finset.range q).filter (fun a => badDiv K0 N q a) =
            if q ∈ Qsm K0 N then {HMod.hMod N q, forbRes N q} else {HMod.hMod N q} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, badDiv, hpfq, Finset.mem_singleton,
            forall_eq, badSmall]
          split_ifs with hqsm
          · have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hqsm).1
            obtain ⟨hflt, _, _⟩ := forbRes_props h12 hN hq0
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨ha, h1 | ⟨_, h2⟩⟩
              · left; rwa [Nat.mod_eq_of_lt ha] at h1
              · right; rwa [Nat.mod_eq_of_lt ha] at h2
            · rintro (rfl | rfl)
              · exact ⟨Nat.mod_lt N hqP.pos, Or.inl (Nat.mod_mod N q)⟩
              · exact ⟨hflt, Or.inr ⟨hqsm, Nat.mod_eq_of_lt hflt⟩⟩
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨ha, h1 | ⟨hbad, _⟩⟩
              · rwa [Nat.mod_eq_of_lt ha] at h1
              · exact False.elim (hqsm hbad)
            · rintro rfl
              exact ⟨Nat.mod_lt N hqP.pos, Or.inl (Nat.mod_mod N q)⟩
        rw [hfilt]
        split_ifs with hqsm
        · have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hqsm).1
          obtain ⟨hflt, _, hne⟩ := forbRes_props h12 hN hq0
          have hne' : HMod.hMod N q ≠ forbRes N q := by
            intro heq
            exact hne (by rw [Nat.mod_eq_of_lt hflt, heq])
          exact Finset.card_pair hne'
        · exact Finset.card_singleton _
      rw [hbij, hbase, ih hSsub]
  have hprod : ∏ q ∈ d1.primeFactors, q = d1 := Nat.prod_primeFactors_of_squarefree hsf
  simpa only [hprod] using hgen d1.primeFactors hsub

/-- Truncation parameter `t(N) = ⌊10 log(log N)⌋₊` for Brun's pure sieve on `P₁`. -/
noncomputable def truncT (N : ℕ) : ℕ := ⌊10 * Real.log (Real.log (N : ℝ))⌋₊

/-- Brun pure sieve weight of depth `r` on divisors of `P₁Prod`. -/
noncomputable def brunW (K0 : ℝ) (N r d1 : ℕ) : ℝ :=
  if d1 ∣ P1Prod K0 N ∧ d1.primeFactors.card ≤ r then
    (-1 : ℝ) ^ d1.primeFactors.card
  else 0

/-- Brun pure sieve indicator sum `∑_{d1 ∣ P1Prod} brunW K0 N r d1 * 1_{badDiv d1 x}`. -/
noncomputable def brunInd (K0 : ℝ) (N r x : ℕ) : ℝ :=
  ∑ d1 ∈ (P1Prod K0 N).divisors,
    brunW K0 N r d1 * (if badDiv K0 N d1 x then 1 else 0)

/-- Elementary alternating binomial sum identity. -/
lemma alt_binom_sum (M r : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (Nat.choose M k : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (M - 1) r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : Nat.choose M (r + 1) = Nat.choose (M - 1) r + Nat.choose (M - 1) (r + 1) := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.choose_succ_succ]
    rw [hpas]
    push_cast
    ring

/-- Fundamental pointwise Brun pure sieve (Bonferroni) bounds. -/
theorem brunInd_bounds (K0 : ℝ) (N t x : ℕ) :
    brunInd K0 N (2 * t + 1) x ≤ (if U1 K0 N x then (1 : ℝ) else 0) ∧
      (if U1 K0 N x then (1 : ℝ) else 0) ≤ brunInd K0 N (2 * t) x := by
  classical
  let S := (P1 K0 N).filter (fun q => badSmall K0 N q x)
  have hrewrite : ∀ r : ℕ,
      brunInd K0 N r x =
        ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (Nat.choose S.card k : ℝ) := by
    intro r
    unfold brunInd brunW
    -- Every `d1 ∣ P1Prod K0 N` corresponds bijectively to `T = d1.primeFactors ⊆ P1 K0 N`
    have hbij : (∑ d1 ∈ (P1Prod K0 N).divisors,
        (if d1 ∣ P1Prod K0 N ∧ d1.primeFactors.card ≤ r then (-1 : ℝ) ^ d1.primeFactors.card else 0) *
          (if badDiv K0 N d1 x then 1 else 0)) =
        ∑ T ∈ (P1 K0 N).powerset,
          if T.card ≤ r ∧ T ⊆ S then (-1 : ℝ) ^ T.card else 0 := by
      refine Finset.sum_bij (fun d1 _ => d1.primeFactors) ?_ ?_ ?_ ?_
      · intro d1 hd1
        rw [Finset.mem_powerset, ← P1Prod_primeFactors]
        exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd1) (P1Prod_squarefree K0 N).ne_zero
      · intro d1 hd1 d2 hd2 heq
        have hsf1 := (P1Prod_squarefree K0 N).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1)
        have hsf2 := (P1Prod_squarefree K0 N).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2)
        rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
      · intro T hT
        have hTsub : T ⊆ P1 K0 N := Finset.mem_powerset.mp hT
        let d := ∏ q ∈ T, q
        have hd_dvd : d ∣ P1Prod K0 N := Finset.prod_dvd_prod_of_subset T (P1 K0 N) id hTsub
        have hd_pf : d.primeFactors = T :=
          primeFactors_prod_of_primes T (fun q hq => (Finset.mem_filter.mp (hTsub hq)).2.1)
        exact ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, (P1Prod_squarefree K0 N).ne_zero⟩, hd_pf⟩
      · intro d1 hd1
        have hd1_dvd : d1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors hd1
        have hsub : d1.primeFactors ⊆ P1 K0 N := by
          rw [← P1Prod_primeFactors]
          exact Nat.primeFactors_mono hd1_dvd (P1Prod_squarefree K0 N).ne_zero
        have hbad_iff : badDiv K0 N d1 x ↔ d1.primeFactors ⊆ S := by
          constructor
          · intro h q hq
            exact Finset.mem_filter.mpr ⟨hsub hq, h q hq⟩
          · intro h q hq
            exact (Finset.mem_filter.mp (h hq)).2
        by_cases h1 : d1.primeFactors.card ≤ r
        · by_cases h2 : badDiv K0 N d1 x
          · rw [ite_eq_left ⟨hd1_dvd, h1⟩, ite_eq_left h2, ite_eq_left ⟨h1, hbad_iff.mp h2⟩, mul_one]
          · rw [ite_eq_left ⟨hd1_dvd, h1⟩, ite_eq_right h2,
              ite_eq_right (fun hc => h2 (hbad_iff.mpr hc.2)), mul_zero]
        · rw [ite_eq_right (fun hc => h1 hc.2), zero_mul, ite_eq_right (fun hc => h1 hc.1)]
    rw [hbij]
    have hSsub : S ⊆ P1 K0 N := Finset.filter_subset _ _
    have hpow : (∑ T ∈ (P1 K0 N).powerset, if T.card ≤ r ∧ T ⊆ S then (-1 : ℝ) ^ T.card else 0) =
        ∑ T ∈ S.powerset, if T.card ≤ r then (-1 : ℝ) ^ T.card else 0 := by
      rw [← Finset.sum_subset (Finset.powerset_mono.mpr hSsub)]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hTS : T ⊆ S := Finset.mem_powerset.mp hT
        by_cases hle : T.card ≤ r
        · rw [ite_eq_left ⟨hle, hTS⟩, ite_eq_left hle]
        · rw [ite_eq_right (fun hc => hle hc.1), ite_eq_right hle]
      · intro T _ hnot
        have hnotS : ¬ T ⊆ S := fun h => hnot (Finset.mem_powerset.mpr h)
        exact ite_eq_right (fun hc => hnotS hc.2)
    rw [hpow]
    -- Group `T ∈ S.powerset` with `T.card ≤ r` by `k = T.card`
    have hgrp : (∑ T ∈ S.powerset, if T.card ≤ r then (-1 : ℝ) ^ T.card else 0) =
        ∑ k ∈ Finset.range (r + 1), ∑ T ∈ S.powersetCard k, (-1 : ℝ) ^ k := by
      rw [← Finset.sum_filter]
      have hcard_eq : S.powerset.filter (fun T => T.card ≤ r) =
          (Finset.range (r + 1)).biUnion (fun k => S.powersetCard k) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hTS, hle⟩; exact ⟨T.card, by omega, hTS, rfl⟩
        · rintro ⟨k, hk, hTS, rfl⟩; exact ⟨hTS, by omega⟩
      rw [hcard_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_powersetCard.mp hT).2]
      · intro k1 _ k2 _ hne
        exact Finset.disjoint_left.mpr fun T h1 h2 =>
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hgrp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  have hU1_iff : U1 K0 N x ↔ S.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rfl
  rw [hrewrite (2 * t + 1), hrewrite (2 * t)]
  by_cases h0 : S.card = 0
  · rw [ite_eq_left (hU1_iff.mpr h0), h0]
    have hsum0 : ∀ r : ℕ,
        ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (Nat.choose 0 k : ℝ) = 1 := by
      intro r
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos r)))
    rw [hsum0 (2 * t + 1), hsum0 (2 * t)]
    exact ⟨le_rfl, le_rfl⟩
  · have hM1 : 1 ≤ S.card := Nat.pos_of_ne_zero h0
    rw [ite_eq_right (fun h => h0 (hU1_iff.mp h)),
      alt_binom_sum S.card (2 * t + 1) hM1,
      alt_binom_sum S.card (2 * t) hM1]
    have hodd : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (2 * t) = 1 := by
      rw [pow_mul]; norm_num
    rw [hodd, heven]
    constructor
    · have hnn : (0 : ℝ) ≤ (Nat.choose (S.card - 1) (2 * t + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    · positivity

/-- 4-line pointwise product sieve inequalities for combining `U₁` and `U₂`. -/
theorem product_sieve_lower {a1 b1 a2 b2 u1 u2 : ℝ}
    (hu1 : u1 = 0 ∨ u1 = 1) (hu2 : u2 = 0 ∨ u2 = 1)
    (ha1 : a1 ≤ u1) (hb1 : u1 ≤ b1) (ha2 : a2 ≤ u2) (hb2 : u2 ≤ b2) :
    b1 * a2 - (b1 - a1) * b2 ≤ u1 * u2 := by
  have hb1_nn : 0 ≤ b1 := by rcases hu1 with rfl | rfl <;> linarith
  have hb2_nn : 0 ≤ b2 := by rcases hu2 with rfl | rfl <;> linarith
  rcases hu1 with rfl | rfl
  · nlinarith
  · nlinarith

theorem product_sieve_upper {b1 b2 u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hb1 : u1 ≤ b1) (hb2 : u2 ≤ b2) :
    u1 * u2 ≤ b1 * b2 :=
  mul_le_mul hb1 hb2 hu2 (hu1.trans hb1)

/-! ### Section 4: Local Density `V₁`, Brun Main-Term Accuracy, and Support Bounds -/

/-- Local density `ω₁(d1) = |resSet d1| / φ(d1)`. -/
noncomputable def omega1 (K0 : ℝ) (N d1 : ℕ) : ℝ :=
  ((resSet K0 N d1).card : ℝ) / (d1.totient : ℝ)

/-- Small-prime Euler product `V₁(K₀, N) = ∏_{q ∈ P₁} (1 - c₁(q) / (q - 1))`. -/
noncomputable def V1 (K0 : ℝ) (N : ℕ) : ℝ :=
  ∏ q ∈ P1 K0 N, (1 - (localCount K0 N q : ℝ) / ((q : ℝ) - 1))

/-- Standard Euler product over `P₁(K₀, N)` with 1 forbidden residue class per prime. -/
noncomputable def V1Std (K0 : ℝ) (N : ℕ) : ℝ :=
  ∏ q ∈ P1 K0 N, (1 - 1 / ((q : ℝ) - 1))

/-- Standard Euler product over all odd primes `< y` not dividing `N`. -/
noncomputable def VallNotN (N y : ℕ) : ℝ :=
  ∏ q ∈ (Finset.Icc 3 (y - 1)).filter (fun q => q.Prime ∧ ¬ q ∣ N), (1 - 1 / ((q : ℝ) - 1))

/-- Medium-prime Euler product `V₂(K₀, N, u) = ∏_{q ∈ P₂(u)} (1 - 1/(q - 1))`. -/
noncomputable def V2 (K0 : ℝ) (N u : ℕ) : ℝ :=
  ∏ q ∈ P2 K0 N u, (1 - 1 / ((q : ℝ) - 1))

/-- Clean decomposition `V1Std * V2 = VallNotN` once `2 ≤ y0 < u`. -/
lemma V1Std_mul_V2_eq_VallNotN {K0 : ℝ} {N u : ℕ} (hy2 : 2 ≤ y0 K0 N) (hyu : y0 K0 N < u) :
    V1Std K0 N * V2 K0 N u = VallNotN N u := by
  unfold V1Std V2 VallNotN
  rw [← Finset.prod_union (P1_P2_disjoint K0 N u)]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro (⟨⟨h3, hle⟩, hP, hN⟩ | ⟨⟨hgt, hlt⟩, hP, hN⟩)
    · exact ⟨⟨h3, by omega⟩, hP, hN⟩
    · exact ⟨⟨by omega, by omega⟩, hP, hN⟩
  · rintro ⟨⟨h3, hle⟩, hP, hN⟩
    by_cases hqy : q ≤ y0 K0 N
    · exact Or.inl ⟨⟨h3, hqy⟩, hP, hN⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hP, hN⟩

lemma omega1_eq_prod {K0 : ℝ} {N d1 : ℕ} (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hd1 : d1 ∣ P1Prod K0 N) :
    omega1 K0 N d1 = ∏ q ∈ d1.primeFactors, (localCount K0 N q : ℝ) / ((q : ℝ) - 1) := by
  unfold omega1
  rw [resSet_card h12 hN hd1]
  have hsf : Squarefree d1 := (P1Prod_squarefree K0 N).squarefree_of_dvd hd1
  have htot : (d1.totient : ℝ) = ∏ q ∈ d1.primeFactors, ((q : ℝ) - 1) := by
    have hnat : d1.totient = ∏ q ∈ d1.primeFactors, (q - 1) := by
      have hprod : d1 = ∏ q ∈ d1.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsf).symm
      conv_lhs => rw [hprod]
      have hgen : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
          (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
        intro S
        induction S using Finset.induction with
        | empty => intro _; simp
        | @insert q S hqS ih =>
          intro hP
          have hqP : q.Prime := hP q (Finset.mem_insert_self q S)
          have hSP : ∀ r ∈ S, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
          have hcop : Nat.Coprime q (∏ r ∈ S, r) := by
            rw [Nat.coprime_prod_right_iff]
            intro r hr
            exact (Nat.coprime_primes hqP (hSP r hr)).mpr (fun e => hqS (e ▸ hr))
          rw [Finset.prod_insert hqS, Finset.prod_insert hqS, Nat.totient_mul hcop,
            Nat.totient_prime hqP, ih hSP]
      exact hgen d1.primeFactors (fun q hq => (Nat.mem_primeFactors.mp hq).1)
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Nat.mem_primeFactors.mp hq).1.one_le
    rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [htot, Nat.cast_prod, Finset.prod_div_distrib]

/-- Telescoping lower bound `∏_{n=3}^{M} (1 - 1 / n^2) ≥ 2 / 3`. -/
lemma prod_one_sub_inv_sq_ge (M : ℕ) :
    (2 / 3 : ℝ) ≤ ∏ n ∈ Finset.Icc 3 M, (1 - 1 / ((n : ℝ) ^ 2)) := by
  by_cases hM : M < 3
  · have : Finset.Icc 3 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.prod_empty]; norm_num
  have hge : 3 ≤ M := by omega
  have htel : ∀ k : ℕ, ∏ n ∈ Finset.Icc 3 (k + 3), (1 - 1 / ((n : ℝ) ^ 2)) =
      (2 / 3 : ℝ) * (((k + 3 : ℕ) : ℝ) + 1) / ((k + 3 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, Finset.Icc_self, Finset.prod_singleton]
      norm_num
    | succ k ih =>
      have hIcc : Finset.Icc 3 (k + 1 + 3) = insert (k + 4) (Finset.Icc 3 (k + 3)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih]
      have h1 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((k + 4 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((k + 1 + 3 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      try rw [hcast2]
      field_simp [h1, h2]
      ring
  have hM' : M = (M - 3) + 3 := by omega
  rw [hM', htel (M - 3)]
  have hpos : (0 : ℝ) < (((M - 3 + 3 : ℕ) : ℝ)) := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Exact lower bound comparing `V₁(K₀, N)` to `V₁Std(K₀, N)` with a `1 / log(log N)` loss. -/
theorem V1_lower_relative :
    ∃ c1 : ℝ, 0 < c1 ∧ ∀ K0 : ℝ, 100 ≤ K0 →
      ∀ᶠ N : ℕ in atTop, 12 ∣ N →
        (c1 / Real.log (Real.log (N : ℝ))) * V1Std K0 N ≤ V1 K0 N ∧
          (c1 / Real.log (Real.log (N : ℝ))) ≤ V1Std K0 N := by
  obtain ⟨cV, hcV, hVlow⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  refine ⟨cV / 6, by positivity, ?_⟩
  intro K0 hK0
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop 1000,
    hlog.eventually_ge_atTop (max 10 (2 * K0)),
    hloglog.eventually_ge_atTop (max 2 (2 * Real.log (2 * K0)))] with N hN hlogN hllN h12
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlogN)
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hllN)
  have hy0_ge5 : 5 ≤ y0 K0 N := by
    unfold y0
    have h5 : (5 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith [le_max_left (10 : ℝ) (2 * K0)]
    have h5' : (5 : ℝ) ≤ ((⌈K0 * Real.log (N : ℝ)⌉₊ : ℕ) : ℝ) := h5.trans (Nat.le_ceil _)
    exact_mod_cast h5'
  have hy0_le : ((y0 K0 N + 1 : ℕ) : ℝ) ≤ 2 * K0 * Real.log (N : ℝ) := by
    unfold y0
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ K0 * Real.log (N : ℝ) by positivity)
    have h1 : (2 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith [le_max_left (10 : ℝ) (2 * K0)]
    push_cast; linarith
  have hlogy0 : Real.log ((y0 K0 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    calc Real.log ((y0 K0 N + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * K0 * Real.log (N : ℝ)) := Real.log_le_log (by positivity) hy0_le
      _ = Real.log (2 * K0) + Real.log (Real.log (N : ℝ)) :=
          Real.log_mul (by positivity) hlogN_pos.ne'
      _ ≤ 2 * Real.log (Real.log (N : ℝ)) := by
          linarith [le_max_right (2 : ℝ) (2 * Real.log (2 * K0))]
  have hV_std_ge : Taske724d7d203de1af512de02c5_V (y0 K0 N + 1) ≤ V1Std K0 N := by
    unfold Taske724d7d203de1af512de02c5_V V1Std
    have hsub : P1 K0 N ⊆ (Finset.Icc 3 (y0 K0 N + 1 - 1)).filter Nat.Prime := by
      intro q hq
      obtain ⟨hI, hP, _⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨by simpa using hI, hP⟩
    exact prod_subset_ge_of_mem_Icc01 hsub
      (fun q hq => by
        have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have : 0 < (q : ℝ) - 1 := by linarith
        exact sub_nonneg.mpr ((div_le_one this).mpr (by linarith)))
      (fun q hq => by
        have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have : 0 < (q : ℝ) - 1 := by linarith
        exact sub_le_self 1 (by positivity))
  have hV_low : cV / (2 * Real.log (Real.log (N : ℝ))) ≤
      Taske724d7d203de1af512de02c5_V (y0 K0 N + 1) := by
    have h1 := hVlow (y0 K0 N + 1) (by omega)
    have hlogpos : 0 < Real.log ((y0 K0 N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < y0 K0 N + 1))
    exact (div_le_div_of_nonneg_left hcV.le hlogpos hlogy0).trans h1
  have hV1Std_ge : cV / 6 / Real.log (Real.log (N : ℝ)) ≤ V1Std K0 N := by
    have h0 : cV / 6 / Real.log (Real.log (N : ℝ)) ≤ cV / (2 * Real.log (Real.log (N : ℝ))) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hcV.le (by positivity) (by linarith)
    exact h0.trans (hV_low.trans hV_std_ge)
  -- Express `V1 K0 N = V1Std K0 N * ∏_{q ∈ Qsm} ((q - 3) / (q - 2))`
  have hQsm_sub : Qsm K0 N ⊆ P1 K0 N := Qsm_subset_P1 h12 (by omega)
  have hV1_factor : V1 K0 N = V1Std K0 N *
      ∏ q ∈ Qsm K0 N, ((1 - 1 / ((q : ℝ) - 1)) * (1 - 1 / (((q : ℝ) - 2) ^ 2))) := by
    unfold V1 V1Std
    rw [← Finset.prod_sdiff hQsm_sub, ← Finset.prod_sdiff hQsm_sub]
    have hrest : (∏ q ∈ P1 K0 N \ Qsm K0 N, (1 - (localCount K0 N q : ℝ) / ((q : ℝ) - 1))) =
        ∏ q ∈ P1 K0 N \ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hnot : q ∉ Qsm K0 N := (Finset.mem_sdiff.mp hq).2
      unfold localCount; rw [ite_eq_right hnot]; simp
    rw [hrest]
    have hmul : (∏ q ∈ Qsm K0 N, (1 - (localCount K0 N q : ℝ) / ((q : ℝ) - 1))) =
        (∏ q ∈ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1))) *
          ∏ q ∈ Qsm K0 N, ((1 - 1 / ((q : ℝ) - 1)) * (1 - 1 / (((q : ℝ) - 2) ^ 2))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq0 : q ∈ Q0 N := (Finset.mem_filter.mp hq).1
      have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Q0_props h12 (by omega) hq0).2.1
      unfold localCount; rw [ite_eq_left hq]; push_cast
      have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    rw [hmul]; ring
  have hQsm_prod1 : Taske724d7d203de1af512de02c5_V (y0 K0 N + 1) ≤
      ∏ q ∈ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1)) := by
    unfold Taske724d7d203de1af512de02c5_V
    have hsub : Qsm K0 N ⊆ (Finset.Icc 3 (y0 K0 N + 1 - 1)).filter Nat.Prime := by
      intro q hq
      have hqP1 := hQsm_sub hq
      obtain ⟨hI, hP, _⟩ := Finset.mem_filter.mp hqP1
      exact Finset.mem_filter.mpr ⟨by simpa using hI, hP⟩
    exact prod_subset_ge_of_mem_Icc01 hsub
      (fun q hq => by
        have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have : 0 < (q : ℝ) - 1 := by linarith
        exact sub_nonneg.mpr ((div_le_one this).mpr (by linarith)))
      (fun q hq => by
        have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have : 0 < (q : ℝ) - 1 := by linarith
        exact sub_le_self 1 (by positivity))
  have hQsm_prod2 : (2 / 3 : ℝ) ≤ ∏ q ∈ Qsm K0 N, (1 - 1 / (((q : ℝ) - 2) ^ 2)) := by
    have hinj : (∏ q ∈ Qsm K0 N, (1 - 1 / (((q : ℝ) - 2) ^ 2))) =
        ∏ n ∈ (Qsm K0 N).image (fun q : ℕ => q - 2), (1 - 1 / ((n : ℝ) ^ 2)) := by
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hq5 := (Q0_props h12 (by omega) (Finset.mem_filter.mp hq).1).2.1
        rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
      · intro q1 hq1 q2 hq2 heq
        dsimp only at heq
        have h1 := (Q0_props h12 (by omega) (Finset.mem_filter.mp hq1).1).2.1
        have h2 := (Q0_props h12 (by omega) (Finset.mem_filter.mp hq2).1).2.1
        omega
    rw [hinj]
    have hsub : (Qsm K0 N).image (fun q => q - 2) ⊆ Finset.Icc 3 (y0 K0 N) := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      have hq5 := (Q0_props h12 (by omega) (Finset.mem_filter.mp hq).1).2.1
      have hqle := (Finset.mem_filter.mp hq).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (prod_one_sub_inv_sq_ge (y0 K0 N)).trans
      (prod_subset_ge_of_mem_Icc01 hsub
        (fun n hn => by
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr this))
        (fun n hn => by
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          exact sub_le_self 1 (by positivity)))
  have hV1Std_nn : 0 ≤ V1Std K0 N := by
    unfold V1Std
    refine Finset.prod_nonneg fun q hq => ?_
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have : 0 < (q : ℝ) - 1 := by linarith
    exact sub_nonneg.mpr ((div_le_one this).mpr (by linarith))
  refine ⟨?_, hV1Std_ge⟩
  rw [hV1_factor, Finset.prod_mul_distrib]
  have hprod_ge : cV / 6 / Real.log (Real.log (N : ℝ)) ≤
      (∏ q ∈ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1))) *
        (∏ q ∈ Qsm K0 N, (1 - 1 / (((q : ℝ) - 2) ^ 2))) := by
    have h0 : (cV / (2 * Real.log (Real.log (N : ℝ)))) * (2 / 3 : ℝ) =
        cV / 3 / Real.log (Real.log (N : ℝ)) := by ring
    have h1 : cV / 6 / Real.log (Real.log (N : ℝ)) ≤ cV / 3 / Real.log (Real.log (N : ℝ)) := by
      exact div_le_div_of_nonneg_right (by linarith) hllN_pos.le
    have h2 : (cV / (2 * Real.log (Real.log (N : ℝ)))) * (2 / 3 : ℝ) ≤
        (∏ q ∈ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1))) *
          (∏ q ∈ Qsm K0 N, (1 - 1 / (((q : ℝ) - 2) ^ 2))) := by
      have h1a := hV_low.trans hQsm_prod1
      have h1_nn : 0 ≤ ∏ q ∈ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1)) :=
        le_trans (by positivity) h1a
      exact mul_le_mul h1a hQsm_prod2 (by norm_num) h1_nn
    linarith
  calc (cV / 6 / Real.log (Real.log (N : ℝ))) * V1Std K0 N
      = V1Std K0 N * (cV / 6 / Real.log (Real.log (N : ℝ))) := by ring
    _ ≤ V1Std K0 N * ((∏ q ∈ Qsm K0 N, (1 - 1 / ((q : ℝ) - 1))) *
          (∏ q ∈ Qsm K0 N, (1 - 1 / (((q : ℝ) - 2) ^ 2)))) :=
        mul_le_mul_of_nonneg_left hprod_ge hV1Std_nn

/-- Elementary symmetric sum bound: `∑_{|T| = k} ∏_{q ∈ T} f q ≤ (∑ f q)^k / k!`. -/
lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    ∑ T ∈ S.powersetCard k, ∏ x ∈ T, f x ≤ (∑ x ∈ S, f x) ^ k / (Nat.factorial k : ℝ) := by
  have hmul : (Nat.factorial k : ℝ) * ∑ T ∈ S.powersetCard k, ∏ x ∈ T, f x ≤
      (∑ x ∈ S, f x) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      -- `(k + 1) * ∑_{|T| = k+1} ∏ T = ∑_{|U| = k} (∏ U) * ∑_{x ∈ S \ U} f x`
      have hdouble : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ x ∈ T, f x =
          ∑ U ∈ S.powersetCard k, (∏ x ∈ U, f x) * ∑ x ∈ S \ U, f x := by
        have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ x ∈ T, f x =
            ∑ T ∈ S.powersetCard (k + 1), ∑ x ∈ T, ∏ y ∈ T, f y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
        rw [hlhs]
        -- Bijection `(T, x)` with `T ∈ powersetCard (k+1), x ∈ T` ↔ `(U, x)` with `U ∈ powersetCard k, x ∈ S \ U`
        let A := (S.powersetCard (k + 1)).sigma fun T => T
        let B := (S.powersetCard k).sigma fun U => S \ U
        have hA : (∑ T ∈ S.powersetCard (k + 1), ∑ x ∈ T, ∏ y ∈ T, f y) =
            ∑ p ∈ A, ∏ y ∈ p.1, f y := by
          dsimp [A]; rw [Finset.sum_sigma']
        have hB : (∑ U ∈ S.powersetCard k, (∏ x ∈ U, f x) * ∑ x ∈ S \ U, f x) =
            ∑ p ∈ B, (∏ y ∈ p.1, f y) * f p.2 := by
          simp_rw [Finset.mul_sum]; dsimp [B]; rw [Finset.sum_sigma']
        rw [hA, hB]
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨T, x⟩ hp
          obtain ⟨hT, hxT⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · exact (Finset.erase_subset x T).trans hTS
          · rw [Finset.card_erase_of_mem hxT, hTc]; omega
          · exact Finset.mem_sdiff.mpr ⟨hTS hxT, Finset.notMem_erase x T⟩
        · intro ⟨T1, x1⟩ hp1 ⟨T2, x2⟩ hp2 heq
          have hx1 : x1 ∈ T1 := (Finset.mem_sigma.mp hp1).2
          have hx2 : x2 ∈ T2 := (Finset.mem_sigma.mp hp2).2
          have hx : x1 = x2 := by
            have := congrArg Sigma.snd heq; simpa using this
          have hT : T1.erase x1 = T2.erase x2 := by
            have := congrArg Sigma.fst heq; simpa using this
          have hT12 : T1 = T2 := by
            rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, hT, hx]
          subst hx; subst hT12; rfl
        · intro ⟨U, x⟩ hp
          obtain ⟨hU, hxSU⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hUS, hUc⟩ := Finset.mem_powersetCard.mp hU
          obtain ⟨hxS, hxnotU⟩ := Finset.mem_sdiff.mp hxSU
          refine ⟨⟨insert x U, x⟩, ?_, ?_⟩
          · refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self x U⟩
            · exact Finset.insert_subset hxS hUS
            · rw [Finset.card_insert_of_notMem hxnotU, hUc]
          · simp [Finset.erase_insert hxnotU]
        · intro ⟨T, x⟩ hp
          have hxT : x ∈ T := (Finset.mem_sigma.mp hp).2
          dsimp only
          rw [← Finset.mul_prod_erase T f hxT, mul_comm]
      have hstep : ∑ U ∈ S.powersetCard k, (∏ x ∈ U, f x) * ∑ x ∈ S \ U, f x ≤
          (∑ U ∈ S.powersetCard k, ∏ x ∈ U, f x) * ∑ x ∈ S, f x := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun U hU => ?_
        have hUS : U ⊆ S := (Finset.mem_powersetCard.mp hU).1
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x hx _ => hf x hx))
          (Finset.prod_nonneg fun x hx => hf x (hUS hx))
      calc ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ x ∈ T, f x
          = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ x ∈ T, f x) := by
              ring
        _ = (Nat.factorial k : ℝ) * ∑ U ∈ S.powersetCard k, (∏ x ∈ U, f x) * ∑ x ∈ S \ U, f x := by
              rw [hdouble]
        _ ≤ (Nat.factorial k : ℝ) * ((∑ U ∈ S.powersetCard k, ∏ x ∈ U, f x) * ∑ x ∈ S, f x) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = ((Nat.factorial k : ℝ) * ∑ U ∈ S.powersetCard k, ∏ x ∈ U, f x) * ∑ x ∈ S, f x := by
              ring
        _ ≤ (∑ x ∈ S, f x) ^ k * ∑ x ∈ S, f x :=
              mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg hf)
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))).mpr (by linarith)

/-- Main-term accuracy of Brun pure sieve weights `brunW K0 N r` compared to `V1 K0 N`. -/
theorem brun_main_term_error (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      ∀ r : ℕ, 2 * truncT N ≤ r →
        |(∑ d1 ∈ (P1Prod K0 N).divisors, brunW K0 N r d1 * omega1 K0 N d1) - V1 K0 N| ≤
          (Real.log (N : ℝ)) ^ (-(8 : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop 1000,
    hlog.eventually_ge_atTop (max 100 (2 * K0)),
    hll.eventually_ge_atTop (max 20 (2 * Real.log (2 * K0) + 10))] with N hN hlogN hllN h12 r hr
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlogN)
  have hllN_ge20 : 20 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hllN
  -- Rewrite full Euler product `V1 = ∑_{T ⊆ P1} (-1)^|T| ∏_{q ∈ T} f q`
  let f : ℕ → ℝ := fun q => (localCount K0 N q : ℝ) / ((q : ℝ) - 1)
  have hf_nn : ∀ q ∈ P1 K0 N, 0 ≤ f q := by
    intro q hq
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    dsimp [f]; exact div_nonneg (Nat.cast_nonneg _) hq1.le
  have hV1_exp : V1 K0 N = ∑ T ∈ (P1 K0 N).powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q := by
    unfold V1
    have h1 : ∀ q ∈ P1 K0 N, (1 - (localCount K0 N q : ℝ) / ((q : ℝ) - 1)) = 1 + (-f q) := by
      intro q _; dsimp [f]; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_neg]
  have hsum_exp : (∑ d1 ∈ (P1Prod K0 N).divisors, brunW K0 N r d1 * omega1 K0 N d1) =
      ∑ T ∈ (P1 K0 N).powerset,
        if T.card ≤ r then (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q else 0 := by
    unfold brunW
    refine Finset.sum_bij (fun d1 _ => d1.primeFactors) ?_ ?_ ?_ ?_
    · intro d1 hd1
      rw [Finset.mem_powerset, ← P1Prod_primeFactors]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd1) (P1Prod_squarefree K0 N).ne_zero
    · intro d1 hd1 d2 hd2 heq
      have hsf1 := (P1Prod_squarefree K0 N).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1)
      have hsf2 := (P1Prod_squarefree K0 N).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2)
      rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
    · intro T hT
      have hTsub : T ⊆ P1 K0 N := Finset.mem_powerset.mp hT
      let d := ∏ q ∈ T, q
      have hd_dvd : d ∣ P1Prod K0 N := Finset.prod_dvd_prod_of_subset T (P1 K0 N) id hTsub
      have hd_pf : d.primeFactors = T :=
        primeFactors_prod_of_primes T (fun q hq => (Finset.mem_filter.mp (hTsub hq)).2.1)
      exact ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, (P1Prod_squarefree K0 N).ne_zero⟩, hd_pf⟩
    · intro d1 hd1
      have hd1_dvd : d1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors hd1
      rw [omega1_eq_prod h12 (by omega) hd1_dvd]
      by_cases hle : d1.primeFactors.card ≤ r
      · rw [ite_eq_left ⟨hd1_dvd, hle⟩, ite_eq_left hle]
      · rw [ite_eq_right (fun hc => hle hc.2), ite_eq_right hle, zero_mul]
  -- Difference is the tail `T.card > r`
  have hdiff : |(∑ d1 ∈ (P1Prod K0 N).divisors, brunW K0 N r d1 * omega1 K0 N d1) - V1 K0 N| ≤
      ∑ k ∈ Finset.Icc (r + 1) (P1 K0 N).card,
        (∑ q ∈ P1 K0 N, f q) ^ k / (Nat.factorial k : ℝ) := by
    rw [hsum_exp, hV1_exp, ← Finset.sum_sub_distrib]
    have htri : |∑ T ∈ (P1 K0 N).powerset,
        ((if T.card ≤ r then (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q else 0) -
          (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q)| ≤
        ∑ T ∈ (P1 K0 N).powerset.filter (fun T => r + 1 ≤ T.card), ∏ q ∈ T, f q := by
      calc |∑ T ∈ (P1 K0 N).powerset, _|
          ≤ ∑ T ∈ (P1 K0 N).powerset,
              |(if T.card ≤ r then (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q else 0) -
                (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ (P1 K0 N).powerset, if r + 1 ≤ T.card then ∏ q ∈ T, f q else 0 := by
            refine Finset.sum_congr rfl fun T hT => ?_
            have hTsub := Finset.mem_powerset.mp hT
            have hprod_nn : 0 ≤ ∏ q ∈ T, f q := Finset.prod_nonneg fun q hq => hf_nn q (hTsub hq)
            by_cases hle : T.card ≤ r
            · rw [ite_eq_left hle, ite_eq_right (by omega), sub_self, abs_zero]
            · rw [ite_eq_right hle, ite_eq_left (by omega), zero_sub, abs_neg, abs_mul,
                abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hprod_nn]
        _ = ∑ T ∈ (P1 K0 N).powerset.filter (fun T => r + 1 ≤ T.card), ∏ q ∈ T, f q := by
            rw [Finset.sum_filter]
    refine htri.trans ?_
    have hgrp : (P1 K0 N).powerset.filter (fun T => r + 1 ≤ T.card) =
        (Finset.Icc (r + 1) (P1 K0 N).card).biUnion (fun k => (P1 K0 N).powersetCard k) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hTS, hge⟩
        exact ⟨T.card, ⟨hge, Finset.card_le_card hTS⟩, hTS, rfl⟩
      · rintro ⟨k, ⟨hge, _⟩, hTS, rfl⟩
        exact ⟨hTS, hge⟩
    rw [hgrp, Finset.sum_biUnion]
    · exact Finset.sum_le_sum fun k _ => sum_powersetCard_prod_le (P1 K0 N) f hf_nn k
    · intro k1 _ k2 _ hne
      exact Finset.disjoint_left.mpr fun T h1 h2 =>
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  -- Bound `Λ := ∑ q ∈ P1, f q ≤ 3 * log(log N)` using `harmonic_le_one_add_log`
  set Λ := ∑ q ∈ P1 K0 N, f q
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg hf_nn
  have hΛ_le : Λ ≤ 3 * Real.log (Real.log (N : ℝ)) := by
    have h1 : Λ ≤ 2 * (harmonic (y0 K0 N) : ℝ) := by
      have hsum : Λ ≤ ∑ q ∈ P1 K0 N, 2 * ((q - 1 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have hlc : (localCount K0 N q : ℝ) ≤ 2 := by
          unfold localCount; split_ifs <;> norm_num
        have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        have hq1 : (0 : ℝ) ≤ ((q : ℝ) - 1)⁻¹ := by
          have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
          exact inv_nonneg.mpr (by linarith)
        dsimp [f]; rw [hcast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hlc hq1
      refine hsum.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hinj : ∑ q ∈ P1 K0 N, ((q - 1 : ℕ) : ℝ)⁻¹ =
          ∑ n ∈ (P1 K0 N).image (fun q : ℕ => q - 1), ((n : ℝ)⁻¹) := by
        rw [Finset.sum_image]
        intro q1 h1 q2 h2 heq
        dsimp only at heq
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hinj]
      have hsub : (P1 K0 N).image (fun q => q - 1) ⊆ Finset.Icc 1 (y0 K0 N) := by
        intro n hn
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨h3, hle⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hharm : (harmonic (y0 K0 N) : ℝ) = ∑ n ∈ Finset.Icc 1 (y0 K0 N), ((n : ℝ)⁻¹) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
        · intro _ _ _ _ h; omega
        · intro n hn; obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hn
          exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; push_cast; rfl
      rw [hharm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := harmonic_le_one_add_log (y0 K0 N)
    have hy0_le : (y0 K0 N : ℝ) ≤ 2 * K0 * Real.log (N : ℝ) := by
      unfold y0
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ K0 * Real.log (N : ℝ) by positivity)
      have h1' : (2 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith [le_max_left (100 : ℝ) (2 * K0)]
      linarith
    have hy0_pos : (0 : ℝ) < (y0 K0 N : ℝ) := by
      unfold y0
      have : (1 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith [le_max_left (100 : ℝ) (2 * K0)]
      exact lt_of_lt_of_le one_pos (this.trans (Nat.le_ceil _))
    have hlog_y0 : Real.log (y0 K0 N : ℝ) ≤ Real.log (2 * K0) + Real.log (Real.log (N : ℝ)) := by
      calc Real.log (y0 K0 N : ℝ)
          ≤ Real.log (2 * K0 * Real.log (N : ℝ)) := Real.log_le_log hy0_pos hy0_le
        _ = Real.log (2 * K0) + Real.log (Real.log (N : ℝ)) :=
            Real.log_mul (by positivity) hlogN_pos.ne'
    have hbound : 2 * (1 + (Real.log (2 * K0) + Real.log (Real.log (N : ℝ)))) ≤
        3 * Real.log (Real.log (N : ℝ)) := by
      linarith [le_max_right (20 : ℝ) (2 * Real.log (2 * K0) + 10)]
    linarith
  have hr_ge : 18 * Real.log (Real.log (N : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) := by
    have hfl : 10 * Real.log (Real.log (N : ℝ)) - 1 < (truncT N : ℝ) := by
      unfold truncT
      linarith [Nat.lt_floor_add_one (10 * Real.log (Real.log (N : ℝ)))]
    have hrr : (2 * (truncT N : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hr
    push_cast; linarith
  have hfact_low : ∀ m : ℕ, ((m : ℝ) / 3) ^ m ≤ (Nat.factorial m : ℝ) := by
    intro m
    have hexp : ((m : ℝ) ^ m) / (Nat.factorial m : ℝ) ≤ Real.exp (m : ℝ) :=
      Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hexp_le : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
      calc Real.exp (m : ℝ) = Real.exp ((m : ℕ) * (1 : ℝ)) := by ring_nf
        _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
        _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he3 m
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ))).mp (hexp.trans hexp_le)
    linarith [mul_comm ((3 : ℝ) ^ m) (Nat.factorial m : ℝ)]
  -- For `k ≥ r + 1`, `Λ ≤ (1 / 2) * (k / 3)`, so `Λ^k / k! ≤ (1 / 2)^k`
  have hterm : ∀ k : ℕ, r + 1 ≤ k →
      Λ ^ k / (Nat.factorial k : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hkR : 18 * Real.log (Real.log (N : ℝ)) ≤ (k : ℝ) :=
      hr_ge.trans (by exact_mod_cast hk)
    have hratio : Λ ≤ (1 / 2 : ℝ) * ((k : ℝ) / 3) := by linarith
    have hpow : Λ ^ k ≤ ((1 / 2 : ℝ) * ((k : ℝ) / 3)) ^ k :=
      pow_le_pow_left₀ hΛ_nn hratio k
    rw [mul_pow] at hpow
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))]
    exact hpow.trans (mul_le_mul_of_nonneg_left (hfact_low k) (by positivity))
  have hgeom : (∑ k ∈ Finset.Icc (r + 1) (P1 K0 N).card, Λ ^ k / (Nat.factorial k : ℝ)) ≤
      2 * (1 / 2 : ℝ) ^ (r + 1) := by
    calc (∑ k ∈ Finset.Icc (r + 1) (P1 K0 N).card, Λ ^ k / (Nat.factorial k : ℝ))
        ≤ ∑ k ∈ Finset.Icc (r + 1) (P1 K0 N).card, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk => hterm k (Finset.mem_Icc.mp hk).1
      _ ≤ 2 * (1 / 2 : ℝ) ^ (r + 1) := by
          by_cases hemp : (P1 K0 N).card < r + 1
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
          · have hshift : ∑ k ∈ Finset.Icc (r + 1) (P1 K0 N).card, (1 / 2 : ℝ) ^ k =
                (1 / 2 : ℝ) ^ (r + 1) *
                  ∑ j ∈ Finset.range ((P1 K0 N).card - (r + 1) + 1), (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun k _ => k - (r + 1)) ?_ ?_ ?_ ?_
              · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
                exact Finset.mem_range.mpr (by omega)
              · intro k1 h1 k2 h2 heq
                have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
              · intro j hj; have := Finset.mem_range.mp hj
                exact ⟨r + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; have h1 := (Finset.mem_Icc.mp hk).1
                rw [← pow_add, Nat.add_sub_cancel' h1]
            rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((P1 K0 N).card - (r + 1) + 1) := by positivity
            have hfrac : ((1 / 2 : ℝ) ^ ((P1 K0 N).card - (r + 1) + 1) - 1) / (1 / 2 - 1) ≤ 2 := by
              rw [show ((1 / 2 : ℝ) ^ ((P1 K0 N).card - (r + 1) + 1) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ ((P1 K0 N).card - (r + 1) + 1) by ring]
              linarith
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (r + 1)]
  -- `2 * (1/2)^(r+1) ≤ (log N)^(-8)` since `r + 1 ≥ 18 log(log N)` and `18 * log 2 > 12`
  have hfin : 2 * (1 / 2 : ℝ) ^ (r + 1) ≤ (Real.log (N : ℝ)) ^ (-(8 : ℝ)) := by
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hexp1 : 2 * (1 / 2 : ℝ) ^ (r + 1) = Real.exp (Real.log 2 - ((r + 1 : ℕ) : ℝ) * Real.log 2) := by
      have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
      calc 2 * (1 / 2 : ℝ) ^ (r + 1)
          = Real.exp (Real.log 2) * (Real.exp (-Real.log 2)) ^ (r + 1) := by rw [← h2e, ← hhalf]
        _ = Real.exp (Real.log 2) * Real.exp (((r + 1 : ℕ) : ℝ) * (-Real.log 2)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (Real.log 2 - ((r + 1 : ℕ) : ℝ) * Real.log 2) := by
            rw [← Real.exp_add]; congr 1; ring
    have hexp2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) = Real.exp (-(8 : ℝ) * Real.log (Real.log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hlogN_pos]; congr 1; ring
    rw [hexp1, hexp2, Real.exp_le_exp]
    have hlog2_le : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith
  exact hdiff.trans (hgeom.trans hfin)

/-- Support modulus and residue-class count bounds for Brun divisors `d1 ∣ P1Prod`. -/
theorem brun_support_and_class_bounds (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      ∀ d1 : ℕ, d1 ∣ P1Prod K0 N → d1.primeFactors.card ≤ 2 * truncT N + 1 →
        (d1 : ℝ) ≤ (N : ℝ) ^ (1 / 5000 : ℝ) ∧
          ((resSet K0 N d1).card : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  -- `(log(log N))^2 = o(log N)` via `isLittleO_log_rpow_rpow_atTop`
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (21 * Real.log (Real.log (N : ℝ))) * (Real.log (2 * K0) + Real.log (Real.log (N : ℝ))) ≤
        (1 / 5000 : ℝ) * Real.log (N : ℝ) := by
    have ho := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 : ℝ) (s := (1 / 2 : ℝ)) (by norm_num)
    have hoN : ∀ᶠ N : ℕ in atTop, (Real.log (Real.log (N : ℝ))) ^ (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
      hlog.eventually ho
    have hbig : ∀ᶠ N : ℕ in atTop, 42 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (1 / 5000 : ℝ) * Real.log (N : ℝ) := by
      filter_upwards [hlog.eventually_ge_atTop ((42 * 5000 : ℝ) ^ 2)] with N hN
      have hpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) hN
      have hsqrt : (42 * 5000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hN (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
      have hsq : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) = Real.log (N : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      nlinarith
    filter_upwards [hoN, hbig, hll.eventually_ge_atTop (max 2 (Real.log (2 * K0)))] with N hoN' hbig' hll'
    have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := le_trans (by norm_num) ((le_max_left _ _).trans hll')
    have hsq2 : (Real.log (Real.log (N : ℝ))) ^ (2 : ℝ) = (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) :=
      Real.rpow_natCast _ 2
    rw [hsq2] at hoN'
    have hK_le : Real.log (2 * K0) ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hll'
    nlinarith
  filter_upwards [eventually_ge_atTop 1000,
    hlog.eventually_ge_atTop (max 100 (2 * K0)),
    hll.eventually_ge_atTop 2, hsmall] with N hN hlogN hllN hsm h12 d1 hd1 hcard
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlogN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsf : Squarefree d1 := (P1Prod_squarefree K0 N).squarefree_of_dvd hd1
  have hsub : d1.primeFactors ⊆ P1 K0 N := by
    rw [← P1Prod_primeFactors]
    exact Nat.primeFactors_mono hd1 (P1Prod_squarefree K0 N).ne_zero
  have hy0_le : (y0 K0 N : ℝ) ≤ 2 * K0 * Real.log (N : ℝ) := by
    unfold y0
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ K0 * Real.log (N : ℝ) by positivity)
    have h1' : (2 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith [le_max_left (100 : ℝ) (2 * K0)]
    linarith
  have hd1_le_pow : (d1 : ℝ) ≤ (2 * K0 * Real.log (N : ℝ)) ^ d1.primeFactors.card := by
    have hprod : d1 = ∏ q ∈ d1.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsf).symm
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod]
    calc (∏ q ∈ d1.primeFactors, (q : ℝ))
        ≤ ∏ _q ∈ d1.primeFactors, (2 * K0 * Real.log (N : ℝ)) := by
          gcongr with q hq
          have hqle : q ≤ y0 K0 N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hq)).1).2
          exact (show (q : ℝ) ≤ (y0 K0 N : ℝ) by exact_mod_cast hqle).trans hy0_le
      _ = (2 * K0 * Real.log (N : ℝ)) ^ d1.primeFactors.card := Finset.prod_const _
  have hcard_R : (d1.primeFactors.card : ℝ) ≤ 21 * Real.log (Real.log (N : ℝ)) := by
    have h1 : (d1.primeFactors.card : ℝ) ≤ 2 * (truncT N : ℝ) + 1 := by exact_mod_cast hcard
    have h2 : (truncT N : ℝ) ≤ 10 * Real.log (Real.log (N : ℝ)) := by
      unfold truncT; exact Nat.floor_le (by positivity)
    linarith
  have hd1_bound : (d1 : ℝ) ≤ (N : ℝ) ^ (1 / 5000 : ℝ) := by
    have hbase : 1 ≤ 2 * K0 * Real.log (N : ℝ) := by nlinarith [le_max_left (100 : ℝ) (2 * K0)]
    have hlog_base : 0 ≤ Real.log (2 * K0 * Real.log (N : ℝ)) := Real.log_nonneg hbase
    have hlog_eq : Real.log (2 * K0 * Real.log (N : ℝ)) =
        Real.log (2 * K0) + Real.log (Real.log (N : ℝ)) :=
      Real.log_mul (by positivity) hlogN_pos.ne'
    have hpow_exp : (2 * K0 * Real.log (N : ℝ)) ^ d1.primeFactors.card =
        Real.exp ((d1.primeFactors.card : ℝ) * (Real.log (2 * K0) + Real.log (Real.log (N : ℝ)))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), hlog_eq, mul_comm]
    have hrhs_exp : (N : ℝ) ^ (1 / 5000 : ℝ) = Real.exp ((1 / 5000 : ℝ) * Real.log (N : ℝ)) := by
      rw [Real.rpow_def_of_pos hNpos, mul_comm]
    refine hd1_le_pow.trans ?_
    rw [hpow_exp, hrhs_exp, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hcard_R (hlog_eq ▸ hlog_base)).trans hsm
  have hclass_bound : ((resSet K0 N d1).card : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) := by
    rw [resSet_card h12 (by omega) hd1, Nat.cast_prod]
    have h1 : (∏ q ∈ d1.primeFactors, (localCount K0 N q : ℝ)) ≤ (2 : ℝ) ^ d1.primeFactors.card := by
      calc (∏ q ∈ d1.primeFactors, (localCount K0 N q : ℝ))
          ≤ ∏ _q ∈ d1.primeFactors, (2 : ℝ) := by
            gcongr with q _
            unfold localCount; split_ifs <;> norm_num
        _ = (2 : ℝ) ^ d1.primeFactors.card := Finset.prod_const _
    have h2 : (2 : ℝ) ^ d1.primeFactors.card ≤ (2 : ℝ) ^ (2 * truncT N + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have h3 : (2 : ℝ) ^ (2 * truncT N + 1) ≤ 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) := by
      rw [pow_succ, mul_comm _ (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h2t : ((2 * truncT N : ℕ) : ℝ) ≤ 20 * Real.log (Real.log (N : ℝ)) := by
        have : (truncT N : ℝ) ≤ 10 * Real.log (Real.log (N : ℝ)) :=
          Nat.floor_le (by positivity)
        push_cast; linarith
      have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
      have hlhs : (2 : ℝ) ^ (2 * truncT N) = Real.exp (((2 * truncT N : ℕ) : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hrhs : (Real.log (N : ℝ)) ^ (14 : ℕ) = Real.exp (14 * Real.log (Real.log (N : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogN_pos]; push_cast; ring_nf
      rw [hlhs, hrhs, Real.exp_le_exp]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact h1.trans (h2.trans h3)
  exact ⟨hd1_bound, hclass_bound⟩

/-- Basic eventual scale ordering `2 ≤ y0 K0 N < zM N < N / 3`. -/
theorem scale_order_eventually (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ y0 K0 N ∧ y0 K0 N < zM N ∧ zM N < N / 3 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_small := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (1 : ℝ) (s := (1 / 16 : ℝ)) (by norm_num)
  have hlog_smallN : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog_small] with N hN
    simpa [Real.rpow_one] using hN
  have hN16 : ∀ᶠ N : ℕ in atTop, 4 * K0 ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hN78 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 1000, hlog.eventually_ge_atTop 2, hlog_smallN, hN16, hN78]
    with N hN hlog2 hls h16 h78
  have hy2 : 2 ≤ y0 K0 N := by
    unfold y0
    have : (2 : ℝ) ≤ K0 * Real.log (N : ℝ) := by nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hMge : (N : ℝ) / 2 ≤ (Mof N : ℝ) := by
    unfold Mof
    have : N ≤ 2 * (2 * N / 3) := by omega
    have hR : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hz_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := by
    unfold zM Taske724d7d203de1af512de02c5_z
    have h1 : ((N : ℝ) / 2) ^ (1 / 8 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hMge (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := by
      have : (1 / 2 : ℝ) ^ (8 : ℕ) ≤ 1 / 2 := by norm_num
      have h' := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h'
    have hsplit : ((N : ℝ) / 2) ^ (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [show (N : ℝ) / 2 = (1 / 2 : ℝ) * (N : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have h3 : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ ((N : ℝ) / 2) ^ (1 / 8 : ℝ) := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact (h3.trans h1).trans (Nat.le_ceil _)
  have hy_lt_z : y0 K0 N < zM N := by
    have hy_le : (y0 K0 N : ℝ) < 2 * K0 * Real.log (N : ℝ) := by
      unfold y0
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ K0 * Real.log (N : ℝ) by positivity)
      nlinarith
    have hmul : 2 * K0 * Real.log (N : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsp : (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have h1 : 2 * K0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := by linarith
      calc 2 * K0 * Real.log (N : ℝ)
          ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ)) * (N : ℝ) ^ (1 / 16 : ℝ) :=
            mul_le_mul h1 hls (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← hsp]
    have hltR : (y0 K0 N : ℝ) < (zM N : ℝ) := lt_of_lt_of_le hy_le (hmul.trans hz_ge)
    exact_mod_cast hltR
  have hz_lt_third : zM N < N / 3 := by
    have hz_le : (zM N : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) + 1 := by
      unfold zM Taske724d7d203de1af512de02c5_z
      have hMle : (Mof N : ℝ) ≤ (N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ))).le
      have h2 := Real.rpow_le_rpow (by positivity) hMle (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsp : (N : ℝ) = (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hthird : (N : ℝ) / 3 - 1 ≤ ((N / 3 : ℕ) : ℝ) := by
      have : N ≤ 3 * (N / 3) + 2 := by omega
      have hR : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have h18_ge : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hltR : (zM N : ℝ) < ((N / 3 : ℕ) : ℝ) := by nlinarith
    exact_mod_cast hltR
  exact ⟨hy2, hy_lt_z, hz_lt_third⟩

end TwoSidedPrimitiveChen
