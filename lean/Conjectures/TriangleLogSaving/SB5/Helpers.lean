import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace SB5Proof

/-! ### Part 1: Target definitions matching the theorem statement -/

def dP (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
     (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val + 2))).card

noncomputable def AP (P : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dP P n : ℝ)

noncomputable def LP (P : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 n,
    if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0 then Real.log p else 0

noncomputable def SF (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, (f a - 1) * ∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)

noncomputable def RP (P : ℕ → Bool) (N : ℕ) : ℝ :=
  |SF (LP P) N - SF (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N : ℝ) * Real.log N ^ 2)

/-! ### Part 2: Elementary prime-counting bounds -/

def res30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

lemma prime_mod30_mem {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) : p % 30 ∈ res30 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have h5 : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h; omega
  have h2m : p % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have h3m : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have h5m : p % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  have hr30 : p % 30 < 30 := Nat.mod_lt p (by norm_num)
  have hmod2 : (p % 30) % 2 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by norm_num)]; exact h2m
  have hmod3 : (p % 30) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by norm_num)]; exact h3m
  have hmod5 : (p % 30) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by norm_num)]; exact h5m
  simp only [res30, Finset.mem_insert, Finset.mem_singleton]
  revert hr30 hmod2 hmod3 hmod5
  generalize p % 30 = r
  intro hr30 hmod2 hmod3 hmod5
  interval_cases r <;> simp_all

lemma card_primes_Ioc_le {a w : ℕ} (ha : 5 ≤ a) :
    ((Finset.Ioc a (a + w)).filter Nat.Prime).card ≤ 8 * (w / 30 + 2) := by
  let S := (Finset.Ioc a (a + w)).filter Nat.Prime
  let T := (Finset.Icc (a / 30) ((a + w) / 30)) ×ˢ res30
  have hinj : Set.InjOn (fun n : ℕ => (n / 30, n % 30)) (S : Set ℕ) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    omega
  have hmaps : Set.MapsTo (fun n : ℕ => (n / 30, n % 30)) (S : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro n hn
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨Nat.div_le_div_right hn.1.1.le, Nat.div_le_div_right hn.1.2⟩,
      prime_mod30_mem hn.2 (by omega)⟩
  have hle : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hT : T.card = ((a + w) / 30 + 1 - a / 30) * 8 := by
    simp only [T, Finset.card_product, Nat.card_Icc]
    have hres : res30.card = 8 := by decide
    rw [hres]
  have hdiv : (a + w) / 30 + 1 - a / 30 ≤ w / 30 + 2 := by omega
  calc S.card ≤ T.card := hle
    _ = ((a + w) / 30 + 1 - a / 30) * 8 := hT
    _ ≤ (w / 30 + 2) * 8 := Nat.mul_le_mul_right 8 hdiv
    _ = 8 * (w / 30 + 2) := Nat.mul_comm _ _

lemma card_primes_Ico_le {a w : ℕ} (ha : 6 ≤ a) :
    ((Finset.Ico a (a + w)).filter Nat.Prime).card ≤ 8 * (w / 30 + 2) := by
  have hsub : (Finset.Ico a (a + w)).filter Nat.Prime ⊆ (Finset.Ioc (a - 1) ((a - 1) + w)).filter Nat.Prime := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  exact (Finset.card_le_card hsub).trans (card_primes_Ioc_le (by omega))

lemma card_primes_Ioc_M_two_M {k : ℕ} (hk : 20 ≤ k) :
    let M : ℕ := 2 ^ (20 * k)
    M ≤ 2 * (20 * k + 1) * ((Finset.Ioc M (2 * M)).filter Nat.Prime).card := by
  intro M
  have hM_ge : 512 ≤ M := by
    dsimp only [M]
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (20 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM_pos : 0 < M := by omega
  have h2M_pos : 1 ≤ 2 * M := by omega
  have hcb_lo : 4 ^ M < M * M.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom M (by omega)
  let f : ℕ → ℕ := fun p => p ^ M.centralBinom.factorization p
  let A := (Finset.range (2 * M + 1)).filter Nat.Prime
  have hprod_all : M.centralBinom = ∏ p ∈ A, f p := by
    have h1 := M.prod_pow_factorization_centralBinom
    have h2 : ∏ p ∈ A, f p = ∏ p ∈ Finset.range (2 * M + 1), f p := by
      refine Finset.prod_filter_of_ne fun p _ hp => ?_
      contrapose hp
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime M.centralBinom hp, pow_zero]
    exact h1.symm.trans h2.symm
  let A1 := A.filter (fun p => p ≤ Nat.sqrt (2 * M))
  let A2 := A.filter (fun p => Nat.sqrt (2 * M) < p ∧ p ≤ 2 * M / 3)
  let A3 := A.filter (fun p => M < p)
  have hA_split : M.centralBinom = (∏ p ∈ A1, f p) * (∏ p ∈ A2, f p) * (∏ p ∈ A3, f p) := by
    rw [hprod_all]
    have hdisj12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [A1, A2, Finset.mem_filter] at hp1 hp2; omega
    have hdisj123 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]; intro p hp12 hp3
      simp only [Finset.mem_union, A1, A2, A3, Finset.mem_filter] at hp12 hp3
      have hsq : Nat.sqrt (2 * M) ≤ M := by
        calc Nat.sqrt (2 * M) ≤ Nat.sqrt (M * M) := Nat.sqrt_le_sqrt (by nlinarith)
          _ = M := Nat.sqrt_eq M
      rcases hp12 with h1 | h2 <;> omega
    rw [← Finset.prod_union hdisj12, ← Finset.prod_union hdisj123]
    symm
    refine Finset.prod_subset (fun p hp => ?_) (fun p hp hpnot => ?_)
    · simp only [Finset.mem_union, A1, A2, A3, Finset.mem_filter] at hp
      rcases hp with (h | h) | h <;> exact h.1
    · have hpA : p ∈ A := hp
      simp only [A, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_union, A1, A2, A3, Finset.mem_filter, not_or, not_and] at hpnot
      have hleM : p ≤ M := by
        by_contra hgt; exact hpnot.2 hpA (by omega)
      have hgt23 : 2 * M / 3 < p := by
        have hgt_sq : Nat.sqrt (2 * M) < p := by
          by_contra hle; exact hpnot.1.1 hpA (by omega)
        by_contra hle23
        exact hpnot.1.2 hpA hgt_sq (by omega)
      have h2p3 : 2 * M < 3 * p := by omega
      dsimp only [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hleM h2p3, pow_zero]
  have hbd1 : ∏ p ∈ A1, f p ≤ (2 * M) ^ (Nat.sqrt (2 * M)) := by
    refine (Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2 * M)).trans ?_
    rw [Finset.prod_const]
    have hcard : A1.card ≤ Nat.sqrt (2 * M) := by
      have hsub : A1 ⊆ Finset.Icc 1 (Nat.sqrt (2 * M)) := fun p hp => by
        simp only [A1, A, Finset.mem_filter] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.2.one_lt.le, hp.2⟩
      calc A1.card ≤ (Finset.Icc 1 (Nat.sqrt (2 * M))).card := Finset.card_le_card hsub
        _ = Nat.sqrt (2 * M) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.pow_le_pow_right h2M_pos hcard
  have hbd2 : ∏ p ∈ A2, f p ≤ 4 ^ (2 * M / 3) := by
    refine le_trans ?_ (primorial_le_four_pow (2 * M / 3))
    calc ∏ p ∈ A2, f p
        ≤ ∏ p ∈ A2, p := by
          refine Finset.prod_le_prod fun p hp => ?_
          simp only [A2, A, Finset.mem_filter] at hp
          have hle1 : M.centralBinom.factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp.2.1)
          exact (Nat.pow_le_pow_right hp.1.2.one_lt.le hle1).trans (pow_one p).le
      _ ≤ primorial (2 * M / 3) := by
          unfold primorial
          refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) (fun p hp _ => ?_)
          · simp only [A2, A, Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.1.2⟩
          · simp only [Finset.mem_filter] at hp; exact hp.2.one_lt.le
  have hA3_eq : A3 = (Finset.Ioc M (2 * M)).filter Nat.Prime := by
    ext p; simp only [A3, A, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, h1⟩
  have hbd3 : ∏ p ∈ A3, f p ≤ (2 * M) ^ ((Finset.Ioc M (2 * M)).filter Nat.Prime).card := by
    rw [← hA3_eq]
    calc ∏ p ∈ A3, f p
        ≤ ∏ _p ∈ A3, (2 * M) := by
          refine Finset.prod_le_prod fun p hp => ?_
          simp only [A3, A, Finset.mem_filter, Finset.mem_range] at hp
          have hsq : 2 * M < p ^ 2 := by nlinarith [hp.1.1, hp.2]
          have hle1 : M.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
          calc f p = p ^ M.centralBinom.factorization p := rfl
            _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.one_lt.le hle1
            _ = p := pow_one p
            _ ≤ 2 * M := by omega
      _ = (2 * M) ^ A3.card := Finset.prod_const _
  -- Combine in powers of 2
  have hsq_le : Nat.sqrt (2 * M) ≤ 2 * 2 ^ (10 * k) := by
    have hmul : 2 * M ≤ (2 * 2 ^ (10 * k)) * (2 * 2 ^ (10 * k)) := by
      have : 2 * M = 2 * (2 ^ (10 * k) * 2 ^ (10 * k)) := by
        dsimp only [M]; rw [← pow_add, show 10 * k + 10 * k = 20 * k by omega]
      nlinarith [Nat.one_le_pow (10 * k) 2 (by norm_num)]
    calc Nat.sqrt (2 * M) ≤ Nat.sqrt ((2 * 2 ^ (10 * k)) * (2 * 2 ^ (10 * k))) := Nat.sqrt_le_sqrt hmul
      _ = 2 * 2 ^ (10 * k) := Nat.sqrt_eq _
  have h2M_eq : 2 * M = 2 ^ (20 * k + 1) := by dsimp only [M]; rw [pow_succ, mul_comm]
  have h4M_eq : 4 ^ M = 2 ^ (2 * M) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4_23 : 4 ^ (2 * M / 3) ≤ 2 ^ (4 * M / 3) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbd1' : (2 * M) ^ (Nat.sqrt (2 * M)) ≤ 2 ^ ((20 * k + 1) * (2 * 2 ^ (10 * k))) := by
    calc (2 * M) ^ (Nat.sqrt (2 * M))
        ≤ (2 * M) ^ (2 * 2 ^ (10 * k)) := Nat.pow_le_pow_right h2M_pos hsq_le
      _ = 2 ^ ((20 * k + 1) * (2 * 2 ^ (10 * k))) := by rw [h2M_eq, ← pow_mul]
  have hsmall_exp : 20 * k + (20 * k + 1) * (2 * 2 ^ (10 * k)) + 4 * M / 3 ≤ 3 * M / 2 := by
    have hM_div : 4 * M / 3 + M / 6 ≤ 3 * M / 2 := by omega
    have h2k_big : 20 * k + (20 * k + 1) * (2 * 2 ^ (10 * k)) ≤ M / 6 := by
      have hlin : 6 * (20 * k + 2 * (20 * k + 1)) ≤ 2 ^ (10 * k) := by
        have hstep : ∀ t : ℕ, 20 ≤ t → 360 * t + 12 ≤ 2 ^ (10 * t) := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
              rw [show 10 * (m + 1) = 10 * m + 10 by omega, pow_add]
              have : 2 ^ 10 = 1024 := by norm_num
              omega
        have := hstep k hk
        omega
      have hM_fac : M = 2 ^ (10 * k) * 2 ^ (10 * k) := by
        dsimp only [M]; rw [← pow_add, show 10 * k + 10 * k = 20 * k by omega]
      have h1 : 6 * (20 * k + (20 * k + 1) * (2 * 2 ^ (10 * k))) ≤ 6 * (20 * k + 2 * (20 * k + 1)) * 2 ^ (10 * k) := by
        nlinarith [Nat.one_le_pow (10 * k) 2 (by norm_num)]
      have h2 : 6 * (20 * k + 2 * (20 * k + 1)) * 2 ^ (10 * k) ≤ 2 ^ (10 * k) * 2 ^ (10 * k) :=
        Nat.mul_le_mul_right _ hlin
      rw [← hM_fac] at h2
      omega
    linarith
  set Pcnt := ((Finset.Ioc M (2 * M)).filter Nat.Prime).card
  have hchain : 2 ^ (2 * M) < 2 ^ (3 * M / 2 + (20 * k + 1) * Pcnt) := by
    calc 2 ^ (2 * M) = 4 ^ M := h4M_eq.symm
      _ < M * M.centralBinom := hcb_lo
      _ = M * ((∏ p ∈ A1, f p) * (∏ p ∈ A2, f p) * (∏ p ∈ A3, f p)) := by rw [hA_split]
      _ ≤ M * ((2 * M) ^ (Nat.sqrt (2 * M)) * 4 ^ (2 * M / 3) * (2 * M) ^ Pcnt) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.mul_le_mul hbd1 hbd2) hbd3
      _ ≤ 2 ^ (20 * k) * (2 ^ ((20 * k + 1) * (2 * 2 ^ (10 * k))) * 2 ^ (4 * M / 3) * 2 ^ ((20 * k + 1) * Pcnt)) := by
          apply Nat.mul_le_mul (le_rfl)
          apply Nat.mul_le_mul (Nat.mul_le_mul hbd1' h4_23)
          rw [h2M_eq, ← pow_mul]
      _ = 2 ^ (20 * k + (20 * k + 1) * (2 * 2 ^ (10 * k)) + 4 * M / 3 + (20 * k + 1) * Pcnt) := by
          simp only [← pow_add, Nat.add_assoc]
      _ ≤ 2 ^ (3 * M / 2 + (20 * k + 1) * Pcnt) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp : 2 * M < 3 * M / 2 + (20 * k + 1) * Pcnt :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hchain
  have hMhalf : M ≤ 2 * (2 * M - 3 * M / 2) := by omega
  have hdiff : 2 * M - 3 * M / 2 ≤ (20 * k + 1) * Pcnt := by omega
  calc M ≤ 2 * (2 * M - 3 * M / 2) := hMhalf
    _ ≤ 2 * ((20 * k + 1) * Pcnt) := Nat.mul_le_mul_left 2 hdiff
    _ = 2 * (20 * k + 1) * Pcnt := by ring

def isProperPrimePower (n : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e = n

lemma card_proper_prime_powers_le {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 (2 ^ (20 * k))).filter isProperPrimePower).card ≤ 2 ^ (10 * k) * (20 * k) := by
  let S := (Finset.Icc 1 (2 ^ (20 * k))).filter isProperPrimePower
  let T := (Finset.Icc 2 (2 ^ (10 * k))) ×ˢ (Finset.Icc 2 (20 * k))
  have hsub : S ⊆ T.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc, isProperPrimePower] at hn
    rcases hn.2 with ⟨p, e, hp, he2, rfl⟩
    simp only [Finset.mem_image, Prod.exists, T, Finset.mem_product, Finset.mem_Icc]
    refine ⟨p, e, ⟨⟨hp.two_le, ?_⟩, ⟨he2, ?_⟩⟩, rfl⟩
    · have hp2 : p ^ 2 ≤ 2 ^ (20 * k) := (Nat.pow_le_pow_right hp.pos he2).trans hn.1.2
      have hsq : (2 ^ (10 * k)) ^ 2 = 2 ^ (20 * k) := by rw [← pow_mul]; congr 1; omega
      by_contra hgt; push Not at hgt
      have : (2 ^ (10 * k)) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
      omega
    · have h2e : 2 ^ e ≤ 2 ^ (20 * k) := (Nat.pow_le_pow_left hp.two_le e).trans hn.1.2
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2e
  calc S.card ≤ (T.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = (Finset.Icc 2 (2 ^ (10 * k))).card * (Finset.Icc 2 (20 * k)).card := Finset.card_product _ _
    _ ≤ 2 ^ (10 * k) * (20 * k) := by
        rw [Nat.card_Icc, Nat.card_Icc]
        have hpow1 : 1 ≤ 2 ^ (10 * k) := Nat.one_le_pow _ _ (by norm_num)
        exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Part 3: Factorization counts for high-threshold perturbations -/

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℕ)
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | @insert x t hx ih =>
      rw [Finset.prod_insert hx] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨x, Finset.mem_insert_self x t, h1⟩
      · rcases ih h2 with ⟨i, hi, hid⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

lemma unique_prime_factorization_card (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      ∀ i, (f i).val ≠ 0 → (i.val + 2).Prime)).card = 1 := by
  have hfac_lt : ∀ p : ℕ, n.factorization p < n + 1 := fun p => by
    by_cases hp : p.Prime
    · have hpow : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2 : 2 ^ n.factorization p ≤ n := (Nat.pow_le_pow_left hp.two_le _).trans hpow
      have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]; omega
  let f0 : Fin (n - 1) → Fin (n + 1) := fun i => ⟨n.factorization (i.val + 2), hfac_lt (i.val + 2)⟩
  have hf0_mem : f0 ∈ (Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      ∀ i, (f i).val ≠ 0 → (i.val + 2).Prime) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun i hi => ?_⟩
    · have hprod_n : n.factorization.prod (fun p k => p ^ k) = n := Nat.prod_factorization_pow_eq_self (by omega)
      rw [Finsupp.prod] at hprod_n
      have hsupp : n.factorization.support ⊆ Finset.Icc 2 n := fun p hp => by
        have hpm : p ∈ n.primeFactors := by rwa [← Nat.support_factorization]
        have hp' := Nat.prime_of_mem_primeFactors hpm
        have hdvd := Nat.dvd_of_mem_primeFactors hpm
        exact Finset.mem_Icc.mpr ⟨hp'.two_le, Nat.le_of_dvd (by omega) hdvd⟩
      have h1 : ∏ p ∈ Finset.Icc 2 n, p ^ n.factorization p = n := by
        rw [← Finset.prod_subset hsupp (fun p _ hp => by
          have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
          rw [this, pow_zero])]
        exact hprod_n
      refine Eq.trans ?_ h1
      apply Finset.prod_bij (fun (i : Fin (n - 1)) _ => i.val + 2)
      · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro p hp
        simp only [Finset.mem_Icc] at hp
        exact ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, show p - 2 + 2 = p by omega⟩
      · intro i _; rfl
    · by_contra hnp
      dsimp only [f0] at hi
      rw [Nat.factorization_eq_zero_of_not_prime n hnp] at hi
      exact hi rfl
  rw [Finset.card_eq_one]
  refine ⟨f0, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hprod, hpr⟩
    ext i
    dsimp only [f0]
    have hfac_prod : (∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val).factorization (i.val + 2) = (f i).val := by
      rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (by omega)), finsupp_sum_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hfi : (f i).val = 0
        · simp [hfi]
        · have hpi : (i.val + 2).Prime := hpr i hfi
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpi.factorization_self, mul_one]
      · intro j _ hji
        by_cases hfj : (f j).val = 0
        · simp [hfj]
        · have hpj : (j.val + 2).Prime := hpr j hfj
          have hne : j.val + 2 ≠ i.val + 2 := fun h => hji (Fin.ext (by omega))
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization hpj, Finsupp.single_apply]
          simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hprod] at hfac_prod
    exact hfac_prod.symm
  · rintro rfl
    exact (Finset.mem_filter.mp hf0_mem).2

lemma factor_high_unique_gen {Y n : ℕ} (hY2 : n < (Y + 1) ^ 2)
    (f : Fin (n - 1) → Fin (n + 1))
    (hprod : (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n)
    {i : Fin (n - 1)} (hi : (f i).val ≠ 0) (hhigh : Y < i.val + 2) :
    (f i).val = 1 ∧ (∀ j : Fin (n - 1), j ≠ i → (f j).val ≠ 0 → j.val + 2 ≤ Y) := by
  let g : Fin (n - 1) → ℕ := fun j => (j.val + 2) ^ (f j).val
  have hg1 : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))), 1 ≤ g j := fun j _ =>
    Nat.one_le_pow _ _ (by omega)
  have hgi_le : g i ≤ n := by
    rw [← hprod]; exact Finset.single_le_prod hg1 (Finset.mem_univ i)
  have hfi1 : (f i).val = 1 := by
    by_contra hne
    have hge2 : 2 ≤ (f i).val := by omega
    have h1 : (Y + 1) ^ 2 ≤ (i.val + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (i.val + 2) ^ 2 ≤ g i := Nat.pow_le_pow_right (by omega) hge2
    omega
  refine ⟨hfi1, fun j hji hj => ?_⟩
  by_contra hgt; push Not at hgt
  have hjmem : j ∈ (Finset.univ : Finset (Fin (n - 1))).erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hrest : g j ≤ ∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).erase i, g k :=
    Finset.single_le_prod (fun k _ => hg1 k (Finset.mem_univ k)) hjmem
  have hsplit : g i * (∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).erase i, g k) = n :=
    (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)).trans hprod
  have hmul : g i * g j ≤ n := (Nat.mul_le_mul_left (g i) hrest).trans hsplit.le
  have hgi_ge : Y + 1 ≤ g i := by dsimp only [g]; rw [hfi1, pow_one]; omega
  have hgj_ge : Y + 1 ≤ g j := by
    dsimp only [g]
    calc Y + 1 ≤ j.val + 2 := by omega
      _ = (j.val + 2) ^ 1 := (pow_one _).symm
      _ ≤ (j.val + 2) ^ (f j).val := Nat.pow_le_pow_right (by omega) (by omega)
  have : (Y + 1) ^ 2 ≤ g i * g j := by rw [sq]; exact Nat.mul_le_mul hgi_ge hgj_ge
  omega

lemma smooth_factorization_card {Y n : ℕ} (hn : 1 ≤ n)
    (P : ℕ → Bool) (hPY : ∀ p : ℕ, p ≤ Y → P p = decide p.Prime) :
    ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      (∀ i, (f i).val ≠ 0 → P (i.val + 2)) ∧
      (∀ i, (f i).val ≠ 0 → i.val + 2 ≤ Y))).card =
    if ∀ p : ℕ, p ∈ n.primeFactors → p ≤ Y then 1 else 0 := by
  split_ifs with hsm
  · have hEq : ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
        (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
        (∀ i, (f i).val ≠ 0 → P (i.val + 2)) ∧
        (∀ i, (f i).val ≠ 0 → i.val + 2 ≤ Y))) =
      ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
        (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
        ∀ i, (f i).val ≠ 0 → (i.val + 2).Prime)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hp, hP, hY⟩
        refine ⟨hp, fun i hi => ?_⟩
        have h1 := hP i hi
        rw [hPY (i.val + 2) (hY i hi)] at h1
        exact of_decide_eq_true h1
      · rintro ⟨hp, hpr⟩
        have hY : ∀ i : Fin (n - 1), (f i).val ≠ 0 → i.val + 2 ≤ Y := fun i hi => by
          have hpi : (i.val + 2).Prime := hpr i hi
          have hdvd : i.val + 2 ∣ n := by
            have hpow : i.val + 2 ∣ (i.val + 2) ^ (f i).val := dvd_pow_self _ hi
            have hd : i.val + 2 ∣ ∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val :=
              hpow.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
            rwa [hp] at hd
          exact hsm (i.val + 2) (Nat.mem_primeFactors.mpr ⟨hpi, hdvd, by omega⟩)
        refine ⟨hp, fun i hi => ?_, hY⟩
        rw [hPY (i.val + 2) (hY i hi)]
        exact decide_eq_true (hpr i hi)
    rw [hEq]
    exact unique_prime_factorization_card n hn
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _
    rintro ⟨hp, hP, hY⟩
    push Not at hsm
    rcases hsm with ⟨p, hpmem, hpY⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpdvd : p ∣ ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val := by
      have hd := Nat.dvd_of_mem_primeFactors hpmem; rwa [← hp] at hd
    rcases prime_dvd_finset_prod hpp Finset.univ _ hpdvd with ⟨i, _, hpi⟩
    have hfi : (f i).val ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hpi; exact hpp.not_dvd_one hpi
    have hdiv : p ∣ i.val + 2 := hpp.prime.dvd_of_dvd_pow hpi
    have hqi : (i.val + 2).Prime := by
      have h1 := hP i hfi
      rw [hPY (i.val + 2) (hY i hfi)] at h1
      exact of_decide_eq_true h1
    have heq : p = i.val + 2 := (Nat.prime_dvd_prime_iff_eq hpp hqi).mp hdiv
    have := hY i hfi
    omega

lemma dP_eq_of_high_pert {Y M : ℕ} (hYM : Y ≤ M) (hY2 : 2 * M < (Y + 1) ^ 2)
    (P : ℕ → Bool) (hPY : ∀ p : ℕ, p ≤ Y → P p = decide p.Prime)
    (hPmax : ∀ n : ℕ, M < n → P n = false)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * M) :
    (dP P n : ℤ) =
      (if M < n ∧ n.Prime then (0 : ℤ) else 1) +
      (((Finset.Ioc Y M).filter (fun g => P g = true ∧ ¬ g.Prime ∧ g ∣ n)).card : ℤ) -
      (((Finset.Ioc Y M).filter (fun p => P p = false ∧ p.Prime ∧ p ∣ n)).card : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  let F := (Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
    (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
    ∀ i, (f i).val ≠ 0 → P (i.val + 2))
  have hd_eq : dP P n = F.card := by unfold dP; simp only [hn0, ↓reduceIte, F]
  let F0 := F.filter (fun f => ∀ i : Fin (n - 1), (f i).val ≠ 0 → i.val + 2 ≤ Y)
  let F1 := F.filter (fun f => ¬ ∀ i : Fin (n - 1), (f i).val ≠ 0 → i.val + 2 ≤ Y)
  have hsplit : F.card = F0.card + F1.card := (Finset.card_filter_add_card_filter_not _).symm
  have hF0 : F0.card = if ∀ p : ℕ, p ∈ n.primeFactors → p ≤ Y then 1 else 0 := by
    have hEq : F0 = (Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
        (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
        (∀ i, (f i).val ≠ 0 → P (i.val + 2)) ∧
        (∀ i, (f i).val ≠ 0 → i.val + 2 ≤ Y)) := by
      ext f; simp only [F0, F, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hEq]
    exact smooth_factorization_card hn1 P hPY
  -- Count F1: every f ∈ F1 has a unique high factor g ∈ (Y, M] with P g = true and g ∣ n,
  -- and n / g ≤ Y has a unique prime factorization!
  let G := (Finset.Ioc Y M).filter (fun g => P g = true ∧ g ∣ n)
  have hF1 : F1.card = G.card := by
    -- Bijection between G and F1 via sending g ∈ G to the unique factorization of n with g^1 and prime factorization of n/g
    have hF1_eq : F1.card = ∑ g ∈ G, (F1.filter (fun f => ∃ i : Fin (n - 1), i.val + 2 = g ∧ (f i).val = 1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, G, Finset.mem_Ioc]
        constructor
        · intro hf1
          have hfF := (Finset.mem_filter.mp hf1).1
          have hnot := (Finset.mem_filter.mp hf1).2
          push Not at hnot
          rcases hnot with ⟨i, hfi, hhigh⟩
          have hf_prop := (Finset.mem_filter.mp hfF).2
          have hPgi : P (i.val + 2) = true := hf_prop.2 i hfi
          have hleM : i.val + 2 ≤ M := by
            by_contra hgt; rw [hPmax (i.val + 2) (by omega)] at hPgi; exact Bool.false_ne_true hPgi
          have hu := factor_high_unique_gen (by omega : n < (Y + 1) ^ 2) f hf_prop.1 hfi hhigh
          have hdvd : i.val + 2 ∣ n := by
            have h1 : (i.val + 2) ^ (f i).val ∣ ∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val :=
              Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
            rw [hu.1, pow_one, hf_prop.1] at h1; exact h1
          exact ⟨i.val + 2, ⟨⟨hhigh, hleM⟩, hPgi, hdvd⟩, hf1, ⟨i, rfl, hu.1⟩⟩
        · rintro ⟨_, _, hf1, _⟩; exact hf1
      · intro g1 hg1 g2 hg2 hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [Finset.mem_filter] at hf1 hf2
        rcases hf1.2 with ⟨i1, hi1g, hfi1⟩
        rcases hf2.2 with ⟨i2, hi2g, hfi2⟩
        have hfF := (Finset.mem_filter.mp hf1.1).2
        have hY1 : Y < i1.val + 2 := by rw [hi1g]; exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hg1).1).1
        have hY2' : Y < i2.val + 2 := by rw [hi2g]; exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hg2).1).1
        have hu := factor_high_unique_gen (by omega : n < (Y + 1) ^ 2) f (Finset.mem_filter.mp (Finset.mem_filter.mp hf1.1).1).2.1 (by omega) hY1
        by_cases heq : i1 = i2
        · subst heq; exact hne (hi1g.symm.trans hi2g)
        · have := hu.2 i2 (Ne.symm heq) (by omega); omega
    rw [hF1_eq]
    have hcard1 : ∀ g ∈ G, (F1.filter (fun f => ∃ i : Fin (n - 1), i.val + 2 = g ∧ (f i).val = 1)).card = 1 := by
      intro g hg
      simp only [G, Finset.mem_filter, Finset.mem_Ioc] at hg
      rcases hg with ⟨⟨hgY, hgM⟩, hPg, hgdvd⟩
      have hg_le_n : g ≤ n := Nat.le_of_dvd (by omega) hgdvd
      have hq_pos : 1 ≤ n / g := Nat.div_pos hg_le_n (by omega)
      have hq_le_Y : n / g ≤ Y := by
        by_contra hgt; push Not at hgt
        have h1 : (Y + 1) ^ 2 ≤ g * (n / g) := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hgdvd] at h1; omega
      have hq_lt : ∀ p : ℕ, (n / g).factorization p < n + 1 := fun p => by
        by_cases hp : p.Prime
        · have h1 : p ^ (n / g).factorization p ≤ n / g := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (n / g) p)
          have h2 : 2 ^ (n / g).factorization p ≤ n / g := (Nat.pow_le_pow_left hp.two_le _).trans h1
          have h3 : (n / g).factorization p < 2 ^ (n / g).factorization p := Nat.lt_two_pow_self
          have h4 : n / g ≤ n := Nat.div_le_self n g
          omega
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega
      let i0 : Fin (n - 1) := ⟨g - 2, by omega⟩
      let f0 : Fin (n - 1) → Fin (n + 1) := fun i =>
        if i = i0 then ⟨1, by omega⟩ else ⟨(n / g).factorization (i.val + 2), hq_lt (i.val + 2)⟩
      have hprod_f0 : (∏ i : Fin (n - 1), (i.val + 2) ^ (f0 i).val) = n := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi0_val : (i0.val + 2) ^ (f0 i0).val = g := by
          dsimp only [f0, i0]; simp; omega
        rw [hi0_val]
        have hrest : (∏ i ∈ (Finset.univ : Finset (Fin (n - 1))).erase i0, (i.val + 2) ^ (f0 i).val) = n / g := by
          have hprod_q : (n / g).factorization.prod (fun p k => p ^ k) = n / g :=
            Nat.prod_factorization_pow_eq_self (by omega)
          rw [Finsupp.prod] at hprod_q
          have hsupp : (n / g).factorization.support ⊆ Finset.Icc 2 Y := fun p hp => by
            have hpm : p ∈ (n / g).primeFactors := by rwa [← Nat.support_factorization]
            have hp' := Nat.prime_of_mem_primeFactors hpm
            have hdvd := Nat.dvd_of_mem_primeFactors hpm
            exact Finset.mem_Icc.mpr ⟨hp'.two_le, (Nat.le_of_dvd (by omega) hdvd).trans hq_le_Y⟩
          have hq1 : ∏ p ∈ Finset.Icc 2 Y, p ^ (n / g).factorization p = n / g := by
            rw [← Finset.prod_subset hsupp (fun p _ hp => by
              rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
            exact hprod_q
          rw [← hq1]
          have hsub_er : (Finset.univ.erase i0).filter (fun i : Fin (n - 1) => i.val + 2 ≤ Y) ⊆ Finset.univ.erase i0 :=
            Finset.filter_subset _ _
          have hzero_hi : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))).erase i0,
              i ∉ (Finset.univ.erase i0).filter (fun i : Fin (n - 1) => i.val + 2 ≤ Y) →
              (i.val + 2) ^ (f0 i).val = 1 := by
            intro i hi hnot
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            have hgtY : Y < i.val + 2 := by
              simp only [Finset.mem_filter] at hnot; push Not at hnot; exact hnot hi
            have hfac0 : (n / g).factorization (i.val + 2) = 0 := by
              by_cases hpr : (i.val + 2).Prime
              · apply Nat.factorization_eq_zero_of_not_dvd
                intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
              · exact Nat.factorization_eq_zero_of_not_prime _ hpr
            dsimp only [f0]; simp only [hne, ↓reduceIte, hfac0, pow_zero]
          rw [← Finset.prod_subset hsub_er hzero_hi]
          apply Finset.prod_bij (fun (i : Fin (n - 1)) _ => i.val + 2)
          · intro i hi
            simp only [Finset.mem_filter] at hi
            exact Finset.mem_Icc.mpr ⟨by omega, hi.2⟩
          · intro a _ b _ h; exact Fin.ext (by omega)
          · intro p hp
            simp only [Finset.mem_Icc] at hp
            refine ⟨⟨p - 2, by omega⟩, ?_, show p - 2 + 2 = p by omega⟩
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega, show p - 2 + 2 ≤ Y by omega⟩
          · intro i hi
            have hne : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
            dsimp only [f0]; simp only [hne, ↓reduceIte]
        rw [hrest, Nat.mul_div_cancel' hgdvd]
      rw [Finset.card_eq_one]
      refine ⟨f0, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton, F1, F, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hprod, hP⟩, _⟩, ⟨i1, hi1g, hfi1⟩⟩
        have hi1_eq : i1 = i0 := Fin.ext (by dsimp only [i0]; omega)
        subst hi1_eq
        have hu := factor_high_unique_gen (by omega : n < (Y + 1) ^ 2) f hprod (by omega) (show i0.val + 2 > Y by dsimp only [i0]; omega)
        have hq_prod : (∏ j ∈ (Finset.univ : Finset (Fin (n - 1))).erase i0, (j.val + 2) ^ (f j).val) = n / g := by
          have hsp := Finset.mul_prod_erase Finset.univ (fun j : Fin (n - 1) => (j.val + 2) ^ (f j).val) (Finset.mem_univ i0)
          rw [hprod] at hsp
          have hi0v : (i0.val + 2) ^ (f i0).val = g := by rw [hfi1, pow_one]; dsimp only [i0]; omega
          rw [hi0v] at hsp
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (hsp.trans (Nat.mul_div_cancel' hgdvd).symm)
        ext j
        by_cases hj : j = i0
        · subst hj; dsimp only [f0]; simp [hfi1]
        · dsimp only [f0]; simp only [hj, ↓reduceIte]
          have hfac := congrArg (fun m => m.factorization (j.val + 2)) hq_prod
          rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ (by omega)), finsupp_sum_apply] at hfac
          rw [Finset.sum_eq_single j] at hfac
          · by_cases hfj : (f j).val = 0
            · simp only [hfj, pow_zero, Nat.factorization_one, Finsupp.zero_apply] at hfac
              rw [hfj]; exact hfac
            · have hjY : j.val + 2 ≤ Y := hu.2 j hj hfj
              have hPj : P (j.val + 2) = true := hP j hfj
              rw [hPY (j.val + 2) hjY] at hPj
              have hpj : (j.val + 2).Prime := of_decide_eq_true hPj
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpj.factorization_self, mul_one] at hfac
              exact hfac
          · intro k hk hkj
            by_cases hfk : (f k).val = 0
            · simp [hfk]
            · have hki0 : k ≠ i0 := (Finset.mem_erase.mp hk).1
              have hkY : k.val + 2 ≤ Y := hu.2 k hki0 hfk
              have hPk : P (k.val + 2) = true := hP k hfk
              rw [hPY (k.val + 2) hkY] at hPk
              have hpk : (k.val + 2).Prime := of_decide_eq_true hPk
              have hne : k.val + 2 ≠ j.val + 2 := fun h => hkj (Fin.ext (by omega))
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.Prime.factorization hpk, Finsupp.single_apply]
              simp only [hne, ↓reduceIte, mul_zero]
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hnot
      · rintro rfl
        refine ⟨⟨⟨hprod_f0, fun j hj => ?_⟩, ?_⟩, ⟨i0, by dsimp only [i0]; omega, by dsimp only [f0]; simp⟩⟩
        · by_cases hji : j = i0
          · subst hji; have : i0.val + 2 = g := by dsimp only [i0]; omega
            rw [this]; exact hPg
          · dsimp only [f0] at hj; simp only [hji, ↓reduceIte] at hj
            have hne0 : (n / g).factorization (j.val + 2) ≠ 0 := hj
            have hmem : j.val + 2 ∈ (n / g).primeFactors := by
              simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne0
            have hpr : (j.val + 2).Prime := Nat.prime_of_mem_primeFactors hmem
            have hdvd : j.val + 2 ∣ n / g := Nat.dvd_of_mem_primeFactors hmem
            have hjY : j.val + 2 ≤ Y := (Nat.le_of_dvd (by omega) hdvd).trans hq_le_Y
            rw [hPY (j.val + 2) hjY]; exact decide_eq_true hpr
        · intro hall
          have := hall i0 (by dsimp only [f0]; simp)
          dsimp only [i0] at this; omega
    rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one]
  -- Split G into composite g (S_+) and prime g (P g = true ∧ g.Prime)
  let Gcomp := (Finset.Ioc Y M).filter (fun g => P g = true ∧ ¬ g.Prime ∧ g ∣ n)
  let Gpr := (Finset.Ioc Y M).filter (fun g => P g = true ∧ g.Prime ∧ g ∣ n)
  let Mpr := (Finset.Ioc Y M).filter (fun p => P p = false ∧ p.Prime ∧ p ∣ n)
  let Apr := (Finset.Ioc Y M).filter (fun p => p.Prime ∧ p ∣ n)
  have hG_split : G.card = Gcomp.card + Gpr.card := by
    have hdisj : Disjoint Gcomp Gpr := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Gcomp, Gpr, Finset.mem_filter] at h1 h2; exact h1.2.2.1 h2.2.2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext g; simp only [G, Gcomp, Gpr, Finset.mem_union, Finset.mem_filter]; tauto
  have hApr_split : Apr.card = Gpr.card + Mpr.card := by
    have hdisj : Disjoint Gpr Mpr := by
      rw [Finset.disjoint_left]; intro g h1 h2
      simp only [Gpr, Mpr, Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; simp at h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext g; simp only [Apr, Gpr, Mpr, Finset.mem_union, Finset.mem_filter]
    cases h : P g <;> simp
  -- Show F0.card + Apr.card = if M < n ∧ n.Prime then 0 else 1
  have hbase : F0.card + Apr.card = if M < n ∧ n.Prime then 0 else 1 := by
    rw [hF0]
    by_cases hsm : ∀ p : ℕ, p ∈ n.primeFactors → p ≤ Y
    · have hnot : ¬ (M < n ∧ n.Prime) := by
        rintro ⟨hnM, hnp⟩
        have := hsm n (Nat.mem_primeFactors.mpr ⟨hnp, dvd_refl n, by omega⟩)
        omega
      have hApr0 : Apr.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp; simp only [Finset.mem_Ioc] at hp
        rintro ⟨hpp, hpdvd⟩
        have := hsm p (Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, by omega⟩)
        omega
      simp only [hnot, ↓reduceIte, hApr0, Nat.add_zero]
      exact ite_eq_left_iff.mpr fun h => absurd hsm h
    · push Not at hsm
      rcases hsm with ⟨p0, hp0mem, hp0Y⟩
      have hp0_pr : p0.Prime := Nat.prime_of_mem_primeFactors hp0mem
      have hp0_dvd : p0 ∣ n := Nat.dvd_of_mem_primeFactors hp0mem
      have hnot_sm : ¬ ∀ p : ℕ, p ∈ n.primeFactors → p ≤ Y := fun h => by have := h p0 hp0mem; omega
      simp only [hnot_sm, ↓reduceIte, Nat.zero_add]
      by_cases hp0M : M < p0
      · have hnp0 : n = p0 := by
          rcases hp0_dvd with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by by_contra h0; simp [show q = 0 by omega] at hq; omega
          have hqlt2 : q < 2 := by by_contra hge2; nlinarith
          have : q = 1 := by omega
          rw [hq, this, mul_one]
        have hcond : M < n ∧ n.Prime := by rw [hnp0]; exact ⟨hp0M, hp0_pr⟩
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q hq; simp only [Finset.mem_Ioc] at hq
        rintro ⟨hqp, hqdvd⟩
        rw [hnp0] at hqdvd
        have := (Nat.prime_dvd_prime_iff_eq hqp hp0_pr).mp hqdvd
        omega
      · have hp0_leM : p0 ≤ M := by omega
        have hnot : ¬ (M < n ∧ n.Prime) := by
          rintro ⟨hnM, hnp⟩
          have := (Nat.prime_dvd_prime_iff_eq hp0_pr hnp).mp hp0_dvd
          omega
        simp only [hnot, ↓reduceIte]
        rw [Finset.card_eq_one]
        refine ⟨p0, ?_⟩
        ext q
        simp only [Apr, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hqY, _⟩, hqp, hqdvd⟩
          by_contra hne
          have hmul : p0 * q ∣ n := (Nat.Coprime.mul_dvd_of_dvd_of_dvd
            ((Nat.coprime_primes hp0_pr hqp).mpr (Ne.symm hne)) hp0_dvd hqdvd)
          have hle : p0 * q ≤ n := Nat.le_of_dvd (by omega) hmul
          have hbig : (Y + 1) ^ 2 ≤ p0 * q := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        · rintro rfl; exact ⟨⟨hp0Y, hp0_leM⟩, hp0_pr, hp0_dvd⟩
  rw [hd_eq, hsplit, hF1, hG_split]
  have hcast : (F0.card : ℤ) + (Apr.card : ℤ) = if M < n ∧ n.Prime then (0 : ℤ) else 1 := by
    have hZ : ((F0.card + Apr.card : ℕ) : ℤ) = ((if M < n ∧ n.Prime then 0 else 1 : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hbase
    rw [Nat.cast_add] at hZ
    rw [hZ]
    split_ifs <;> norm_num
  have hAprZ : (Apr.card : ℤ) = (Gpr.card : ℤ) + (Mpr.card : ℤ) := by exact_mod_cast hApr_split
  push_cast
  linarith

/-! ### Part 4: Self-contained SB4 step lemma on (M, 2M] -/

lemma dQ_step {M : ℕ} (P Q : ℕ → Bool)
    (hPQ : ∀ n : ℕ, n ≤ M → Q n = P n) (hPmax : ∀ n : ℕ, M < n → P n = false)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * M) :
    dP Q n = dP P n + if M < n ∧ Q n = true then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  let FQ := (Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
    (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧ ∀ i, (f i).val ≠ 0 → Q (i.val + 2))
  let FP := (Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
    (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧ ∀ i, (f i).val ≠ 0 → P (i.val + 2))
  have hdQ : dP Q n = FQ.card := by unfold dP; simp only [hn0, ↓reduceIte, FQ]
  have hdP : dP P n = FP.card := by unfold dP; simp only [hn0, ↓reduceIte, FP]
  rw [hdQ, hdP]
  have hsub : FP ⊆ FQ := by
    intro f hf
    simp only [FP, FQ, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨hf.1, fun i hi => ?_⟩
    have hPi := hf.2 i hi
    have hleM : i.val + 2 ≤ M := by
      by_contra hgt; rw [hPmax _ (by omega)] at hPi; exact Bool.false_ne_true hPi
    rw [hPQ _ hleM]; exact hPi
  have hsq : 2 * M < (M + 1) ^ 2 := by nlinarith
  split_ifs with hQn
  · have hMn : M < n := hQn.1
    let i0 : Fin (n - 1) := ⟨n - 2, by omega⟩
    let f0 : Fin (n - 1) → Fin (n + 1) := fun i => if i = i0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hf0_Q : f0 ∈ FQ := by
      simp only [FQ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [Finset.prod_eq_single i0]
        · dsimp only [f0, i0]; simp; omega
        · intro j _ hji; dsimp only [f0]; simp [hji]
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      · by_cases hj : i = i0
        · subst hj; have : i0.val + 2 = n := by dsimp only [i0]; omega
          rw [this]; exact hQn.2
        · dsimp only [f0] at hi; simp [hj] at hi
    have hf0_notP : f0 ∉ FP := by
      intro hmem
      have hPi := (Finset.mem_filter.mp hmem).2.2 i0 (by dsimp only [f0]; simp)
      have : i0.val + 2 = n := by dsimp only [i0]; omega
      rw [this, hPmax n hMn] at hPi; exact Bool.false_ne_true hPi
    have hEq : FQ = insert f0 FP := by
      ext f; simp only [Finset.mem_insert]
      constructor
      · intro hf
        by_cases hall : ∀ i : Fin (n - 1), (f i).val ≠ 0 → i.val + 2 ≤ M
        · right
          simp only [FP, FQ, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact ⟨hf.1, fun i hi => by rw [← hPQ _ (hall i hi)]; exact hf.2 i hi⟩
        · left
          push Not at hall
          rcases hall with ⟨i, hfi, hhigh⟩
          have hf_prop := (Finset.mem_filter.mp hf).2
          have hu := factor_high_unique_gen (by omega : n < (M + 1) ^ 2) f hf_prop.1 hfi hhigh
          have hall0 : ∀ j : Fin (n - 1), j ≠ i → (f j).val = 0 := fun j hji => by
            by_contra hj
            have hjmem : j ∈ (Finset.univ : Finset (Fin (n - 1))).erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hsplit := Finset.mul_prod_erase Finset.univ (fun k : Fin (n - 1) => (k.val + 2) ^ (f k).val) (Finset.mem_univ i)
            rw [hf_prop.1] at hsplit
            have hrest : (j.val + 2) ^ (f j).val ≤ ∏ k ∈ Finset.univ.erase i, (k.val + 2) ^ (f k).val :=
              Finset.single_le_prod (fun k _ => Nat.one_le_pow (f k).val (k.val + 2) (by omega)) hjmem
            have hgi : M + 1 ≤ (i.val + 2) ^ (f i).val := by rw [hu.1, pow_one]; omega
            have hgj : 2 ≤ (j.val + 2) ^ (f j).val := by
              have h1 : 1 ≤ (f j).val := by omega
              calc 2 ≤ j.val + 2 := by omega
                _ = (j.val + 2) ^ 1 := (pow_one _).symm
                _ ≤ (j.val + 2) ^ (f j).val := Nat.pow_le_pow_right (by omega) h1
            have : (M + 1) * 2 ≤ n := by
              calc (M + 1) * 2 ≤ (i.val + 2) ^ (f i).val * (j.val + 2) ^ (f j).val := Nat.mul_le_mul hgi hgj
                _ ≤ (i.val + 2) ^ (f i).val * ∏ k ∈ Finset.univ.erase i, (k.val + 2) ^ (f k).val :=
                    Nat.mul_le_mul_left _ hrest
                _ = n := hsplit
            omega
          have hn_eq : i.val + 2 = n := by
            have h1 := hf_prop.1
            rw [Finset.prod_eq_single i (fun j _ hji => by rw [hall0 j hji, pow_zero])
              (fun hnot => absurd (Finset.mem_univ i) hnot), hu.1, pow_one] at h1
            exact h1
          have hi_eq : i = i0 := Fin.ext (by dsimp only [i0]; omega)
          subst hi_eq
          ext j
          by_cases hj : j = i0
          · subst hj; dsimp only [f0]; simp [hu.1]
          · dsimp only [f0]; simp [hj, hall0 j hj]
      · rintro (rfl | hf)
        · exact hf0_Q
        · exact hsub hf
    rw [hEq, Finset.card_insert_of_notMem hf0_notP]
  · suffices hEq : FQ = FP by rw [hEq]; rfl
    ext f
    constructor
    · intro hf
      simp only [FQ, FP, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      refine ⟨hf.1, fun i hi => ?_⟩
      by_cases hleM : i.val + 2 ≤ M
      · rw [← hPQ _ hleM]; exact hf.2 i hi
      · have hu := factor_high_unique_gen (by omega : n < (M + 1) ^ 2) f hf.1 hi (by omega)
        have hall0 : ∀ j : Fin (n - 1), j ≠ i → (f j).val = 0 := fun j hji => by
          by_contra hj
          have hjmem : j ∈ (Finset.univ : Finset (Fin (n - 1))).erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hsplit := Finset.mul_prod_erase Finset.univ (fun k : Fin (n - 1) => (k.val + 2) ^ (f k).val) (Finset.mem_univ i)
          rw [hf.1] at hsplit
          have hrest : (j.val + 2) ^ (f j).val ≤ ∏ k ∈ Finset.univ.erase i, (k.val + 2) ^ (f k).val :=
            Finset.single_le_prod (fun k _ => Nat.one_le_pow (f k).val (k.val + 2) (by omega)) hjmem
          have hgi : M + 1 ≤ (i.val + 2) ^ (f i).val := by rw [hu.1, pow_one]; omega
          have hgj : 2 ≤ (j.val + 2) ^ (f j).val :=
            calc 2 ≤ j.val + 2 := by omega
              _ = (j.val + 2) ^ 1 := (pow_one _).symm
              _ ≤ (j.val + 2) ^ (f j).val := Nat.pow_le_pow_right (by omega) (by omega)
          have : (M + 1) * 2 ≤ n := (Nat.mul_le_mul hgi hgj).trans ((Nat.mul_le_mul_left _ hrest).trans hsplit.le)
          omega
        have hn_eq : i.val + 2 = n := by
          have h1 := hf.1
          rw [Finset.prod_eq_single i (fun j _ hji => by rw [hall0 j hji, pow_zero])
            (fun hnot => absurd (Finset.mem_univ i) hnot), hu.1, pow_one] at h1
          exact h1
        have hQi := hf.2 i hi
        rw [hn_eq] at hQi
        exact absurd ⟨by omega, hQi⟩ hQn
    · exact fun hf => hsub hf

lemma LP_step {M : ℕ} (P Q : ℕ → Bool)
    (hPQ : ∀ n : ℕ, n ≤ M → Q n = P n) (hPmax : ∀ n : ℕ, M < n → P n = false)
    {n : ℕ} (hn2 : n ≤ 2 * M) :
    LP Q n = LP P n + if M < n ∧ Q n = true then Real.log (n : ℝ) else 0 := by
  unfold LP
  have hterm : ∀ p ∈ Finset.Icc 2 n,
      (if Q p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0 then Real.log p else 0) =
      (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0 then Real.log p else 0) +
      (if p = n ∧ M < n ∧ Q n = true then Real.log n else 0) := by
    intro p hp
    simp only [Finset.mem_Icc] at hp
    by_cases hleM : p ≤ M
    · have hne : p ≠ n ∨ ¬ M < n := by omega
      have hcond : ¬ (p = n ∧ M < n ∧ Q n = true) := by rintro ⟨rfl, hMn, _⟩; omega
      simp only [hPQ p hleM, hcond, ↓reduceIte, add_zero]
    · have hpM : M < p := by omega
      have hPp : P p = false := hPmax p hpM
      by_cases hpn : p = n
      · subst hpn
        have hpow1 : 0 < ((Finset.Icc 1 p).filter (fun k : ℕ => p ^ k = p)).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, pow_one p⟩⟩
        by_cases hQp : Q p = true
        · simp [hPp, hQp, hpow1, hpM]
        · simp [hPp, hQp, hpM]
      · have hno : ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k hk; simp only [Finset.mem_Icc] at hk
          intro hpk
          rcases eq_or_lt_of_le hk.1 with rfl | hk2
          · rw [pow_one] at hpk; exact hpn hpk
          · have h2 : (M + 1) ^ 2 ≤ p ^ k :=
              (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) hk2)
            have : 2 * M < (M + 1) ^ 2 := by nlinarith
            omega
        simp [hPp, hno, hpn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  by_cases hcond : M < n ∧ Q n = true
  · have hn_mem : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single n (fun p _ hpn => by simp [hpn]) (fun hnot => absurd hn_mem hnot)]
    simp [hcond]
  · simp only [hcond, ↓reduceIte]
    apply Finset.sum_eq_zero; intro p _
    simp

lemma SF_step {M : ℕ} (P Q : ℕ → Bool)
    (hPQ : ∀ n : ℕ, n ≤ M → Q n = P n) (hPmax : ∀ n : ℕ, M < n → P n = false) :
    SF (LP Q) (2 * M) - SF (LP P) (2 * M) =
      2 * ∑ n ∈ (Finset.Ioc M (2 * M)).filter (fun n => Q n = true),
        Real.log (n : ℝ) * ∑ a ∈ Finset.Icc 1 (2 * M - n), (LP P a - 1) := by
  let J := (Finset.Ioc M (2 * M)).filter (fun n => Q n = true)
  let δ : ℕ → ℝ := fun n => if n ∈ J then Real.log (n : ℝ) else 0
  have hL : ∀ n ∈ Finset.Icc 1 (2 * M), LP Q n - 1 = (LP P n - 1) + δ n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    rw [LP_step P Q hPQ hPmax hn.2]
    dsimp only [δ, J]
    have hiff : n ∈ (Finset.Ioc M (2 * M)).filter (fun n => Q n = true) ↔ M < n ∧ Q n = true := by
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hn.2⟩, h2⟩
    by_cases hc : M < n ∧ Q n = true
    · simp only [hc.1, hc.2, and_self, hiff.mpr hc, ↓reduceIte]; ring
    · have hnot : n ∉ (Finset.Ioc M (2 * M)).filter (fun n => Q n = true) := fun h => hc (hiff.mp h)
      simp only [hc, hnot, ↓reduceIte]; ring
  have htri_swap : ∀ f g : ℕ → ℝ,
      (∑ a ∈ Finset.Icc 1 (2 * M), f a * ∑ b ∈ Finset.Icc 1 (2 * M - a), g b) =
      ∑ a ∈ Finset.Icc 1 (2 * M), g a * ∑ b ∈ Finset.Icc 1 (2 * M - a), f b := by
    intro f g
    have hrewrite : ∀ u v : ℕ → ℝ,
        (∑ a ∈ Finset.Icc 1 (2 * M), u a * ∑ b ∈ Finset.Icc 1 (2 * M - a), v b) =
        ∑ a ∈ Finset.Icc 1 (2 * M), ∑ b ∈ Finset.Icc 1 (2 * M), if a + b ≤ 2 * M then u a * v b else 0 := by
      intro u v
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
    rw [hrewrite f g, hrewrite g f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Nat.add_comm a b, mul_comm]
  have hSsplit : SF (LP Q) (2 * M) - SF (LP P) (2 * M) =
      (∑ a ∈ Finset.Icc 1 (2 * M), δ a * ∑ b ∈ Finset.Icc 1 (2 * M - a), (LP P b - 1)) +
      (∑ a ∈ Finset.Icc 1 (2 * M), (LP P a - 1) * ∑ b ∈ Finset.Icc 1 (2 * M - a), δ b) +
      (∑ a ∈ Finset.Icc 1 (2 * M), δ a * ∑ b ∈ Finset.Icc 1 (2 * M - a), δ b) := by
    unfold SF
    have hQ : (∑ a ∈ Finset.Icc 1 (2 * M), (LP Q a - 1) * ∑ b ∈ Finset.Icc 1 (2 * M - a), (LP Q b - 1)) =
        ∑ a ∈ Finset.Icc 1 (2 * M), ((LP P a - 1) + δ a) *
          ∑ b ∈ Finset.Icc 1 (2 * M - a), ((LP P b - 1) + δ b) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hL a ha]
      congr 1
      refine Finset.sum_congr rfl fun b hb => hL b (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, by have := (Finset.mem_Icc.mp hb).2; omega⟩)
    rw [hQ]
    simp_rw [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  have hCzero : (∑ a ∈ Finset.Icc 1 (2 * M), δ a * ∑ b ∈ Finset.Icc 1 (2 * M - a), δ b) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    by_cases haJ : a ∈ J
    · have hinner : ∑ b ∈ Finset.Icc 1 (2 * M - a), δ b = 0 := by
        apply Finset.sum_eq_zero; intro b hb
        have haM : M < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp haJ).1).1
        have hbM : b ≤ M := by have := (Finset.mem_Icc.mp hb).2; omega
        have hbnot : b ∉ J := fun h => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1; omega
        simp [δ, hbnot]
      rw [hinner, mul_zero]
    · simp [δ, haJ]
  have hAeq : (∑ a ∈ Finset.Icc 1 (2 * M), δ a * ∑ b ∈ Finset.Icc 1 (2 * M - a), (LP P b - 1)) =
      ∑ n ∈ J, Real.log (n : ℝ) * ∑ a ∈ Finset.Icc 1 (2 * M - n), (LP P a - 1) := by
    have hsub : J ⊆ Finset.Icc 1 (2 * M) := fun n hn => by
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    rw [← Finset.sum_subset hsub (fun x _ hxJ => by simp [δ, hxJ])]
    exact Finset.sum_congr rfl fun n hn => by simp [δ, hn]
  rw [hSsplit, htri_swap (fun a => LP P a - 1) δ, hCzero, hAeq]
  ring

/-! ### Part 5: Auxiliary numeric inequalities and block sum lemmas -/

lemma rpow_fifth_ge_pow3 {k : ℕ} {x : ℝ} (hx : ((2 ^ (19 * k) : ℕ) : ℝ) < x) :
    ((2 ^ (3 * k) : ℕ) : ℝ) ≤ x ^ ((1 / 5 : ℚ) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ ((2 ^ (19 * k) : ℕ) : ℝ) by positivity]
  have h15 : ((2 ^ (3 * k) : ℕ) : ℝ) ^ (5 : ℝ) ≤ x := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : (2 ^ (3 * k)) ^ 5 ≤ 2 ^ (19 * k) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : (((2 ^ (3 * k)) ^ 5 : ℕ) : ℝ) ≤ ((2 ^ (19 * k) : ℕ) : ℝ) := by exact_mod_cast hpow
    rw [Nat.cast_pow] at hcast
    linarith
  have hq : ((1 / 5 : ℚ) : ℝ) = (5 : ℝ)⁻¹ := by norm_num
  rw [hq]
  have hmono := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((2 ^ (3 * k) : ℕ) : ℝ) ^ (5 : ℝ)) h15 (by norm_num : (0 : ℝ) ≤ (5 : ℝ)⁻¹)
  rw [← Real.rpow_mul (by positivity), show (5 : ℝ) * (5 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one] at hmono
  exact hmono

lemma block_count_diff_le {ι : Type*} (s : Finset ι) (A B : ι → Finset ℕ) (lo hi : ι → ℕ)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) (fun i => Finset.Icc (lo i) (hi i)))
    (hAsub : ∀ i ∈ s, A i ⊆ Finset.Icc (lo i) (hi i))
    (hBsub : ∀ i ∈ s, B i ⊆ Finset.Icc (lo i) (hi i))
    (hcard : ∀ i ∈ s, (A i).card = (B i).card)
    (C : ℕ) (hC : ∀ i ∈ s, (A i).card ≤ C) (Z : ℕ) :
    |((∑ i ∈ s, (((A i).filter (· ≤ Z)).card : ℤ)) - (∑ i ∈ s, (((B i).filter (· ≤ Z)).card : ℤ)))| ≤ (C : ℤ) := by
  rw [← Finset.sum_sub_distrib]
  by_cases hex : ∃ i0 ∈ s, Z ∈ Finset.Icc (lo i0) (hi i0)
  · rcases hex with ⟨i0, hi0, hZi0⟩
    have hother : ∀ i ∈ s, i ≠ i0 →
        (((A i).filter (· ≤ Z)).card : ℤ) - (((B i).filter (· ≤ Z)).card : ℤ) = 0 := by
      intro i his hne
      have hnot : Z ∉ Finset.Icc (lo i) (hi i) := by
        intro hmem
        have hd := hdisj (Finset.mem_coe.mpr his) (Finset.mem_coe.mpr hi0) hne
        exact (Finset.disjoint_left.mp hd hmem) hZi0
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · have hA0 : (A i).filter (· ≤ Z) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx
          have := (Finset.mem_Icc.mp (hAsub i his hx)).1; omega
        have hB0 : (B i).filter (· ≤ Z) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx
          have := (Finset.mem_Icc.mp (hBsub i his hx)).1; omega
        simp [hA0, hB0]
      · have hAall : (A i).filter (· ≤ Z) = A i := by
          rw [Finset.filter_eq_self]; intro x hx
          have := (Finset.mem_Icc.mp (hAsub i his hx)).2; omega
        have hBall : (B i).filter (· ≤ Z) = B i := by
          rw [Finset.filter_eq_self]; intro x hx
          have := (Finset.mem_Icc.mp (hBsub i his hx)).2; omega
        rw [hAall, hBall, hcard i his, sub_self]
    rw [Finset.sum_eq_single i0 hother (fun hnot => absurd hi0 hnot)]
    have hA_le : ((A i0).filter (· ≤ Z)).card ≤ C := (Finset.card_filter_le _ _).trans (hC i0 hi0)
    have hB_le : ((B i0).filter (· ≤ Z)).card ≤ C := (Finset.card_filter_le _ _).trans ((hcard i0 hi0).symm ▸ hC i0 hi0)
    rw [abs_le]
    omega
  · push Not at hex
    have hall0 : ∀ i ∈ s, (((A i).filter (· ≤ Z)).card : ℤ) - (((B i).filter (· ≤ Z)).card : ℤ) = 0 := by
      intro i hi
      have hnot := hex i hi
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · have hA0 : (A i).filter (· ≤ Z) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx
          have := (Finset.mem_Icc.mp (hAsub i hi hx)).1; omega
        have hB0 : (B i).filter (· ≤ Z) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x hx
          have := (Finset.mem_Icc.mp (hBsub i hi hx)).1; omega
        simp [hA0, hB0]
      · have hAall : (A i).filter (· ≤ Z) = A i := by
          rw [Finset.filter_eq_self]; intro x hx
          have := (Finset.mem_Icc.mp (hAsub i hi hx)).2; omega
        have hBall : (B i).filter (· ≤ Z) = B i := by
          rw [Finset.filter_eq_self]; intro x hx
          have := (Finset.mem_Icc.mp (hBsub i hi hx)).2; omega
        rw [hAall, hBall, hcard i hi, sub_self]
    rw [Finset.sum_eq_zero hall0, abs_zero]
    exact Int.natCast_nonneg C

lemma log_diff_le_div {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b : ℝ) - Real.log (a : ℝ) ≤ ((b - a : ℕ) : ℝ) / (a : ℝ) := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [← Real.log_div hbpos.ne' hapos.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
  have h2 : (b : ℝ) / (a : ℝ) - 1 = ((b - a : ℕ) : ℝ) / (a : ℝ) := by
    rw [Nat.cast_sub hab]; field_simp [hapos.ne']
  linarith

lemma exp_beats_quad (j : ℕ) :
    let k := j + 20
    (j : ℝ) * (4 * 441 * (k : ℝ) ^ 2) < ((4 ^ k : ℕ) : ℝ) := by
  intro k
  have hnat : j * (4 * 441 * k ^ 2) < 4 ^ k := by
    have hstep : ∀ t : ℕ, 20 ≤ t → 1764 * t ^ 3 < 4 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have hcub : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
            have h1 : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
            have h2 : m ^ 3 = m * m * m := by ring
            nlinarith
          calc 1764 * (m + 1) ^ 3 ≤ 1764 * (2 * m ^ 3) := Nat.mul_le_mul_left 1764 hcub
            _ = 2 * (1764 * m ^ 3) := by ring
            _ < 2 * 4 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
            _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_right _ (by norm_num)
            _ = 4 ^ (m + 1) := by rw [pow_succ, mul_comm]
    have h1 := hstep k (by dsimp only [k]; omega)
    have hjle : j ≤ k := by dsimp only [k]; omega
    calc j * (4 * 441 * k ^ 2) = 1764 * (j * k ^ 2) := by ring
      _ ≤ 1764 * (k * k ^ 2) := Nat.mul_le_mul_left 1764 (Nat.mul_le_mul_right _ hjle)
      _ = 1764 * k ^ 3 := by ring
      _ < 4 ^ k := h1
  exact_mod_cast hnat

end SB5Proof
