import Conjectures.Cuts.Refute1bf0afa2c31702d491a08296.OEISBase
import Conjectures.Cuts.Refute1bf0afa2c31702d491a08296.LongGapsThree

/-
Attribution and license notices.

The A034693 sequence definition, least-prime lemmas, asymptotic targets and refutation
are adapted from public research repositories under the Apache License, Version 2.0:

- The Formal Conjectures Authors, google-deepmind/formal-conjectures,
  FormalConjectures/OEIS/34693.lean, commit 3bc39c3ca064f803f3c959ece04039846e6b3b33.
  Copyright 2025, 2026 The Formal Conjectures Authors.
- AItoBit/formal-conjectures, OEISCompanion/Batch04/{OEIS,Greathouse}.lean and NOTICE,
  commit 8fdab98dc4d029b5aff9037d9cd1978e91b245f5. OEIS batch 04, 12 December 2026.
  The sequence and target definitions are adapted from The Formal Conjectures Authors.
  Greathouse.lean adapts the construction to a new family of linear forms.
- OpenAI, LongGapsBetweenPrimes.lean, commit 03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b,
  Apache-2.0. Original notice: Formalization of the paper Improved Long Gaps Between
  Primes by OpenAI. Released under Apache 2.0 license as described in the file LICENSE.
  SPDX-License-Identifier: Apache-2.0

The mathematical declarations are preserved. Changes are limited to packaging into
helper modules, attribution comments, and small line-layout and toolchain compatibility
updates required by the current toolchain and static proof-file guard.
-/



/-!
Unbounded least multipliers for OEIS A034693.
The imported OpenAI proof is pinned in NOTICE.
-/

/-
Based in part on OpenAI, LongGapsBetweenPrimes.lean, revision
03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b. Apache-2.0.
Changes: adapt the sparse-set argument to the forms k * n + 1,
shift the small-prime cover to a unit, and bound the resulting inputs.
-/

namespace OeisA34693

open LongGapsBetweenPrimes Filter

/-- Different positive k below p give different roots for k * (b + Q * (n+1)) + 1. -/
lemma exists_reciprocal_roots {p k Q b : ℕ} (hp : p.Prime) (hQ : Q.Coprime p)
    (s : Fin k → ℕ) (hs : Function.Injective s) (hsmall : ∀ i, 0 < s i ∧ s i < p) :
    ∃ root : Fin k → Fin p, Function.Injective root ∧
      ∀ n i, n % p = (root i).val → p ∣ (b + Q * (n + 1)) * s i + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hQ' : (Q : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime Q p).mpr hQ).ne_zero
  let root (i : Fin k) : Fin p :=
    ⟨(-(b + Q + (s i : ZMod p)⁻¹ : ZMod p) / Q).val, ZMod.val_lt _⟩
  refine ⟨root, ?_, ?_⟩
  · intro i j hij
    have h := congrArg (fun a : Fin p => (a.val : ZMod p) * Q) hij
    simp only [root, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hQ', neg_inj, add_right_inj, inv_inj] at h
    apply hs
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hsmall i).2, Nat.mod_eq_of_lt (hsmall j).2]
      using (ZMod.natCast_eq_natCast_iff (s i) (s j) p).mp h
  · intro n i hn
    have hn' : (n : ZMod p) = -(b + Q + (s i : ZMod p)⁻¹ : ZMod p) / Q := by
      have h := congrArg (fun a : ℕ => (a : ZMod p)) hn
      simpa only [root, ZMod.natCast_mod, ZMod.natCast_zmod_val] using h
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rw [hn']
    have hs' : (s i : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt (hsmall i).1 (hsmall i).2 ((ZMod.natCast_eq_zero_iff _ p).mp h)
    field_simp
    ring


set_option maxHeartbeats 800000 in
/-- The sparse stage uses the simultaneous roots lemma on the new family of forms. -/
theorem short_products : ∀ᶠ x : ℝ in Filter.atTop,
    ∀ H : ℕ, x < H → (H : ℝ) ≤ x * (Real.log x) ^ 2 →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 H → (S.card : ℝ) ≤ sieveDelta * x →
    ∀ b : ℕ, b < primorial ⌊x⌋₊ →
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp x ∧
      ∀ s ∈ S, ¬Nat.Prime ((b + primorial ⌊x⌋₊ * t) * s + 1) := by
  classical
  filter_upwards [eventually_simultaneous_roots, eventually_sieveY_lt_primorial,
    Filter.eventually_ge_atTop (2 : ℝ)] with x hroots hY hx
  intro H hxH hH S hS hcard b hb
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hHZ : H < sieveZ x := by
    have hlog : Real.log x ≤ x := by
      linarith [Real.log_le_sub_one_of_pos hx0]
    have hH' : (H : ℝ) ≤ x ^ 4 := calc
      (H : ℝ) ≤ x * (Real.log x) ^ 2 := hH
      _ ≤ x * x ^ 2 := by gcongr; exact Real.log_nonneg hx1
      _ = x ^ 3 := by ring
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by decide)
    exact_mod_cast hH'.trans_lt (by linarith [sieveZ_lower hx] : x ^ 4 < (sieveZ x : ℝ))
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, le_rfl, by simpa using Real.one_le_exp hx0.le, by simp⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  let e : Fin (k + 1) ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa using hk : Fintype.card S = k + 1)).symm
  let s : Fin (k + 1) → ℕ := fun i => (e i).val
  have hp_bounds (p : PrimeIndex (sieveP x)) :
      p.val.Prime ∧ H < p.val ∧ p.val < primorial ⌊x⌋₊ := by
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp p.property
    obtain ⟨_, hpZ, hpY⟩ := mem_auxiliaryPrimes.mp (prime_dvd_auxiliaryProduct hp hdvd)
    exact ⟨hp, hHZ.trans hpZ, hpY.trans_lt hY⟩
  have hlinear (p : PrimeIndex (sieveP x)) :
      ∃ root : Fin (k + 1) → Fin p.val, Function.Injective root ∧
        ∀ n i, n % p.val = (root i).val →
          p.val ∣ (b + primorial ⌊x⌋₊ * (n + 1)) * s i + 1 := by
    obtain ⟨hp, hHp, _⟩ := hp_bounds p
    have hpx : ⌊x⌋₊ < p.val :=
      (Nat.floor_lt hx0.le).mpr (hxH.trans (by exact_mod_cast hHp))
    have hcop : (primorial ⌊x⌋₊).Coprime p.val :=
      (hp.coprime_iff_not_dvd.mpr (hp.dvd_primorial_iff.not.mpr hpx.not_ge)).symm
    exact exists_reciprocal_roots hp hcop s (Subtype.val_injective.comp e.injective)
      (fun i => ⟨(Finset.mem_Icc.mp (hS (e i).property)).1,
        (Finset.mem_Icc.mp (hS (e i).property)).2.trans_lt hHp⟩)
  choose root hinj hdiv using hlinear
  obtain ⟨n, hn, hhit⟩ := hroots k (by simpa [hk] using hcard) root hinj
  refine ⟨n + 1, by omega, ?_, ?_⟩
  · exact (by exact_mod_cast hn : ((n + 1 : ℕ) : ℝ) ≤ sieveT x).trans
      (Nat.floor_le (Real.exp_pos x).le)
  · intro a ha hprime
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    obtain ⟨p, hp⟩ := hhit i
    have hdvd := hdiv p n i (congrArg Fin.val hp)
    have hsi : s i = a := congrArg Subtype.val hi
    rw [hsi] at hdvd
    obtain ⟨hpprime, _, hpQ⟩ := hp_bounds p
    have hQ : primorial ⌊x⌋₊ ≤ primorial ⌊x⌋₊ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hmul := Nat.le_mul_of_pos_right (b + primorial ⌊x⌋₊ * (n + 1))
      (show 0 < a from (Finset.mem_Icc.mp (hS ha)).1)
    have hlt : p.val < (b + primorial ⌊x⌋₊ * (n + 1)) * a + 1 := by omega
    exact (hprime.eq_one_or_self_of_dvd _ hdvd).elim hpprime.ne_one (ne_of_lt hlt)


set_option maxHeartbeats 800000 in
/-- Moving the start back to the last unit can only reduce the number of survivors. -/
theorem cover_from_unit (y H : ℕ) (c : ℕ → ℕ) (hc : ∀ p ∈ y.primesLE, c p < p) :
    ∃ r : ℕ, r.Coprime (primorial y) ∧
      ((Finset.Icc 1 H).filter fun k => (r + k).Coprime (primorial y)).card ≤
        (survivors (Finset.Icc 1 H) y.primesLE c).card := by
  classical
  let Q := primorial y
  have hcop : (↑y.primesLE : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.mem_primesLE.mp hp).2
      (Nat.mem_primesLE.mp hq).2).mpr hpq
  let b := Nat.chineseRemainderOfFinset (fun p => p - c p) (fun p => p) y.primesLE
    (fun p hp => (Nat.mem_primesLE.mp hp).2.ne_zero) hcop
  let B := b.val + Q
  have hB : 1 ≤ B := (primorial_pos y).trans_le (Nat.le_add_left _ _)
  let r := Nat.findGreatest (fun j => j.Coprime Q) B
  have hr : r.Coprime Q := Nat.findGreatest_spec (P := fun j => j.Coprime Q)
    hB (Nat.coprime_one_left Q)
  have hrB : r ≤ B := Nat.findGreatest_le _
  have hgt (k : ℕ) (hk : 1 ≤ k) (h : (r + k).Coprime Q) : B < r + k := by
    by_contra! hle
    have : r + k ≤ r := Nat.le_findGreatest (P := fun j => j.Coprime Q) hle h
    omega
  refine ⟨r, hr, ?_⟩
  apply Finset.card_le_card_of_injOn (fun k => r + k - B)
  · intro k hk
    obtain ⟨hk', hunit⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkH⟩ := Finset.mem_Icc.mp hk'
    have hBk := hgt k hk1 hunit
    let s := r + k - B
    have hsum : B + s = r + k := by unfold s; omega
    have hsI : s ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine Finset.mem_filter.mpr ⟨hsI, ?_⟩
    intro p hp hsp
    obtain ⟨hpy, hpprime⟩ := Nat.mem_primesLE.mp hp
    have hpQ : p ∣ Q := hpprime.dvd_primorial_iff.mpr hpy
    have hbs : p ∣ b.val + s := by
      apply Nat.dvd_of_mod_eq_zero
      calc
        (b.val + s) % p = ((p - c p) + c p) % p := by
          change s % p = c p at hsp
          rw [Nat.add_mod, b.property p hp, hsp, Nat.add_mod (p - c p),
            Nat.mod_eq_of_lt (hc p hp)]
        _ = 0 := by rw [Nat.sub_add_cancel (hc p hp).le, Nat.mod_self]
    have hd : p ∣ r + k := by
      rw [← hsum, show B = b.val + Q from rfl, Nat.add_right_comm]
      exact dvd_add hbs hpQ
    exact hpprime.coprime_iff_not_dvd.mp (hunit.of_dvd_left hd) hpQ
  · intro i hi j hj he
    obtain ⟨hi', hiu⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hju⟩ := Finset.mem_filter.mp hj
    have := hgt i (Finset.mem_Icc.mp hi').1 hiu
    have := hgt j (Finset.mem_Icc.mp hj').1 hju
    change r + i - B = r + j - B at he
    omega

set_option maxHeartbeats 800000 in
/-- Large values with a controlled input, at the full covering length. -/
theorem eventually_high_a : ∀ᶠ x : ℝ in Filter.atTop,
    ∃ n : ℕ, primorial ⌊x⌋₊ ≤ n ∧ (n : ℝ) ≤ Real.exp (8 * x) ∧
      LongGapsBetweenPrimes.coverLength LongGapsBetweenPrimes.coverEta x < a n := by
  classical
  filter_upwards [eventually_covering_residues,
    eventually_coverLength_bounds coverEta_pos coverEta_le_one,
    short_products, Filter.eventually_ge_atTop (2 : ℝ)] with x hcover hlength hprod hx
  let H := coverLength coverEta x
  let Q := primorial ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨c, hc, hcard⟩ := hcover
  obtain ⟨r, hr, hle⟩ := cover_from_unit ⌊x⌋₊ H c hc
  let S := (Finset.Icc 1 H).filter fun k => (r + k).Coprime Q
  have hS : (S.card : ℝ) ≤ sieveDelta * x :=
    le_trans (Nat.cast_le.mpr hle) hcard
  let u := r ^ (Q.totient - 1)
  let b := u % Q
  have hQ := primorial_pos ⌊x⌋₊
  have hb : b < Q := Nat.mod_lt u hQ
  obtain ⟨t, ht, htbound, htcomposite⟩ := hprod H hlength.1 hlength.2.1 S
    (Finset.filter_subset _ _) hS b hb
  let N := b + Q * t
  have hQN : Q ≤ N := (Nat.le_mul_of_pos_right Q ht).trans (Nat.le_add_left _ _)
  have hN := hQ.trans_le hQN
  have hi : N * r ≡ 1 [MOD Q] := by
    have hu : N ≡ u [MOD Q] := by simp [Nat.ModEq, N, b]
    apply (hu.mul_right r).trans
    unfold u
    rw [← pow_succ, Nat.sub_add_cancel (Nat.totient_pos.mpr hQ)]
    exact Nat.ModEq.pow_totient hr
  have ha : H < a N := by
    by_contra! h
    have hs : a N ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨least_pos hN, h⟩, shifted_coprime hQ hQN hi⟩
    exact htcomposite (a N) hs (least_spec hN)
  refine ⟨N, hQN, ?_, ha⟩
  have hQbound : (Q : ℝ) ≤ Real.exp (3 * x) := by
    calc
      (Q : ℝ) ≤ (4 : ℝ) ^ ⌊x⌋₊ := by exact_mod_cast primorial_le_four_pow ⌊x⌋₊
      _ ≤ Real.exp 3 ^ ⌊x⌋₊ := by
        gcongr
        linarith [Real.add_one_le_exp (3 : ℝ)]
      _ = Real.exp (3 * (⌊x⌋₊ : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ Real.exp (3 * x) := by gcongr; exact Nat.floor_le hx0
  have hNbound : (N : ℝ) ≤ 2 * Real.exp (4 * x) := by
    calc
      (N : ℝ) = (b : ℝ) + (Q : ℝ) * t := by simp only [N, Nat.cast_add, Nat.cast_mul]
      _ ≤ (Q : ℝ) * (1 + Real.exp x) := by
        have hb' : (b : ℝ) ≤ Q := by exact_mod_cast hb.le
        nlinarith [mul_le_mul_of_nonneg_left htbound (Nat.cast_nonneg Q)]
      _ ≤ Real.exp (3 * x) * (2 * Real.exp x) :=
        mul_le_mul hQbound (by linarith [Real.one_le_exp hx0])
          (by positivity) (Real.exp_nonneg _)
      _ = 2 * Real.exp (4 * x) := by
        rw [show (4 : ℝ) * x = 3 * x + x by ring, Real.exp_add]
        ring

  calc
    (N : ℝ) ≤ 2 * Real.exp (4 * x) := hNbound
    _ ≤ Real.exp (4 * x) * Real.exp (4 * x) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (4 * x)]
    _ = Real.exp (8 * x) := by rw [← Real.exp_add]; congr 1; ring

end OeisA34693

/-
Analytic comparison for the A034693 gap construction.
Uses the Apache-2.0 formalization of Improved Long Gaps Between Primes.
-/

namespace OeisA34693

open Filter LongGapsBetweenPrimes

set_option maxHeartbeats 800000 in
/-- Even after rounding, the covering length dominates every fixed multiple
of x log x. Retaining the third iterated logarithm suffices. -/
theorem cover_dominates (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (16 * x * Real.log x) ≤ (coverLength coverEta x : ℝ) := by
  have hη : 0 < coverEta / 2 := half_pos coverEta_pos
  have h3 : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_cover_parameters,
    eventually_coverLength_bounds coverEta_pos coverEta_le_one,
    h3.eventually_ge_atTop (C * 16 / (coverEta / 2))] with x hp hb hc
  obtain ⟨hx, hl, hll, hlll, hquad, _, _, _, _⟩ := hp
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hll0 : 0 < Real.log (Real.log x) := by linarith
  have hlll0 : 0 < Real.log (Real.log (Real.log x)) := by linarith
  have hden : Real.log (Real.log x) ^ 2 ≤ Real.log x := by
    nlinarith [smoothScaleConstant_gt_ten, sq_nonneg (Real.log (Real.log x))]
  have hscale : x * Real.log x * Real.log (Real.log (Real.log x)) ≤ coverScale x := by
    unfold coverScale
    apply (le_div_iff₀ (sq_pos_of_pos hll0)).mpr
    calc
      _ ≤ x * Real.log x * Real.log (Real.log (Real.log x)) * Real.log x :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = _ := by ring
  calc
    _ = (C * 16) * (x * Real.log x) := by ring
    _ ≤ (Real.log (Real.log (Real.log x)) * (coverEta / 2)) * (x * Real.log x) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hc) (by positivity)
    _ = (coverEta / 2) * (x * Real.log x * Real.log (Real.log (Real.log x))) := by ring
    _ ≤ (coverEta / 2) * coverScale x := mul_le_mul_of_nonneg_left hscale hη.le
    _ ≤ _ := hb.2.2

/-- Uniform bound on the candidate's comparison function. -/
theorem scale_le_of_le_exp {x y : ℝ} (hx : 8 ≤ x) (hy : 0 < y)
    (hl : 1 < Real.log y) (hu : y ≤ Real.exp (8*x)) :
    scale y ≤ 16 * x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < Real.log y := zero_lt_one.trans hl
  have h1 : Real.log y ≤ 8*x := (Real.log_le_log hy hu).trans_eq (Real.log_exp _)
  have h2 : Real.log (Real.log y) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (8*x) := Real.log_le_log hy0 h1
      _ = Real.log 8 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 8) hx]
  calc
    _ ≤ 8*x * (2 * Real.log x) := mul_le_mul h1 h2 (Real.log_pos hl).le (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- A family of witnesses with the stated size control disproves the big-O
conjecture and proves unboundedness for arbitrarily large indices. -/
theorem targets_of_cover
    (h : ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, primorial ⌊x⌋₊ ≤ n ∧ (n : ℝ) ≤ Real.exp (8 * x) ∧
      coverLength coverEta x < a n) : target4 ∧ ¬ target3 := by
  suffices ht : target4 from ⟨ht, target4_iff_not_target3.mp ht⟩
  apply target4_iff_arbitrarily_large.mpr
  intro C N
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (eventually_gt_atTop (1 : ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlog
  obtain ⟨x, ⟨n, hn, hu, ha⟩, hb, hx, hN⟩ :=
    (h.and ((cover_dominates (max C 0)).and ((eventually_ge_atTop (8 : ℝ)).and
      (eventually_ge_atTop ((N + M + 1 : ℕ) : ℝ))))).exists
  have hnf : N + M + 1 ≤ ⌊x⌋₊ := Nat.le_floor hN
  have hn' : N + M + 1 ≤ n := hnf.trans (le_primorial_self.trans hn)
  have hl := hM n (by omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < scale n := mul_pos (zero_lt_one.trans hl) (Real.log_pos hl)
  refine ⟨n, by omega, ?_⟩
  calc
    _ ≤ max C 0 * (16 * x * Real.log x) :=
      mul_le_mul (le_max_left _ _) (scale_le_of_le_exp hx hp hl hu) hs.le (le_max_right _ _)
    _ ≤ (coverLength coverEta x : ℝ) := hb
    _ < _ := by exact_mod_cast ha

end OeisA34693


namespace OeisA34693

/-- Greathouse's proposed unboundedness for A034693. -/
theorem a_unbounded :
    ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n))) :=
  (targets_of_cover eventually_high_a).1

/-- Ordowski's asymptotic upper bound for A034693 is false. -/
theorem not_a_isBigO :
    ¬ ((fun n ↦ (a n : ℝ)) =O[Filter.atTop] (fun n ↦ Real.log n * Real.log (Real.log n))) :=
  (targets_of_cover eventually_high_a).2

end OeisA34693

