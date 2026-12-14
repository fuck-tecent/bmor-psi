import Conjectures.Goldbach.ErdosSelfridge1975ConsecutiveProductNeverPower.SupportC

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (Apache-2.0).

Adapted from lefttosolve2/open-math-agents, commit
41949cf5a57a3e8bd5c63222e73e1ff314290a92,
proofs/Erdos137.erdos_137.variants.perfect_power.R1.H3.R1.H2.lean.
Strong valuation formalization: Genbox, PR 5357 (merge 98226adfec7b7eb3e58ec827182f018456efed38).
Full perfect-power assembly: YOHSUKE-TAKAHASHI, PR 6516
(merge fb9b6743108e13956aeaa6b03d5e8ca8d6d9a3c2), and subsequent project contributors.
Mathematical source: P. Erdos and J. L. Selfridge, Illinois J. Math. 19 (1975), 292-301.

Changes for Goldbach: split into four task support modules; expose only helpers used
across these module boundaries; place declarations in a task-specific namespace;
replace the upstream target-type dependency by an explicit theorem statement.
Compatibility changes for version 4.36: induction case labels and product monotonicity API.
The original proof and its local resource options are retained.
-/


open scoped BigOperators
open Finset

namespace Conjectures.Goldbach.ErdosSelfridgeProof

open Finset

namespace CubicSmoothCover

def smooth (P B : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun v => ∀ p ∈ v.primeFactors, p ≤ P)

def coprimeUpTo (M x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (M.Coprime ·)

private theorem coprime_primorial {P u : ℕ} :
    (primorial P).Coprime u ↔ ∀ q, q.Prime → q ∣ u → P < q := by
  constructor
  · intro h q hq hqu
    by_contra! hqP
    exact hq.ne_one (Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd
      (hq.dvd_primorial_iff.mpr hqP) hqu))
  · intro h
    by_contra hn
    have hg : (primorial P).gcd u ≠ 1 := hn
    let q := ((primorial P).gcd u).minFac
    have hq := Nat.minFac_prime hg
    have hd : q ∣ (primorial P).gcd u := Nat.minFac_dvd _
    exact (not_lt_of_ge (hq.dvd_primorial_iff.mp (hd.trans (Nat.gcd_dvd_left _ _))))
      (h q hq (hd.trans (Nat.gcd_dvd_right _ _)))

private theorem greedy {P B : ℕ} (u v : ℕ) (hu : 0 < u) (hv : v ∈ smooth P B)
    (horder : ∀ q, q.Prime → q ∣ u → ∀ p ∈ v.primeFactors, p ≤ q) :
    ∃ a b : ℕ, 0 < a ∧ b ∈ smooth P B ∧ a * b = u * v ∧
      ((primorial P).Coprime a ∨
        ∃ p, p.Prime ∧ p ≤ P ∧ p ∣ a ∧ B < p * b ∧
          (∀ q, q.Prime → q ∣ a → p ≤ q) ∧ ∀ q ∈ b.primeFactors, q ≤ p) := by
  by_cases hcop : (primorial P).Coprime u
  · exact ⟨u, v, hu, hv, rfl, Or.inl hcop⟩
  have hun : u ≠ 1 := by
    intro he; exact hcop (he ▸ Nat.coprime_one_right _)
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hun
  have hpdvd : p ∣ u := Nat.minFac_dvd u
  have hpmin (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le hqu
  have hpP : p ≤ P := by
    by_contra! hlt
    exact hcop (coprime_primorial.mpr
      (fun q hq hd => hlt.trans_le (hpmin q hq hd)))
  by_cases hnext : p * v ≤ B
  · have hvpos : 0 < v := by
      have := (mem_Icc.mp (mem_filter.mp hv).1).1
      omega
    have hdivide : u / p * p = u := Nat.div_mul_cancel hpdvd
    have hu' : 0 < u / p := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hdivide
      omega
    have hv' : p * v ∈ smooth P B := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.mul_pos hp.pos hvpos), hnext⟩, ?_⟩
      intro q hq
      rcases (Nat.mem_primeFactors.mp hq).1.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)
        with hd | hd
      · have he := (Nat.dvd_prime hp).mp hd
        rcases he with he | he
        · exact ((Nat.prime_of_mem_primeFactors hq).ne_one he).elim
        · simpa [he] using hpP
      · exact (mem_filter.mp hv).2 q ((Nat.prime_of_mem_primeFactors hq).mem_primeFactors
          hd hvpos.ne')
    have horder' (q : ℕ) (hq : q.Prime) (hqu : q ∣ u / p)
        (w : ℕ) (hw : w ∈ (p * v).primeFactors) : w ≤ q := by
      have hqu' : q ∣ u := hqu.trans (show u / p ∣ u by exact ⟨p, hdivide.symm⟩)
      rcases (Nat.prime_of_mem_primeFactors hw).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hw)
        with hd | hd
      · rcases (Nat.dvd_prime hp).mp hd with he | he
        · exact ((Nat.prime_of_mem_primeFactors hw).ne_one he).elim
        · simpa [he] using hpmin q hq hqu'
      · exact horder q hq hqu' w ((Nat.prime_of_mem_primeFactors hw).mem_primeFactors
          hd hvpos.ne')
    obtain ⟨a, b, ha, hb, hab, ht⟩ := greedy (u / p) (p * v) hu' hv' horder'
    exact ⟨a, b, ha, hb, hab.trans (by rw [← mul_assoc, hdivide]), ht⟩
  · exact ⟨u, v, hu, hv, rfl, Or.inr
      ⟨p, hp, hpP, hpdvd, lt_of_not_ge hnext, hpmin, horder p hp hpdvd⟩⟩
termination_by u
decreasing_by exact Nat.div_lt_self hu hp.one_lt

def multiples (x p d : ℕ) : Finset ℕ :=
  (coprimeUpTo (primorial (p - 1)) (x / (p * d))).image (p * ·)

def remaining (P : ℕ) (d : ℕ → ℕ) (x : ℕ) : Finset ℕ :=
  coprimeUpTo (primorial P) x ∪ (Nat.primesLE P).biUnion (fun p => multiples x p (d p))

theorem remaining_pos {P : ℕ} {d : ℕ → ℕ} {x a : ℕ} (ha : a ∈ remaining P d x) :
    0 < a := by
  rcases mem_union.mp ha with hr | hr
  · have := (mem_Icc.mp (mem_filter.mp hr).1).1
    omega
  · obtain ⟨p, hp, hap⟩ := mem_biUnion.mp hr
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hap
    have hp' : p.Prime := Nat.prime_of_mem_primesLE hp
    have hw' := (mem_Icc.mp (mem_filter.mp hw).1).1
    exact Nat.mul_pos hp'.pos (by omega)

theorem smooth_pos {P B v : ℕ} (hv : v ∈ smooth P B) : 0 < v := by
  have := (mem_Icc.mp (mem_filter.mp hv).1).1
  omega

theorem factor {P B a x : ℕ} {d : ℕ → ℕ} (hB : 1 ≤ B) (ha : 0 < a) (hax : a ≤ x)
    (hd : ∀ p b, p.Prime → p ≤ P → b ∈ smooth P B → B < p * b →
      (∀ q ∈ b.primeFactors, q ≤ p) → d p ≤ b)
    (hdpos : ∀ p ∈ Nat.primesLE P, 0 < d p) :
    ∃ u ∈ remaining P d x, ∃ v ∈ smooth P B, u * v = a := by
  have h1 : 1 ∈ smooth P B := by simp [smooth, hB]
  obtain ⟨u, v, hu, hv, huv, hdone⟩ :=
    greedy a 1 ha h1 (by simp)
  rw [mul_one] at huv
  have hux : u ≤ x :=
    (Nat.le_mul_of_pos_right _ (smooth_pos hv)).trans (huv ▸ hax)
  refine ⟨u, ?_, v, hv, huv⟩
  rcases hdone with hcop | ⟨p, hp, hple, hpu, hbig, hmin, hsmall⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hux⟩, hcop⟩)
  · have hpmem : p ∈ Nat.primesLE P := Nat.mem_primesLE.mpr ⟨hple, hp⟩
    have hdiv : u / p * p = u := Nat.div_mul_cancel hpu
    have hmul : u / p * (p * d p) ≤ x := by
      rw [← mul_assoc, hdiv]
      exact (Nat.mul_le_mul_left u (hd p v hp hple hv hbig hsmall)).trans (huv ▸ hax)
    have hun : 1 ≤ u / p := by
      by_contra! hz
      have he : u / p = 0 := Nat.lt_one_iff.mp hz
      rw [he, zero_mul] at hdiv
      omega
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hpmem, mem_image.mpr
      ⟨u / p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hun, ?_⟩, ?_⟩, ?_⟩⟩)
    · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos (hdpos p hpmem))).mpr hmul
    · exact coprime_primorial.mpr (fun q hq hqdiv => by
        have := hmin q hq (hqdiv.trans (show u / p ∣ u by exact ⟨p, hdiv.symm⟩))
        exact lt_of_lt_of_le (Nat.sub_lt (hp.pos) (by decide)) this)
    · rwa [mul_comm]

end CubicSmoothCover

namespace CubicSmoothCover

private theorem coprimeUpTo_period (M x : ℕ) :
    (coprimeUpTo M (x + M)).card = (coprimeUpTo M x).card + M.totient := by
  let A := Icc 1 x
  let B := Ico (x + 1) (x + 1 + M)
  have hsplit : Icc 1 (x + M) = A ∪ B := by
    ext i
    simp only [A, B, mem_union, mem_Icc, mem_Ico]
    omega
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have hi' := (mem_Icc.mp hi).2
    have hj' := (mem_Ico.mp hj).1
    omega
  unfold coprimeUpTo
  rw [hsplit, filter_union, card_union_of_disjoint (hdis.mono
    (filter_subset _ _) (filter_subset _ _))]
  exact congrArg _ (Nat.filter_coprime_Ico_eq_totient M (x + 1))

private def prefixCount (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixCount M n + if M.Coprime (n + 1) then 1 else 0

private theorem card_coprimeUpTo (M x : ℕ) :
    (coprimeUpTo M x).card = prefixCount M x := by
  induction x with
  | zero => simp [coprimeUpTo, prefixCount]
  | succ x ih =>
    have hsplit : Icc 1 (x + 1) = insert (x + 1) (Icc 1 x) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [coprimeUpTo, hsplit, filter_insert, prefixCount, ← ih]
    split
    · rw [card_insert_of_notMem]
      · rfl
      · simp [mem_filter, mem_Icc]
    · simp only [coprimeUpTo, add_zero]

private def scan (M φ D : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, t, c => decide (M * c ≤ φ * t + D)
  | n + 1, t, c => decide (M * c ≤ φ * t + D) &&
      scan M φ D n (t + 1) (c + if M.Coprime (t + 1) then 1 else 0)

private theorem scan_sound {M φ D n t : ℕ} (h : scan M φ D n t (prefixCount M t) = true)
    (r : ℕ) (ht : t ≤ r) (hr : r ≤ t + n) :
    M * prefixCount M r ≤ φ * r + D := by
  induction n generalizing t with
  | zero =>
    have he : r = t := by omega
    simpa [scan, he] using h
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, ← prefixCount.eq_2] at h
    by_cases he : r = t
    · simpa [he] using h.1
    · exact ih h.2 (by omega) (by omega)

private theorem card_le_of_scan {M D : ℕ} (hM : 0 < M)
    (h : scan M M.totient D (M - 1) 0 0 = true) (x : ℕ) :
    M * (coprimeUpTo M x).card ≤ M.totient * x + D := by
  have hmod : x % M ≤ M - 1 := by have := Nat.mod_lt x hM; omega
  have hpre : M * (coprimeUpTo M (x % M)).card ≤ M.totient * (x % M) + D := by
    rw [card_coprimeUpTo]
    exact scan_sound (t := 0) (n := M - 1) h _ (Nat.zero_le _) (by omega)
  suffices ∀ q : ℕ, M * (coprimeUpTo M (x % M + q * M)).card ≤
      M.totient * (x % M + q * M) + D by
    have H := this (x / M)
    rwa [mul_comm (x / M), Nat.mod_add_div] at H
  intro q
  induction q with
  | zero => simpa using hpre
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, coprimeUpTo_period, mul_add, mul_add, mul_comm M M.totient]
    omega

private theorem coprime_card_1 (x : ℕ) : (coprimeUpTo 1 x).card ≤ x := by
  simpa using card_le_of_scan (M := 1) (D := 0) (by decide) (by decide) x

private theorem coprime_card_2 (x : ℕ) : 2 * (coprimeUpTo 2 x).card ≤ x + 1 := by
  have hφ : Nat.totient 2 = 1 := by decide
  simpa [hφ] using card_le_of_scan (M := 2) (D := 1) (by decide) (by decide) x

private theorem coprime_card_6 (x : ℕ) : 6 * (coprimeUpTo 6 x).card ≤ 2*x + 4 := by
  have hφ : Nat.totient 6 = 2 := by decide
  simpa [hφ] using card_le_of_scan (M := 6) (D := 4) (by decide) (by decide) x

private theorem coprime_card_30 (x : ℕ) : 30 * (coprimeUpTo 30 x).card ≤ 8*x + 28 := by
  have hφ : Nat.totient 30 = 8 := by decide
  simpa [hφ] using card_le_of_scan (M := 30) (D := 28) (by decide) (by decide) x

set_option maxRecDepth 10000 in
private theorem coprime_card_210 (x : ℕ) : 210 * (coprimeUpTo 210 x).card ≤ 48*x + 318 := by
  have hφ : Nat.totient 210 = 48 := by decide
  simpa [hφ] using card_le_of_scan (M := 210) (D := 318) (by decide) (by rw [hφ]; decide) x

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
private theorem coprime_card_2310 (x : ℕ) :
    2310 * (coprimeUpTo 2310 x).card ≤ 480*x + 5820 := by
  have hφ : Nat.totient 2310 = 480 := by decide
  simpa [hφ] using card_le_of_scan (M := 2310) (D := 5820) (by decide) (by rw [hφ]; decide) x

end CubicSmoothCover

namespace CubicSmoothCover

def cutoff100 : ℕ → ℕ
  | 2 => 64
  | 3 => 36
  | 5 => 21
  | 7 => 15
  | 11 => 10
  | _ => 1

private theorem primes_11 : Nat.primesLE 11 = {2, 3, 5, 7, 11} := by decide

private def trialSmooth (P B : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun v => ∀ p ∈ Nat.primesLE B, p ∣ v → p ≤ P)

private theorem trialSmooth_eq (P B : ℕ) : trialSmooth P B = smooth P B := by
  ext v
  simp only [trialSmooth, smooth, mem_filter]
  refine and_congr_right fun hv => ⟨?_, ?_⟩
  · intro h q hq
    exact h q (Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hq).trans
      (mem_Icc.mp hv).2, Nat.prime_of_mem_primeFactors hq⟩) (Nat.dvd_of_mem_primeFactors hq)
  · intro h q hq hdiv
    exact h q ((Nat.prime_of_mem_primesLE hq).mem_primeFactors hdiv
      (by have := (mem_Icc.mp hv).1; omega))


set_option maxRecDepth 12000 in
private theorem cutoff_100_valid {p b : ℕ} (hp : p.Prime) (hple : p ≤ 11)
    (hb : b ∈ smooth 11 100) (hbig : 100 < p * b) (hsm : ∀ q ∈ b.primeFactors, q ≤ p) :
    cutoff100 p ≤ b := by
  have hp' : p ∈ Nat.primesLE 11 := Nat.mem_primesLE.mpr ⟨hple, hp⟩
  rw [primes_11] at hp'
  simp only [mem_insert, mem_singleton] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl
  · have hcheck : ∀ t : Fin 13, 51 + t.val ∉ trialSmooth 2 100 := by decide
    by_contra! hs
    change b < 64 at hs
    have hb' : 51 ≤ b := by omega
    let t : Fin 13 := ⟨b - 51, by omega⟩
    have hmem : b ∈ smooth 2 100 := mem_filter.mpr ⟨(mem_filter.mp hb).1, hsm⟩
    rw [← trialSmooth_eq] at hmem
    exact hcheck t (by simpa [t, Nat.add_sub_of_le hb'] using hmem)
  · have hcheck : ∀ t : Fin 2, 34 + t.val ∉ trialSmooth 3 100 := by decide
    by_contra! hs
    change b < 36 at hs
    have hb' : 34 ≤ b := by omega
    let t : Fin 2 := ⟨b - 34, by omega⟩
    have hmem : b ∈ smooth 3 100 := mem_filter.mpr ⟨(mem_filter.mp hb).1, hsm⟩
    rw [← trialSmooth_eq] at hmem
    exact hcheck t (by simpa [t, Nat.add_sub_of_le hb'] using hmem)
  · change 21 ≤ b
    omega
  · change 15 ≤ b
    omega
  · change 10 ≤ b
    omega

theorem factor100 {a x : ℕ} (ha : 0 < a) (hax : a ≤ x) :
    ∃ u ∈ remaining 11 cutoff100 x, ∃ v ∈ smooth 11 100, u * v = a := by
  apply factor (by decide) ha hax
  · intro p b hp hple hb hbig hsm
    exact cutoff_100_valid hp hple hb hbig hsm
  · intro p hp
    rw [primes_11] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem multiples_card (x p d : ℕ) (hp : 0 < p) :
    (multiples x p d).card = (coprimeUpTo (primorial (p - 1)) (x / (p * d))).card := by
  apply card_image_of_injective
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left hp hab

private theorem aggregate_100 (x : ℕ) :
    (remaining 11 cutoff100 x).card ≤ (coprimeUpTo 2310 x).card +
      ((coprimeUpTo 1 (x / 128)).card + (coprimeUpTo 2 (x / 108)).card +
      (coprimeUpTo 6 (x / 105)).card + (coprimeUpTo 30 (x / 105)).card +
      (coprimeUpTo 210 (x / 110)).card) := by
  have hprim : primorial 11 = 2310 := by decide
  have h₂ : primorial (2 - 1) = 1 := by decide
  have h₃ : primorial (3 - 1) = 2 := by decide
  have h₅ : primorial (5 - 1) = 6 := by decide
  have h₇ : primorial (7 - 1) = 30 := by decide
  have h₁₁ : primorial (11 - 1) = 210 := by decide
  have hm (p : ℕ) (hp : 0 < p) := multiples_card x p (cutoff100 p) hp
  have h := (card_union_le (s := coprimeUpTo (primorial 11) x)
    ((Nat.primesLE 11).biUnion (fun p => multiples x p (cutoff100 p)))).trans
    (Nat.add_le_add_left (card_biUnion_le) _)
  rw [primes_11] at h
  have hf : ((remaining 11 cutoff100 x).card) ≤
      (coprimeUpTo (primorial 11) x).card +
        ∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (multiples x p (cutoff100 p)).card := by
    simpa only [remaining, primes_11] using h
  rw [hprim] at hf
  simp only [sum_insert (by decide : 2 ∉ ({3, 5, 7, 11} : Finset ℕ)),
    sum_insert (by decide : 3 ∉ ({5, 7, 11} : Finset ℕ)),
    sum_insert (by decide : 5 ∉ ({7, 11} : Finset ℕ)),
    sum_insert (by decide : 7 ∉ ({11} : Finset ℕ)), sum_singleton] at hf
  rw [hm 2 (by decide), hm 3 (by decide), hm 5 (by decide),
    hm 7 (by decide), hm 11 (by decide), h₂, h₃, h₅, h₇, h₁₁] at hf
  simp only [cutoff100] at hf
  norm_num1 at hf
  omega

theorem remaining_100_card (x : ℕ) :
    10000 * (remaining 11 cutoff100 x).card ≤ 2281 * x + 62000 := by
  have H := aggregate_100 x
  have h₁ := coprime_card_1 (x / 128)
  have h₂ := coprime_card_2 (x / 108)
  have h₆ := coprime_card_6 (x / 105)
  have h₃₀ := coprime_card_30 (x / 105)
  have h₂₁₀ := coprime_card_210 (x / 110)
  have h₂₃₁₀ := coprime_card_2310 x
  have hdiv₁ : 128 * (x / 128) ≤ x := by simpa [mul_comm] using Nat.div_mul_le_self x 128
  have hdiv₂ : 108 * (x / 108) ≤ x := by simpa [mul_comm] using Nat.div_mul_le_self x 108
  have hdiv₃ : 105 * (x / 105) ≤ x := by simpa [mul_comm] using Nat.div_mul_le_self x 105
  have hdiv₄ : 110 * (x / 110) ≤ x := by simpa [mul_comm] using Nat.div_mul_le_self x 110
  omega

end CubicSmoothCover

namespace CubicSmoothCover

def ratios (V : Finset ℕ) : Finset ℚ :=
  ((V ×ˢ V).filter (fun w => w.2 < w.1)).image (fun w => (w.1 : ℚ) / w.2)

/-- Bound the surplus over one factorization per first factor by distinct ratios in the
second factors, when products of two elements determine the unordered pair. -/
theorem pair_count_ratios (A U V : Finset ℕ)
    (hU : ∀ u ∈ U, 0 < u) (hV : ∀ v ∈ V, 0 < v)
    (hfactor : ∀ a ∈ A, ∃ u ∈ U, ∃ v ∈ V, u * v = a)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a * b = c * d → (a ::ₘ b ::ₘ (0 : Multiset ℕ)) = c ::ₘ d ::ₘ 0) :
    A.card ≤ U.card + (ratios V).card := by
  classical
  have hchoose (a : A) : ∃ u : ℕ, u ∈ U ∧ ∃ v ∈ V, u * v = a.val := hfactor a.val a.prop
  let first (a : A) : ℕ := (hchoose a).choose
  have hfirst (a : A) := (hchoose a).choose_spec
  let N (u : ℕ) := V.filter (fun v => ∃ h : u * v ∈ A, first ⟨u * v, h⟩ = u)
  have hmem {u v : ℕ} (hv : v ∈ N u) : u * v ∈ A := (mem_filter.mp hv).2.choose
  have hlabel {u v : ℕ} (hv : v ∈ N u) : first ⟨u * v, hmem hv⟩ = u :=
    (mem_filter.mp hv).2.choose_spec
  let base (u : ℕ) := if h : (N u).Nonempty then (N u).min' h else 0
  have hbase {u : ℕ} (h : (N u).Nonempty) : base u ∈ N u := by
    simpa [base, h] using (N u).min'_mem h
  have hb_le {u v : ℕ} (hv : v ∈ N u) : base u ≤ v := by
    have h : (N u).Nonempty := ⟨v, hv⟩
    simpa [base, h] using (N u).min'_le v hv
  let E := U.sigma (fun u => (N u).erase (base u))
  let quotient (p : Sigma (fun _ : ℕ => ℕ)) : ℚ := (p.2 : ℚ) / base p.1
  have hf (p : Sigma (fun _ : ℕ => ℕ)) (hp : p ∈ E) :
      p.1 ∈ U ∧ p.2 ∈ N p.1 ∧ base p.1 ∈ N p.1 ∧ base p.1 < p.2 := by
    have h := mem_sigma.mp hp
    have h' := mem_erase.mp h.2
    exact ⟨h.1, h'.2, hbase ⟨_, h'.2⟩, lt_of_le_of_ne (hb_le h'.2) (Ne.symm h'.1)⟩
  have hquot : Set.MapsTo quotient E (ratios V) := by
    intro p hp
    obtain ⟨_, hv, hb, hlt⟩ := hf p hp
    exact mem_image.mpr ⟨(p.2, base p.1), mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hb).1⟩, hlt⟩, rfl⟩
  have hinj : Set.InjOn quotient E := by
    rintro ⟨u, v⟩ hu ⟨w, z⟩ hw hq
    obtain ⟨hu, hv, hb, hlt⟩ := hf ⟨u,v⟩ hu
    obtain ⟨hw, hz, hc, hlt'⟩ := hf ⟨w,z⟩ hw
    change (v : ℚ) / (base u : ℚ) = (z : ℚ) / (base w : ℚ) at hq
    have hu0 : (base u : ℚ) ≠ 0 := by exact_mod_cast (hV _ (mem_filter.mp hb).1).ne'
    have hw0 : (base w : ℚ) ≠ 0 := by exact_mod_cast (hV _ (mem_filter.mp hc).1).ne'
    have hr : v * base w = z * base u := by exact_mod_cast (div_eq_div_iff hu0 hw0).mp hq
    have hprod : (u * v) * (w * base w) = (w * z) * (u * base u) := by
      rw [show u * v * (w * base w) = (u * w) * (v * base w) by ring, hr]
      ring
    have he := hpair _ (hmem hv) _ (hmem hc)
      _ (hmem hz) _ (hmem hb) hprod
    have hm : u * v ∈ w * z ::ₘ u * base u ::ₘ (0 : Multiset ℕ) :=
      he ▸ Multiset.mem_cons_self _ _
    have hval : u * v = w * z := by
      rcases (by simpa using hm : u * v = w * z ∨ u * v = u * base u) with h | h
      · exact h
      · exact (ne_of_gt (Nat.mul_lt_mul_of_pos_left hlt (hU u hu)) h).elim
    have hl : (⟨u * v, hmem hv⟩ : A) = ⟨w * z, hmem hz⟩ := Subtype.ext hval
    have huw : u = w := (hlabel hv).symm.trans ((congrArg first hl).trans (hlabel hz))
    subst w
    have heq : v = z := Nat.eq_of_mul_eq_mul_left (hU u hu) hval
    subst z
    rfl
  have heCard : E.card ≤ (ratios V).card := card_le_card_of_injOn quotient hquot hinj
  have hsum : (∑ u ∈ U, (N u).card) ≤ U.card + E.card := by
    rw [card_sigma]
    calc
      (∑ u ∈ U, (N u).card) ≤ ∑ u ∈ U, (1 + ((N u).erase (base u)).card) := by
        refine sum_le_sum fun u _ => ?_
        by_cases h : (N u).Nonempty
        · rw [card_erase_of_mem (hbase h)]
          have := card_pos.mpr h
          omega
        · simp [not_nonempty_iff_eq_empty.mp h]
      _ = _ := by rw [sum_add_distrib]; simp
  let f (p : Sigma (fun _ : ℕ => ℕ)) := p.1 * p.2
  have hsubset : A ⊆ (U.sigma N).image f := by
    intro a ha
    obtain ⟨hu, v, hv, hmul⟩ := hfirst ⟨a, ha⟩
    let u := first ⟨a, ha⟩
    have ha' : u * v ∈ A := hmul ▸ ha
    have hs : (⟨u * v, ha'⟩ : A) = ⟨a, ha⟩ := Subtype.ext hmul
    exact mem_image.mpr ⟨⟨u, v⟩, mem_sigma.mpr ⟨hu,
      mem_filter.mpr ⟨hv, ⟨ha', congrArg first hs⟩⟩⟩, hmul⟩
  exact ((card_le_card hsubset).trans card_image_le).trans
    (by rw [card_sigma]; exact hsum.trans (Nat.add_le_add_left heCard _))

end CubicSmoothCover

namespace CubicSmoothCover

private def reducedPairs (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter (fun w => w.2 < w.1 ∧ w.1.Coprime w.2)

private theorem smooth_of_dvd {P B a b : ℕ} (hb : b ∈ smooth P B)
    (ha : 0 < a) (hdiv : a ∣ b) : a ∈ smooth P B := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd (smooth_pos hb) hdiv).trans
    (mem_Icc.mp (mem_filter.mp hb).1).2⟩, ?_⟩
  intro p hp
  exact (mem_filter.mp hb).2 _ ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors
    ((Nat.dvd_of_mem_primeFactors hp).trans hdiv) (smooth_pos hb).ne')

private theorem ratios_le_reduced (P B : ℕ) :
    (ratios (smooth P B)).card ≤ (reducedPairs (smooth P B)).card := by
  refine (card_le_card (t := (reducedPairs (smooth P B)).image
    (fun z => (z.1 : ℚ) / z.2)) ?_).trans card_image_le
  intro q hq
  obtain ⟨⟨v, w⟩, h, rfl⟩ := mem_image.mp hq
  obtain ⟨hmem, hlt⟩ := mem_filter.mp h
  obtain ⟨hv, hw⟩ := mem_product.mp hmem
  let g := v.gcd w
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (smooth_pos hv)
  have hvg : (v / g) * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_left v w)
  have hwg : (w / g) * g = w := Nat.div_mul_cancel (Nat.gcd_dvd_right v w)
  have ha : 0 < v / g := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hvg
    exact (smooth_pos hv).ne' hvg.symm
  have hb : 0 < w / g := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hwg
    exact (smooth_pos hw).ne' hwg.symm
  refine mem_image.mpr ⟨(v / g,w / g), mem_filter.mpr ⟨mem_product.mpr
    ⟨smooth_of_dvd hv ha ⟨g,hvg.symm⟩, smooth_of_dvd hw hb ⟨g,hwg.symm⟩⟩, ?_⟩, ?_⟩
  · refine ⟨?_, Nat.coprime_div_gcd_div_gcd hg⟩
    exact Nat.lt_of_mul_lt_mul_right (show (w/g)*g < (v/g)*g by rwa [hvg,hwg])
  · apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast (smooth_pos hw).ne')).mpr
    exact_mod_cast (show (v/g)*w = v*(w/g) from calc
      (v/g)*w = (v/g)*((w/g)*g) := by rw [hwg]
      _ = ((v/g)*g)*(w/g) := by ac_rfl
      _ = _ := by rw [hvg])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
theorem ratios_100_card : (ratios (smooth 11 100)).card ≤ 513 := by
  apply (ratios_le_reduced 11 100).trans
  rw [← trialSmooth_eq]
  decide

end CubicSmoothCover

open Finset

namespace CubicPrimeCount

private theorem factorial_factorization_of_lt_sq {n p : ℕ} (hp : p.Prime)
    (hn : n < p ^ 2) : n.factorial.factorization p = n / p := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hn
  rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = {1} by decide, sum_singleton, pow_one]

private def multinomial42 (m : ℕ) : ℕ :=
  (42*m).choose (21*m) * (21*m).choose (14*m) * (7*m).choose (6*m)

private theorem multinomial42_pos (m : ℕ) : 0 < multinomial42 m :=
  mul_pos (mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega))

private theorem prime_dvd_multinomial42 {m p : ℕ} (hm : 40 ≤ m)
    (hp : p.Prime) (hmp : m < p) (hpm : p ≤ 42*m) : p ∣ multinomial42 m := by
  have h1 : (42*m).choose (21*m) * (21*m).factorial * (21*m).factorial =
      (42*m).factorial := by
    simpa only [show 42*m-21*m = 21*m by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n := 42*m) (k := 21*m) (by omega))
  have h2 : (21*m).choose (14*m) * (14*m).factorial * (7*m).factorial =
      (21*m).factorial := by
    simpa only [show 21*m-14*m = 7*m by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n := 21*m) (k := 14*m) (by omega))
  have h3 : (7*m).choose (6*m) * (6*m).factorial * m.factorial = (7*m).factorial := by
    simpa only [show 7*m-6*m = m by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n := 7*m) (k := 6*m) (by omega))
  have hM : multinomial42 m * (21*m).factorial * (14*m).factorial * (6*m).factorial *
      m.factorial = (42*m).factorial := calc
    _ = (42*m).choose (21*m) * (21*m).factorial *
        ((21*m).choose (14*m) * (14*m).factorial *
          ((7*m).choose (6*m) * (6*m).factorial * m.factorial)) := by
      unfold multinomial42
      ac_rfl
    _ = _ := by rw [h3, h2, h1]
  have hp2 : 42*m < p^2 := by
    have h := Nat.pow_le_pow_left (show m+1 ≤ p by omega) 2
    have h' : 40 * m ≤ m * m := Nat.mul_le_mul_right m hm
    nlinarith only [h, h']
  have hfac := congrArg (fun n : ℕ => n.factorization p) hM
  have hM0 := (multinomial42_pos m).ne'
  rw [Nat.factorization_mul (by positivity : multinomial42 m * (21*m).factorial *
      (14*m).factorial * (6*m).factorial ≠ 0) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (by positivity : multinomial42 m * (21*m).factorial *
      (14*m).factorial ≠ 0) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (mul_ne_zero hM0 (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul hM0 (Nat.factorial_ne_zero _)] at hfac
  simp only [Finsupp.add_apply] at hfac
  rw [factorial_factorization_of_lt_sq hp hp2,
    factorial_factorization_of_lt_sq hp (show 21*m < p^2 by omega),
    factorial_factorization_of_lt_sq hp (show 14*m < p^2 by omega),
    factorial_factorization_of_lt_sq hp (show 6*m < p^2 by omega),
    factorial_factorization_of_lt_sq hp (show m < p^2 by omega), Nat.div_eq_of_lt hmp] at hfac
  have hd (j a : ℕ) (hj : (42*m)/j = a) : (42*m)/p/j = a/p := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p j, ← Nat.div_div_eq_div_mul, hj]
  rw [← hd 2 (21*m) (by omega), ← hd 3 (14*m) (by omega), ← hd 7 (6*m) (by omega)] at hfac
  have hLo : 1 ≤ (42*m)/p := (Nat.one_le_div_iff hp.pos).mpr hpm
  have hHi : (42*m)/p < 42 := (Nat.div_lt_iff_lt_mul hp.pos).mpr
    (Nat.mul_lt_mul_of_pos_left hmp (by decide))
  have hstrict : ∀ q : Fin 42, 0 < q.val → q.val/2 + q.val/3 + q.val/7 < q.val := by decide
  have hf : 0 < (multinomial42 m).factorization p := by
    have hi := hstrict ⟨(42*m)/p, hHi⟩ (by exact hLo)
    dsimp at hi
    omega
  exact Nat.dvd_of_mem_primeFactors (by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hf.ne' : p ∈ (multinomial42 m).primeFactors)

private theorem weighted_binomial (m a b : ℕ) (hb : b ≤ a) :
    (a*m).choose (b*m) * (b^b * (a-b)^(a-b))^m ≤ (a^a)^m := by
  have hm : b*m ≤ a*m := Nat.mul_le_mul_right m hb
  have hs := single_le_sum (s := range (a*m+1))
    (f := fun j => b^j * (a-b)^(a*m-j) * (a*m).choose j)
    (fun _ _ => Nat.zero_le _) (a := b*m) (mem_range.mpr (by omega))
  have hexpand : a^(a*m) = ∑ j ∈ range (a*m+1), b^j * (a-b)^(a*m-j) * (a*m).choose j := by
    simpa only [Nat.add_sub_of_le hb, Nat.cast_id] using (add_pow b (a-b) (a*m))
  rw [← hexpand] at hs
  rw [← Nat.sub_mul, pow_mul b b, pow_mul (a-b) (a-b), ← mul_pow, pow_mul a a] at hs
  simpa only [Nat.mul_comm] using hs

private theorem multinomial42_bound (m : ℕ) :
    multinomial42 m * ((21^42 * 14^14 * 7^7 * 6^6 : ℕ)^m) ≤
      ((42^42 * 21^21 * 7^7 : ℕ)^m) := by
  have h1 := weighted_binomial m 42 21 (by decide)
  have h2 := weighted_binomial m 21 14 (by decide)
  have h3 := weighted_binomial m 7 6 (by decide)
  simp only [show 42-21=21 by decide, show 21-14=7 by decide,
    show 7-6=1 by decide, one_pow, mul_one] at h1 h2 h3
  have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [show (21^42 : ℕ) = 21^21 * 21^21 by rw [← pow_add]] 
  simp only [mul_pow] at h
  simp only [mul_pow, multinomial42]
  exact h.trans_eq' (by ring)

private theorem primorial_div (m : ℕ) (hm : 40 ≤ m) :
    primorial (42*m) ∣ primorial m * multinomial42 m := by
  rw [show 42*m = m+(41*m) by omega, primorial_add]
  apply Nat.mul_dvd_mul_left
  refine prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime) ?_
  intro p hp
  obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hpI
  exact prime_dvd_multinomial42 hm hpP (by omega) (by omega)

set_option maxRecDepth 10000 in
private theorem primorial42
    (hseven : ∀ n : ℕ, 2^n * primorial n ≤ 7^n) (m : ℕ) (hm : 40 ≤ m) :
    primorial (42*m) * 100^(42*m) ≤ 304^(42*m) := by
  let den : ℕ := 21^42 * 14^14 * 7^7 * 6^6
  let num : ℕ := 42^42 * 21^21 * 7^7
  have hden : 0 < den := by dsimp [den]; positivity
  have h := Nat.le_of_dvd (mul_pos (primorial_pos _) (multinomial42_pos _))
    (primorial_div m hm)
  have hn : multinomial42 m * den^m ≤ num^m := multinomial42_bound m
  have hconst : 7*num*100^42 ≤ 2*den*304^42 := by norm_num [num, den]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*den)^m by positivity)
  calc
    (2*den)^m * (primorial (42*m) * 100^(42*m)) ≤
        (2*den)^m * ((primorial m * multinomial42 m) * 100^(42*m)) := by gcongr
    _ = (2^m * primorial m) * (multinomial42 m * den^m) * (100^42)^m := by
      rw [mul_pow, pow_mul 100 42]
      ring
    _ ≤ (7^m * num^m) * (100^42)^m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (hseven m) hn)
    _ = (7*num*100^42)^m := by simp only [mul_pow]
    _ ≤ (2*den*304^42)^m := Nat.pow_le_pow_left hconst _
    _ = (2*den)^m * 304^(42*m) := by rw [mul_pow, pow_mul 304 42]

theorem theta_le
    (hseven : ∀ n : ℕ, 2^n * primorial n ≤ 7^n) {x : ℝ} (hx : 1680 ≤ x) :
    Chebyshev.theta x ≤ (9/8 : ℝ) * (x + 41) := by
  let n := ⌊x⌋₊
  let m := (n+41)/42
  have hn : 1680 ≤ n := by
    dsimp [n]
    apply (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr
    exact_mod_cast hx
  have hm : 40 ≤ m := by dsimp [m]; omega
  have hround : n ≤ 42*m := by dsimp [m]; omega
  have hround' : 42*m ≤ n+41 := by dsimp [m]; omega
  have hprim := primorial42 hseven m hm
  have hcast : (primorial (42*m) : ℝ) * (100:ℝ)^(42*m) ≤ (304:ℝ)^(42*m) := by
    exact_mod_cast hprim
  have hr : (primorial (42*m) : ℝ) ≤ (304/100:ℝ)^(42*m) := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr hcast
  have hlog : Real.log (304/100:ℝ) ≤ 9/8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact (by norm_num [Finset.sum_range_succ, Nat.factorial] : (304/100:ℝ) ≤
      ∑ i ∈ range 6, (9/8:ℝ)^i / (i.factorial : ℝ)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  have hprimpos : 0 < (primorial (42*m) : ℝ) := by exact_mod_cast primorial_pos (42*m)
  have hpos : 0 < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  rw [Chebyshev.theta_eq_log_primorial]
  change Real.log (primorial n : ℝ) ≤ _
  calc
    _ ≤ Real.log (primorial (42*m) : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast primorial_mono hround)
    _ ≤ Real.log ((304/100 : ℝ)^(42*m)) := Real.log_le_log hprimpos hr
    _ = (42*m : ℕ) * Real.log (304/100:ℝ) := Real.log_pow _ _
    _ ≤ (42*m : ℕ) * (9/8 : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (9/8 : ℝ) * (x + 41) := by
      have h := (show (42*m : ℕ) ≤ n+41 from hround')
      have h' : ((42*m : ℕ) : ℝ) ≤ n+41 := by exact_mod_cast h
      linarith

end CubicPrimeCount

namespace CubicPrimeCount

open MeasureTheory

private theorem log2000_ge : (7:ℝ) ≤ Real.log 2000 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp 7 = Real.exp 1 ^ 7 := by
    convert Real.exp_nat_mul 1 7 using 2; norm_num
  rw [h]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans
    (by norm_num : (2.7182818286:ℝ) ≤ 11/4)) 7).trans (by norm_num)

theorem log250000_ge : (12:ℝ) ≤ Real.log 250000 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp 12 = Real.exp 1 ^ 12 := by
    convert Real.exp_nat_mul 1 12 using 2; norm_num
  rw [h]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans
    (by norm_num : (2.7182818286:ℝ) ≤ 11/4)) 12).trans (by norm_num)

private theorem log250000_le : Real.log 250000 ≤ (13:ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h : Real.exp 13 = Real.exp 1 ^ 13 := by
    convert Real.exp_nat_mul 1 13 using 2; norm_num
  rw [h]
  exact (by norm_num : (250000:ℝ) ≤ (8/3)^13).trans
    (pow_le_pow_left₀ (by norm_num) ((by norm_num : (8/3:ℝ) ≤ 2.7182818283).trans
      Real.exp_one_gt_d9.le) 13)

theorem log_div_le {x : ℝ} (hx : 250000 ≤ x) : Real.log x / x ≤ 13 / 250000 := by
  have h : 250000 ∈ Set.Ici (Real.exp 1) := by
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  exact (Real.log_div_self_antitoneOn h (h.trans hx) hx).trans
    (div_le_div_of_nonneg_right log250000_le (by norm_num))

set_option maxHeartbeats 1500000 in
private theorem integral_tail {x : ℝ} (hx : 2000 ≤ x) :
    (∫ t in (2000:ℝ)..x, 1 / Real.log t ^ 2) ≤ (7/5) * x / Real.log x ^ 2 := by
  let g (t : ℝ) := (7/5) * t / Real.log t ^ 2
  let d (t : ℝ) := (7/5) * ((Real.log t - 2) / Real.log t ^ 3)
  have hlog {t : ℝ} (ht : 2000 ≤ t) : 7 ≤ Real.log t :=
    log2000_ge.trans (Real.log_le_log (by norm_num) ht)
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc 2000 x) : HasDerivAt g (d t) t := by
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl : 0 < Real.log t := lt_of_lt_of_le (by norm_num) (hlog ht.1)
    have h := ((hasDerivAt_id t).const_mul (7/5:ℝ)).div
      ((Real.hasDerivAt_log ht0.ne').pow 2) (pow_ne_zero 2 hl.ne')
    convert h using 1
    all_goals first | rfl | (dsimp [d, g]; field_simp [ht0.ne', hl.ne'])
  have hdc : ContinuousOn d (Set.uIcc 2000 x) := by
    change ContinuousOn (fun t : ℝ => (7 / 5 : ℝ) *
      ((Real.log t - 2) / Real.log t ^ 3)) (Set.uIcc 2000 x)
    refine continuousOn_const.mul ((Real.continuousOn_log.mono ?_).sub continuousOn_const
      |>.div ((Real.continuousOn_log.mono ?_).pow 3) ?_)
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact fun h => by have he := Set.mem_singleton_iff.mp h; linarith [ht.1]
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact fun h => by have he := Set.mem_singleton_iff.mp h; linarith [ht.1]
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      change Real.log t ^ 3 ≠ 0
      exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le (by norm_num) (hlog ht.1)))
  have hInt : IntervalIntegrable d volume 2000 x := hdc.intervalIntegrable
  calc
    _ ≤ ∫ t in (2000:ℝ)..x, d t := by
      refine intervalIntegral.integral_mono_on hx
        (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith))
        hInt (fun t ht => ?_)
      have hl := hlog ht.1
      have hl0 : 0 < Real.log t := by linarith
      dsimp [d]
      rw [show Real.log t ^ 3 = Real.log t ^ 2 * Real.log t by ring, ← mul_div_assoc,
        le_div_iff₀ (mul_pos (pow_pos hl0 2) hl0)]
      field_simp [hl0.ne']
      linarith
    _ = g x - g 2000 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt
    _ ≤ _ := sub_le_self _ (by dsimp [g]; positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
private theorem prime_count_2000 : Nat.primeCounting 2000 ≤ 377 := by
  let R := (range 2001).filter ((510510:ℕ).Coprime ·)
  have hR : R.card ≤ 359 := by decide
  have hP : primorial 17 = 510510 := by decide
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (range 2001).filter Nat.Prime ⊆ range 18 ∪ R := by
    intro p hp
    obtain ⟨hpr, hprime⟩ := mem_filter.mp hp
    by_cases h : p < 18
    · exact mem_union_left _ (mem_range.mpr h)
    · have hcop : (primorial 17).Coprime p := by
        rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd, hprime.dvd_primorial_iff]
        omega
      exact mem_union_right _ (mem_filter.mpr ⟨hpr, hP ▸ hcop⟩)
  exact (card_le_card hsub).trans ((card_union_le (range 18) R).trans (by simp only [card_range]; omega))

set_option maxHeartbeats 750000 in
theorem prime_count
    (hseven : ∀ n : ℕ, 2^n * primorial n ≤ 7^n) {k : ℕ} (hk : 250000 ≤ k) :
    (Nat.primeCounting k : ℝ) * Real.log (k : ℝ) ≤ (128/100:ℝ) * k := by
  let x : ℝ := k
  have hx : 250000 ≤ x := by dsimp [x]; exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hx2 : (2000:ℝ) ≤ x := by linarith
  have hlog : 12 ≤ Real.log x := log250000_ge.trans (Real.log_le_log (by norm_num) hx)
  have hl0 : 0 < Real.log x := by linarith
  let f (t : ℝ) := Chebyshev.theta t / (t * Real.log t ^ 2)
  have hi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    refine intervalIntegrable_iff.mpr ?_
    rw [Set.uIoc_of_le hab, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Icc_subset_Icc_left ha)
  have hs := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := x) (by linarith)
  have hs' := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (2000:ℝ)) (by norm_num)
  have hn : ⌊x⌋₊ = k := Nat.floor_natCast k
  have hn' : ⌊(2000:ℝ)⌋₊ = 2000 := Nat.floor_natCast 2000
  rw [hn, ← intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ (by norm_num) (by norm_num : (2:ℝ) ≤ 2000)) (hi _ _ (by norm_num) hx2)] at hs
  rw [hn'] at hs'
  change (Nat.primeCounting k : ℝ) = _ + ((∫ t in 2..2000, f t) + ∫ t in 2000..x, f t) at hs
  change (Nat.primeCounting 2000 : ℝ) = _ + ∫ t in 2..2000, f t at hs'
  have hfirst : (∫ t in (2:ℝ)..2000, f t) ≤ 377 := by
    have hθ : 0 ≤ Chebyshev.theta 2000 / Real.log 2000 :=
      div_nonneg (Chebyshev.theta_nonneg _) (by linarith [log2000_ge])
    have hc : (Nat.primeCounting 2000 : ℝ) ≤ 377 := by exact_mod_cast prime_count_2000
    linarith
  have hsecond : (∫ t in (2000:ℝ)..x, f t) ≤ (23/20)*(7/5)*x/Real.log x^2 := by
    have hbound (t : ℝ) (ht : t ∈ Set.Icc 2000 x) :
        f t ≤ (23/20:ℝ) * (1 / Real.log t ^ 2) := by
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h := theta_le hseven (show 1680 ≤ t by linarith [ht.1])
      dsimp [f]
      rw [div_le_iff₀ (mul_pos ht0 (pow_pos hlogt 2))]
      field_simp [hlogt.ne']
      linarith [ht.1]
    calc
      _ ≤ ∫ t in (2000:ℝ)..x, (23/20:ℝ)*(1 / Real.log t ^ 2) :=
        intervalIntegral.integral_mono_on hx2 (hi _ _ (by norm_num) hx2)
          ((Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul _)
          hbound
      _ = (23/20:ℝ) * (∫ t in (2000:ℝ)..x, 1 / Real.log t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (integral_tail hx2) (show 0 ≤ (23/20:ℝ) by norm_num)
        simpa only [mul_div_assoc, mul_assoc] using h
  have hθ : Chebyshev.theta x ≤ (1126/1000:ℝ)*x := by
    have h := theta_le hseven (show 1680 ≤ x by linarith)
    linarith
  have hp : (Nat.primeCounting k : ℝ) ≤ 377 + (1126/1000)*x/Real.log x +
      (23/20)*(7/5)*x/Real.log x^2 := by
    linarith [div_le_div_of_nonneg_right hθ hl0.le]
  have hd := mul_le_mul_of_nonneg_right hp hl0.le
  have hr : Real.log x ≤ (13/250000)*x := (div_le_iff₀ hx0).mp (log_div_le hx)
  have ht : x / Real.log x ≤ x / 12 := div_le_div_of_nonneg_left hx0.le (by norm_num) hlog
  have he : (377 + (1126/1000)*x/Real.log x + (23/20)*(7/5)*x/Real.log x^2) *
      Real.log x = 377 * Real.log x + (1126/1000)*x + (23/20)*(7/5)*(x/Real.log x) := by
    field_simp [hl0.ne']
  rw [he] at hd
  change (Nat.primeCounting k : ℝ) * Real.log x ≤ (128/100:ℝ) * x
  linarith

end CubicPrimeCount

namespace ErdosSelfridge

private theorem scaled_prod_ge_of_card_below_shift (A : Finset ℕ) (D a b : ℕ) 
    (hA : ∀ j ∈ A, 0 < j)
    (hcount : ∀ x, a * (A.filter (· ≤ x)).card ≤ b * x + a*D) :
    a ^ (A.card - D) * (A.card - D).factorial ≤ b ^ (A.card - D) * A.prod id := by
  classical
  let e := A.orderEmbOfFin rfl
  have ranked (i : Fin A.card) : a * (i.val + 1) ≤ b * e i + a*D := by
    let f : Fin (i.val + 1) ↪ ℕ :=
      ⟨fun j => e ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩,
        fun j z h => Fin.ext (congrArg (fun z : Fin A.card => z.val) (e.injective h))⟩
    have hsub : Finset.univ.map f ⊆ A.filter (· ≤ e i) := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp ha
      apply mem_filter.mpr
      exact ⟨A.orderEmbOfFin_mem rfl _, e.monotone (by
        change j.val ≤ i.val
        omega)⟩
    have h := card_le_card hsub
    simp only [card_map, card_univ, Fintype.card_fin] at h
    exact (Nat.mul_le_mul_left _ h).trans (hcount _)
  let m := A.card - D
  let g : Fin m ↪ ℕ :=
    ⟨fun j => e ⟨D + j.val, by have := j.isLt; dsimp [m] at this; omega⟩,
      fun j z h => Fin.ext (by
        have h' := congrArg Fin.val (e.injective h)
        change D + j.val = D + z.val at h'
        omega)⟩
  have hmono (i : Fin m) : a * (i.val + 1) ≤ b * g i := by
    have h := ranked ⟨D + i.val, by have := i.isLt; dsimp [m] at this; omega⟩
    change a * (D + i.val + 1) ≤ b * g i + a*D at h
    rw [show a * (D + i.val + 1) = a * D + a * (i.val + 1) by ring] at h
    omega
  have hA' : Finset.univ.map g ⊆ A := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp ha
    exact A.orderEmbOfFin_mem rfl _
  have hmul : (∏ i : Fin m, a * (i.val + 1)) = a ^ m * m.factorial := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), prod_range_add_one_eq_factorial]
  change a ^ m * m.factorial ≤ b ^ m * A.prod id
  rw [← hmul]
  calc
    (∏ i : Fin m, a * (i.val + 1)) ≤ ∏ i : Fin m, b * g i :=
      prod_le_prod (fun i _ => hmono i)
    _ = b ^ m * (Finset.univ.map g).prod id := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_map]
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le' hA' (fun _ hj _ => hA _ hj))


private theorem factor_cover_ratios {n k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (hn : k ^ l < n)
    (S U V : Finset ℕ) (hSI : S ⊆ Icc (n + 1) (n + k))
    (hU : ∀ u ∈ U, 0 < u) (hV : ∀ v ∈ V, 0 < v)
    (hcover : ∀ j ∈ S, ∃ u ∈ U, ∃ v ∈ V, u * v = powerFreePart l j) :
    S.card ≤ U.card + (CubicSmoothCover.ratios V).card := by
  have h0 (j : ℕ) (hj : j ∈ S) : j ≠ 0 := by have := (mem_Icc.mp (hSI hj)).1; omega
  rw [← card_image_of_injOn (powerFreePart_injOn_interval hk (by omega) hn S hSI)]
  apply CubicSmoothCover.pair_count_ratios (S.image (powerFreePart l)) U V hU hV
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact hcover j hj
  intro a ha b hb c hc d hd hprod
  obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
  have hp (p : ℕ) : (w * x).factorization p % l = (y * z).factorization p % l := by
    rw [← powerFreePart_mul_residue (h0 w hw) (h0 x hx),
      ← powerFreePart_mul_residue (h0 y hy) (h0 z hz), hprod]
  have he := interval_products_residue_injective (r := 2) hk hn (by decide) (by omega)
    (w ::ₘ x ::ₘ 0) (y ::ₘ z ::ₘ 0) (by simp) (by simp)
    (by intro j hj; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
        rcases hj with rfl | rfl
        · exact hSI hw
        · exact hSI hx)
    (by intro j hj; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
        rcases hj with rfl | rfl
        · exact hSI hy
        · exact hSI hz)
    (by simpa using hp)
  simpa using congrArg (Multiset.map (powerFreePart l)) he

private theorem powerFreePart_cubic_prod_lower {n k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hn : k ^ l < n) (S : Finset ℕ) (hS : S ⊆ Icc (n + 1) (n + k)) :
    10000^(S.card-520) * (S.card-520).factorial ≤
      2281^(S.card-520) * ∏ j ∈ S, powerFreePart l j := by
  let f := powerFreePart l
  have hi : Set.InjOn f S := powerFreePart_injOn_interval hk (by omega) hn S hS
  let A := S.image f
  have hA (a : ℕ) (ha : a ∈ A) : 0 < a := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hjpos := (mem_Icc.mp (hS hj)).1
    exact Nat.pos_of_ne_zero (powerFreePart_nonzero (by omega))
  have hcount (x : ℕ) : 10000 * (A.filter (· ≤ x)).card ≤ 2281*x + 10000*520 := by
    let T := S.filter (fun j => f j ≤ x)
    have he : A.filter (· ≤ x) = T.image f := by
      ext a
      simp only [A, T, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hx⟩
        exact ⟨j, ⟨hj, hx⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hx⟩
    rw [he, card_image_of_injOn (hi.mono (filter_subset _ _))]
    let U := CubicSmoothCover.remaining 11 CubicSmoothCover.cutoff100 x
    let V := CubicSmoothCover.smooth 11 100
    have hcover : T.card ≤ U.card + (CubicSmoothCover.ratios V).card :=
      factor_cover_ratios hk hl hn T U V ((filter_subset _ _).trans hS)
        (fun _ => CubicSmoothCover.remaining_pos) (fun _ => CubicSmoothCover.smooth_pos)
        (fun j hj => CubicSmoothCover.factor100
          (hA (f j) (mem_image.mpr ⟨j, (mem_filter.mp hj).1, rfl⟩)) (mem_filter.mp hj).2)
    have hU : 10000 * U.card ≤ 2281*x + 62000 := CubicSmoothCover.remaining_100_card x
    have hV : (CubicSmoothCover.ratios V).card ≤ 513 := CubicSmoothCover.ratios_100_card
    change 10000 * T.card ≤ 2281 * x + 10000 * 520
    omega
  have h := scaled_prod_ge_of_card_below_shift A 520 10000 2281 hA hcount
  simpa only [A, card_image_of_injOn hi, prod_image hi, id_eq] using h

private theorem log_ratio_lower : (147/100:ℝ) ≤ Real.log (10000/2281) := by
  have h := Real.le_log_one_add_of_nonneg (x := (219/2281 : ℝ)) (by norm_num)
  rw [show (10000/2281:ℝ) = 2^2*(1 + 219/2281) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num at h ⊢
  linarith [Real.log_two_gt_d9]

set_option maxRecDepth 8192 in
private theorem explicit_factorial_ratio {k : ℕ} (hk : 250000 ≤ k) :
    let m := k - (Nat.primeCounting k + 520)
    2281^m * k.factorial < 10000^m * m.factorial := by
  let b := Nat.primeCounting k + 520
  let m := k - b
  change 2281^m * k.factorial < 10000^m * m.factorial
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkR : (250000 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog := CubicPrimeCount.log250000_ge.trans (Real.log_le_log (by norm_num) hkR)
  have hp := CubicPrimeCount.prime_count primorial_le_seven_halves_pow hk
  have hp' : (Nat.primeCounting k : ℝ) ≤ (128/1200:ℝ)*k := by
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (Nat.primeCounting k))
    linarith
  have hd : (520:ℝ) ≤ (520/250000:ℝ)*k := by linarith
  have hb : (b : ℝ) ≤ (128/1200 + 520/250000:ℝ)*k := by
    simp only [b, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hb_le : b ≤ k := by
    have hbR : (b : ℝ) ≤ k := by linarith
    exact_mod_cast hbR
  have hmR : (m : ℝ) = (k : ℝ) - b := Nat.cast_sub hb_le
  have hlogUpper := (div_le_iff₀ hk0).mp (CubicPrimeCount.log_div_le hkR)
  have hleft : (b : ℝ)*Real.log k ≤
      (128/100 + 520*13/250000:ℝ) * k := by
    simp only [b, Nat.cast_add, Nat.cast_ofNat, add_mul]
    linarith
  have hright : (147/100:ℝ)*((1-(128/1200+520/250000))*k) ≤
      (m:ℝ)*Real.log (10000/2281) := by
    have hmLower : ((1-(128/1200+520/250000):ℝ)*k) ≤ (m:ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left hmLower (by norm_num)).trans ?_
    rw [mul_comm (147/100:ℝ) (m:ℝ)]
    exact mul_le_mul_of_nonneg_left log_ratio_lower (Nat.cast_nonneg m)
  have hlogcmp : (b : ℝ) * Real.log k < (m : ℝ) * Real.log (10000/2281) := by
    linarith
  have hR : (k : ℝ)^b < (10000/2281:ℝ)^m := by
    apply (Real.log_lt_log_iff (pow_pos hk0 b)
      (pow_pos (by norm_num : (0 : ℝ) < 10000 / 2281) m)).1
    simpa only [Real.log_pow] using hlogcmp
  rw [div_pow, lt_div_iff₀ (by positivity)] at hR
  have hpower : k^b * 2281^m < 10000^m := by exact_mod_cast hR
  have hfac : k.factorial ≤ m.factorial * k^b := by
    have h := Nat.ascFactorial_le_pow_add m b
    have he : m+b = k := Nat.sub_add_cancel hb_le
    rw [he] at h
    have he' := Nat.factorial_mul_ascFactorial m b
    rw [he] at he'
    exact he'.symm.le.trans (Nat.mul_le_mul_left _ h)
  calc
    _ ≤ 2281^m * (m.factorial*k^b) := Nat.mul_le_mul_left _ hfac
    _ = m.factorial * (k^b * 2281^m) := by ring
    _ < m.factorial * 10000^m := Nat.mul_lt_mul_of_pos_left hpower (Nat.factorial_pos _)
    _ = _ := mul_comm _ _

/-- A prime exponent obstruction for every width at least 250,000. -/
theorem large_prime_exponent_obstruction_explicit {n k l : ℕ} (hk : 250000 ≤ k)
    (hl : 3 ≤ l) (hn : k ^ l < n) :
    ∃ p, k ≤ p ∧ p.Prime ∧
      ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p) := by
  by_contra! hbad
  obtain ⟨S, hS, hsize, hdvd, _⟩ := reduce_to_small_prime_parts n k l (by omega) hbad
  have hcount : ((range k).filter Nat.Prime).card ≤ Nat.primeCounting k := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ _)
  have hlow := powerFreePart_cubic_prod_lower (by omega) hl hn S hS
  have hd : (∏ j ∈ S, powerFreePart l j) ≤ k.factorial :=
    (Nat.le_of_dvd (Nat.factorial_pos _) hdvd).trans (Nat.factorial_le (Nat.sub_le _ _))
  let m := k - (Nat.primeCounting k + 520)
  let s := S.card - 520
  have hm : m ≤ s := by dsimp [m, s]; omega
  have hfac := explicit_factorial_ratio hk
  change 2281^m * k.factorial < 10000^m * m.factorial at hfac
  have hfac' : 2281^s * k.factorial < 10000^s * s.factorial := calc
    _ = 2281^(s-m) * (2281^m * k.factorial) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    _ < 2281^(s-m) * (10000^m * m.factorial) :=
      Nat.mul_lt_mul_of_pos_left hfac (by positivity)
    _ ≤ 10000^(s-m) * (10000^m * s.factorial) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul_left _ (Nat.factorial_le hm))
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  exact (not_lt_of_ge (hlow.trans (Nat.mul_le_mul_left _ hd))) hfac'

end ErdosSelfridge

/-- Erdős and Selfridge's large-prime valuation theorem for consecutive products. -/
private theorem valuation_for_closed_interval (k l n : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k) :
    ∃ p, k ≤ p ∧ p.Prime ∧ ¬ l ∣ (∏ m ∈ Icc (n + 1) (n + k), m).factorization p := by
  by_cases heven : 2 ∣ l
  · exact ErdosSelfridge.consecutive_strong_of_even_exponent hk heven hend
  by_cases hsmall : k ≤ 1000
  · exact ErdosSelfridge.consecutive_strong_through_thousand hk hsmall hl hend
  have hlodd : l = 3 ∨ 5 ≤ l := by omega
  by_cases hmiddle : k < 250000
  · exact ErdosSelfridge.consecutive_strong_of_sparse_sieve_cover
      ErdosSelfridge.sparseSieveCover_to_250001 k l n (by omega) (by omega) hk hlodd hend
  by_cases hshort : n ≤ k
  · exact ErdosSelfridge.short_interval k l n hk hl hend hshort
  by_contra! hdiv
  obtain ⟨i, hi, p, hpk, hp, hd⟩ := SylvesterSchur.exists_large_prime
    (show k < n + 1 by omega) (show 0 < k by omega)
  have hi' := mem_range.mp hi
  have hm : n + 1 + i ∈ Icc (n + 1) (n + k) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt := ErdosSelfridge.modulus_growth_of_large_prime (by omega) hl hpk hp hm hd
    (hdiv p hpk.le hp)
  obtain ⟨q, hqk, hq, hqnd⟩ := ErdosSelfridge.large_prime_exponent_obstruction_explicit
    (show 250000 ≤ k by omega) (show 3 ≤ l by omega) hgt
  exact hqnd (hdiv q hqk hq)

/-- If the endpoint reaches a prime at least k, one large prime has
multiplicity indivisible by the proposed exponent. -/
private theorem valuation_for_block (k n l : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l)
    (hprime : ∃ q : ℕ, k ≤ q ∧ q ≤ n + k ∧ q.Prime) :
    ∃ p, k ≤ p ∧ p.Prime ∧ ¬ l ∣ (∏ m ∈ Ioc n (n + k), m).factorization p := by
  obtain ⟨q, hkq, hqend, hq⟩ := hprime
  have hend : ErdosSelfridge.firstPrimeAtLeast k ≤ n + k :=
    (Nat.find_min' (Nat.exists_infinite_primes k) ⟨hkq, hq⟩).trans hqend
  have hinterval : Icc (n + 1) (n + k) = Ioc n (n + k) := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  simpa only [hinterval] using valuation_for_closed_interval k l n hk hl hend

private theorem two_consecutive_factors :
    ∀ (n x l : ℕ), 2 ≤ l → (∏ m ∈ Ioc n (n + 2), m) ≠ x ^ l := by
  intro n x l hl hp
  have hi : Ioc n (n + 2) = {n + 1, n + 2} := by
    ext i
    simp only [mem_Ioc, mem_insert, mem_singleton]
    omega
  have hmem : n + 1 ∉ ({n + 2} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  rw [hi, prod_insert hmem, prod_singleton] at hp
  have hc : Nat.Coprime (n + 1) (n + 2) := by
    change Nat.Coprime (n + 1) ((n + 1) + 1)
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hunit {a b : ℕ} (hab : a.Coprime b) : IsUnit (gcd a b) := by
    rw [gcd_eq_nat_gcd, hab.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (hunit hc) hp
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (hunit hc.symm) ((mul_comm _ _).trans hp)
  have hl0 : l ≠ 0 := by omega
  have ha0 : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, zero_pow hl0] at ha
    omega
  have hab : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h l
    omega
  have hterm : 2 ≤ l * a ^ (l - 1) := by
    calc
      2 ≤ l := hl
      _ = l * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ ha0)
  have hgap : a ^ l + 2 ≤ (a + 1) ^ l := by
    calc
      a ^ l + 2 ≤ a ^ l + l * a ^ (l - 1) := Nat.add_le_add_left hterm _
      _ ≤ _ := by simpa only [Nat.cast_id, mul_one] using
        (pow_add_mul_le_add_pow (b := (1 : ℕ)) (Nat.zero_le a) (Nat.zero_le _) l)
  have hle := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) l
  omega

private theorem prime_of_multiplicity_one :
    ∀ (k n : ℕ), 3 ≤ k → (¬ ∃ q : ℕ, k ≤ q ∧ q ≤ n + k ∧ q.Prime) →
    ∃ p : ℕ, p.Prime ∧ (∏ m ∈ Ioc n (n + k), m).factorization p = 1 := by
  intro k n hk hNoLargePrime
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.bertrand ((n + k) / 2) (by omega)
  have hpN : p ≤ n + k := by omega
  have hpk : p < k := lt_of_not_ge fun h => hNoLargePrime ⟨p, h, hpN, hp⟩
  have hnp : n < p := by omega
  have hUnique (m : ℕ) (hm : m ∈ Ioc n (n + k)) (hmp : m ≠ p) : ¬ p ∣ m := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    rintro ⟨t, rfl⟩
    have ht : 2 ≤ t := by
      by_contra! h
      interval_cases t <;> simp_all
    have ht' := Nat.mul_le_mul_left p ht
    omega
  refine ⟨p, hp, ?_⟩
  calc
    _ = ∑ m ∈ Ioc n (n + k), m.factorization p :=
      Nat.factorization_prod_apply fun m hm => by
        have h := (Finset.mem_Ioc.mp hm).1
        omega
    _ = p.factorization p := Finset.sum_eq_single_of_mem p (Finset.mem_Ioc.mpr ⟨hnp, hpN⟩)
      fun m hm hne => Nat.factorization_eq_zero_of_not_dvd (hUnique m hm hne)
    _ = 1 := by simp [hp.factorization]

/-- No block of two or more consecutive positive integers has a perfect-power product. -/
theorem OMA.consecutive_product_not_power :
    ∀ (k : ℕ), k ≥ 2 → ∀ (n x l : ℕ), 2 ≤ l →
      (∏ a ∈ Finset.Ioc n (n + k), a) ≠ x ^ l := by
  intro k hk n x l hl
  by_cases htwo : k = 2
  · subst k
    exact two_consecutive_factors n x l hl
  have hk' : 3 ≤ k := by omega
  intro hpower
  have hdiv (p : ℕ) : l ∣ (∏ m ∈ Ioc n (n + k), m).factorization p := by
    rw [hpower, Nat.factorization_pow]
    exact ⟨x.factorization p, rfl⟩
  by_cases hprime : ∃ q : ℕ, k ≤ q ∧ q ≤ n + k ∧ q.Prime
  · obtain ⟨p, _, _, hbad⟩ := valuation_for_block k n l hk' hl hprime
    exact hbad (hdiv p)
  · obtain ⟨p, _, hp⟩ := prime_of_multiplicity_one k n hk' hprime
    have h := hdiv p
    rw [hp] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega

end Conjectures.Goldbach.ErdosSelfridgeProof
