import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIBilinear

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIDyadicLedger (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeIIRange (N u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun d => u < d)

@[simp] theorem mem_vaughanTypeIIRange {N u d : ℕ} :
    d ∈ vaughanTypeIIRange N u ↔ 0 < d ∧ d ≤ N ∧ u < d := by
  simp [vaughanTypeIIRange, Nat.succ_le_iff, and_assoc]

def vaughanCanonicalDyadicBases (N u : ℕ) : Finset ℕ :=
  (vaughanTypeIIRange N u).image (Nat.log 2)

def vaughanCanonicalDyadicBlock (N u k : ℕ) : Finset ℕ :=
  (vaughanTypeIIRange N u).filter (fun d => Nat.log 2 d = k)

@[simp] theorem mem_vaughanCanonicalDyadicBlock {N u k d : ℕ} :
    d ∈ vaughanCanonicalDyadicBlock N u k ↔
      0 < d ∧ d ≤ N ∧ u < d ∧ Nat.log 2 d = k := by
  simp [vaughanCanonicalDyadicBlock, and_assoc]

theorem mem_vaughanCanonicalDyadicBases_iff {N u k : ℕ} :
    k ∈ vaughanCanonicalDyadicBases N u ↔
      ∃ d ∈ vaughanCanonicalDyadicBlock N u k, True := by
  simp [vaughanCanonicalDyadicBases, vaughanCanonicalDyadicBlock]

theorem vaughanCanonicalDyadicBlock_pow_bounds {N u k d : ℕ}
    (hd : d ∈ vaughanCanonicalDyadicBlock N u k) :
    2 ^ k ≤ d ∧ d < 2 ^ (k + 1) := by
  have hpos : 0 < d := (mem_vaughanCanonicalDyadicBlock.mp hd).1
  have hlog : Nat.log 2 d = k :=
    (mem_vaughanCanonicalDyadicBlock.mp hd).2.2.2
  exact (Nat.log_eq_iff (Or.inr ⟨by omega, hpos.ne'⟩)).mp hlog

theorem sum_vaughanCanonicalDyadicBlock {M : Type*} [AddCommMonoid M]
    (N u : ℕ) (f : ℕ → M) :
    (∑ k ∈ vaughanCanonicalDyadicBases N u,
      ∑ d ∈ vaughanCanonicalDyadicBlock N u k, f d) =
        ∑ d ∈ vaughanTypeIIRange N u, f d := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun d hd => Finset.mem_image.mpr ⟨d, hd, rfl⟩) f

theorem card_vaughanCanonicalDyadicBases_le (N u : ℕ) :
    (vaughanCanonicalDyadicBases N u).card ≤ Nat.log 2 N + 1 := by
  calc
    (vaughanCanonicalDyadicBases N u).card ≤
        (Finset.range (Nat.log 2 N + 1)).card := by
      apply Finset.card_le_card
      intro k hk
      rw [Finset.mem_range]
      rw [vaughanCanonicalDyadicBases, Finset.mem_image] at hk
      obtain ⟨d, hd, rfl⟩ := hk
      have hdN : d ≤ N := (mem_vaughanTypeIIRange.mp hd).2.1
      exact Nat.lt_succ_of_le (Nat.log_monotone hdN)
    _ = Nat.log 2 N + 1 := Finset.card_range _

def vaughanCanonicalDyadicRectangles (N u v : ℕ) : Finset (ℕ × ℕ) :=
  vaughanCanonicalDyadicBases N u ×ˢ vaughanCanonicalDyadicBases N v

theorem card_vaughanCanonicalDyadicRectangles_le (N u v : ℕ) :
    (vaughanCanonicalDyadicRectangles N u v).card ≤ (Nat.log 2 N + 1) ^ 2 := by
  rw [vaughanCanonicalDyadicRectangles, Finset.card_product, pow_two]
  exact Nat.mul_le_mul (card_vaughanCanonicalDyadicBases_le N u)
    (card_vaughanCanonicalDyadicBases_le N v)

def vaughanTypeIIFullAt (n u v : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d => u < d),
    ∑ e ∈ (n / d).divisors.filter (fun e => v < e),
      vaughanMoebiusCoeff d * vaughanMangoldtCoeff e

theorem vaughanTypeIIFullAt_eq_vaughanThird (n u v : ℕ) :
    vaughanTypeIIFullAt n u v = (Sieve.vaughanThird n u v : ℂ) := by
  unfold vaughanTypeIIFullAt Sieve.vaughanThird
    vaughanMoebiusCoeff vaughanMangoldtCoeff
  push_cast
  rfl

theorem vaughanTypeIIFullAt_eq_bounded_rectangular {n N u v : ℕ}
    (hn : 0 < n) (hnN : n ≤ N) :
    vaughanTypeIIFullAt n u v =
      ∑ d ∈ vaughanTypeIIRange N u,
        ∑ e ∈ vaughanTypeIIRange N v,
          if d * e ∣ n then
            vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0 := by
  unfold vaughanTypeIIFullAt
  have hdset : n.divisors.filter (fun d => u < d) =
      (vaughanTypeIIRange N u).filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hud⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      exact ⟨mem_vaughanTypeIIRange.mpr
        ⟨hdpos, (Nat.le_of_dvd hn hdn).trans hnN, hud⟩, hdn⟩
    · rintro ⟨hd, hdn⟩
      exact ⟨⟨hdn, hn.ne'⟩,
        (mem_vaughanTypeIIRange.mp hd).2.2⟩
  rw [hdset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdn : d ∣ n
  · simp only [if_pos hdn]
    have hdpos : 0 < d := (mem_vaughanTypeIIRange.mp hd).1
    have hndpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
    have heset : (n / d).divisors.filter (fun e => v < e) =
        (vaughanTypeIIRange N v).filter (fun e => d * e ∣ n) := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hed, _⟩, hve⟩
        have hmul : d * e ∣ n := (Nat.dvd_div_iff_mul_dvd hdn).mp hed
        have hepos : 0 < e := Nat.pos_of_dvd_of_pos hed hndpos
        have hen : e ≤ n := Nat.le_of_dvd hn ((dvd_mul_left e d).trans hmul)
        exact ⟨mem_vaughanTypeIIRange.mpr ⟨hepos, hen.trans hnN, hve⟩, hmul⟩
      · rintro ⟨he, hmul⟩
        have hed : e ∣ n / d := (Nat.dvd_div_iff_mul_dvd hdn).mpr hmul
        exact ⟨⟨hed, hndpos.ne'⟩,
          (mem_vaughanTypeIIRange.mp he).2.2⟩
    rw [heset, Finset.sum_filter]
  · have hde : ∀ e : ℕ, ¬ d * e ∣ n := by
      intro e h
      exact hdn ((dvd_mul_right d e).trans h)
    simp [hdn, hde]

theorem vaughanTypeIIFullAt_eq_sum_canonical_blocks {n N u v : ℕ}
    (hn : 0 < n) (hnN : n ≤ N) :
    vaughanTypeIIFullAt n u v =
      ∑ k ∈ vaughanCanonicalDyadicBases N u,
        ∑ l ∈ vaughanCanonicalDyadicBases N v,
          ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
            ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
              if d * e ∣ n then
                vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0 := by
  rw [vaughanTypeIIFullAt_eq_bounded_rectangular hn hnN]
  rw [← sum_vaughanCanonicalDyadicBlock N u (fun d =>
    ∑ e ∈ vaughanTypeIIRange N v,
      if d * e ∣ n then
        vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0)]
  apply Finset.sum_congr rfl
  intro k hk

  rw [Finset.sum_comm, ← sum_vaughanCanonicalDyadicBlock N v]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

def vaughanTypeIICanonicalBlockPrefix
    (b : ℕ → ℂ) (y N u v k l q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    b n * χ.1 (n : ZMod q) *
      ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
        ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
          if d * e ∣ n then
            vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0

def vaughanTypeIICanonicalBilinearBlock
    (b : ℕ → ℂ) (y N u v k l q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
    (vaughanMoebiusCoeff d * χ.1 (d : ZMod q)) *
      ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
        (vaughanMangoldtCoeff e * χ.1 (e : ZMod q)) *
          ∑ m ∈ Finset.Icc 1 (y / (d * e)),
            b (d * e * m) * χ.1 (m : ZMod q)

theorem vaughanTypeIICanonicalBlockPrefix_eq_bilinear
    (b : ℕ → ℂ) (y N u v k l q : ℕ) (χ : PrimitiveCharacter q) :
    vaughanTypeIICanonicalBlockPrefix b y N u v k l q χ =
      vaughanTypeIICanonicalBilinearBlock b y N u v k l q χ := by
  unfold vaughanTypeIICanonicalBlockPrefix vaughanTypeIICanonicalBilinearBlock
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hdpos : 0 < d := (mem_vaughanCanonicalDyadicBlock.mp hd).1
  have hepos : 0 < e := (mem_vaughanCanonicalDyadicBlock.mp he).1
  have hkpos : 0 < d * e := Nat.mul_pos hdpos hepos
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  rw [sum_multiples_Icc_reindex
    (fun n => b n * χ.1 (n : ZMod q) *
      (vaughanMoebiusCoeff d * vaughanMangoldtCoeff e)) hkpos]
  apply Finset.sum_congr rfl
  intro m hm
  have hcast : ((d * e * m : ℕ) : ZMod q) =
      (d : ZMod q) * (e : ZMod q) * (m : ZMod q) := by
    simp only [Nat.cast_mul]
  rw [hcast, map_mul, map_mul]
  ring

def vaughanTypeIIFullPrefix
    (b : ℕ → ℂ) (y u v q : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    b n * χ.1 (n : ZMod q) * vaughanTypeIIFullAt n u v

theorem vaughanTypeIIFullPrefix_eq_sum_canonical_bilinear
    (b : ℕ → ℂ) (y N u v q : ℕ) (χ : PrimitiveCharacter q) (hyN : y ≤ N) :
    vaughanTypeIIFullPrefix b y u v q χ =
      ∑ k ∈ vaughanCanonicalDyadicBases N u,
        ∑ l ∈ vaughanCanonicalDyadicBases N v,
          vaughanTypeIICanonicalBilinearBlock b y N u v k l q χ := by
  calc
    vaughanTypeIIFullPrefix b y u v q χ =
        ∑ n ∈ Finset.Icc 1 y,
          b n * χ.1 (n : ZMod q) *
            (∑ k ∈ vaughanCanonicalDyadicBases N u,
              ∑ l ∈ vaughanCanonicalDyadicBases N v,
                ∑ d ∈ vaughanCanonicalDyadicBlock N u k,
                  ∑ e ∈ vaughanCanonicalDyadicBlock N v l,
                    if d * e ∣ n then
                      vaughanMoebiusCoeff d * vaughanMangoldtCoeff e else 0) := by
      unfold vaughanTypeIIFullPrefix
      apply Finset.sum_congr rfl
      intro n hn
      rw [vaughanTypeIIFullAt_eq_sum_canonical_blocks
        (Finset.mem_Icc.mp hn).1 ((Finset.mem_Icc.mp hn).2.trans hyN)]
    _ = ∑ k ∈ vaughanCanonicalDyadicBases N u,
          ∑ l ∈ vaughanCanonicalDyadicBases N v,
            vaughanTypeIICanonicalBlockPrefix b y N u v k l q χ := by
      unfold vaughanTypeIICanonicalBlockPrefix
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _ = ∑ k ∈ vaughanCanonicalDyadicBases N u,
          ∑ l ∈ vaughanCanonicalDyadicBases N v,
            vaughanTypeIICanonicalBilinearBlock b y N u v k l q χ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      exact vaughanTypeIICanonicalBlockPrefix_eq_bilinear b y N u v k l q χ

end

end AnalyticNumberTheory.LargeSieve
