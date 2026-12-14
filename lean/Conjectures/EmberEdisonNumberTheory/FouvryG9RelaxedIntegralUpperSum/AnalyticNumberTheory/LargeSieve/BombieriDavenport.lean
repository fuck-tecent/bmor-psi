import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.AnalyticNumberTheory.Sieve.PanMeanValueBody
import Mathlib.NumberTheory.DirichletCharacter.GaussSum

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.LargeSieve.BombieriDavenport (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Finset
open scoped BigOperators
open Classical
open AnalyticNumberTheory.Sieve

noncomputable section

set_option maxHeartbeats 4000000 in
lemma charReal_periodic_zmod {q : ℕ} (hq : 0 < q) {m n : ℤ}
    (hmn : m ≡ n [ZMOD (q : ℤ)]) :
    charReal ((m : ℝ) / (q : ℝ)) = charReal ((n : ℝ) / (q : ℝ)) := by
  rcases (Int.modEq_iff_add_fac.mp hmn) with ⟨t, ht⟩
  have hm : m = n - (q : ℤ) * t := by omega
  calc
    charReal ((m : ℝ) / (q : ℝ)) = charReal (((n : ℝ) / (q : ℝ)) + (-(t : ℝ))) := by
      congr 1
      rw [hm]
      norm_num
      field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']
      ring
    _ = charReal ((n : ℝ) / (q : ℝ)) := by
      simpa using charReal_periodic_int ((n : ℝ) / (q : ℝ)) (-t)

lemma cast_mul_sum {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    (c : ℂ) * (∑ x ∈ s, (f x : ℂ)) = (algebraMap ℝ ℂ) (c * ∑ x ∈ s, f x) := by
  calc
    (c : ℂ) * (∑ x ∈ s, (f x : ℂ)) = ∑ x ∈ s, (c : ℂ) * (f x : ℂ) := by
      rw [Finset.mul_sum]
    _ = ∑ x ∈ s, ((c * f x : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro x hx
      norm_num
    _ = ((∑ x ∈ s, (c * f x : ℝ)) : ℂ) := by
      simp
    _ = (algebraMap ℝ ℂ) (c * ∑ x ∈ s, f x) := by
      rw [show (∑ x ∈ s, ((c * f x : ℝ) : ℂ)) =
          (algebraMap ℝ ℂ) (∑ x ∈ s, (c * f x : ℝ)) by
            exact (map_sum (algebraMap ℝ ℂ) (fun x => c * f x) s).symm]
      congr 1
      rw [Finset.mul_sum]

lemma zmodSum_eq_rangeSum {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    (∑ a : ZMod q, f a) = ∑ r ∈ Finset.range q, f (r : ZMod q) := by
  exact zmod_sum_range f

set_option maxHeartbeats 4000000 in
lemma zmodParseval_zmod {q : ℕ} [NeZero q] (z : ZMod q → ℂ) :
    (∑ a : ZMod q, ‖∑ x : ZMod q, charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) * z x‖ ^ 2) =
      (q : ℝ) * ∑ x : ZMod q, ‖z x‖ ^ 2 := by
  let z' : ℕ → ℂ := fun r => z (r : ZMod q)
  have hL : (∑ a : ZMod q, ‖∑ x : ZMod q, charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) * z x‖ ^ 2)
      = ∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q, charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z' r‖ ^ 2 := by
    rw [zmodSum_eq_rangeSum]
    apply Finset.sum_congr rfl
    intro a ha
    have haq : (a : ZMod q).val = a := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    rw [haq]
    congr 1
    rw [zmodSum_eq_rangeSum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hrq : (r : ZMod q).val = r := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    rw [hrq]
  have hR : (q : ℝ) * ∑ x : ZMod q, ‖z x‖ ^ 2 = (q : ℝ) * ∑ r ∈ Finset.range q, ‖z' r‖ ^ 2 := by
    congr 1
    rw [zmodSum_eq_rangeSum]
  have hP := zmodParseval (NeZero.pos q) z'
  have hP2 : (∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q, charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z' r‖ ^ 2)
      = (q : ℝ) * ∑ r ∈ Finset.range q, ‖z' r‖ ^ 2 := by
    have hc : ((∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q, charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z' r‖ ^ 2 : ℝ) : ℂ)
        = (algebraMap ℝ ℂ) ((q : ℝ) * (∑ r ∈ Finset.range q, ‖z' r‖ ^ 2)) := by
      calc
        ((∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q, charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z' r‖ ^ 2 : ℝ) : ℂ)
            = (q : ℂ) * (∑ r ∈ Finset.range q, ((‖z' r‖ ^ 2 : ℝ) : ℂ)) := by
              simpa [map_sum] using hP
        _ = (algebraMap ℝ ℂ) ((q : ℝ) * (∑ r ∈ Finset.range q, ‖z' r‖ ^ 2)) := by
              exact cast_mul_sum (Finset.range q) (q : ℝ) (fun r => ‖z' r‖ ^ 2)
    exact Complex.ofReal_inj.mp hc
  calc
    (∑ a : ZMod q, ‖∑ x : ZMod q, charReal ((a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) * z x‖ ^ 2)
        = ∑ a ∈ Finset.range q, ‖∑ r ∈ Finset.range q, charReal ((a : ℝ) * (r : ℝ) / (q : ℝ)) * z' r‖ ^ 2 := hL
    _ = (q : ℝ) * ∑ r ∈ Finset.range q, ‖z' r‖ ^ 2 := hP2
    _ = (q : ℝ) * ∑ x : ZMod q, ‖z x‖ ^ 2 := hR.symm

lemma dirichletChar_norm_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    ‖χ a‖ = 1 := by
  have : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  let n : ℕ := Fintype.card (ZMod q)ˣ
  have hn : n ≠ 0 := ne_of_gt (Fintype.card_pos (α := (ZMod q)ˣ))
  have hpow_u : ha.unit ^ n = 1 := pow_card_eq_one (G := (ZMod q)ˣ) (x := ha.unit)
  have hspec : (a : ZMod q) = (ha.unit : ZMod q) := ha.unit_spec.symm
  have hpow_l : a ^ n = 1 := by
    rw [hspec]
    simpa using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hpow_u
  have hpow_χ : (χ a) ^ n = 1 := by
    rw [← map_pow, hpow_l, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow_χ hn

lemma dirichletChar_norm_le_one (q : ℕ) (χ : DirichletCharacter ℂ q) (a : ZMod q) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · rw [dirichletChar_norm_unit χ ha]
  · have hz : χ a = 0 := MulChar.map_nonunit χ ha
    rw [hz]
    norm_num

lemma charNormSq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, ‖χ a‖ ^ 2) = (q.totient : ℝ) := by
  calc
    (∑ a : ZMod q, ‖χ a‖ ^ 2) = ∑ a : ZMod q, (if IsUnit a then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : IsUnit a
      · have hnorm : ‖χ a‖ = 1 := dirichletChar_norm_unit χ h
        simp [h, hnorm]
      · have h0 : χ a = 0 := χ.map_nonunit h
        simp [h, h0]
    _ = (q.totient : ℝ) := by

      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun a : ZMod q => IsUnit a)).card = q.totient := by

        rw [← Fintype.card_subtype]
        refine (Fintype.card_congr ?_).trans (ZMod.card_units_eq_totient q)
        refine ⟨fun x => x.2.unit, fun u => ⟨(u : ZMod q), ⟨u, rfl⟩⟩, ?_, ?_⟩
        · intro x
          apply Subtype.ext
          exact x.2.unit_spec.symm
        · intro u
          ext
          rfl
      simp [hcard]

lemma charOrthSum_star {q : ℕ} [NeZero q] (a b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b) =
      if IsUnit a ∧ IsUnit b ∧ a = b then (q.totient : ℂ) else 0 := by

  calc
    (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b)
        = star (∑ χ : DirichletCharacter ℂ q, χ a * star (χ b)) := by
          change (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b) =
            (starRingEnd ℂ) (∑ χ : DirichletCharacter ℂ q, χ a * star (χ b))
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro χ hχ
          change star (χ a) * χ b = star (χ a * star (χ b))
          rw [star_mul, star_star]
          ring
    _ = if IsUnit a ∧ IsUnit b ∧ a = b then (q.totient : ℂ) else 0 := by
          rw [charOrthSum (Nat.pos_of_ne_zero (NeZero.ne q)) a b]

          split_ifs <;> simp

lemma charParseval_units {q : ℕ} [NeZero q] (T : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, star (χ x) * T x‖ ^ 2) =
      (q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then ‖T x‖ ^ 2 else 0) := by
  have hC : (∑ χ : DirichletCharacter ℂ q, (‖∑ x : ZMod q, star (χ x) * T x‖ ^ 2 : ℂ)) =
      (q.totient : ℂ) * (∑ x : ZMod q, (if IsUnit x then (‖T x‖ ^ 2 : ℂ) else 0)) := by
    calc
      (∑ χ : DirichletCharacter ℂ q, (‖∑ x : ZMod q, star (χ x) * T x‖ ^ 2 : ℂ))
          = ∑ x : ZMod q, ∑ y : ZMod q,
              T x * star (T y) * (∑ χ : DirichletCharacter ℂ q, star (χ x) * χ y) := by

            calc
              (∑ χ : DirichletCharacter ℂ q, (‖∑ x : ZMod q, star (χ x) * T x‖ ^ 2 : ℂ))
                  = ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ∑ y : ZMod q,
                      (star (χ x) * T x) * star (star (χ y) * T y) := by
                    apply Finset.sum_congr rfl
                    intro χ hχ
                    exact normSq_sum_eq_sum_mul_star (Finset.univ)
                      (fun x : ZMod q => star (χ x) * T x)
              _ = ∑ x : ZMod q, ∑ y : ZMod q,
                    T x * star (T y) * (∑ χ : DirichletCharacter ℂ q, star (χ x) * χ y) := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro x hx
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl
                    intro y hy
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro χ hχ
                    rw [star_mul, star_star]
                    ring
      _ = ∑ x : ZMod q, ∑ y : ZMod q,
            T x * star (T y) * (if IsUnit x ∧ IsUnit y ∧ x = y then (q.totient : ℂ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            exact congrArg (fun t : ℂ => T x * star (T y) * t) (charOrthSum_star x y)
      _ = ∑ x : ZMod q, T x * star (T x) * (if IsUnit x then (q.totient : ℂ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hx' : IsUnit x
            · rw [Finset.sum_eq_single x]
              · simp [hx']
              · intro y hy hxy
                have hfalse : ¬ (IsUnit x ∧ IsUnit y ∧ x = y) := by
                  intro h
                  exact hxy (h.2.2.symm)
                simp [hfalse]
              · intro hnx
                exact False.elim (hnx (Finset.mem_univ x))
            · simp [hx']
      _ = (q.totient : ℂ) * ∑ x : ZMod q, (if IsUnit x then (‖T x‖ ^ 2 : ℂ) else 0) := by
            have h1 : (∑ x : ZMod q, T x * star (T x) * (if IsUnit x then (q.totient : ℂ) else 0)) =
                ∑ x : ZMod q, (if IsUnit x then T x * star (T x) * (q.totient : ℂ) else 0) := by
              apply Finset.sum_congr rfl
              intro x hx
              by_cases h : IsUnit x <;> simp [h]
            have h2 : (∑ x : ZMod q, (if IsUnit x then T x * star (T x) * (q.totient : ℂ) else 0)) =
                (q.totient : ℂ) * ∑ x : ZMod q, (if IsUnit x then (‖T x‖ ^ 2 : ℂ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              by_cases h : IsUnit x
              · have hmul : T x * star (T x) = (‖T x‖ ^ 2 : ℂ) := by
                  have hc := Complex.mul_conj (T x)
                  rw [Complex.normSq_eq_norm_sq] at hc
                  simpa using hc
                simp [h]
                change T x * star (T x) * (q.totient : ℂ) = (q.totient : ℂ) * (‖T x‖ ^ 2 : ℂ)
                rw [hmul]
                ring
              · simp [h]
            exact h1.trans h2

  exact Complex.ofReal_inj.mp (by
    calc
      ((∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, star (χ x) * T x‖ ^ 2 : ℝ) : ℂ)
          = ∑ χ : DirichletCharacter ℂ q, (‖∑ x : ZMod q, star (χ x) * T x‖ ^ 2 : ℂ) := by
            simp
      _ = (q.totient : ℂ) * (∑ x : ZMod q, (if IsUnit x then (‖T x‖ ^ 2 : ℂ) else 0)) := hC
      _ = (algebraMap ℝ ℂ) ((q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then ‖T x‖ ^ 2 else 0)) := by
            have hmid : (q.totient : ℂ) * (∑ x : ZMod q, (((if IsUnit x then ‖T x‖ ^ 2 else 0 : ℝ) : ℂ))) =
                (algebraMap ℝ ℂ) ((q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then ‖T x‖ ^ 2 else 0)) := by
              simp
            calc
              (q.totient : ℂ) * (∑ x : ZMod q, (if IsUnit x then (‖T x‖ ^ 2 : ℂ) else 0))
                  = (q.totient : ℂ) * (∑ x : ZMod q, (((if IsUnit x then ‖T x‖ ^ 2 else 0 : ℝ) : ℂ))) := by
                    congr 1
                    apply Finset.sum_congr rfl
                    intro x hx
                    by_cases h : IsUnit x <;> simp [h]
              _ = (algebraMap ℝ ℂ) ((q.totient : ℝ) * ∑ x : ZMod q, (if IsUnit x then ‖T x‖ ^ 2 else 0)) := hmid)

lemma unitsSum_eq_reducedFracs {q : ℕ} [NeZero q] (T : ZMod q → ℂ) :
    (∑ x : ZMod q, (if IsUnit x then ‖T x‖ ^ 2 else 0)) =
      ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q), ‖T (r : ZMod q)‖ ^ 2 := by
  calc
    (∑ x : ZMod q, (if IsUnit x then ‖T x‖ ^ 2 else 0))
        = ∑ r ∈ Finset.range q,
            (if IsUnit (r : ZMod q) then ‖T (r : ZMod q)‖ ^ 2 else 0) := by
          rw [zmodSum_eq_rangeSum (f := fun x : ZMod q =>
            if IsUnit x then ‖T x‖ ^ 2 else 0)]
    _ = ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q), ‖T (r : ZMod q)‖ ^ 2 := by
          rw [← Finset.sum_filter]
          have hext : (Finset.range q).filter (fun r : ℕ => IsUnit (r : ZMod q)) =
              (Finset.range q).filter (fun r : ℕ => r.Coprime q) := by
            ext r
            constructor
            · intro h
              rw [Finset.mem_filter] at h ⊢
              exact ⟨h.1, (ZMod.isUnit_iff_coprime r q).1 h.2⟩
            · intro h
              rw [Finset.mem_filter] at h ⊢
              exact ⟨h.1, (ZMod.isUnit_iff_coprime r q).2 h.2⟩
          rw [hext]
