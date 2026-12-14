import Conjectures.EmberEdisonNumberTheory.OeisConsecutiveProductsPowerfulParts.Erdos935

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/Erdos935All.lean
Adapted for Goldbach.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Polynomial Filter Real

namespace Erdos935All

 
noncomputable def AB : ℕ → ℤ[X] × ℤ[X]
  | 0 => (X, X + 1)
  | k + 1 => ((AB k).1 * (AB k).2.comp (X + 1), (AB k).2 * (AB k).1.comp (X + 1))

noncomputable def A (k : ℕ) : ℤ[X] := (AB k).1
noncomputable def B (k : ℕ) : ℤ[X] := (AB k).2
noncomputable def C (k : ℕ) : ℤ[X] := A k - B k

lemma A_zero : A 0 = X := rfl
lemma B_zero : B 0 = X + 1 := rfl
lemma A_succ (k : ℕ) : A (k + 1) = A k * (B k).comp (X + 1) := rfl
lemma B_succ (k : ℕ) : B (k + 1) = B k * (A k).comp (X + 1) := rfl

lemma monic_X_add_one : (X + 1 : ℤ[X]).Monic := monic_X_add_C 1
lemma natDegree_X_add_one : (X + 1 : ℤ[X]).natDegree = 1 := natDegree_X_add_C 1

lemma monic_deg (k : ℕ) : (A k).Monic ∧ (B k).Monic ∧
    (A k).natDegree = 2 ^ k ∧ (B k).natDegree = 2 ^ k := by
  induction k with
  | zero => exact ⟨monic_X, monic_X_add_one, by simp [A_zero], by rw [B_zero, natDegree_X_add_one]; rfl⟩
  | succ k ih =>
    obtain ⟨ha, hb, da, db⟩ := ih
    have h1 : (X + 1 : ℤ[X]).natDegree ≠ 0 := by rw [natDegree_X_add_one]; norm_num
    have hbc : ((B k).comp (X + 1)).Monic := hb.comp monic_X_add_one h1
    have hac : ((A k).comp (X + 1)).Monic := ha.comp monic_X_add_one h1
    refine ⟨ha.mul hbc, hb.mul hac, ?_, ?_⟩
    · rw [A_succ, ha.natDegree_mul hbc, natDegree_comp, natDegree_X_add_one, da, db]; ring
    · rw [B_succ, hb.natDegree_mul hac, natDegree_comp, natDegree_X_add_one, da, db]; ring

lemma C_succ (k : ℕ) :
    C (k + 1) = C k * (B k).comp (X + 1) - B k * (C k).comp (X + 1) := by
  simp only [C, A_succ, B_succ, sub_comp]; ring

 
lemma natDegree_cross_le (f g : ℤ[X]) (hg : g.Monic) (hg1 : 1 ≤ g.natDegree) :
    (f * g.comp (X + 1) - g * f.comp (X + 1)).natDegree ≤ f.natDegree + g.natDegree - 1 := by
  by_cases hf : f = 0
  · simp [hf]
  have h1 : (X + 1 : ℤ[X]).natDegree ≠ 0 := by rw [natDegree_X_add_one]; norm_num
  have hlX : (X + 1 : ℤ[X]).leadingCoeff = 1 := monic_X_add_one
  have hgc : g.comp (X + 1) ≠ 0 := (hg.comp monic_X_add_one h1).ne_zero
  have hfc : f.comp (X + 1) ≠ 0 := by
    intro h0
    have := congrArg leadingCoeff h0
    rw [leadingCoeff_comp h1, hlX, one_pow, mul_one, leadingCoeff_zero] at this
    exact hf (leadingCoeff_eq_zero.mp this)
  have hg0 : g ≠ 0 := hg.ne_zero
  set p := f * g.comp (X + 1)
  set q := g * f.comp (X + 1)
  have hp0 : p ≠ 0 := mul_ne_zero hf hgc
  have hq0 : q ≠ 0 := mul_ne_zero hg0 hfc
  have hdp : p.natDegree = f.natDegree + g.natDegree := by
    simp only [p]; rw [natDegree_mul hf hgc, natDegree_comp, natDegree_X_add_one, mul_one]
  have hdq : q.natDegree = f.natDegree + g.natDegree := by
    simp only [q]; rw [natDegree_mul hg0 hfc, natDegree_comp, natDegree_X_add_one, mul_one]; ring
  have hlc : p.leadingCoeff = q.leadingCoeff := by
    simp only [p, q]
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_comp h1, leadingCoeff_comp h1, hlX]
    simp; ring
  have hdeg : p.degree = q.degree := by
    rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0, hdp, hdq]
  by_cases hpq : p - q = 0
  · rw [hpq]; simp
  have hlt := degree_sub_lt hdeg hp0 hlc
  have := natDegree_lt_natDegree hpq hlt
  omega

lemma natDegree_C_le (k : ℕ) : (C k).natDegree ≤ 2 ^ k - (k + 1) := by
  induction k with
  | zero => simp [C, A_zero, B_zero]
  | succ k ih =>
    obtain ⟨_, hb, _, db⟩ := monic_deg k
    have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [C_succ]
    have := natDegree_cross_le (C k) (B k) hb (by rw [db]; exact hk1)
    rw [db] at this
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

 
lemma eval_lower (k : ℕ) (m : ℤ) (hm : 0 ≤ m) :
    m ^ (2 ^ k) ≤ (A k).eval m ∧ m ^ (2 ^ k) ≤ (B k).eval m := by
  induction k generalizing m with
  | zero => simp [A_zero, B_zero]
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih m hm
    obtain ⟨ha1, hb1⟩ := ih (m + 1) (by linarith)
    have hmm : m ^ (2 ^ k) ≤ (m + 1) ^ (2 ^ k) := pow_le_pow_left₀ hm (by linarith) _
    have h0 : 0 ≤ m ^ (2 ^ k) := pow_nonneg hm _
    have e : m ^ (2 ^ (k + 1)) = m ^ (2 ^ k) * m ^ (2 ^ k) := by rw [pow_succ, pow_mul, sq]
    rw [A_succ, B_succ, eval_mul, eval_mul, eval_comp, eval_comp, eval_add, eval_X, eval_one, e]
    exact ⟨mul_le_mul ha (hmm.trans hb1) h0 (h0.trans ha),
      mul_le_mul hb (hmm.trans ha1) h0 (h0.trans hb)⟩

lemma A_eval_zero (k : ℕ) : (A k).eval 0 = 0 := by
  induction k with
  | zero => simp [A_zero]
  | succ k ih => rw [A_succ, eval_mul, ih, zero_mul]

lemma B_eval_zero_pos (k : ℕ) : 0 < (B k).eval 0 := by
  induction k with
  | zero => simp [B_zero]
  | succ k ih =>
    rw [B_succ, eval_mul, eval_comp]
    have := (eval_lower k 1 (by norm_num)).1
    simp at this ⊢
    exact mul_pos ih (by linarith)

lemma C_ne_zero (k : ℕ) : C k ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp only [C, eval_sub, A_eval_zero, eval_zero] at this
  linarith [B_eval_zero_pos k]

 

noncomputable def P (k : ℕ) : ℤ[X] := ∏ i ∈ Finset.range (k + 2), (X + Polynomial.C (i : ℤ))

lemma P_dvd_succ (k : ℕ) : P k ∣ P (k + 1) := by
  unfold P; rw [Finset.prod_range_succ _ (k + 2)]; exact dvd_mul_right _ _

lemma P_comp_dvd_succ (k : ℕ) : (P k).comp (X + 1) ∣ P (k + 1) := by
  unfold P
  have : (∏ i ∈ Finset.range (k + 2), (X + Polynomial.C (i : ℤ))).comp (X + 1) =
      ∏ i ∈ Finset.range (k + 2), (X + Polynomial.C (((i + 1 : ℕ)) : ℤ)) := by
    rw [← Polynomial.coe_compRingHom_apply, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Polynomial.coe_compRingHom_apply, add_comp, X_comp, C_comp]
    push_cast; rw [Polynomial.C_add, Polynomial.C_1]; ring
  rw [this, show k + 1 + 2 = (k + 2) + 1 by ring,
    Finset.prod_range_succ' (fun i => X + Polynomial.C ((i : ℕ) : ℤ)) (k + 2)]
  exact dvd_mul_right _ _

lemma comp_dvd_comp {p q : ℤ[X]} (h : p ∣ q) : p.comp (X + 1) ∣ q.comp (X + 1) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.comp (X + 1), by rw [mul_comp]⟩

lemma AB_dvd_P (k : ℕ) : A k ∣ P k ^ (2 ^ k) ∧ B k ∣ P k ^ (2 ^ k) := by
  induction k with
  | zero =>
    have hP : P 0 = (X + Polynomial.C ((0 : ℕ) : ℤ)) * (X + Polynomial.C ((1 : ℕ) : ℤ)) := by
      unfold P; simp [Finset.prod_range_succ]
    rw [hP, pow_zero, pow_one, A_zero, B_zero]
    constructor
    · exact ⟨X + Polynomial.C ((1 : ℕ) : ℤ), by simp⟩
    · exact ⟨X + Polynomial.C ((0 : ℕ) : ℤ), by simp; ring⟩
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih
    have h2 : P (k + 1) ^ (2 ^ (k + 1)) = P (k + 1) ^ (2 ^ k) * P (k + 1) ^ (2 ^ k) := by
      rw [← pow_add]; ring_nf
    have hP1 : P k ^ (2 ^ k) ∣ P (k + 1) ^ (2 ^ k) := pow_dvd_pow_of_dvd (P_dvd_succ k) _
    have hP2 : (P k ^ (2 ^ k)).comp (X + 1) ∣ P (k + 1) ^ (2 ^ k) := by
      rw [pow_comp]; exact pow_dvd_pow_of_dvd (P_comp_dvd_succ k) _
    rw [A_succ, B_succ, h2]
    exact ⟨mul_dvd_mul (ha.trans hP1) ((comp_dvd_comp hb).trans hP2),
      mul_dvd_mul (hb.trans hP1) ((comp_dvd_comp ha).trans hP2)⟩

lemma prod_Icc_eq_range (n j : ℕ) :
    ∏ m ∈ Finset.Icc n (n + j), m = ∏ i ∈ Finset.range (j + 1), (n + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by ring, Finset.prod_Icc_succ_top (by omega), ih,
      Finset.prod_range_succ (fun i => n + i) (j + 1)]; ring

lemma P_eval (k n : ℕ) :
    (P k).eval (n : ℤ) = ((∏ m ∈ Finset.Icc n (n + (k + 1)), m : ℕ) : ℤ) := by
  rw [prod_Icc_eq_range, P, eval_prod]; push_cast
  exact Finset.prod_congr rfl (fun i _ => by simp)

 

lemma abs_eval_le (p : ℤ[X]) (m : ℕ) (hdeg : p.natDegree ≤ m) (n : ℤ) (hn : 1 ≤ n) :
    |p.eval n| ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * n ^ m := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℤ) < n)]
  have hi' : i ≤ m := by simp at hi; omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hi') (abs_nonneg _)

 

open AbcStatement

lemma rad_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

lemma rad_le_mul_of_subset {x y z : ℕ} (h : x.primeFactors ⊆ y.primeFactors ∪ z.primeFactors) :
    naturalRadical x ≤ naturalRadical y * naturalRadical z := by
  unfold naturalRadical
  calc ∏ p ∈ x.primeFactors, p ≤ ∏ p ∈ y.primeFactors ∪ z.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' h
          (fun p hp _ => by
            rcases Finset.mem_union.mp hp with hp | hp <;>
              exact (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ (∏ p ∈ y.primeFactors ∪ z.primeFactors, p) * ∏ p ∈ y.primeFactors ∩ z.primeFactors, p :=
        Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos))
    _ = _ := Finset.prod_union_inter


 
lemma abc_core {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hab : NaturalInequalityAt ε K)
    (s d t Rp : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hsum : s + d = t) (hpf : (s * t).primeFactors ⊆ Rp.primeFactors) :
    (t : ℝ) ≤ K * ((naturalRadical Rp : ℝ) * d) ^ (1 + ε) := by
  obtain ⟨a, b, hcop, ha, hb⟩ := Nat.exists_coprime s d
  set g := s.gcd d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at ha; omega
    · exact h0
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, zero_mul] at hb; omega
    · exact h0
  have ht : t = (a + b) * g := by rw [← hsum, ha, hb]; ring
  have habc := hab a b (a + b) ha0 hb0 hcop rfl
  have hpf' : (a * b * (a + b)).primeFactors ⊆ Rp.primeFactors ∪ b.primeFactors := by
    have hst0 : s * t ≠ 0 := by rw [ht]; positivity
    have h1 : (a * (a + b)) ∣ s * t := by rw [ha, ht]; exact ⟨g * g, by ring⟩
    rw [show a * b * (a + b) = (a * (a + b)) * b by ring,
      Nat.primeFactors_mul (by positivity) (by positivity)]
    exact Finset.union_subset_union ((Nat.primeFactors_mono h1 hst0).trans hpf) subset_rfl
  have hrad : naturalRadical (a * b * (a + b)) ≤ naturalRadical Rp * b :=
    (rad_le_mul_of_subset hpf').trans (Nat.mul_le_mul_left _ (rad_le_self hb0.ne'))
  have hradR : (naturalRadical (a * b * (a + b)) : ℝ) ≤ (naturalRadical Rp : ℝ) * b := by
    exact_mod_cast hrad
  have hτ1 : 1 ≤ 1 + ε := by linarith
  have hR : (0 : ℝ) ≤ (naturalRadical Rp : ℝ) := Nat.cast_nonneg _
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have h1 : (((a + b : ℕ)) : ℝ) ≤ K * ((naturalRadical Rp : ℝ) * b) ^ (1 + ε) :=
    habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR (by linarith)) hK)
  have hd' : (d : ℝ) = b * g := by rw [hb]; push_cast; ring
  have ht' : (t : ℝ) = ((a + b : ℕ) : ℝ) * g := by rw [ht]; push_cast; ring
  have hgτ : (g : ℝ) ≤ (g : ℝ) ^ (1 + ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hgR hτ1
  have hX : 0 ≤ K * ((naturalRadical Rp : ℝ) * b) ^ (1 + ε) :=
    mul_nonneg hK (Real.rpow_nonneg (mul_nonneg hR (Nat.cast_nonneg _)) _)
  rw [ht', hd']
  calc ((a + b : ℕ) : ℝ) * g ≤ K * ((naturalRadical Rp : ℝ) * b) ^ (1 + ε) * g :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ K * ((naturalRadical Rp : ℝ) * b) ^ (1 + ε) * (g : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left hgτ hX
    _ = K * ((naturalRadical Rp : ℝ) * (b * g)) ^ (1 + ε) := by
        rw [← mul_assoc (naturalRadical Rp : ℝ),
          Real.mul_rpow (mul_nonneg hR (Nat.cast_nonneg _)) (by linarith)]; ring

 

lemma final_general {Q R n K τ ε c0 : ℝ} {D ℓ : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hQ : 0 ≤ Q)
    (hK : 1 ≤ K) (hc0 : 1 ≤ c0) (hτ : 1 ≤ τ) (hε : 0 < ε) (hDl : ℓ ≤ D)
    (hδ : 2 * (D : ℝ) * (τ - 1) ≤ ε / 2)
    (habc : n ^ D ≤ K * (R * (c0 * n ^ (D - ℓ))) ^ τ)
    (harith : R ^ 2 * Q ≤ (2 * n) ^ (2 * (ℓ + 1)))
    (hbig : K ^ 2 * c0 ^ (2 * τ) * (2 : ℝ) ^ (2 * ((ℓ : ℝ) + 1) * τ) < n ^ (ε / 2)) :
    Q < n ^ (2 + ε) := by
  have hn0 : 0 < n := by linarith
  rcases hQ.eq_or_lt with hQ0 | hQp
  · rw [← hQ0]; positivity
  have hR0 : 0 < R := by linarith
  have hK0 : 0 < K := by linarith
  have hc00 : 0 < c0 := by linarith
  have hτ0 : 0 < τ := by linarith
  set L := Real.log n with hLdef
  have hL : 0 ≤ L := Real.log_nonneg hn
  have hr : 0 ≤ Real.log R := Real.log_nonneg hR
  have hc : 0 ≤ Real.log c0 := Real.log_nonneg hc0
  have hk : 0 ≤ Real.log K := Real.log_nonneg hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDl' : ((D - ℓ : ℕ) : ℝ) = D - ℓ := Nat.cast_sub hDl
  have e1 : D * L ≤ Real.log K + τ * (Real.log R + (Real.log c0 + (D - ℓ) * L)) := by
    have := Real.log_le_log (by positivity) habc
    rw [Real.log_pow, Real.log_mul hK0.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_mul hR0.ne' (by positivity), Real.log_mul hc00.ne' (by positivity),
      Real.log_pow, hDl'] at this
    exact this
  have e2 : 2 * Real.log R + Real.log Q ≤ 2 * ((ℓ : ℝ) + 1) * (Real.log 2 + L) := by
    have := Real.log_le_log (by positivity) harith
    rw [Real.log_mul (by positivity) hQp.ne', Real.log_pow, Real.log_pow,
      Real.log_mul (by norm_num) hn0.ne'] at this
    push_cast at this; linarith
  have e3 : 2 * Real.log K + 2 * τ * Real.log c0 + 2 * ((ℓ : ℝ) + 1) * τ * Real.log 2
      < ε / 2 * L := by
    have := Real.log_lt_log (by positivity) hbig
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow hc00, Real.log_rpow (by norm_num), Real.log_rpow hn0] at this
    push_cast at this; linarith
  have key : τ * Real.log Q < τ * ((2 + ε) * L) := by
    have p1 := mul_le_mul_of_nonneg_left e2 hτ0.le
    have p2 := mul_le_mul_of_nonneg_left hδ hL
    have p3 : 0 ≤ ε * (τ - 1) * L := by
      have := sub_nonneg.2 hτ; positivity
    nlinarith [p1, p2, p3, e1, e3]
  have hq : Real.log Q < (2 + ε) * L := lt_of_mul_lt_mul_left key hτ0.le
  calc Q = Real.exp (Real.log Q) := (Real.exp_log hQp).symm
    _ < Real.exp (Real.log n * (2 + ε)) := Real.exp_lt_exp.mpr (by rw [← hLdef]; linarith)
    _ = n ^ (2 + ε) := (Real.rpow_def_of_pos hn0 _).symm

 

open Erdos935Abc in

 
theorem erdos_935_parts_i_of_abc (h : AbcInequality) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  intro ε hε ℓ hℓ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  set D : ℕ := 2 ^ k with hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_two_pow
  have hkD : k + 1 ≤ D := Nat.lt_two_pow_self
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * D) by positivity)
  obtain ⟨T, hTpos, hab⟩ := h N
  set K : ℝ := (T : ℝ) with hKdef
  have hK : 1 ≤ K := by rw [hKdef]; exact_mod_cast hTpos
  set δ : ℝ := 1 / ((N : ℝ) + 1) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  set τ : ℝ := 1 + δ with hτdef
  have hτ : 1 ≤ τ := by linarith
  have hδε : 2 * (D : ℝ) * (τ - 1) ≤ ε / 2 := by
    have h1 : δ < ε / (4 * D) := by simpa [hδdef] using hN
    have h2 : 2 * (D : ℝ) * δ ≤ 2 * D * (ε / (4 * D)) :=
      mul_le_mul_of_nonneg_left h1.le (by positivity)
    have h3 : 2 * (D : ℝ) * (ε / (4 * D)) = ε / 2 := by field_simp; ring
    simp only [hτdef]; linarith
  set S : ℤ := ∑ i ∈ Finset.range ((C k).natDegree + 1), |(C k).coeff i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set c0 : ℝ := 1 + (S : ℝ) with hc0def
  have hc0 : 1 ≤ c0 := by
    have : (0 : ℝ) ≤ S := by exact_mod_cast hS0
    linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hroots : ∀ᶠ n : ℕ in atTop, (C k).eval (n : ℤ) ≠ 0 := by
    have hfin : ((fun n : ℕ => (n : ℤ)) ⁻¹' {x | (C k).IsRoot x}).Finite :=
      Set.Finite.preimage Nat.cast_injective.injOn
        (Polynomial.finite_setOf_isRoot (C_ne_zero k))
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simpa using hn
  filter_upwards [hlim.eventually_gt_atTop
      (K ^ 2 * c0 ^ (2 * τ) * (2 : ℝ) ^ (2 * (((k + 1 : ℕ) : ℝ) + 1) * τ)),
    eventually_ge_atTop (k + 1), eventually_ge_atTop 1, hroots] with n hbig hnk hn1 hC
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn1
  set a : ℤ := (A k).eval (n : ℤ) with ha
  set b : ℤ := (B k).eval (n : ℤ) with hb
  have hlow := eval_lower k n (by positivity)
  have hnD : (1 : ℤ) ≤ (n : ℤ) ^ D := one_le_pow₀ hnZ
  have ha1 : (n : ℤ) ^ D ≤ a := hlow.1
  have hb1 : (n : ℤ) ^ D ≤ b := hlow.2
  have hCab : (C k).eval (n : ℤ) = a - b := by simp [C, ha, hb]
  set ua := a.natAbs with hua'
  set ub := b.natAbs with hub'
  have hua : (ua : ℤ) = a := Int.natAbs_of_nonneg (by linarith)
  have hub : (ub : ℤ) = b := Int.natAbs_of_nonneg (by linarith)
  have hua1 : 1 ≤ ua := by exact_mod_cast (show (1 : ℤ) ≤ ua by rw [hua]; linarith)
  have hub1 : 1 ≤ ub := by exact_mod_cast (show (1 : ℤ) ≤ ub by rw [hub]; linarith)
  set d := (a - b).natAbs with hd
  have hd0 : 0 < d := Int.natAbs_pos.mpr (by rw [← hCab]; exact hC)
  set Pn := ∏ m ∈ Finset.Icc n (n + (k + 1)), m with hPn
  have hPn0 : Pn ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun m hm => by simp [Finset.mem_Icc] at hm; omega)
  obtain ⟨hAP, hBP⟩ := AB_dvd_P k
  have hPe := P_eval k n
  have hdvdA : ua ∣ Pn ^ D := by
    have h1 := Polynomial.eval_dvd (x := (n : ℤ)) hAP
    rw [eval_pow, hPe] at h1
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h2
    exact h2
  have hdvdB : ub ∣ Pn ^ D := by
    have h1 := Polynomial.eval_dvd (x := (n : ℤ)) hBP
    rw [eval_pow, hPe] at h1
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h2
    exact h2
  have hpf : (min ua ub * max ua ub).primeFactors ⊆ Pn.primeFactors := by
    rw [min_mul_max]
    have hdiv : ua * ub ∣ Pn ^ (D + D) := by rw [pow_add]; exact mul_dvd_mul hdvdA hdvdB
    have := Nat.primeFactors_mono hdiv (pow_ne_zero _ hPn0)
    rwa [Nat.primeFactors_pow _ (by omega)] at this
  have hsum : min ua ub + d = max ua ub := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_min, Nat.cast_max]
    rw [hua, hub, hd, Int.natCast_natAbs]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (by linarith)]; ring
  have habc0 := abc_core hδ0 (by linarith) hab (min ua ub) d (max ua ub) Pn
    (by omega) hd0 hsum hpf
  
  have hDle : (n : ℝ) ^ D ≤ (max ua ub : ℕ) := by
    have h1 : ((n : ℤ)) ^ D ≤ (ua : ℤ) := by rw [hua]; exact ha1
    have h2 : (n : ℝ) ^ D ≤ (ua : ℝ) := by exact_mod_cast h1
    exact h2.trans (by exact_mod_cast le_max_left ua ub)
  have hdle : (d : ℝ) ≤ c0 * (n : ℝ) ^ (D - (k + 1)) := by
    have h1 := abs_eval_le (C k) (D - (k + 1)) (natDegree_C_le k) (n : ℤ) hnZ
    rw [hCab] at h1
    have h2 : (d : ℤ) ≤ S * (n : ℤ) ^ (D - (k + 1)) := by
      rw [hd, Int.natCast_natAbs]; exact h1
    have h3 : (d : ℝ) ≤ (S : ℝ) * (n : ℝ) ^ (D - (k + 1)) := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (D - (k + 1)) := by positivity
    nlinarith
  set R : ℝ := (naturalRadical Pn : ℝ) with hRdef
  have hR1 : 1 ≤ R := by rw [hRdef]; exact_mod_cast naturalRadical_pos Pn
  have habcF : (n : ℝ) ^ D ≤ K * (R * (c0 * (n : ℝ) ^ (D - (k + 1)))) ^ τ := by
    refine hDle.trans (habc0.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hdle (by linarith)) (by linarith)
  
  have hPle : Pn ≤ (2 * n) ^ ((k + 1) + 1) := by
    have h1 : Pn ≤ (n + (k + 1)) ^ (Finset.Icc n (n + (k + 1))).card :=
      Finset.prod_le_pow_card _ _ _ (fun m hm => (Finset.mem_Icc.mp hm).2)
    rw [Nat.card_Icc, show n + (k + 1) + 1 - n = (k + 1) + 1 by omega] at h1
    exact h1.trans (Nat.pow_le_pow_left (by omega) _)
  have harithN : naturalRadical Pn ^ 2 * Erdos367.B 2 Pn ≤ (2 * n) ^ (2 * ((k + 1) + 1)) := by
    calc naturalRadical Pn ^ 2 * Erdos367.B 2 Pn ≤ Pn ^ 2 := rad_sq_mul_B_le Pn hPn0
      _ ≤ ((2 * n) ^ ((k + 1) + 1)) ^ 2 := Nat.pow_le_pow_left hPle 2
      _ = (2 * n) ^ (2 * ((k + 1) + 1)) := by rw [← pow_mul]; ring_nf
  have harith : R ^ 2 * (Erdos367.B 2 Pn : ℝ) ≤ (2 * (n : ℝ)) ^ (2 * ((k + 1) + 1)) := by
    rw [hRdef]; exact_mod_cast harithN
  exact final_general (D := D) (ℓ := k + 1) hnR hR1 (Nat.cast_nonneg _) hK hc0 hτ hε hkD
    hδε habcF harith hbig

end Erdos935All
