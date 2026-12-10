import Mathlib

/-!
# Bilinear large sieve over Farey fractions and their inverses

Assuming the sharp additive large sieve `LargeSieveStmt` (verbatim the first conjunct of the
frozen target statement), we prove

* `ls_interval`, `ls_interval_crude`: the large sieve for coefficients on `Icc 1 M`;
* `ls_inverse`, `ls_inverse_gcdA`: the same with the frequency `x` replaced by an inverse of
  `x` modulo `c` (the map to inverses permutes the reduced residues);
* `ls_bilinear`: the bilinear form, by Cauchy-Schwarz over the pairs `(c, x)`;
* `kl_weighted`, `kl_weighted_dyadic`: the weighted Kloosterman corollary.
-/

open Finset

namespace DISoft

/-- The sharp additive large sieve, verbatim first conjunct of the frozen target. -/
def LargeSieveStmt : Prop :=
  ∀ (M : ℤ) (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q → ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I * (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2 ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2

/-- Exponential sum with integer frequency `k` over `Icc 1 M`, modulus `c`. -/
noncomputable def eSum (a : ℕ → ℂ) (M c : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, a m * Complex.exp (2 * Real.pi * Complex.I * (((k : ℂ) * (m : ℂ)) / (c : ℂ)))

/-- Reduced residues modulo `c`. -/
def redRes (c : ℕ) : Finset ℕ := (Finset.range c).filter (fun x => Nat.Coprime x c)

/-- Periodicity of the phase in the frequency. -/
lemma exp_freq_congr (c : ℕ) (hc : 0 < c) (k k' : ℤ) (h : k ≡ k' [ZMOD c]) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k : ℂ) * (m : ℂ)) / (c : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((k' : ℂ) * (m : ℂ)) / (c : ℂ))) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  have hk : (k' : ℂ) = (k : ℂ) + (c : ℂ) * (t : ℂ) := by
    have : k' = k + (c : ℤ) * t := by linarith
    rw [this]; push_cast; ring
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have harg : 2 * Real.pi * Complex.I * ((((k : ℂ) + (c : ℂ) * (t : ℂ)) * (m : ℂ)) / (c : ℂ)) =
      2 * Real.pi * Complex.I * (((k : ℂ) * (m : ℂ)) / (c : ℂ)) +
        (((t * (m : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [hk, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eSum_congr (a : ℕ → ℂ) (M c : ℕ) (hc : 0 < c) (k k' : ℤ) (h : k ≡ k' [ZMOD c]) :
    eSum a M c k = eSum a M c k' := by
  unfold eSum
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [exp_freq_congr c hc k k' h m]

lemma Icc_sum_shift {β : Type*} [AddCommMonoid β] (M : ℕ) (f : ℕ → β) :
    ∑ m ∈ Finset.Icc 1 M, f m = ∑ n ∈ Finset.range M, f (n + 1) := by
  symm
  refine Finset.sum_nbij' (fun n => n + 1) (fun m => m - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
  · intro n _; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm; show m - 1 + 1 = m; omega
  · intro n _; rfl

/-- The core interval form in terms of `eSum`. -/
theorem ls_eSum (hLS : LargeSieveStmt) (a : ℕ → ℂ) (M C : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ redRes c, ‖eSum a M c (x : ℤ)‖ ^ 2 ≤
      ((M - 1 : ℝ) + (C : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have h := hLS 1 M C (fun n => a (n + 1)) hM hC
  have hsum : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.Icc 1 M, f m = ∑ n ∈ Finset.range M, f (n + 1) :=
    fun f => Icc_sum_shift M f
  have hsumR : ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 = ∑ n ∈ Finset.range M, ‖a (n + 1)‖ ^ 2 :=
    Icc_sum_shift M (fun m => ‖a m‖ ^ 2)
  have hterm : ∀ c x : ℕ, ‖eSum a M c (x : ℤ)‖ ^ 2 = ‖∑ n ∈ Finset.range M, a (n + 1) *
      Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (((1 : ℤ) + (n : ℤ) : ℤ) : ℂ)) /
        (c : ℂ)))‖ ^ 2 := by
    intro c x
    unfold eSum
    rw [hsum]
    have hp : ∀ n : ℕ, ((x : ℤ) : ℂ) * (((n + 1 : ℕ)) : ℂ) = (x : ℂ) * (((1 : ℤ) + (n : ℤ) : ℤ) : ℂ) := by
      intro n; push_cast; ring
    simp only [hp]
  simp only [redRes, hterm]
  rw [hsumR]
  exact h

/-- Item 1 (sharp): interval form. -/
theorem ls_interval (hLS : LargeSieveStmt) (a : ℕ → ℂ) (M C : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ ^ 2 ≤
      ((M - 1 : ℝ) + (C : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have h := ls_eSum hLS a M C hM hC
  unfold eSum redRes at h
  simpa only [Int.cast_natCast] using h

/-- Item 1 (crude): interval form with constant `C^2 + M`. -/
theorem ls_interval_crude (hLS : LargeSieveStmt) (a : ℕ → ℂ) (M C : ℕ) (hM : 1 ≤ M)
    (hC : 1 ≤ C) :
    ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ ^ 2 ≤
      ((C : ℝ) ^ 2 + M) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  refine (ls_interval hLS a M C hM hC).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => by positivity))
  linarith

/-! ## Inverses permute the reduced residues -/

section Inverse

variable (inv : ℕ → ℕ → ℤ)

/-- Reduced representative of the inverse. -/
def sig (c x : ℕ) : ℕ := Int.toNat (Int.emod (inv c x) (c : ℤ))

lemma sig_cast (c x : ℕ) (hc : 0 < c) : ((sig inv c x : ℕ) : ℤ) = Int.emod (inv c x) (c : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hc.ne'))

lemma sig_lt (c x : ℕ) (hc : 0 < c) : sig inv c x < c := by
  have h1 := sig_cast inv c x hc
  have h2 : Int.emod (inv c x) (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hc)
  omega

lemma sig_modEq (c x : ℕ) (hc : 0 < c) : ((sig inv c x : ℕ) : ℤ) ≡ inv c x [ZMOD c] := by
  rw [sig_cast inv c x hc]
  exact Int.mod_modEq _ _

variable (hinv : ∀ c x : ℕ, 0 < c → Nat.Coprime x c → (x : ℤ) * inv c x ≡ 1 [ZMOD c])
include hinv

lemma sig_mul (c x : ℕ) (hc : 0 < c) (hx : Nat.Coprime x c) :
    (x : ℤ) * ((sig inv c x : ℕ) : ℤ) ≡ 1 [ZMOD c] :=
  ((sig_modEq inv c x hc).mul_left _).trans (hinv c x hc hx)

lemma sig_coprime (c x : ℕ) (hc : 0 < c) (hx : Nat.Coprime x c) :
    Nat.Coprime (sig inv c x) c := by
  have h := sig_mul inv hinv c x hc hx
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  apply Nat.isCoprime_iff_coprime.mp
  exact ⟨x, k, by linear_combination -hk⟩

lemma sig_sig (c x : ℕ) (hc : 0 < c) (hxc : x < c) (hx : Nat.Coprime x c) :
    sig inv c (sig inv c x) = x := by
  set y := sig inv c x with hy
  have h1 : (x : ℤ) * (y : ℤ) ≡ 1 [ZMOD c] := sig_mul inv hinv c x hc hx
  have h2 : (y : ℤ) * inv c y ≡ 1 [ZMOD c] := hinv c y hc (sig_coprime inv hinv c x hc hx)
  have h3 : inv c y ≡ x [ZMOD c] := by
    calc inv c y = 1 * inv c y := by ring
      _ ≡ ((x : ℤ) * y) * inv c y [ZMOD c] := h1.symm.mul_right _
      _ = (x : ℤ) * (y * inv c y) := by ring
      _ ≡ (x : ℤ) * 1 [ZMOD c] := h2.mul_left _
      _ = x := by ring
  have h4 : ((sig inv c y : ℕ) : ℤ) ≡ x [ZMOD c] := (sig_modEq inv c y hc).trans h3
  have l1 := sig_lt inv c y hc
  unfold Int.ModEq at h4
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hxc)] at h4
  exact_mod_cast h4

lemma sum_inv_eq (c : ℕ) (hc : 0 < c) (g : ℤ → ℝ) (hg : ∀ k k' : ℤ, k ≡ k' [ZMOD c] → g k = g k') :
    ∑ x ∈ redRes c, g (inv c x) = ∑ x ∈ redRes c, g (x : ℤ) := by
  have e1 : ∑ x ∈ redRes c, g (inv c x) = ∑ x ∈ redRes c, g ((sig inv c x : ℕ) : ℤ) :=
    Finset.sum_congr rfl (fun x _ => hg _ _ (sig_modEq inv c x hc).symm)
  rw [e1]
  refine Finset.sum_nbij' (sig inv c) (sig inv c) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [redRes, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨sig_lt inv c x hc, sig_coprime inv hinv c x hc hx.2⟩
  · intro x hx
    simp only [redRes, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨sig_lt inv c x hc, sig_coprime inv hinv c x hc hx.2⟩
  · intro x hx
    simp only [redRes, Finset.mem_filter, Finset.mem_range] at hx
    exact sig_sig inv hinv c x hc hx.1 hx.2
  · intro x hx
    simp only [redRes, Finset.mem_filter, Finset.mem_range] at hx
    exact sig_sig inv hinv c x hc hx.1 hx.2
  · intro x _; rfl

/-- Item 2: inverse form (sharp constant). -/
theorem ls_inverse (hLS : LargeSieveStmt) (a : ℕ → ℂ) (M C : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((inv c x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ ^ 2 ≤
      ((M - 1 : ℝ) + (C : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  refine le_of_eq_of_le ?_ (ls_eSum hLS a M C hM hC)
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have hc0 : 0 < c := by simp only [Finset.mem_Icc] at hc; omega
  exact sum_inv_eq inv hinv c hc0 (fun k => ‖eSum a M c k‖ ^ 2)
    (fun k k' h => by simp only [eSum_congr a M c hc0 k k' h])

end Inverse

lemma gcdA_inv (c x : ℕ) (_hc : 0 < c) (hx : Nat.Coprime x c) :
    (x : ℤ) * Nat.gcdA x c ≡ 1 [ZMOD c] := by
  have h := Nat.gcd_eq_gcd_ab x c
  rw [hx] at h
  apply Int.modEq_iff_dvd.mpr
  exact ⟨Nat.gcdB x c, by push_cast at h; linarith⟩

/-- Item 2, concrete instance with `Nat.gcdA`. -/
theorem ls_inverse_gcdA (hLS : LargeSieveStmt) (a : ℕ → ℂ) (M C : ℕ) (hM : 1 ≤ M)
    (hC : 1 ≤ C) :
    ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((Nat.gcdA x c : ℂ) * (m : ℂ)) / (c : ℂ)))‖ ^ 2 ≤
      ((M - 1 : ℝ) + (C : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 :=
  ls_inverse (fun c x => Nat.gcdA x c) gcdA_inv hLS a M C hM hC

/-! ## Bilinear form -/

/-- Item 3: bilinear large sieve over pairs `(x, inverse of x)`. -/
theorem ls_bilinear (hLS : LargeSieveStmt) (inv : ℕ → ℕ → ℤ)
    (hinv : ∀ c x : ℕ, 0 < c → Nat.Coprime x c → (x : ℤ) * inv c x ≡ 1 [ZMOD c])
    (a b : ℕ → ℂ) (M N C : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ *
      ‖∑ n ∈ Finset.Icc 1 N, b n *
        Complex.exp (2 * Real.pi * Complex.I * (((inv c x : ℂ) * (n : ℂ)) / (c : ℂ)))‖ ≤
      Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt ((C : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos C with h0 | hC
  · subst h0; simp only [Finset.Icc_eq_empty_of_lt, zero_lt_one,
      Finset.sum_empty]; positivity
  rw [Finset.sum_sigma']
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [← Finset.sum_sigma' (Finset.Icc 1 C) (fun c => (Finset.range c).filter
      (fun x => Nat.Coprime x c)) (fun c x => ‖∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ ^ 2),
    ← Finset.sum_sigma' (Finset.Icc 1 C) (fun c => (Finset.range c).filter
      (fun x => Nat.Coprime x c)) (fun c x => ‖∑ n ∈ Finset.Icc 1 N, b n *
        Complex.exp (2 * Real.pi * Complex.I * (((inv c x : ℂ) * (n : ℂ)) / (c : ℂ)))‖ ^ 2)]
  have hA := Real.sqrt_le_sqrt (ls_interval_crude hLS a M C hM hC)
  have hB : ∑ c ∈ Finset.Icc 1 C, ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      ‖∑ n ∈ Finset.Icc 1 N, b n *
        Complex.exp (2 * Real.pi * Complex.I * (((inv c x : ℂ) * (n : ℂ)) / (c : ℂ)))‖ ^ 2 ≤
      ((C : ℝ) ^ 2 + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    refine (ls_inverse inv hinv hLS b N C hN hC).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => by positivity))
    linarith
  have hB' := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_mul (by positivity)] at hA hB'
  calc _ ≤ (Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2)) *
        (Real.sqrt ((C : ℝ) ^ 2 + N) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) :=
        mul_le_mul hA hB' (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-! ## Weighted Kloosterman corollary -/

lemma kl_open (a b : ℕ → ℂ) (M N c : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n *
      (∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))) =
    ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
      (∑ m ∈ Finset.Icc 1 M, a m *
        Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))) *
      (∑ n ∈ Finset.Icc 1 N, b n *
        Complex.exp (2 * Real.pi * Complex.I * (((Nat.gcdA x c : ℂ) * (n : ℂ)) / (c : ℂ)))) := by
  have hsplit : ∀ (m n x : ℕ), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (((Nat.gcdA x c : ℂ) * (n : ℂ)) / (c : ℂ))) := by
    intro m n x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit, Finset.sum_mul_sum, Finset.mul_sum]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun m _ =>
    Finset.sum_congr rfl (fun n _ => ?_)))
  ring

/-- Core weighted bound with `0 ≤ W` and weights bounded on `Icc 1 C`. -/
theorem kl_weighted_core (hLS : LargeSieveStmt) (a b : ℕ → ℂ) (M N C : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (w : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ c ∈ Finset.Icc 1 C, |w c| ≤ W) :
    ‖∑ c ∈ Finset.Icc 1 C, (w c : ℂ) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * (∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))))‖ ≤
      W * Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt ((C : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  simp_rw [kl_open]
  have hbil := ls_bilinear hLS (fun c x => Nat.gcdA x c) gcdA_inv a b M N C hM hN
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ c ∈ Finset.Icc 1 C, W * ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
        ‖∑ m ∈ Finset.Icc 1 M, a m *
          Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) * (m : ℂ)) / (c : ℂ)))‖ *
        ‖∑ n ∈ Finset.Icc 1 N, b n *
          Complex.exp (2 * Real.pi * Complex.I * (((Nat.gcdA x c : ℂ) * (n : ℂ)) / (c : ℂ)))‖ := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (hw c hc) ?_ (norm_nonneg _) hW
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun x _ => norm_mul _ _)
    _ = W * _ := by rw [← Finset.mul_sum]
    _ ≤ W * (Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt ((C : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)) := mul_le_mul_of_nonneg_left hbil hW
    _ = _ := by ring

/-- Item 4: weighted Kloosterman corollary, with `kl` as in the frozen target. -/
theorem kl_weighted (hLS : LargeSieveStmt) (a b : ℕ → ℂ) (M N C : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hC : 1 ≤ C) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ c ∈ Finset.Icc 1 C, |w c| ≤ W) :
    let kl : ℕ → ℕ → ℕ → ℂ := fun m n c => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))
    ‖∑ c ∈ Finset.Icc 1 C, (w c : ℂ) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * kl m n c‖ ≤
      W * Real.sqrt ((C : ℝ) ^ 2 + M) * Real.sqrt ((C : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  intro kl
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw 1 (by simp only [Finset.mem_Icc]; omega))
  exact kl_weighted_core hLS a b M N C hM hN w W hW hw

/-- Item 4, dyadic variant: moduli in `Icc C1 C2`. -/
theorem kl_weighted_dyadic (hLS : LargeSieveStmt) (a b : ℕ → ℂ) (M N C1 C2 : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hC1 : 1 ≤ C1) (w : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ c ∈ Finset.Icc C1 C2, |w c| ≤ W) :
    let kl : ℕ → ℕ → ℕ → ℂ := fun m n c => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))
    ‖∑ c ∈ Finset.Icc C1 C2, (w c : ℂ) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * kl m n c‖ ≤
      W * Real.sqrt ((C2 : ℝ) ^ 2 + M) * Real.sqrt ((C2 : ℝ) ^ 2 + N) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  intro kl
  set w' : ℕ → ℝ := fun c => if C1 ≤ c then w c else 0 with hw'
  have hw'b : ∀ c ∈ Finset.Icc 1 C2, |w' c| ≤ W := by
    intro c hc
    simp only [hw']
    split_ifs with h
    · exact hw c (by simp only [Finset.mem_Icc] at hc ⊢; omega)
    · simpa using hW
  have key := kl_weighted_core hLS a b M N C2 hM hN w' W hW hw'b
  refine le_of_eq_of_le ?_ key
  congr 1
  have hset : Finset.Icc C1 C2 = (Finset.Icc 1 C2).filter (fun c => C1 ≤ c) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [hw', kl]
  split_ifs <;> simp

end DISoft
