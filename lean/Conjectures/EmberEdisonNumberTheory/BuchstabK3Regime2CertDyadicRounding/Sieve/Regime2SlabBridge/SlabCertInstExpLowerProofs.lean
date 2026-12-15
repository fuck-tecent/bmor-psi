import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstSciProofs

namespace BuchstabSwitching.SieveInst

noncomputable section

private def inv32Succ64Lb : List ℕ := [
  576460752303423488, 288230376151711744, 192153584101141162, 144115188075855872,
  115292150460684697, 96076792050570581, 82351536043346212, 72057594037927936
]

private def checkInv32Succ : ℕ → List ℕ → Bool
  | _, [] => true
  | j, c :: rest => decide (c * (32 * (j + 1)) ≤ q64Scale) && checkInv32Succ (j + 1) rest

private lemma inv32Succ64Lb_ok : checkInv32Succ 0 inv32Succ64Lb = true := by decide

private def expGeLoopQ64 (x64 : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, r => r
  | c :: rest, t, r =>
    let tx := (t * x64) >>> 64
    let t' := (tx * c) >>> 64
    expGeLoopQ64 x64 rest t' (r + t')

private lemma expGeLoopQ64_sound {x : ℝ} (hx_nn : 0 ≤ x) {x64 : ℕ}
    (hx64 : (x64 : ℝ) / (q64Scale : ℝ) ≤ x) :
    ∀ (cs : List ℕ) (j t r : ℕ), checkInv32Succ j cs = true →
      (t : ℝ) / (q64Scale : ℝ) ≤ (x / 32) ^ j / (j.factorial : ℝ) →
      (r : ℝ) / (q64Scale : ℝ) ≤ ∑ m ∈ Finset.range (j + 1), (x / 32) ^ m / (m.factorial : ℝ) →
      (expGeLoopQ64 x64 cs t r : ℝ) / (q64Scale : ℝ) ≤
        ∑ m ∈ Finset.range (j + 1 + cs.length), (x / 32) ^ m / (m.factorial : ℝ)
  | [], _, _, r, _, _, hr => by simpa [expGeLoopQ64] using hr
  | c :: rest, j, t, r, hchk, ht, hr => by
    simp only [checkInv32Succ, Bool.and_eq_true, decide_eq_true_eq] at hchk
    set t' := (((t * x64) >>> 64) * c) >>> 64
    have hc : (c : ℝ) / (q64Scale : ℝ) ≤ 1 / (32 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ q64Scale_pos (by positivity)]
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
        (by exact_mod_cast hchk.1 : (c : ℝ) * (32 * ((j : ℝ) + 1)) ≤ (q64Scale : ℝ))
    have ht' : (t' : ℝ) / (q64Scale : ℝ) ≤ (x / 32) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      have htx := (q64MulLb_le t x64).trans (mul_le_mul ht hx64 (by positivity) (by positivity))
      have h1 := (q64MulLb_le ((t * x64) >>> 64) c).trans (mul_le_mul htx hc (by positivity) (by positivity))
      refine h1.trans_eq ?_
      rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp [(by positivity : (j.factorial : ℝ) ≠ 0), (by positivity : (j : ℝ) + 1 ≠ 0)]
    have hr' : ((r + t' : ℕ) : ℝ) / (q64Scale : ℝ) ≤
        ∑ m ∈ Finset.range (j + 2), (x / 32) ^ m / (m.factorial : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hr ht'
    have hrec := expGeLoopQ64_sound hx_nn hx64 rest (j + 1) t' (r + t') hchk.2 ht' hr'
    rw [List.length_cons, show j + 1 + (rest.length + 1) = (j + 1) + 1 + rest.length by omega]
    exact hrec

private def square5Q64 : ℕ → ℕ → ℕ
  | 0, r => r
  | s + 1, r => square5Q64 s ((r * r) >>> 64)

private lemma square5Q64_sound : ∀ (s : ℕ) (r : ℕ) (y : ℝ),
    (r : ℝ) / (q64Scale : ℝ) ≤ y →
    (square5Q64 s r : ℝ) / (q64Scale : ℝ) ≤ y ^ (2 ^ s)
  | 0, r, y, hy => by simpa [square5Q64] using hy
  | s + 1, r, y, hy => by
    have hr_nn : 0 ≤ (r : ℝ) / (q64Scale : ℝ) := by positivity
    have hsq : (((r * r) >>> 64 : ℕ) : ℝ) / (q64Scale : ℝ) ≤ y ^ 2 :=
      (q64MulLb_le r r).trans (sq y ▸ mul_le_mul hy hy hr_nn (hr_nn.trans hy))
    rw [show y ^ (2 ^ (s + 1)) = (y ^ 2) ^ (2 ^ s) by rw [← pow_mul, pow_succ', mul_comm]]
    exact square5Q64_sound s ((r * r) >>> 64) (y ^ 2) hsq

def expGeQ64 (x64 : ℕ) : ℕ :=
  max q64Scale (square5Q64 5 (expGeLoopQ64 x64 inv32Succ64Lb q64Scale q64Scale))

lemma expGeQ64_sound {x64 : ℕ} {x : ℝ} (hx_nn : 0 ≤ x)
    (hx : (x64 : ℝ) / (q64Scale : ℝ) ≤ x) :
    (q64Scale : ℝ) ≤ (expGeQ64 x64 : ℝ) ∧
      ((expGeQ64 x64 : ℝ) / (q64Scale : ℝ)) ≤ Real.exp x := by
  refine ⟨by unfold expGeQ64; exact_mod_cast le_max_left _ _, ?_⟩
  have hloop := expGeLoopQ64_sound hx_nn hx inv32Succ64Lb 0 q64Scale q64Scale inv32Succ64Lb_ok
    (by simp [div_self q64Scale_pos.ne'])
    (by simp [div_self q64Scale_pos.ne'])
  have hsum : ∑ m ∈ Finset.range (0 + 1 + inv32Succ64Lb.length), (x / 32) ^ m / (m.factorial : ℝ) ≤
      Real.exp (x / 32) :=
    Real.sum_le_exp_of_nonneg (by positivity) _
  have hsq5 := square5Q64_sound 5 (expGeLoopQ64 x64 inv32Succ64Lb q64Scale q64Scale)
    (Real.exp (x / 32)) (hloop.trans hsum)
  have hexp32 : (Real.exp (x / 32)) ^ (2 ^ 5) = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp32] at hsq5
  unfold expGeQ64
  by_cases hle : q64Scale ≤ square5Q64 5 (expGeLoopQ64 x64 inv32Succ64Lb q64Scale q64Scale)
  · rw [max_eq_right hle]; exact hsq5
  · rw [max_eq_left (le_of_not_ge hle), div_self q64Scale_pos.ne']; exact Real.one_le_exp hx_nn

end

end BuchstabSwitching.SieveInst
