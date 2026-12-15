import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstSciProofs

namespace BuchstabSwitching.SieveInst

noncomputable section

private def invSucc64Ub : List ℕ := [
  18446744073709551616, 9223372036854775808, 6148914691236517206, 4611686018427387904,
  3689348814741910324, 3074457345618258603, 2635249153387078803, 2305843009213693952,
  2049638230412172402, 1844674407370955162, 1676976733973595602, 1537228672809129302
]

private def checkInvSucc : ℕ → List ℕ → Bool
  | _, [] => true
  | j, c :: rest => decide (q64Scale ≤ c * (j + 1)) && checkInvSucc (j + 1) rest

private lemma invSucc64Ub_ok : checkInvSucc 0 invSucc64Ub = true := by decide
private lemma invSucc64Ub_len : invSucc64Ub.length = 12 := rfl

private def expTaylorLoopQ64 (y64 : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], t, s => (t, s)
  | c :: rest, t, s =>
    let ty := Dyadic.ceilShr (t * y64) 64
    let t' := Dyadic.ceilShr (ty * c) 64
    expTaylorLoopQ64 y64 rest t' (s + t)

private lemma expTaylorLoopQ64_sound {y : ℝ} (hy_nn : 0 ≤ y) {y64 : ℕ}
    (hy64 : y ≤ (y64 : ℝ) / (q64Scale : ℝ)) :
    ∀ (cs : List ℕ) (j t s : ℕ), checkInvSucc j cs = true →
      y ^ j / (j.factorial : ℝ) ≤ (t : ℝ) / (q64Scale : ℝ) →
      ∑ m ∈ Finset.range j, y ^ m / (m.factorial : ℝ) ≤ (s : ℝ) / (q64Scale : ℝ) →
      let res := expTaylorLoopQ64 y64 cs t s
      y ^ (j + cs.length) / ((j + cs.length).factorial : ℝ) ≤ (res.1 : ℝ) / (q64Scale : ℝ) ∧
        ∑ m ∈ Finset.range (j + cs.length), y ^ m / (m.factorial : ℝ) ≤ (res.2 : ℝ) / (q64Scale : ℝ)
  | [], j, t, s, _, ht, hs => by simpa [expTaylorLoopQ64] using ⟨ht, hs⟩
  | c :: rest, j, t, s, hchk, ht, hs => by
    simp only [checkInvSucc, Bool.and_eq_true, decide_eq_true_eq] at hchk
    set ty := Dyadic.ceilShr (t * y64) 64
    set t' := Dyadic.ceilShr (ty * c) 64
    have hc : 1 / ((j : ℝ) + 1) ≤ (c : ℝ) / (q64Scale : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) q64Scale_pos]
      simpa [Nat.cast_add, Nat.cast_one, one_mul] using
        (by exact_mod_cast hchk.1 : (q64Scale : ℝ) ≤ (c : ℝ) * ((j : ℝ) + 1))
    have ht' : y ^ (j + 1) / ((j + 1).factorial : ℝ) ≤ (t' : ℝ) / (q64Scale : ℝ) := by
      have h1 : y ^ (j + 1) / ((j + 1).factorial : ℝ) =
          (y ^ j / (j.factorial : ℝ) * y) * (1 / ((j : ℝ) + 1)) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast
        field_simp [(by positivity : (j.factorial : ℝ) ≠ 0), (by positivity : (j : ℝ) + 1 ≠ 0)]
      have hty' : y ^ j / (j.factorial : ℝ) * y ≤ (ty : ℝ) / (q64Scale : ℝ) :=
        (mul_le_mul ht hy64 hy_nn (by positivity)).trans (le_q64MulUb t y64)
      have h2 := (mul_le_mul hty' hc (by positivity) (by positivity)).trans (le_q64MulUb ty c)
      rw [h1]; exact h2
    have hs' : ∑ m ∈ Finset.range (j + 1), y ^ m / (m.factorial : ℝ) ≤ ((s + t : ℕ) : ℝ) / (q64Scale : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hs ht
    have hrec := expTaylorLoopQ64_sound hy_nn hy64 rest (j + 1) t' (s + t) hchk.2 ht' hs'
    rw [List.length_cons, show j + (rest.length + 1) = j + 1 + rest.length by omega]
    exact hrec

private lemma expTaylorLoopQ64_ge :
    ∀ (y64 : ℕ) (cs : List ℕ) (t s : ℕ), cs ≠ [] → q64Scale ≤ s + t →
      q64Scale ≤ (expTaylorLoopQ64 y64 cs t s).2
  | _, [], _, _, hne, _ => absurd rfl hne
  | y64, [_], t, s, _, hst => by simpa [expTaylorLoopQ64] using hst
  | y64, _ :: c2 :: rest, t, s, _, hst => by
    dsimp only [expTaylorLoopQ64]
    exact expTaylorLoopQ64_ge y64 (c2 :: rest) _ (s + t) (List.cons_ne_nil _ _) (by omega)

private def dyadicSquareUb : ℕ → Dyadic → Dyadic
  | 0, r => r
  | s + 1, r => dyadicSquareUb s (r.mulUb r)

private lemma dyadicSquareUb_sound : ∀ (s : ℕ) (r : Dyadic) (y : ℝ),
    0 ≤ y → y ≤ r.toReal → y ^ (2 ^ s) ≤ (dyadicSquareUb s r).toReal := by
  intro s
  induction s with
  | zero => intro r y _ hy; simpa [dyadicSquareUb] using hy
  | succ s ih =>
    intro r y hy0 hy
    have hsq : y ^ 2 ≤ (r.mulUb r).toReal := by
      calc y ^ 2 = y * y := sq y
        _ ≤ r.toReal * r.toReal := mul_le_mul hy hy hy0 r.toReal_nonneg
        _ ≤ (r.mulUb r).toReal := Dyadic.le_mulUb r r
    rw [show y ^ (2 ^ (s + 1)) = (y ^ 2) ^ (2 ^ s) by rw [← pow_mul, pow_succ', mul_comm]]
    exact ih (r.mulUb r) (y ^ 2) (sq_nonneg y) hsq

private lemma dyadicSquareUb_ge_one : ∀ (s : ℕ) (r : Dyadic),
    1 ≤ r.toReal → 1 ≤ (dyadicSquareUb s r).toReal := fun s r hr => by
  simpa using dyadicSquareUb_sound s r 1 zero_le_one hr

private def ratio13_12_ub : ℕ := 19983972746518680918

def expUbDyadic (t : Dyadic) : Bool × Dyadic :=
  if t.m == 0 then (true, Dyadic.one)
  else
    let b := Dyadic.msbPos (4 * t.m)
    let s := if dyadicBias ≤ b + 1 + t.e then (b + 1 + t.e) - dyadicBias else 0
    let y := t.divPow2Ub s
    let y64 := y.toQ64Ub
    let ok := decide (4 * y64 ≤ q64Scale)
    let (t12, s12) := expTaylorLoopQ64 y64 invSucc64Ub q64Scale 0
    let rem := Dyadic.ceilShr (t12 * ratio13_12_ub) 64
    let r0 := Dyadic.ofQ64 (s12 + rem)
    (ok, dyadicSquareUb s r0)

lemma expUbDyadic_sound {t : Dyadic} (h : (expUbDyadic t).1 = true) :
    Real.exp t.toReal ≤ (expUbDyadic t).2.toReal ∧ 1 ≤ (expUbDyadic t).2.toReal := by
  unfold expUbDyadic at h ⊢
  split_ifs at h ⊢ with hm0
  · have hm : t.m = 0 := beq_iff_eq.mp hm0
    rw [Dyadic.one_toReal]; simp [Dyadic.toReal, hm]
  · simp only [decide_eq_true_eq] at h
    set b := Dyadic.msbPos (4 * t.m)
    set s := if dyadicBias ≤ b + 1 + t.e then (b + 1 + t.e) - dyadicBias else 0
    set yD := t.divPow2Ub s
    set y64 := yD.toQ64Ub
    set y : ℝ := t.toReal / (2 : ℝ) ^ s
    have hy_nn : 0 ≤ y := div_nonneg t.toReal_nonneg (by positivity)
    have hy_le_y64 : y ≤ (y64 : ℝ) / (q64Scale : ℝ) :=
      (Dyadic.le_divPow2Ub t s).trans (Dyadic.le_toQ64Ub yD)
    have hy_le1 : y ≤ 1 := by
      have hy64_le1 : (y64 : ℝ) / (q64Scale : ℝ) ≤ 1 := by
        rw [div_le_one q64Scale_pos]; exact_mod_cast (by omega : y64 ≤ q64Scale)
      exact hy_le_y64.trans hy64_le1
    have htaylor := expTaylorLoopQ64_sound hy_nn hy_le_y64 invSucc64Ub 0 q64Scale 0
      invSucc64Ub_ok (by simp [div_self q64Scale_pos.ne']) (by simp)
    rw [invSucc64Ub_len, zero_add] at htaylor
    have hge := expTaylorLoopQ64_ge y64 invSucc64Ub q64Scale 0 (List.cons_ne_nil _ _) le_rfl
    set res := expTaylorLoopQ64 y64 invSucc64Ub q64Scale 0
    have hbd := Real.exp_bound' hy_nn hy_le1 (n := 12) (by norm_num)
    have hr13 : (13 : ℝ) / 12 ≤ (ratio13_12_ub : ℝ) / (q64Scale : ℝ) := by
      rw [Dyadic.q64Scale_real_eq]; unfold ratio13_12_ub; norm_num
    have htail_le : y ^ 12 * ((12 + 1 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) ≤
        (Dyadic.ceilShr (res.1 * ratio13_12_ub) 64 : ℝ) / (q64Scale : ℝ) := by
      have h1 : y ^ 12 * ((12 + 1 : ℝ) / (((12 : ℕ).factorial : ℝ) * 12)) =
          (y ^ 12 / ((12 : ℕ).factorial : ℝ)) * ((13 : ℝ) / 12) := by ring
      rw [h1]
      exact (mul_le_mul htaylor.1 hr13 (by positivity) (by positivity)).trans
        (le_q64MulUb res.1 ratio13_12_ub)
    set r0 := Dyadic.ofQ64 (res.2 + Dyadic.ceilShr (res.1 * ratio13_12_ub) 64)
    have hr0_ge : Real.exp y ≤ r0.toReal := by
      dsimp only [r0]; rw [Dyadic.ofQ64_toReal, Nat.cast_add, add_div]; linarith [htaylor.2]
    have hr0_ge1 : 1 ≤ r0.toReal := by
      dsimp only [r0]; rw [Dyadic.ofQ64_toReal, le_div_iff₀ q64Scale_pos, one_mul]
      exact_mod_cast hge.trans (Nat.le_add_right _ _)
    have hexp_eq : Real.exp t.toReal = (Real.exp y) ^ (2 ^ s) := by
      rw [← Real.exp_nat_mul]; congr 1
      dsimp only [y]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    refine ⟨?_, dyadicSquareUb_ge_one s r0 hr0_ge1⟩
    rw [hexp_eq]; exact dyadicSquareUb_sound s r0 (Real.exp y) (Real.exp_pos y).le hr0_ge

end

end BuchstabSwitching.SieveInst
