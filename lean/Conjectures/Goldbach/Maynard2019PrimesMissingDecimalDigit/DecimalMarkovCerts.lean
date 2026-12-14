import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMarkovTrig

/-!
# Decimal Markov Certificates for `a₀ ∈ {0, 1, 2, 3}` (Maynard 2019, Lemmas 10.3 & 10.4)

Certifies the pure-`Nat` tangent trees `tree1` (for `t = 1`, `p = 1/2`) and `tree2`
(for `t = 235/154`, `p = 235/308`), proves the exact cosine difference-multiplicity
decomposition for `allowedDigits10 a₀`, and certifies both `t = 1` (`λ ≤ 2.24207`) and
`t = 235/154` (`λ ≤ 1.368615`) for `a₀ ∈ {0, 1, 2, 3}` at `J = 3`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section MarkovCertHelpers

/-- Pure-`Nat` maximum via `Nat.ble`. -/
def maxNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

lemma maxNat_ge_left (a b : ℕ) : a ≤ maxNat a b := by
  dsimp only [maxNat]
  cases h : Nat.ble a b
  · exact le_rfl
  · exact Nat.ble_eq.mp h

lemma maxNat_ge_right (a b : ℕ) : b ≤ maxNat a b := by
  dsimp only [maxNat]
  cases h : Nat.ble a b
  · by_contra hlt
    push Not at hlt
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr hlt.le
    rw [h] at ht
    exact Bool.noConfusion ht
  · exact le_rfl


/-- Balanced binary tree of piecewise-linear knots `(v0, v1)` for fast O(log K) kernel lookup. -/
inductive PwlinTree where
  | leaf (v0 v1 : ℕ) : PwlinTree
  | node (cut : ℕ) (l r : PwlinTree) : PwlinTree

def PwlinTree.eval (step : ℕ) : PwlinTree → ℕ → ℕ → ℕ
  | .leaf v0 v1, _, r => v0 * (step - r) + v1 * r
  | .node cut l r, idx, rem =>
    match Nat.ble idx cut with
    | true => l.eval step idx rem
    | false => r.eval step idx rem

def pwlinTreeEval (tr : PwlinTree) (step s : ℕ) : ℕ :=
  tr.eval step (s / step) (s % step)

/-- Pure-`Nat` interval upper bound on `(‖digitFactor10 a₀ θ‖ / 9) ^ (2 * p)` over
`θ ∈ [m / M, (m + 1) / M]` with secant margin `sec_err / S10`. -/
def wUpperCheb (c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err : ℕ) (tr : TangentTree) (m : ℕ) : ℕ :=
  let g0 := gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 m M
  let g1 := gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 (m + 1) M
  let gmax := minNat (maxNat g0 g1 + sec_err) S10
  tr.eval gmax

/-- Soundness of `wUpperCheb` on `[m / M, (m + 1) / M]`. -/
lemma wUpperCheb_ge {a₀ c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err p_num p_den : ℕ}
    {tr : TangentTree}
    (hM8 : 8 ∣ M) (hMpos : 0 < M)
    (hsec : (120 : ℝ) / ((M : ℝ) ^ 2) ≤ (sec_err : ℝ) / (S10 : ℝ))
    (hp0 : 0 < p_num) (hp1 : p_num < p_den)
    (htr : tr.valid p_num p_den = true)
    (hc_eq : ∀ θ : ℝ,
      ∑ n ∈ allowedDigits10 a₀, ∑ m ∈ allowedDigits10 a₀,
        Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
      9 + 2 * ((c1 : ℝ) * Real.cos (2 * Real.pi * θ) +
        (c2 : ℝ) * Real.cos (4 * Real.pi * θ) +
        (c3 : ℝ) * Real.cos (6 * Real.pi * θ) +
        (c4 : ℝ) * Real.cos (8 * Real.pi * θ) +
        (c5 : ℝ) * Real.cos (10 * Real.pi * θ) +
        (c6 : ℝ) * Real.cos (12 * Real.pi * θ) +
        (c7 : ℝ) * Real.cos (14 * Real.pi * θ) +
        (c8 : ℝ) * Real.cos (16 * Real.pi * θ) +
        (c9 : ℝ) * Real.cos (18 * Real.pi * θ)))
    (hc_sum : c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 36)
    (hc_le : c1 ≤ 9 ∧ c2 ≤ 8 ∧ c3 ≤ 7 ∧ c4 ≤ 6 ∧ c5 ≤ 5 ∧ c6 ≤ 4 ∧ c7 ≤ 3 ∧ c8 ≤ 2 ∧ c9 ≤ 1)
    (m : ℕ) {θ : ℝ}
    (hlo : (m : ℝ) / (M : ℝ) ≤ θ) (hhi : θ ≤ ((m + 1 : ℕ) : ℝ) / (M : ℝ)) :
    (‖digitFactor10 a₀ θ‖ / 9) ^ (2 * ((p_num : ℝ) / (p_den : ℝ))) ≤
      ((wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr m : ℕ) : ℝ) / (S10 : ℝ) := by
  have hSpos : (0 : ℝ) < (S10 : ℝ) := by norm_num [S10]
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  set y : ℝ := (‖digitFactor10 a₀ θ‖ / 9) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy1 : y ≤ 1 := by
    have hcard : (allowedDigits10 a₀).card = 9 := by
      have h0 := hc_eq 0
      simp only [mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
      have hc_sumR : (c1 : ℝ) + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 36 := by exact_mod_cast hc_sum
      have hsq : ((allowedDigits10 a₀).card : ℝ) ^ 2 = 81 := by nlinarith
      have hnn : 0 ≤ ((allowedDigits10 a₀).card : ℝ) := Nat.cast_nonneg _
      have heq : ((allowedDigits10 a₀).card : ℝ) = 9 := by nlinarith
      exact_mod_cast heq
    have hnorm : ‖digitFactor10 a₀ θ‖ ≤ 9 := by
      calc ‖digitFactor10 a₀ θ‖
          = ‖∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * θ)‖ := rfl
        _ ≤ ∑ d ∈ allowedDigits10 a₀, ‖e ((d : ℝ) * θ)‖ := norm_sum_le _ _
        _ = ((allowedDigits10 a₀).card : ℝ) := by simp [norm_e]
        _ = 9 := by exact_mod_cast hcard
    have hdiv1 : ‖digitFactor10 a₀ θ‖ / 9 ≤ 1 := by linarith
    have hdiv0 : 0 ≤ ‖digitFactor10 a₀ θ‖ / 9 := by positivity
    dsimp [y]
    nlinarith
  have hpow_eq : (‖digitFactor10 a₀ θ‖ / 9) ^ (2 * ((p_num : ℝ) / (p_den : ℝ))) =
      y ^ ((p_num : ℝ) / (p_den : ℝ)) := by
    dsimp [y]
    rw [← Real.rpow_natCast (‖digitFactor10 a₀ θ‖ / 9) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow_eq]
  set g0 := gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 m M
  set g1 := gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 (m + 1) M
  set gmax := minNat (maxNat g0 g1 + sec_err) S10
  have hg0 := gUpperCheb_ge hM8 hMpos hc_eq hc_sum hc_le m
  have hg1 := gUpperCheb_ge hM8 hMpos hc_eq hc_sum hc_le (m + 1)
  have hsec_bound := sq_norm_digitFactor10_le_secant a₀ hlo hhi
  have hdiff : ((m + 1 : ℕ) : ℝ) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
    push_cast; field_simp [hMposR.ne']; ring
  rw [hdiff, one_div, inv_pow, ← one_div, mul_one_div] at hsec_bound
  have hy_le_sum : y ≤ ((maxNat g0 g1 + sec_err : ℕ) : ℝ) / (S10 : ℝ) := by
    have hm0 : (g0 : ℝ) / (S10 : ℝ) ≤ (maxNat g0 g1 : ℝ) / (S10 : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxNat_ge_left g0 g1)) hSpos.le
    have hm1 : (g1 : ℝ) / (S10 : ℝ) ≤ (maxNat g0 g1 : ℝ) / (S10 : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxNat_ge_right g0 g1)) hSpos.le
    have hmax : max ((‖digitFactor10 a₀ ((m : ℝ) / (M : ℝ))‖ / 9) ^ 2)
        ((‖digitFactor10 a₀ (((m + 1 : ℕ) : ℝ) / (M : ℝ))‖ / 9) ^ 2) ≤
        (maxNat g0 g1 : ℝ) / (S10 : ℝ) :=
      max_le (le_trans hg0 hm0) (le_trans hg1 hm1)
    push_cast
    rw [add_div]
    dsimp [y]
    linarith
  have hy_le_gmax : y ≤ (gmax : ℝ) / (S10 : ℝ) := by
    dsimp [gmax]
    rcases minNat_eq_or (maxNat g0 g1 + sec_err) S10 with hmin | hmin
    · rw [hmin]; exact hy_le_sum
    · rw [hmin, div_self hSpos.ne']; exact hy1
  exact TangentTree.eval_ge_rpow hp0 hp1 tr htr gmax y hy0 hy1 hy_le_gmax

/-- Combined pure-`Nat` Markov row checker for BOTH `t = 1` and `t = 235/154` in a single pass
(computing each `gUpperCheb` only once per endpoint). -/
def checkBothRow (c1 c2 c3 c4 c5 c6 c7 c8 c9 N N10 M sec_err step lam1 lam2 : ℕ)
    (tr1 tr2 : TangentTree) (k1 k2 : PwlinTree) (s : ℕ) : Bool :=
  let rec loop (d0 acc1 acc2 : ℕ) : Bool :=
    match d0 with
    | 0 =>
      Nat.ble acc1 (lam1 * pwlinTreeEval k1 step s) &&
      Nat.ble acc2 (lam2 * pwlinTreeEval k2 step s)
    | d' + 1 =>
      let im := symInterval M (d' * N + s)
      let g0 := gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 im M
      let g1 := gUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 (im + 1) M
      let gmax := minNat (maxNat g0 g1 + sec_err) S10
      let w1 := tr1.eval gmax
      let w2 := tr2.eval gmax
      let ns := symState N (d' * N10 + s / 10)
      loop d' (acc1 + w1 * pwlinTreeEval k1 step ns) (acc2 + w2 * pwlinTreeEval k2 step ns)
  loop 10 0 0

/-- Helper: unrolling `checkBothRow.loop` gives exact `Finset.range` sums for both `tr1` and `tr2`. -/
private lemma checkBothRow_loop_sound
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 N N10 M sec_err step lam1 lam2 : ℕ)
    (tr1 tr2 : TangentTree) (k1 k2 : PwlinTree) (s : ℕ) :
    ∀ (n acc1 acc2 : ℕ),
      checkBothRow.loop c1 c2 c3 c4 c5 c6 c7 c8 c9 N N10 M sec_err step lam1 lam2 tr1 tr2 k1 k2 s n acc1 acc2 = true →
      acc1 + ∑ d₀ ∈ Finset.range n,
        wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr1 (symInterval M (d₀ * N + s)) *
          pwlinTreeEval k1 step (symState N (d₀ * N10 + s / 10)) ≤
        lam1 * pwlinTreeEval k1 step s ∧
      acc2 + ∑ d₀ ∈ Finset.range n,
        wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr2 (symInterval M (d₀ * N + s)) *
          pwlinTreeEval k2 step (symState N (d₀ * N10 + s / 10)) ≤
        lam2 * pwlinTreeEval k2 step s := by
  intro n
  induction n with
  | zero =>
    intro acc1 acc2 h
    simp only [checkBothRow.loop, Bool.and_eq_true, Nat.ble_eq] at h
    simpa using h
  | succ d' ih =>
    intro acc1 acc2 h
    have hstep := ih _ _ h
    constructor
    · rw [Finset.sum_range_succ]
      have h1 := hstep.1
      change acc1 + wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr1 (symInterval M (d' * N + s)) *
          pwlinTreeEval k1 step (symState N (d' * N10 + s / 10)) + _ ≤ _ at h1
      omega
    · rw [Finset.sum_range_succ]
      have h2 := hstep.2
      change acc2 + wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr2 (symInterval M (d' * N + s)) *
          pwlinTreeEval k2 step (symState N (d' * N10 + s / 10)) + _ ≤ _ at h2
      omega

/-- Soundness of `checkBothRow`: a single `true` check certifies both `t1` and `t2` rows. -/
lemma checkBothRow_sound
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 N N10 M sec_err step lam1 lam2 : ℕ)
    (tr1 tr2 : TangentTree) (k1 k2 : PwlinTree) (s : ℕ)
    (h : checkBothRow c1 c2 c3 c4 c5 c6 c7 c8 c9 N N10 M sec_err step lam1 lam2 tr1 tr2 k1 k2 s = true) :
    (∑ d₀ ∈ Finset.range 10,
      wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr1 (symInterval M (d₀ * N + s)) *
        pwlinTreeEval k1 step (symState N (d₀ * N10 + s / 10)) ≤
      lam1 * pwlinTreeEval k1 step s) ∧
    (∑ d₀ ∈ Finset.range 10,
      wUpperCheb c1 c2 c3 c4 c5 c6 c7 c8 c9 M sec_err tr2 (symInterval M (d₀ * N + s)) *
        pwlinTreeEval k2 step (symState N (d₀ * N10 + s / 10)) ≤
      lam2 * pwlinTreeEval k2 step s) := by
  have h0 := checkBothRow_loop_sound c1 c2 c3 c4 c5 c6 c7 c8 c9 N N10 M sec_err step lam1 lam2
    tr1 tr2 k1 k2 s 10 0 0 h
  simpa using h0

/-- Exact difference-multiplicity cosine decomposition for any 9-element subset of `{0, ..., 9}`. -/
lemma cos_double_sum_eq_diff_mult (S : Finset ℕ) (hS : S ⊆ Finset.range 10) (hcard : S.card = 9)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ)
    (hc1 : (S.filter (fun m => m + 1 ∈ S)).card = c1)
    (hc2 : (S.filter (fun m => m + 2 ∈ S)).card = c2)
    (hc3 : (S.filter (fun m => m + 3 ∈ S)).card = c3)
    (hc4 : (S.filter (fun m => m + 4 ∈ S)).card = c4)
    (hc5 : (S.filter (fun m => m + 5 ∈ S)).card = c5)
    (hc6 : (S.filter (fun m => m + 6 ∈ S)).card = c6)
    (hc7 : (S.filter (fun m => m + 7 ∈ S)).card = c7)
    (hc8 : (S.filter (fun m => m + 8 ∈ S)).card = c8)
    (hc9 : (S.filter (fun m => m + 9 ∈ S)).card = c9)
    (θ : ℝ) :
    ∑ n ∈ S, ∑ m ∈ S, Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
      9 + 2 * ((c1 : ℝ) * Real.cos (2 * Real.pi * θ) +
        (c2 : ℝ) * Real.cos (4 * Real.pi * θ) +
        (c3 : ℝ) * Real.cos (6 * Real.pi * θ) +
        (c4 : ℝ) * Real.cos (8 * Real.pi * θ) +
        (c5 : ℝ) * Real.cos (10 * Real.pi * θ) +
        (c6 : ℝ) * Real.cos (12 * Real.pi * θ) +
        (c7 : ℝ) * Real.cos (14 * Real.pi * θ) +
        (c8 : ℝ) * Real.cos (16 * Real.pi * θ) +
        (c9 : ℝ) * Real.cos (18 * Real.pi * θ)) := by
  have hprod :
      ∑ n ∈ S, ∑ m ∈ S, Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
      ∑ p ∈ S ×ˢ S, Real.cos (2 * Real.pi * ((p.1 : ℝ) - (p.2 : ℝ)) * θ) := by
    rw [Finset.sum_product]
  rw [hprod]
  let f : ℕ × ℕ → ℝ := fun p => Real.cos (2 * Real.pi * ((p.1 : ℝ) - (p.2 : ℝ)) * θ)
  have hsplit : ∑ p ∈ S ×ˢ S, f p =
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 = p.2), f p) +
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), f p) +
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), f p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => p.1 = p.2) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((S ×ˢ S).filter (fun p => ¬p.1 = p.2)) (fun p => p.2 < p.1) f).symm
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have hlt1 : ((S ×ˢ S).filter (fun p => ¬p.1 = p.2 ∧ p.2 < p.1)) =
        (S ×ˢ S).filter (fun p => p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro hp <;> refine ⟨hp.1, ?_⟩ <;> omega
    have hlt2 : ((S ×ˢ S).filter (fun p => ¬p.1 = p.2 ∧ ¬p.2 < p.1)) =
        (S ×ˢ S).filter (fun p => p.1 < p.2) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro hp <;> refine ⟨hp.1, ?_⟩ <;> omega
    rw [hlt1, hlt2] at h2
    linarith
  have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 = p.2), f p = 9 := by
    have hbij : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 = p.2), f p = ∑ m ∈ S, (1 : ℝ) := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      · intro p1 hp1 p2 hp2 h
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        ext <;> omega
      · intro m hm
        exact ⟨(m, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, rfl⟩, rfl⟩
      · intro p hp
        have heq := (Finset.mem_filter.mp hp).2
        dsimp [f]; rw [heq, sub_self, mul_zero, zero_mul, Real.cos_zero]
    rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; norm_num
  have hsymm : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), f p =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), f p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p1 _ p2 _ h
      have h1 : p1.2 = p2.2 := congrArg Prod.fst h
      have h2 : p1.1 = p2.1 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    · intro p _
      dsimp [f]
      rw [show 2 * Real.pi * ((p.1 : ℝ) - (p.2 : ℝ)) * θ = -(2 * Real.pi * ((p.2 : ℝ) - (p.1 : ℝ)) * θ) by ring,
        Real.cos_neg]
  have hpos : ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), f p =
      ∑ d ∈ Finset.Icc (1 : ℕ) 9,
        ((S.filter (fun m => m + d ∈ S)).card : ℝ) * Real.cos (2 * Real.pi * (d : ℝ) * θ) := by
    have hfiber : ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), f p =
        ∑ d ∈ Finset.Icc (1 : ℕ) 9, ∑ p ∈ ((S ×ˢ S).filter (fun p => p.2 < p.1)).filter (fun p => p.1 - p.2 = d), f p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 - p.2)]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      have h1' := Finset.mem_range.mp (hS h1)
      have h2' := Finset.mem_range.mp (hS h2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hfiber]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hbij :
        ∑ p ∈ ((S ×ˢ S).filter (fun p => p.2 < p.1)).filter (fun p => p.1 - p.2 = d), f p =
        ∑ _m ∈ S.filter (fun m => m + d ∈ S), Real.cos (2 * Real.pi * (d : ℝ) * θ) := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hsub⟩
        rcases Finset.mem_filter.mp hp' with ⟨hmem, hlt⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        have heq : p.2 + d = p.1 := by omega
        exact Finset.mem_filter.mpr ⟨h2, heq.symm ▸ h1⟩
      · intro p1 hp1 p2 hp2 h
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        have hl2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
        ext <;> omega
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
        refine ⟨(m + d, m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hm2, hm1⟩, by omega⟩, by omega⟩, rfl⟩
      · intro p hp
        have hsub := (Finset.mem_filter.mp hp).2
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have heq : (p.1 : ℝ) - (p.2 : ℝ) = (d : ℝ) := by
          have : p.1 = p.2 + d := by omega
          rw [this]; push_cast; ring
        dsimp [f]; rw [heq]
    rw [hbij, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, hdiag, hsymm, hpos]
  have hIcc : Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIcc]
  have hsum9 : ∀ g : ℕ → ℝ,
      ∑ d ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ), g d =
      g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g => by
    simp [Finset.sum_insert, Finset.sum_singleton]; ring
  rw [hsum9]
  simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

end MarkovCertHelpers

section VerifiedTangentTrees

/-- 256-leaf tangent upper-bound tree for `y^(1/2)` (`t = 1`). -/
def tree1 : TangentTree :=
  (.node 9999964 (.node 311993 (.node 55093 (.node 23155 (.node 15016 (.node 12086 (.node 10849 (.node 10274 (.leaf 50001 50000000001) (.leaf 51374 48663719309)) (.node 11455 (.leaf 52785 47363151539) (.leaf 54235 46097342241))) (.node 13470 (.node 12760 (.leaf 55724 44865362473) (.leaf 57254 43666308121)) (.node 14218 (.leaf 58826 42499299232) (.leaf 60441 41363479372)))) (.node 18650 (.node 16730 (.node 15846 (.leaf 62101 40258014995) (.leaf 63806 39182094833)) (.node 17661 (.leaf 65558 38134929297) (.leaf 67358 37115749902))) (.node 20784 (.node 19680 (.leaf 69208 36123808703) (.leaf 71108 35158377741)) (.node 21935 (.leaf 73061 34218748514) (.leaf 75067 33304231456))))) (.node 35721 (.node 28760 (.node 25808 (.node 24449 (.leaf 77128 32414155426) (.leaf 79246 31547867226)) (.node 27248 (.leaf 81422 30704731109) (.leaf 83658 29884128322))) (.node 32053 (.node 30360 (.leaf 85955 29085456648) (.leaf 88315 28308129966)) (.node 33843 (.leaf 90740 27551577816) (.leaf 93232 26815244986)))) (.node 44366 (.node 39816 (.node 37706 (.leaf 95792 26098591104) (.leaf 98422 25401090236)) (.node 42030 (.leaf 101125 24722230507) (.leaf 103902 24061513721))) (.node 49446 (.node 46830 (.leaf 106755 23418454997) (.leaf 109686 22792582412)) (.node 52204 (.leaf 112698 22183436656) (.leaf 115793 21590570695)))))) (.node 131097 (.node 84998 (.node 68428 (.node 61417 (.node 58173 (.leaf 118972 21013549440) (.leaf 122239 20451949432)) (.node 64832 (.leaf 125596 19905358529) (.leaf 129045 19373375604))) (.node 76275 (.node 72252 (.leaf 132588 18855610249) (.leaf 136229 18351682490)) (.node 80506 (.leaf 139970 17861222511) (.leaf 143813 17383870375)))) (.node 105544 (.node 94729 (.node 89721 (.leaf 147762 16919275769) (.leaf 151819 16467097738)) (.node 100015 (.leaf 155988 16027004443) (.leaf 160272 15598672911))) (.node 117650 (.node 111449 (.leaf 164672 15181788802) (.leaf 169194 14776046178)) (.node 124211 (.leaf 173840 14381147273) (.leaf 178614 13996802285))))) (.node 202231 (.node 162844 (.node 146100 (.node 138432 (.leaf 183518 13622729152) (.leaf 188558 13258653353)) (.node 154258 (.leaf 193735 12904307704) (.leaf 199055 12559432159))) (.node 181471 (.node 171907 (.leaf 204521 12223773625) (.leaf 210137 11897085772)) (.node 191592 (.leaf 215907 11579128851) (.leaf 221836 11269669525)))) (.node 251166 (.node 225407 (.node 213516 (.leaf 227927 10968480689) (.leaf 234186 10675341310)) (.node 237935 (.leaf 240617 10390036261) (.leaf 247224 10112356164))) (.node 279954 (.node 265172 (.leaf 254012 9842097238) (.leaf 260987 9579061148)) (.node 295507 (.leaf 268154 9323054859) (.leaf 275517 9073890495))))))) (.node 1766323 (.node 742372 (.node 481215 (.node 387450 (.node 347689 (.node 329330 (.leaf 283083 8831385201) (.leaf 290856 8595361011)) (.node 367032 (.leaf 298843 8365644712) (.leaf 307049 8142067722))) (.node 431823 (.node 409044 (.leaf 315480 7924465964) (.leaf 324143 7712679747)) (.node 455843 (.leaf 333044 7506553646) (.leaf 342189 7305936392)))) (.node 597645 (.node 536282 (.node 508058 (.leaf 351585 7110680757) (.leaf 361240 6920643449)) (.node 566174 (.leaf 371159 6735685005) (.leaf 381351 6555669689))) (.node 666045 (.node 631004 (.leaf 391822 6380465392) (.leaf 402582 6209943538)) (.node 703155 (.leaf 413636 6043978985) (.leaf 424994 5882449937))))) (.node 1145038 (.node 921969 (.node 827283 (.node 783606 (.leaf 436665 5725237851) (.leaf 448655 5572227355)) (.node 873319 (.leaf 460975 5423306159) (.leaf 473633 5278364973))) (.node 1027478 (.node 973215 (.leaf 486639 5137297429) (.leaf 500001 5000000001)) (.node 1084680 (.leaf 513731 4866371932) (.leaf 527838 4736315155)))) (.node 1422144 (.node 1276088 (.node 1208786 (.leaf 542332 4609734225) (.leaf 557224 4486536249)) (.node 1347119 (.leaf 572525 4366630813) (.leaf 588246 4249929925))) (.node 1584875 (.node 1501359 (.leaf 604399 4136347939) (.leaf 620996 4025801501)) (.node 1673087 (.leaf 638048 3918209485) (.leaf 655568 3813492931)))))) (.node 4202708 (.node 2724582 (.node 2193726 (.node 1968447 (.node 1864626 (.leaf 673570 3711574992) (.leaf 692066 3612380872)) (.node 2077947 (.leaf 711070 3515837775) (.leaf 730595 3421874853))) (.node 2444798 (.node 2315757 (.leaf 750657 3330423147) (.leaf 771269 3241415544)) (.node 2580840 (.leaf 792448 3154786724) (.leaf 814208 3070473112)))) (.node 3383795 (.node 3036303 (.node 2876275 (.leaf 836566 2988412834) (.leaf 859538 2908545666)) (.node 3205463 (.leaf 883140 2830812998) (.leaf 907391 2755157783))) (.node 3771034 (.node 3572296 (.leaf 932307 2681524500) (.leaf 957908 2609859112)) (.node 3981087 (.leaf 984211 2540109025) (.leaf 1011237 2472223052))))) (.node 6482726 (.node 5219729 (.node 4683700 (.node 4436764 (.leaf 1039005 2406151373) (.leaf 1067536 2341845501)) (.node 4944301 (.leaf 1096850 2279258243) (.leaf 1126968 2218343667))) (.node 5817129 (.node 5510368 (.leaf 1157914 2159057071) (.leaf 1189710 2101354945)) (.node 6140972 (.leaf 1222379 2045194945) (.leaf 1255945 1990535854)))) (.node 8051498 (.node 7224646 (.node 6843833 (.leaf 1290432 1937337562) (.leaf 1325867 1885561026)) (.node 7627125 (.leaf 1362274 1835168250) (.leaf 1399682 1786122252))) (.node 8973014 (.node 8499883 (.leaf 1438116 1738387039) (.leaf 1477606 1691927578)) (.node 9472764 (.leaf 1518180 1646709775) (.leaf 1559869 1602700446)))))))) (.node 320539722 (.node 56616292 (.node 23794287 (.node 15425274 (.node 12419831 (.node 11144503 (.node 10556651 (.leaf 1602702 1559867292) (.leaf 1646711 1518178882)) (.node 11765036 (.leaf 1691929 1477604619) (.leaf 1738389 1438114729))) (.node 13841348 (.node 13111340 (.leaf 1786124 1399680230) (.leaf 1835170 1362272917)) (.node 14611721 (.leaf 1885563 1325865337) (.leaf 1937339 1290430772)))) (.node 19157930 (.node 17190721 (.node 16284108 (.leaf 1990537 1255943217) (.leaf 2045196 1222377364)) (.node 18148055 (.leaf 2101356 1189708579) (.leaf 2159059 1157912886))) (.node 21350594 (.node 20224852 (.leaf 2218345 1126966954) (.leaf 2279260 1096848070)) (.node 22539383 (.leaf 2341847 1067534132) (.leaf 2406153 1039003627))))) (.node 36703687 (.node 29551979 (.node 26517273 (.node 25118873 (.leaf 2472225 1011235618) (.leaf 2540111 984209725)) (.node 27993452 (.leaf 2609861 957906116) (.leaf 2681526 932305487))) (.node 32934336 (.node 31197256 (.leaf 2755159 907389051) (.leaf 2830814 883138521)) (.node 34767669 (.leaf 2908547 859536102) (.leaf 2988414 836564473)))) (.node 45584813 (.node 40903983 (.node 38746469 (.leaf 3070475 814206774) (.leaf 3154788 792446598)) (.node 43181334 (.leaf 3241417 771267976) (.leaf 3330425 750655366))) (.node 50802129 (.node 48123065 (.leaf 3421876 730593641) (.leaf 3515839 711068077)) (.node 53630426 (.leaf 3612382 692064346) (.leaf 3711576 673568502)))))) (.node 134713625 (.node 87332668 (.node 70316763 (.node 63095722 (.node 59768513 (.leaf 3813494 655566970) (.leaf 3918211 638046541)) (.node 66608200 (.leaf 4025803 620994355) (.leaf 4136349 604397900))) (.node 78364561 (.node 74231568 (.leaf 4249931 588244995) (.leaf 4366632 572523786)) (.node 82726972 (.leaf 4486538 557222737) (.leaf 4609736 542330617)))) (.node 108465702 (.node 97327386 (.node 92194129 (.leaf 4736317 527836499) (.leaf 4866373 513729744)) (.node 102746384 (.leaf 5000001 500000001) (.leaf 5137299 486637195))) (.node 120879417 (.node 114505399 (.leaf 5278366 473631517) (.leaf 5423308 460973424)) (.node 127608899 (.leaf 5572229 448653626) (.leaf 5725239 436663083))))) (.node 207801119 (.node 167312600 (.node 150131474 (.node 142213567 (.leaf 5882451 424992994) (.leaf 6043980 413634795)) (.node 158489464 (.leaf 6209945 402580151) (.leaf 6380467 391820950))) (.node 186460649 (.node 176628391 (.leaf 6555671 381349294) (.leaf 6735687 371157501)) (.node 196841617 (.leaf 6920645 361238089) (.leaf 7110682 351583779)))) (.node 258086446 (.node 231582471 (.node 219369326 (.leaf 7305938 342187487) (.leaf 7506555 333042316)) (.node 244475221 (.leaf 7712681 324141556) (.leaf 7924467 315478674))) (.node 287623813 (.node 272454590 (.leaf 8142069 307047313) (.leaf 8365646 298841285)) (.node 303635524 (.leaf 8595363 290854568) (.leaf 8831387 283081301))))))) (.node 1814777411 (.node 762698438 (.node 494444843 (.node 398107296 (.node 357225483 (.node 338384988 (.leaf 9073892 275515780) (.leaf 9323056 268152451)) (.node 377112058 (.leaf 9579063 260985913) (.leaf 9842099 254010904))) (.node 443668603 (.node 420270833 (.leaf 10112358 247222307) (.leaf 10390038 240615139)) (.node 468368557 (.leaf 10675343 234184551) (.leaf 10968482 227925826)))) (.node 614095477 (.node 551031747 (.node 521971238 (.leaf 11269671 221834368) (.leaf 11579130 215905708)) (.node 581709401 (.leaf 11897087 210135496) (.leaf 12223775 204519496))) (.node 684375587 (.node 648282115 (.leaf 12559434 199053587) (.leaf 12904309 193733758)) (.node 722476513 (.leaf 13258655 188556104) (.leaf 13622731 183516826))))) (.node 1176490995 (.node 947262773 (.node 849986203 (.node 805160215 (.leaf 13996804 178612227) (.leaf 14381149 173838705)) (.node 897305928 (.leaf 14776048 169192759) (.leaf 15181790 164670979))) (.node 1055672307 (.node 1000001167 (.leaf 15598674 160270046) (.leaf 16027006 155986731)) (.node 1114445189 (.leaf 16467099 151817890) (.leaf 16919277 147760463)))) (.node 1461186480 (.node 1311134107 (.node 1241988317 (.leaf 17383872 143811474) (.leaf 17861224 139968024)) (.node 1384129348 (.leaf 18351684 136227293) (.leaf 18855612 132586535))) (.node 1628413998 (.node 1542535917 (.leaf 19373377 129043079) (.leaf 19905360 125594323)) (.node 1719071933 (.leaf 20451951 122237738) (.leaf 21013551 118970859)))))) (.node 4318114008 (.node 2799356890 (.node 2253934472 (.node 2022471611 (.node 1915812515 (.leaf 21590572 115791290) (.leaf 22183438 112696697)) (.node 2135066843 (.leaf 22792584 109684808) (.leaf 23418456 106753415))) (.node 2511887675 (.node 2379417898 (.leaf 24061515 103900364) (.leaf 24722232 101123563)) (.node 2651731074 (.leaf 25401092 98420974) (.leaf 26098593 95790613)))) (.node 3476775483 (.node 3119733877 (.node 2955209492 (.leaf 26815246 93230550) (.leaf 27551579 90738906)) (.node 3293422154 (.leaf 28308131 88313853) (.leaf 29085458 85953612))) (.node 3874673830 (.node 3670337288 (.leaf 29884130 83656449) (.leaf 30704733 81420679)) (.node 4090389269 (.leaf 31547869 79244661) (.leaf 32414157 77126799))))) (.node 6660848156 (.node 5363049204 (.node 4812302438 (.node 4558515143 (.leaf 33304233 75065538) (.leaf 34218750 73059365)) (.node 5080218462 (.leaf 35158379 71106809) (.leaf 36123810 69206436))) (.node 5976822486 (.node 5661626727 (.leaf 37115751 67356852) (.leaf 38134931 65556698)) (.node 6309574494 (.leaf 39182096 63804655) (.leaf 40258016 62099437)))) (.node 8272697238 (.node 7423149999 (.node 7031678522 (.leaf 41363481 60439791) (.leaf 42499301 58824501)) (.node 7836416455 (.leaf 43666310 57252380) (.leaf 44865364 55722275))) (.node 9219472947 (.node 8733258728 (.leaf 46097344 54233063) (.leaf 47363153 52783651)) (.node 9732733662 (.leaf 48663721 51372976) (.leaf 50000001 50000001)))))))))

lemma tree1_valid : tree1.valid 1 2 = true := by decide

/-- 256-leaf tangent upper-bound tree for `y^(235/308)` (`t = 235/154`). -/
def tree2 : TangentTree :=
  (.node 10000319 (.node 312472 (.node 54978 (.node 23090 (.node 14883 (.node 12118 (.node 11023 (.node 10105 (.leaf 628 2016485336) (.leaf 654 1990757186)) (.node 11564 (.leaf 682 1965357298) (.leaf 711 1940281486))) (.node 13262 (.node 12684 (.leaf 741 1915525613) (.leaf 772 1891085599)) (.node 14273 (.leaf 804 1866957412) (.leaf 838 1843137075)))) (.node 18353 (.node 17015 (.node 15937 (.leaf 873 1819620659) (.leaf 910 1796404287)) (.node 17677 (.leaf 949 1773484130) (.leaf 989 1750856410))) (.node 20668 (.node 19951 (.leaf 1030 1728517394) (.leaf 1074 1706463400)) (.node 21865 (.leaf 1119 1684690791) (.leaf 1166 1663195977))))) (.node 36033 (.node 28772 (.node 26109 (.node 24343 (.leaf 1215 1641975413) (.leaf 1266 1621025600)) (.node 26936 (.leaf 1320 1600343084) (.leaf 1375 1579924454))) (.node 32065 (.node 30651 (.leaf 1433 1559766344) (.leaf 1494 1539865429)) (.node 33511 (.leaf 1557 1520218428) (.leaf 1622 1500822101)))) (.node 44529 (.node 39649 (.node 37557 (.leaf 1691 1481673250) (.leaf 1762 1462768718)) (.node 42333 (.leaf 1836 1444105387) (.leaf 1914 1425680179))) (.node 49072 (.node 46775 (.leaf 1995 1407490058) (.leaf 2079 1389532022)) (.node 52563 (.leaf 2166 1371803111) (.leaf 2258 1354300401)))))) (.node 130772 (.node 85297 (.node 68842 (.node 61753 (.node 58034 (.leaf 2353 1337021008) (.leaf 2452 1319962080)) (.node 64355 (.leaf 2556 1303120805) (.leaf 2663 1286494407))) (.node 76259 (.node 72200 (.leaf 2776 1270080144) (.leaf 2893 1253875308)) (.node 80410 (.leaf 3015 1237877229) (.leaf 3142 1222083268)))) (.node 105321 (.node 94754 (.node 89648 (.leaf 3275 1206490820) (.leaf 3413 1191097315)) (.node 99978 (.leaf 3557 1175900214) (.leaf 3707 1160897012))) (.node 117759 (.node 111469 (.leaf 3863 1146085234) (.leaf 4026 1131462438)) (.node 124192 (.leaf 4196 1117026213) (.leaf 4373 1102774179))))) (.node 202417 (.node 163103 (.node 145842 (.node 138942 (.leaf 4557 1088703985) (.leaf 4750 1074813311)) (.node 154374 (.leaf 4950 1061099867) (.leaf 5159 1047561392))) (.node 181931 (.node 171274 (.leaf 5377 1034195653) (.leaf 5603 1021000446)) (.node 191281 (.leaf 5840 1007973595) (.leaf 6086 995112953)))) (.node 251225 (.node 225461 (.node 213808 (.leaf 6343 982416399) (.leaf 6611 969881839)) (.node 237379 (.leaf 6890 957507206) (.leaf 7180 945290460))) (.node 279879 (.node 265390 (.leaf 7483 933229586) (.leaf 7799 921322596)) (.node 295560 (.leaf 8128 909567526) (.leaf 8471 897962438))))))) (.node 1766597 (.node 742830 (.node 480727 (.node 387746 (.node 347467 (.node 328888 (.leaf 8829 886505418) (.leaf 9201 875194577)) (.node 367378 (.leaf 9589 864028050) (.leaf 9994 853003996))) (.node 431772 (.node 408579 (.leaf 10416 842120596) (.leaf 10855 831376057)) (.node 456450 (.leaf 11313 820768607) (.leaf 11791 810296496)))) (.node 597706 (.node 535907 (.node 508495 (.leaf 12288 799957998) (.leaf 12807 789751408)) (.node 566959 (.leaf 13347 779675042) (.leaf 13911 769727240))) (.node 666536 (.node 630184 (.leaf 14498 759906361) (.leaf 15109 750210786)) (.node 702664 (.leaf 15747 740638916) (.leaf 16411 731189172))))) (.node 1145112 (.node 921904 (.node 827043 (.node 783918 (.leaf 17104 721859997) (.leaf 17826 712649852)) (.node 873379 (.leaf 18578 703557218) (.leaf 19362 694580597))) (.node 1026930 (.node 973823 (.leaf 20179 685718507) (.leaf 21031 676969488)) (.node 1084765 (.leaf 21918 668332097) (.leaf 22843 659804909)))) (.node 1423050 (.node 1276060 (.node 1209243 (.leaf 23807 651386519) (.leaf 24812 643075539)) (.node 1346871 (.leaf 25859 634870597) (.leaf 26950 626770342))) (.node 1584522 (.node 1500974 (.leaf 28088 618773437) (.leaf 29273 610878564)) (.node 1673879 (.leaf 30508 603084420) (.leaf 31796 595389722)))))) (.node 4203266 (.node 2725061 (.node 2193679 (.node 1969229 (.node 1864099 (.leaf 33138 587793199) (.leaf 34536 580293600)) (.node 2078132 (.leaf 35994 572889688) (.leaf 37513 565580241))) (.node 2444115 (.node 2316076 (.leaf 39096 558364055) (.leaf 40746 551239939)) (.node 2580837 (.leaf 42465 544206720) (.leaf 44257 537263237)))) (.node 3384683 (.node 3036931 (.node 2877014 (.leaf 46125 530408345) (.leaf 48072 523640913)) (.node 3205049 (.leaf 50101 516959827) (.leaf 52215 510363985))) (.node 3772108 (.node 3571536 (.leaf 54419 503852298) (.leaf 56715 497423693)) (.node 3980459 (.leaf 59109 491077110) (.leaf 61603 484811502))))) (.node 6483602 (.node 5219567 (.node 4682502 (.node 4437717 (.leaf 64203 478625837) (.leaf 66913 472519094)) (.node 4946314 (.leaf 69736 466490266) (.leaf 72680 460538360))) (.node 5816328 (.node 5511122 (.leaf 75747 454662394) (.leaf 78944 448861398)) (.node 6140881 (.leaf 82275 443134417) (.leaf 85747 437480506)))) (.node 8053093 (.node 7225774 (.node 6845043 (.leaf 89366 431898733) (.leaf 93138 426388176)) (.node 7626373 (.leaf 97069 420947929) (.leaf 101165 415577093))) (.node 8974685 (.node 8499122 (.leaf 105435 410274783) (.leaf 109884 405040125)) (.node 9472880 (.leaf 114522 399872256) (.leaf 119355 394770323)))))))) (.node 320560528 (.node 56619688 (.node 23794453 (.node 15427593 (.node 12420950 (.node 11144543 (.node 10557914 (.leaf 124392 389733484) (.leaf 129642 384760911)) (.node 11765205 (.leaf 135113 379851782) (.leaf 140815 375005288))) (.node 13842004 (.node 13112849 (.leaf 146758 370220630) (.leaf 152952 365497019)) (.node 14611702 (.leaf 159407 360833677) (.leaf 166134 356229833)))) (.node 19159044 (.node 17192405 (.node 16284412 (.leaf 173146 351684730) (.leaf 180453 347197617)) (.node 18148592 (.leaf 188069 342767754) (.leaf 196006 338394412))) (.node 21351820 (.node 20227774 (.leaf 204278 334076869) (.leaf 212900 329814413)) (.node 22540060 (.leaf 221885 325606341) (.leaf 231249 321451960))))) (.node 36703910 (.node 29553145 (.node 26519837 (.node 25121960 (.leaf 241008 317350584) (.leaf 251180 313301537)) (.node 27995255 (.leaf 261781 309304152) (.leaf 272829 305357769))) (.node 32937011 (.node 31198635 (.leaf 284343 301461737) (.leaf 296343 297615415)) (.node 34771136 (.leaf 308850 293818167) (.leaf 321885 290069368)))) (.node 45587301 (.node 40907868 (.node 38749251 (.leaf 335469 286368400) (.leaf 349627 282714652)) (.node 43183201 (.leaf 364383 279107522) (.leaf 379761 275546415))) (.node 50806486 (.node 48127024 (.leaf 395788 272030743) (.leaf 412492 268559928)) (.node 53632878 (.leaf 429901 265133397) (.leaf 448044 261750584)))))) (.node 134720993 (.node 87340461 (.node 70321178 (.node 63100331 (.node 59771777 (.leaf 466953 258410933) (.leaf 486660 255113892)) (.node 66613867 (.leaf 507199 251858917) (.leaf 528605 248645472))) (.node 78369809 (.node 74234474 (.leaf 550914 245473028) (.leaf 574164 242341060)) (.node 82730641 (.leaf 598396 239249053) (.leaf 623650 236196496)))) (.node 108473531 (.node 97334228 (.node 92200114 (.leaf 649971 233182887) (.leaf 677402 230207728)) (.node 102751158 (.leaf 705991 227270529) (.leaf 735786 224370805))) (.node 120886320 (.node 114514148 (.leaf 766839 221508079) (.leaf 799203 218681878)) (.node 127618265 (.leaf 832932 215891736) (.leaf 868085 213137193))))) (.node 207811292 (.node 167324431 (.node 150140712 (.node 142224404 (.leaf 904721 210417795) (.leaf 942904 207733094)) (.node 158497701 (.leaf 982698 205082647) (.leaf 1024171 202466016))) (.node 186472270 (.node 176639012 (.leaf 1067395 199882771) (.leaf 1112443 197332485)) (.node 196856079 (.leaf 1159392 194814738) (.leaf 1208323 192329115)))) (.node 258102682 (.node 231597740 (.node 219384042 (.leaf 1259318 189875206) (.leaf 1312466 187452605)) (.node 244492678 (.leaf 1367857 185060915) (.leaf 1425586 182699740))) (.node 287643406 (.node 272471133 (.leaf 1485751 180368691) (.leaf 1548455 178067383)) (.node 303652587 (.leaf 1613806 175795438) (.leaf 1681914 173552480))))))) (.node 1814892712 (.node 762748712 (.node 494475164 (.node 398131852 (.node 357247607 (.node 338408151 (.leaf 1752897 171338140) (.leaf 1826876 169152052)) (.node 377136838 (.leaf 1903977 166993857) (.leaf 1984332 164863198))) (.node 443696528 (.node 420299744 (.leaf 2068078 162759724) (.leaf 2155359 160683087)) (.node 468397971 (.leaf 2246323 158632947) (.leaf 2341126 156608963)))) (.node 614134955 (.node 551066600 (.node 522009565 (.leaf 2439930 154610804) (.leaf 2542905 152638139)) (.node 581744552 (.leaf 2650225 150690643) (.leaf 2762074 148767995))) (.node 684414510 (.node 648327364 (.leaf 2878644 146869878) (.leaf 3000134 144995979)) (.node 722524853 (.leaf 3126750 143145989) (.leaf 3258711 141319602))))) (.node 1176568925 (.node 947321591 (.node 850039206 (.node 805211906 (.leaf 3396241 139516518) (.leaf 3539575 137736440)) (.node 897365622 (.leaf 3688958 135979074) (.leaf 3844646 134244129))) (.node 1055739256 (.node 1000068008 (.leaf 4006904 132531321) (.leaf 4176011 130840366)) (.node 1114514395 (.leaf 4352254 129170986) (.leaf 4535935 127522905)))) (.node 1461279212 (.node 1311212833 (.node 1242070256 (.leaf 4727369 125895852) (.leaf 4926882 124289558)) (.node 1384222309 (.leaf 5134814 122703759) (.leaf 5351523 121138194))) (.node 1628521716 (.node 1542633682 (.leaf 5577377 119592603) (.leaf 5812763 118066732)) (.node 1719184336 (.leaf 6058084 116560329) (.leaf 6313758 115073147)))))) (.node 4318392071 (.node 2799535048 (.node 2254079377 (.node 2022598483 (.node 1915935079 (.leaf 6580222 113604939) (.leaf 6857932 112155464)) (.node 2135208292 (.leaf 7147362 110724483) (.leaf 7449008 109311759))) (.node 2512050000 (.node 2379570398 (.leaf 7763384 107917061) (.leaf 8091028 106540157)) (.node 2651901054 (.leaf 8432500 105180821) (.leaf 8788383 103838829)))) (.node 3476994735 (.node 3119934762 (.node 2955403309 (.leaf 9159285 102513959) (.leaf 9545842 101205992)) (.node 3293630466 (.leaf 9948712 99914715) (.leaf 10368585 98639912))) (.node 3874918781 (.node 3670578198 (.leaf 10806178 97381374) (.leaf 11262240 96138894)) (.node 4090655726 (.leaf 11737548 94912267) (.leaf 12232917 93701290))))) (.node 6661274923 (.node 5363389012 (.node 4812609529 (.node 4558813561 (.leaf 12749192 92505764) (.leaf 13287256 91325492)) (.node 5080549678 (.leaf 13848028 90160278) (.leaf 14432467 89009932))) (.node 5977211498 (.node 5661990046 (.leaf 15041571 87874262) (.leaf 15676382 86753082)) (.node 6309977012 (.leaf 16337984 85646208) (.leaf 17027508 84553456)))) (.node 8273236819 (.node 7423632159 (.node 7032125403 (.leaf 17746133 83474646) (.leaf 18495086 82409601)) (.node 7836915882 (.leaf 19275649 81358144) (.leaf 20089153 80320103))) (.node 9220064216 (.node 8733822136 (.leaf 20936991 79295307) (.leaf 21820611 78283585)) (.node 9733365514 (.leaf 22741523 77284772) (.leaf 23701300 76298703)))))))))

lemma tree2_valid : tree2.valid 235 308 = true := by decide

end VerifiedTangentTrees

section DigitMultiplicities

lemma hc_eq_0 (θ : ℝ) :
    ∑ n ∈ allowedDigits10 0, ∑ m ∈ allowedDigits10 0,
      Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
    9 + 2 * ((8 : ℝ) * Real.cos (2 * Real.pi * θ) +
      (7 : ℝ) * Real.cos (4 * Real.pi * θ) +
      (6 : ℝ) * Real.cos (6 * Real.pi * θ) +
      (5 : ℝ) * Real.cos (8 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (10 * Real.pi * θ) +
      (3 : ℝ) * Real.cos (12 * Real.pi * θ) +
      (2 : ℝ) * Real.cos (14 * Real.pi * θ) +
      (1 : ℝ) * Real.cos (16 * Real.pi * θ) +
      (0 : ℝ) * Real.cos (18 * Real.pi * θ)) := by
  exact cos_double_sum_eq_diff_mult (allowedDigits10 0)
    (by decide) (by decide) 8 7 6 5 4 3 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) θ

lemma hc_eq_1 (θ : ℝ) :
    ∑ n ∈ allowedDigits10 1, ∑ m ∈ allowedDigits10 1,
      Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
    9 + 2 * ((7 : ℝ) * Real.cos (2 * Real.pi * θ) +
      (7 : ℝ) * Real.cos (4 * Real.pi * θ) +
      (6 : ℝ) * Real.cos (6 * Real.pi * θ) +
      (5 : ℝ) * Real.cos (8 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (10 * Real.pi * θ) +
      (3 : ℝ) * Real.cos (12 * Real.pi * θ) +
      (2 : ℝ) * Real.cos (14 * Real.pi * θ) +
      (1 : ℝ) * Real.cos (16 * Real.pi * θ) +
      (1 : ℝ) * Real.cos (18 * Real.pi * θ)) := by
  exact cos_double_sum_eq_diff_mult (allowedDigits10 1)
    (by decide) (by decide) 7 7 6 5 4 3 2 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) θ

lemma hc_eq_2 (θ : ℝ) :
    ∑ n ∈ allowedDigits10 2, ∑ m ∈ allowedDigits10 2,
      Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
    9 + 2 * ((7 : ℝ) * Real.cos (2 * Real.pi * θ) +
      (6 : ℝ) * Real.cos (4 * Real.pi * θ) +
      (6 : ℝ) * Real.cos (6 * Real.pi * θ) +
      (5 : ℝ) * Real.cos (8 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (10 * Real.pi * θ) +
      (3 : ℝ) * Real.cos (12 * Real.pi * θ) +
      (2 : ℝ) * Real.cos (14 * Real.pi * θ) +
      (2 : ℝ) * Real.cos (16 * Real.pi * θ) +
      (1 : ℝ) * Real.cos (18 * Real.pi * θ)) := by
  exact cos_double_sum_eq_diff_mult (allowedDigits10 2)
    (by decide) (by decide) 7 6 6 5 4 3 2 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) θ

lemma hc_eq_3 (θ : ℝ) :
    ∑ n ∈ allowedDigits10 3, ∑ m ∈ allowedDigits10 3,
      Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
    9 + 2 * ((7 : ℝ) * Real.cos (2 * Real.pi * θ) +
      (6 : ℝ) * Real.cos (4 * Real.pi * θ) +
      (5 : ℝ) * Real.cos (6 * Real.pi * θ) +
      (5 : ℝ) * Real.cos (8 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (10 * Real.pi * θ) +
      (3 : ℝ) * Real.cos (12 * Real.pi * θ) +
      (3 : ℝ) * Real.cos (14 * Real.pi * θ) +
      (2 : ℝ) * Real.cos (16 * Real.pi * θ) +
      (1 : ℝ) * Real.cos (18 * Real.pi * θ)) := by
  exact cos_double_sum_eq_diff_mult (allowedDigits10 3)
    (by decide) (by decide) 7 6 5 5 4 3 3 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) θ

lemma hc_eq_4 (θ : ℝ) :
    ∑ n ∈ allowedDigits10 4, ∑ m ∈ allowedDigits10 4,
      Real.cos (2 * Real.pi * ((n : ℝ) - (m : ℝ)) * θ) =
    9 + 2 * ((7 : ℝ) * Real.cos (2 * Real.pi * θ) +
      (6 : ℝ) * Real.cos (4 * Real.pi * θ) +
      (5 : ℝ) * Real.cos (6 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (8 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (10 * Real.pi * θ) +
      (4 : ℝ) * Real.cos (12 * Real.pi * θ) +
      (3 : ℝ) * Real.cos (14 * Real.pi * θ) +
      (2 : ℝ) * Real.cos (16 * Real.pi * θ) +
      (1 : ℝ) * Real.cos (18 * Real.pi * θ)) := by
  exact cos_double_sum_eq_diff_mult (allowedDigits10 4)
    (by decide) (by decide) 7 6 5 4 4 4 3 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) θ

end DigitMultiplicities

section Certs0123

def vKnots_0_t1 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 917315 917290) (.leaf 917290 917201)) (.node 2 (.leaf 917201 917044) (.leaf 917044 916813))) (.node 5 (.node 4 (.leaf 916813 916526) (.leaf 916526 916182)) (.leaf 916182 915765))) (.node 9 (.node 8 (.node 7 (.leaf 915765 915286) (.leaf 915286 914758)) (.leaf 914758 914146)) (.node 11 (.node 10 (.leaf 914146 913491) (.leaf 913491 912757)) (.leaf 912757 911973)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 911973 911111) (.leaf 911111 910195)) (.leaf 910195 909224)) (.node 17 (.node 16 (.leaf 909224 908189) (.leaf 908189 907087)) (.leaf 907087 905945))) (.node 21 (.node 20 (.node 19 (.leaf 905945 904731) (.leaf 904731 903470)) (.leaf 903470 902316)) (.node 23 (.node 22 (.leaf 902316 904249) (.leaf 904249 906734)) (.leaf 906734 909171))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 909171 911483) (.leaf 911483 913730)) (.node 27 (.leaf 913730 915857) (.leaf 915857 917932))) (.node 30 (.node 29 (.leaf 917932 919878) (.leaf 919878 921756)) (.leaf 921756 923504))) (.node 34 (.node 33 (.node 32 (.leaf 923504 925187) (.leaf 925187 926756)) (.leaf 926756 928253)) (.node 36 (.node 35 (.leaf 928253 929585) (.leaf 929585 930881)) (.leaf 930881 932052)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 932052 933137) (.leaf 933137 934123)) (.leaf 934123 935046)) (.node 42 (.node 41 (.leaf 935046 935826) (.leaf 935826 936593)) (.leaf 936593 937369))) (.node 46 (.node 45 (.node 44 (.leaf 937369 939269) (.leaf 939269 941798)) (.leaf 941798 944296)) (.node 48 (.node 47 (.leaf 944296 946694) (.leaf 946694 949019)) (.leaf 949019 951215)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 951215 953361) (.leaf 953361 955365)) (.node 52 (.leaf 955365 957323) (.leaf 957323 959069))) (.node 55 (.node 54 (.leaf 959069 960783) (.leaf 960783 962335)) (.leaf 962335 963852))) (.node 59 (.node 58 (.node 57 (.leaf 963852 965210) (.leaf 965210 966533)) (.leaf 966533 967696)) (.node 61 (.node 60 (.leaf 967696 968774) (.leaf 968774 969686)) (.leaf 969686 970566)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 970566 971299) (.leaf 971299 972012)) (.leaf 972012 972681)) (.node 67 (.node 66 (.leaf 972681 973896) (.leaf 973896 975740)) (.leaf 975740 977616))) (.node 71 (.node 70 (.node 69 (.leaf 977616 979425) (.leaf 979425 981123)) (.leaf 981123 982737)) (.node 73 (.node 72 (.leaf 982737 984196) (.leaf 984196 985559)) (.leaf 985559 986845))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 986845 987994) (.leaf 987994 989081)) (.node 77 (.leaf 989081 989977) (.leaf 989977 990803))) (.node 80 (.node 79 (.leaf 990803 991538) (.leaf 991538 992149)) (.leaf 992149 992660))) (.node 84 (.node 83 (.node 82 (.leaf 992660 993045) (.leaf 993045 993306)) (.leaf 993306 993513)) (.node 86 (.node 85 (.leaf 993513 993608) (.leaf 993608 993572)) (.leaf 993572 993519)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 993519 993773) (.leaf 993773 994680)) (.leaf 994680 995663)) (.node 92 (.node 91 (.leaf 995663 996569) (.leaf 996569 997380)) (.leaf 997380 998110))) (.node 96 (.node 95 (.node 94 (.leaf 998110 998715) (.leaf 998715 999162)) (.leaf 999162 999550)) (.node 98 (.node 97 (.leaf 999550 999848) (.leaf 999848 999978)) (.leaf 999978 1000000)))))))

def vKnots_0_t2 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 905780 905804) (.leaf 905804 905849)) (.node 2 (.leaf 905849 905911) (.leaf 905911 905990))) (.node 5 (.node 4 (.leaf 905990 906094) (.leaf 906094 906219)) (.leaf 906219 906366))) (.node 9 (.node 8 (.node 7 (.leaf 906366 906533) (.leaf 906533 906732)) (.leaf 906732 906942)) (.node 11 (.node 10 (.leaf 906942 907190) (.leaf 907190 907454)) (.leaf 907454 907757)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 907757 908077) (.leaf 908077 908440)) (.leaf 908440 908832)) (.node 17 (.node 16 (.leaf 908832 909271) (.leaf 909271 909743)) (.leaf 909743 910280))) (.node 21 (.node 20 (.node 19 (.leaf 910280 910864) (.leaf 910864 911523)) (.leaf 911523 912282)) (.node 23 (.node 22 (.leaf 912282 913398) (.leaf 913398 914653)) (.leaf 914653 915999))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 915999 917367) (.leaf 917367 918794)) (.node 27 (.leaf 918794 920226) (.leaf 920226 921709))) (.node 30 (.node 29 (.leaf 921709 923181) (.leaf 923181 924689)) (.leaf 924689 926178))) (.node 34 (.node 33 (.node 32 (.leaf 926178 927699) (.leaf 927699 929203)) (.leaf 929203 930731)) (.node 36 (.node 35 (.leaf 930731 932199) (.leaf 932199 933708)) (.leaf 933708 935189)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 935189 936684) (.leaf 936684 938162)) (.leaf 938162 939672)) (.node 42 (.node 41 (.leaf 939672 941142) (.leaf 941142 942664)) (.leaf 942664 944181))) (.node 46 (.node 45 (.node 44 (.leaf 944181 945809) (.leaf 945809 947451)) (.leaf 947451 949114)) (.node 48 (.node 47 (.leaf 949114 950761) (.leaf 950761 952425)) (.leaf 952425 954050)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 954050 955700) (.leaf 955700 957298)) (.node 52 (.leaf 957298 958923) (.leaf 958923 960437))) (.node 55 (.node 54 (.leaf 960437 961979) (.leaf 961979 963448)) (.leaf 963448 964947))) (.node 59 (.node 58 (.node 57 (.leaf 964947 966374) (.leaf 966374 967828)) (.leaf 967828 969208)) (.node 61 (.node 60 (.leaf 969208 970571) (.leaf 970571 971852)) (.leaf 971852 973164)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 973164 974406) (.leaf 974406 975678)) (.leaf 975678 976903)) (.node 67 (.node 66 (.leaf 976903 978146) (.leaf 978146 979381)) (.leaf 979381 980622))) (.node 71 (.node 70 (.node 69 (.leaf 980622 981843) (.leaf 981843 983031)) (.leaf 983031 984192)) (.node 73 (.node 72 (.leaf 984192 985279) (.leaf 985279 986328)) (.leaf 986328 987372))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 987372 988345) (.leaf 988345 989321)) (.node 77 (.leaf 989321 990179) (.leaf 990179 991026))) (.node 80 (.node 79 (.leaf 991026 991843) (.leaf 991843 992608)) (.leaf 992608 993331))) (.node 84 (.node 83 (.node 82 (.leaf 993331 994001) (.leaf 994001 994605)) (.leaf 994605 995214)) (.node 86 (.node 85 (.leaf 995214 995777) (.leaf 995777 996257)) (.leaf 996257 996723)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 996723 997194) (.leaf 997194 997657)) (.leaf 997657 998093)) (.node 92 (.node 91 (.leaf 998093 998488) (.leaf 998488 998840)) (.leaf 998840 999172))) (.node 96 (.node 95 (.node 94 (.leaf 999172 999443) (.leaf 999443 999627)) (.leaf 999627 999802)) (.node 98 (.node 97 (.leaf 999802 999952) (.leaf 999952 999996)) (.leaf 999996 1000000)))))))

private lemma vKnots_0_bounds :
    checkTree (fun s => Nat.ble 500 s || (
      Nat.ble 4511580 (pwlinTreeEval vKnots_0_t1 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_0_t1 5 s) 4999978 &&
      Nat.ble 4528900 (pwlinTreeEval vKnots_0_t2 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_0_t2 5 s) 4999996)) 9 0 = true := by
  decide

set_option maxHeartbeats 2000000 in
private lemma cert_0_rows :
    checkTree (fun s => Nat.ble 500 s || checkBothRow 8 7 6 5 4 3 2 1 0 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_0_t1 vKnots_0_t2 s) 9 0 = true := by
  decide

theorem markov_t1_0 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 0 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      ((4999978 : ℝ) / (4511580 : ℝ)) * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_0_bounds
  have hr := checkTree_sound _ 9 0 cert_0_rows
  refine markov_symm_cert (a₀ := 0) (J := 3) (by omega)
    (W_nat := wUpperCheb 8 7 6 5 4 3 2 1 0 10000 12000 tree1)
    (v_nat := fun s => pwlinTreeEval vKnots_0_t1 5 s)
    (lam_nat := 22420700000) (v_min_nat := 4511580) (v_max_nat := 4999978) (t := 1)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 0) (c1 := 8) (c2 := 7) (c3 := 6)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 2) (c8 := 1) (c9 := 0)
      (M := 10000) (sec_err := 12000) (p_num := 1) (p_den := 2) (tr := tree1)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree1_valid
      hc_eq_0 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 8 7 6 5 4 3 2 1 0 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_0_t1 vKnots_0_t2 s (by
      have h := hr s (Nat.zero_le s) (by omega)
      have hble500 : Nat.ble 500 s = false := by
        cases h5 : Nat.ble 500 s
        · rfl
        · have := Nat.ble_eq.mp h5; omega
      rwa [hble500, Bool.false_or] at h)).1

theorem markov_t2_0 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 0 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      ((4999996 : ℝ) / (4528900 : ℝ)) * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_0_bounds
  have hr := checkTree_sound _ 9 0 cert_0_rows
  refine markov_symm_cert (a₀ := 0) (J := 3) (by omega)
    (W_nat := wUpperCheb 8 7 6 5 4 3 2 1 0 10000 12000 tree2)
    (v_nat := fun s => pwlinTreeEval vKnots_0_t2 5 s)
    (lam_nat := 13686150000) (v_min_nat := 4528900) (v_max_nat := 4999996) (t := (235 : ℝ) / 154)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.2, h.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 0) (c1 := 8) (c2 := 7) (c3 := 6)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 2) (c8 := 1) (c9 := 0)
      (M := 10000) (sec_err := 12000) (p_num := 235) (p_den := 308) (tr := tree2)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree2_valid
      hc_eq_0 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((235 : ℕ) : ℝ) / ((308 : ℕ) : ℝ)) = (235 : ℝ) / 154 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 8 7 6 5 4 3 2 1 0 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_0_t1 vKnots_0_t2 s (by
      have h := hr s (Nat.zero_le s) (by omega)
      have hble500 : Nat.ble 500 s = false := by
        cases h5 : Nat.ble 500 s
        · rfl
        · have := Nat.ble_eq.mp h5; omega
      rwa [hble500, Bool.false_or] at h)).2

def vKnots_1_t1 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 746795 746881) (.leaf 746881 747068)) (.node 2 (.leaf 747068 747358) (.leaf 747358 747767))) (.node 5 (.node 4 (.leaf 747767 748288) (.leaf 748288 748912)) (.leaf 748912 749654))) (.node 9 (.node 8 (.node 7 (.leaf 749654 750509) (.leaf 750509 751472)) (.leaf 751472 752555)) (.node 11 (.node 10 (.leaf 752555 753755) (.leaf 753755 755087)) (.leaf 755087 756508)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 756508 758060) (.leaf 758060 759724)) (.leaf 759724 761521)) (.node 17 (.node 16 (.leaf 761521 763390) (.leaf 763390 765412)) (.leaf 765412 767516))) (.node 21 (.node 20 (.node 19 (.leaf 767516 769761) (.leaf 769761 772056)) (.leaf 772056 774513)) (.node 23 (.node 22 (.leaf 774513 776995) (.leaf 776995 779639)) (.leaf 779639 782320))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 782320 785116) (.leaf 785116 787954)) (.node 27 (.leaf 787954 790920) (.leaf 790920 793898))) (.node 30 (.node 29 (.leaf 793898 797008) (.leaf 797008 800113)) (.leaf 800113 803332))) (.node 34 (.node 33 (.node 32 (.leaf 803332 806538) (.leaf 806538 809860)) (.leaf 809860 813171)) (.node 36 (.node 35 (.leaf 813171 816585) (.leaf 816585 819992)) (.leaf 819992 823532)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 823532 827033) (.leaf 827033 830685)) (.leaf 830685 834305)) (.node 42 (.node 41 (.leaf 834305 838074) (.leaf 838074 841799)) (.leaf 841799 845669))) (.node 46 (.node 45 (.node 44 (.leaf 845669 849531) (.leaf 849531 853542)) (.leaf 853542 857563)) (.node 48 (.node 47 (.leaf 857563 861735) (.leaf 861735 865871)) (.leaf 865871 870117)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 870117 874312) (.leaf 874312 878596)) (.node 52 (.leaf 878596 882820) (.leaf 882820 887112))) (.node 55 (.node 54 (.leaf 887112 891352) (.leaf 891352 895630)) (.leaf 895630 899776))) (.node 59 (.node 58 (.node 57 (.leaf 899776 903968) (.leaf 903968 908034)) (.leaf 908034 912149)) (.node 61 (.node 60 (.leaf 912149 916124) (.leaf 916124 920149)) (.leaf 920149 923947)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 923947 927797) (.leaf 927797 931491)) (.leaf 931491 935211)) (.node 67 (.node 66 (.leaf 935211 938757) (.leaf 938757 942296)) (.leaf 942296 945662))) (.node 71 (.node 70 (.node 69 (.leaf 945662 949022) (.leaf 949022 952216)) (.leaf 952216 955408)) (.node 73 (.node 72 (.leaf 955408 958403) (.leaf 958403 961380)) (.leaf 961380 964214))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 964214 966996) (.leaf 966996 969638)) (.node 77 (.leaf 969638 972175) (.leaf 972175 974604))) (.node 80 (.node 79 (.leaf 974604 976972) (.leaf 976972 979176)) (.leaf 979176 981299))) (.node 84 (.node 83 (.node 82 (.leaf 981299 983282) (.leaf 983282 985221)) (.leaf 985221 986986)) (.node 86 (.node 85 (.leaf 986986 988665) (.leaf 988665 990229)) (.leaf 990229 991682)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 991682 992999) (.leaf 992999 994219)) (.leaf 994219 995310)) (.node 92 (.node 91 (.leaf 995310 996337) (.leaf 996337 997180)) (.leaf 997180 997946))) (.node 96 (.node 95 (.node 94 (.leaf 997946 998610) (.leaf 998610 999108)) (.leaf 999108 999499)) (.node 98 (.node 97 (.leaf 999499 999807) (.leaf 999807 999971)) (.leaf 999971 1000000)))))))

def vKnots_1_t2 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 808743 808815) (.leaf 808815 808982)) (.node 2 (.leaf 808982 809237) (.leaf 809237 809596))) (.node 5 (.node 4 (.leaf 809596 810042) (.leaf 810042 810588)) (.leaf 810588 811222))) (.node 9 (.node 8 (.node 7 (.leaf 811222 811959) (.leaf 811959 812777)) (.leaf 812777 813703)) (.node 11 (.node 10 (.leaf 813703 814708) (.leaf 814708 815826)) (.leaf 815826 817010)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 817010 818305) (.leaf 818305 819672)) (.leaf 819672 821151)) (.node 17 (.node 16 (.leaf 821151 822682) (.leaf 822682 824334)) (.leaf 824334 826035))) (.node 21 (.node 20 (.node 19 (.leaf 826035 827848) (.leaf 827848 829693)) (.leaf 829693 831663)) (.node 23 (.node 22 (.leaf 831663 833653) (.leaf 833653 835766)) (.leaf 835766 837903))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 837903 840145) (.leaf 840145 842407)) (.node 27 (.leaf 842407 844780) (.leaf 844780 847159))) (.node 30 (.node 29 (.leaf 847159 849648) (.leaf 849648 852134)) (.leaf 852134 854718))) (.node 34 (.node 33 (.node 32 (.leaf 854718 857286) (.leaf 857286 859944)) (.leaf 859944 862588)) (.node 36 (.node 35 (.leaf 862588 865322) (.leaf 865322 868040)) (.leaf 868040 870861)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 870861 873647) (.leaf 873647 876540)) (.leaf 876540 879393)) (.node 42 (.node 41 (.leaf 879393 882345) (.leaf 882345 885225)) (.leaf 885225 888195))) (.node 46 (.node 45 (.node 44 (.leaf 888195 891128) (.leaf 891128 894146)) (.leaf 894146 897128)) (.node 48 (.node 47 (.leaf 897128 900202) (.leaf 900202 903213)) (.leaf 903213 906292)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 906292 909288) (.leaf 909288 912349)) (.node 52 (.leaf 912349 915348) (.leaf 915348 918398))) (.node 55 (.node 54 (.leaf 918398 921394) (.leaf 921394 924430)) (.leaf 924430 927352))) (.node 59 (.node 58 (.node 57 (.leaf 927352 930315) (.leaf 930315 933184)) (.leaf 933184 936109)) (.node 61 (.node 60 (.leaf 936109 938925) (.leaf 938925 941794)) (.leaf 941794 944489)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 944489 947236) (.leaf 947236 949867)) (.leaf 949867 952539)) (.node 67 (.node 66 (.leaf 952539 955084) (.leaf 955084 957631)) (.leaf 957631 960044))) (.node 71 (.node 70 (.node 69 (.leaf 960044 962477) (.leaf 962477 964787)) (.leaf 964787 967115)) (.node 73 (.node 72 (.leaf 967115 969284) (.leaf 969284 971453)) (.leaf 971453 973518))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 973518 975560) (.leaf 975560 977495)) (.node 77 (.leaf 977495 979356) (.leaf 979356 981139))) (.node 80 (.node 79 (.leaf 981139 982888) (.leaf 982888 984517)) (.leaf 984517 986086))) (.node 84 (.node 83 (.node 82 (.leaf 986086 987546) (.leaf 987546 988991)) (.leaf 988991 990298)) (.node 86 (.node 85 (.leaf 990298 991542) (.leaf 991542 992701)) (.leaf 992701 993788)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 993788 994771) (.leaf 994771 995678)) (.leaf 995678 996491)) (.node 92 (.node 91 (.leaf 996491 997271) (.leaf 997271 997890)) (.leaf 997890 998461))) (.node 96 (.node 95 (.node 94 (.leaf 998461 998964) (.leaf 998964 999336)) (.leaf 999336 999625)) (.node 98 (.node 97 (.leaf 999625 999864) (.leaf 999864 999980)) (.leaf 999980 1000000)))))))

private lemma vKnots_1_bounds :
    checkTree (fun s => Nat.ble 500 s || (
      Nat.ble 3733975 (pwlinTreeEval vKnots_1_t1 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_1_t1 5 s) 4999971 &&
      Nat.ble 4043715 (pwlinTreeEval vKnots_1_t2 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_1_t2 5 s) 4999980)) 9 0 = true := by
  decide

set_option maxHeartbeats 2000000 in
private lemma cert_1_rows :
    checkTree (fun s => Nat.ble 500 s || checkBothRow 7 7 6 5 4 3 2 1 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_1_t1 vKnots_1_t2 s) 9 0 = true := by
  decide

theorem markov_t1_1 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 1 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      ((4999971 : ℝ) / (3733975 : ℝ)) * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_1_bounds
  have hr := checkTree_sound _ 9 0 cert_1_rows
  refine markov_symm_cert (a₀ := 1) (J := 3) (by omega)
    (W_nat := wUpperCheb 7 7 6 5 4 3 2 1 1 10000 12000 tree1)
    (v_nat := fun s => pwlinTreeEval vKnots_1_t1 5 s)
    (lam_nat := 22420700000) (v_min_nat := 3733975) (v_max_nat := 4999971) (t := 1)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 1) (c1 := 7) (c2 := 7) (c3 := 6)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 2) (c8 := 1) (c9 := 1)
      (M := 10000) (sec_err := 12000) (p_num := 1) (p_den := 2) (tr := tree1)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree1_valid
      hc_eq_1 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 7 6 5 4 3 2 1 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_1_t1 vKnots_1_t2 s (by
      have h := hr s (Nat.zero_le s) (by omega)
      have hble500 : Nat.ble 500 s = false := by
        cases h5 : Nat.ble 500 s
        · rfl
        · have := Nat.ble_eq.mp h5; omega
      rwa [hble500, Bool.false_or] at h)).1

theorem markov_t2_1 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 1 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      ((4999980 : ℝ) / (4043715 : ℝ)) * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_1_bounds
  have hr := checkTree_sound _ 9 0 cert_1_rows
  refine markov_symm_cert (a₀ := 1) (J := 3) (by omega)
    (W_nat := wUpperCheb 7 7 6 5 4 3 2 1 1 10000 12000 tree2)
    (v_nat := fun s => pwlinTreeEval vKnots_1_t2 5 s)
    (lam_nat := 13686150000) (v_min_nat := 4043715) (v_max_nat := 4999980) (t := (235 : ℝ) / 154)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.2, h.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 1) (c1 := 7) (c2 := 7) (c3 := 6)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 2) (c8 := 1) (c9 := 1)
      (M := 10000) (sec_err := 12000) (p_num := 235) (p_den := 308) (tr := tree2)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree2_valid
      hc_eq_1 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((235 : ℕ) : ℝ) / ((308 : ℕ) : ℝ)) = (235 : ℝ) / 154 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 7 6 5 4 3 2 1 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_1_t1 vKnots_1_t2 s (by
      have h := hr s (Nat.zero_le s) (by omega)
      have hble500 : Nat.ble 500 s = false := by
        cases h5 : Nat.ble 500 s
        · rfl
        · have := Nat.ble_eq.mp h5; omega
      rwa [hble500, Bool.false_or] at h)).2

def vKnots_2_t1 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 717860 717983) (.leaf 717983 718271)) (.node 2 (.leaf 718271 718710) (.leaf 718710 719333))) (.node 5 (.node 4 (.leaf 719333 720080) (.leaf 720080 721005)) (.leaf 721005 722052))) (.node 9 (.node 8 (.node 7 (.leaf 722052 723258) (.leaf 723258 724581)) (.leaf 724581 726074)) (.node 11 (.node 10 (.leaf 726074 727655) (.leaf 727655 729393)) (.leaf 729393 731209)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 731209 733186) (.leaf 733186 735215)) (.leaf 735215 737388)) (.node 17 (.node 16 (.leaf 737388 739612) (.leaf 739612 741988)) (.leaf 741988 744375))) (.node 21 (.node 20 (.node 19 (.leaf 744375 746909) (.leaf 746909 749470)) (.leaf 749470 752160)) (.node 23 (.node 22 (.leaf 752160 754889) (.leaf 754889 757743)) (.leaf 757743 760640))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 760640 763678) (.leaf 763678 766759)) (.node 27 (.leaf 766759 770006) (.leaf 770006 773307))) (.node 30 (.node 29 (.leaf 773307 776798) (.leaf 776798 780365)) (.leaf 780365 784120))) (.node 34 (.node 33 (.node 32 (.leaf 784120 787960) (.leaf 787960 792040)) (.leaf 792040 796163)) (.node 36 (.node 35 (.leaf 796163 800508) (.leaf 800508 804866)) (.leaf 804866 809402)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 809402 813931) (.leaf 813931 818610)) (.leaf 818610 823218)) (.node 42 (.node 41 (.leaf 823218 827940) (.leaf 827940 832625)) (.leaf 832625 837382))) (.node 46 (.node 45 (.node 44 (.leaf 837382 842069) (.leaf 842069 846839)) (.leaf 846839 851551)) (.node 48 (.node 47 (.leaf 851551 856281) (.leaf 856281 860912)) (.leaf 860912 865616)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 865616 870219) (.leaf 870219 874861)) (.node 52 (.leaf 874861 879404) (.leaf 879404 883956))) (.node 55 (.node 54 (.leaf 883956 888411) (.leaf 888411 892872)) (.leaf 892872 897205))) (.node 59 (.node 58 (.node 57 (.leaf 897205 901572) (.leaf 901572 905814)) (.leaf 905814 910043)) (.node 61 (.node 60 (.leaf 910043 914150) (.leaf 914150 918220)) (.leaf 918220 922185)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 922185 926148) (.leaf 926148 929932)) (.leaf 929932 933710)) (.node 67 (.node 66 (.leaf 933710 937354) (.leaf 937354 940986)) (.leaf 940986 944447))) (.node 71 (.node 70 (.node 69 (.leaf 944447 947843) (.leaf 947843 951130)) (.leaf 951130 954364)) (.node 73 (.node 72 (.leaf 954364 957480) (.leaf 957480 960488)) (.leaf 960488 963399))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 963399 966222) (.leaf 966222 968937)) (.node 77 (.leaf 968937 971536) (.leaf 971536 974024))) (.node 80 (.node 79 (.leaf 974024 976423) (.leaf 976423 978697)) (.leaf 978697 980842))) (.node 84 (.node 83 (.node 82 (.leaf 980842 982898) (.leaf 982898 984860)) (.leaf 984860 986680)) (.node 86 (.node 85 (.leaf 986680 988387) (.leaf 988387 989980)) (.leaf 989980 991467)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 991467 992807) (.leaf 992807 994081)) (.leaf 994081 995196)) (.node 92 (.node 91 (.leaf 995196 996208) (.leaf 996208 997094)) (.leaf 997094 997877))) (.node 96 (.node 95 (.node 94 (.leaf 997877 998527) (.leaf 998527 999056)) (.leaf 999056 999478)) (.node 98 (.node 97 (.leaf 999478 999759) (.leaf 999759 999931)) (.leaf 999931 1000000)))))))

def vKnots_2_t2 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 781421 781518) (.leaf 781518 781742)) (.node 2 (.leaf 781742 782075) (.leaf 782075 782546))) (.node 5 (.node 4 (.leaf 782546 783112) (.leaf 783112 783816)) (.leaf 783816 784612))) (.node 9 (.node 8 (.node 7 (.leaf 784612 785540) (.leaf 785540 786556)) (.leaf 786556 787711)) (.node 11 (.node 10 (.leaf 787711 788939) (.leaf 788939 790303)) (.leaf 790303 791732)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 791732 793301) (.leaf 793301 794922)) (.leaf 794922 796676)) (.node 17 (.node 16 (.leaf 796676 798479) (.leaf 798479 800419)) (.leaf 800419 802376))) (.node 21 (.node 20 (.node 19 (.leaf 802376 804475) (.leaf 804475 806597)) (.leaf 806597 808847)) (.node 23 (.node 22 (.leaf 808847 811126) (.leaf 811126 813530)) (.leaf 813530 815960))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 815960 818516) (.leaf 818516 821091)) (.node 27 (.leaf 821091 823799) (.leaf 823799 826519))) (.node 30 (.node 29 (.leaf 826519 829377) (.leaf 829377 832248)) (.leaf 832248 835233))) (.node 34 (.node 33 (.node 32 (.leaf 835233 838222) (.leaf 838222 841361)) (.leaf 841361 844485)) (.node 36 (.node 35 (.leaf 844485 847753) (.leaf 847753 850995)) (.leaf 850995 854365)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 854365 857701) (.leaf 857701 861166)) (.leaf 861166 864541)) (.node 42 (.node 41 (.leaf 864541 868020) (.leaf 868020 871453)) (.leaf 871453 874972))) (.node 46 (.node 45 (.node 44 (.leaf 874972 878424) (.leaf 878424 881971)) (.leaf 881971 885454)) (.node 48 (.node 47 (.leaf 885454 888985) (.leaf 888985 892420)) (.leaf 892420 895940)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 895940 899372) (.leaf 899372 902871)) (.node 52 (.leaf 902871 906278) (.leaf 906278 909725))) (.node 55 (.node 54 (.leaf 909725 913067) (.leaf 913067 916452)) (.leaf 916452 919729))) (.node 59 (.node 58 (.node 57 (.leaf 919729 923064) (.leaf 923064 926289)) (.leaf 926289 929527)) (.node 61 (.node 60 (.leaf 929527 932651) (.leaf 932651 935786)) (.leaf 935786 938822)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 938822 941890) (.leaf 941890 944791)) (.leaf 944791 947720)) (.node 67 (.node 66 (.leaf 947720 950527) (.leaf 950527 953357)) (.leaf 953357 956042))) (.node 71 (.node 70 (.node 69 (.leaf 956042 958695) (.leaf 958695 961248)) (.leaf 961248 963789)) (.node 73 (.node 72 (.leaf 963789 966228) (.leaf 966228 968592)) (.leaf 968592 970869))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 970869 973103) (.leaf 973103 975242)) (.node 77 (.leaf 975242 977295) (.leaf 977295 979256))) (.node 80 (.node 79 (.leaf 979256 981169) (.leaf 981169 982969)) (.leaf 982969 984678))) (.node 84 (.node 83 (.node 82 (.leaf 984678 986306) (.leaf 986306 987878)) (.leaf 987878 989316)) (.node 86 (.node 85 (.leaf 989316 990687) (.leaf 990687 991958)) (.leaf 991958 993158)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 993158 994220) (.leaf 994220 995251)) (.leaf 995251 996140)) (.node 92 (.node 91 (.leaf 996140 996953) (.leaf 996953 997662)) (.leaf 997662 998297))) (.node 96 (.node 95 (.node 94 (.leaf 998297 998817) (.leaf 998817 999241)) (.leaf 999241 999582)) (.node 98 (.node 97 (.leaf 999582 999808) (.leaf 999808 999944)) (.leaf 999944 1000000)))))))

private lemma vKnots_2_bounds :
    checkTree (fun s => Nat.ble 500 s || (
      Nat.ble 3589300 (pwlinTreeEval vKnots_2_t1 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_2_t1 5 s) 4999931 &&
      Nat.ble 3907105 (pwlinTreeEval vKnots_2_t2 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_2_t2 5 s) 4999944)) 9 0 = true := by
  decide

set_option maxHeartbeats 2000000 in
private lemma cert_2_rows :
    checkTree (fun s => Nat.ble 500 s || checkBothRow 7 6 6 5 4 3 2 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_2_t1 vKnots_2_t2 s) 9 0 = true := by
  decide

theorem markov_t1_2 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 2 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      ((4999931 : ℝ) / (3589300 : ℝ)) * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_2_bounds
  have hr := checkTree_sound _ 9 0 cert_2_rows
  refine markov_symm_cert (a₀ := 2) (J := 3) (by omega)
    (W_nat := wUpperCheb 7 6 6 5 4 3 2 2 1 10000 12000 tree1)
    (v_nat := fun s => pwlinTreeEval vKnots_2_t1 5 s)
    (lam_nat := 22420700000) (v_min_nat := 3589300) (v_max_nat := 4999931) (t := 1)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 2) (c1 := 7) (c2 := 6) (c3 := 6)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 2) (c8 := 2) (c9 := 1)
      (M := 10000) (sec_err := 12000) (p_num := 1) (p_den := 2) (tr := tree1)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree1_valid
      hc_eq_2 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 6 6 5 4 3 2 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_2_t1 vKnots_2_t2 s (by
      have h := hr s (Nat.zero_le s) (by omega)
      have hble500 : Nat.ble 500 s = false := by
        cases h5 : Nat.ble 500 s
        · rfl
        · have := Nat.ble_eq.mp h5; omega
      rwa [hble500, Bool.false_or] at h)).1

theorem markov_t2_2 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 2 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      ((4999944 : ℝ) / (3907105 : ℝ)) * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_2_bounds
  have hr := checkTree_sound _ 9 0 cert_2_rows
  refine markov_symm_cert (a₀ := 2) (J := 3) (by omega)
    (W_nat := wUpperCheb 7 6 6 5 4 3 2 2 1 10000 12000 tree2)
    (v_nat := fun s => pwlinTreeEval vKnots_2_t2 5 s)
    (lam_nat := 13686150000) (v_min_nat := 3907105) (v_max_nat := 4999944) (t := (235 : ℝ) / 154)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.2, h.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 2) (c1 := 7) (c2 := 6) (c3 := 6)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 2) (c8 := 2) (c9 := 1)
      (M := 10000) (sec_err := 12000) (p_num := 235) (p_den := 308) (tr := tree2)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree2_valid
      hc_eq_2 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((235 : ℕ) : ℝ) / ((308 : ℕ) : ℝ)) = (235 : ℝ) / 154 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 6 6 5 4 3 2 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_2_t1 vKnots_2_t2 s (by
      have h := hr s (Nat.zero_le s) (by omega)
      have hble500 : Nat.ble 500 s = false := by
        cases h5 : Nat.ble 500 s
        · rfl
        · have := Nat.ble_eq.mp h5; omega
      rwa [hble500, Bool.false_or] at h)).2

def vKnots_3_t1 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 729106 729209) (.leaf 729209 729447)) (.node 2 (.leaf 729447 729818) (.leaf 729818 730350))) (.node 5 (.node 4 (.leaf 730350 731020) (.leaf 731020 731856)) (.leaf 731856 732838))) (.node 9 (.node 8 (.node 7 (.leaf 732838 734001) (.leaf 734001 735323)) (.leaf 735323 736846)) (.node 11 (.node 10 (.leaf 736846 738511) (.leaf 738511 740401)) (.leaf 740401 742440)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 742440 744725) (.leaf 744725 747152)) (.leaf 747152 749792)) (.node 17 (.node 16 (.leaf 749792 752563) (.leaf 752563 755530)) (.leaf 755530 758593))) (.node 21 (.node 20 (.node 19 (.leaf 758593 761868) (.leaf 761868 765198)) (.leaf 765198 768705)) (.node 23 (.node 22 (.leaf 768705 772268) (.leaf 772268 775974)) (.leaf 775974 779713))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 779713 783587) (.leaf 783587 787473)) (.node 27 (.leaf 787473 791467) (.leaf 791467 795472))) (.node 30 (.node 29 (.leaf 795472 799553) (.leaf 799553 803615)) (.leaf 803615 807740))) (.node 34 (.node 33 (.node 32 (.leaf 807740 811846) (.leaf 811846 816009)) (.leaf 816009 820134)) (.node 36 (.node 35 (.leaf 820134 824322) (.leaf 824322 828456)) (.leaf 828456 832635)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 832635 836764) (.leaf 836764 840915)) (.leaf 840915 844984)) (.node 42 (.node 41 (.leaf 844984 849091) (.leaf 849091 853128)) (.leaf 853128 857192))) (.node 46 (.node 45 (.node 44 (.leaf 857192 861178) (.leaf 861178 865188)) (.leaf 865188 869081)) (.node 48 (.node 47 (.leaf 869081 873002) (.leaf 873002 876833)) (.leaf 876833 880672)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 880672 884430) (.leaf 884430 888185)) (.node 52 (.leaf 888185 891827) (.leaf 891827 895467))) (.node 55 (.node 54 (.leaf 895467 899020) (.leaf 899020 902545)) (.leaf 902545 905999))) (.node 59 (.node 58 (.node 57 (.leaf 905999 909419) (.leaf 909419 912744)) (.leaf 912744 916047)) (.node 61 (.node 60 (.leaf 916047 919253) (.leaf 919253 922450)) (.leaf 922450 925521)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 925521 928573) (.leaf 928573 931555)) (.leaf 931555 934615)) (.node 67 (.node 66 (.leaf 934615 937839) (.leaf 937839 941252)) (.leaf 941252 944668))) (.node 71 (.node 70 (.node 69 (.leaf 944668 948066) (.leaf 948066 951344)) (.leaf 951344 954553)) (.node 73 (.node 72 (.leaf 954553 957643) (.leaf 957643 960652)) (.leaf 960652 963544))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 963544 966337) (.leaf 966337 969028)) (.node 77 (.leaf 969028 971664) (.leaf 971664 974109))) (.node 80 (.node 79 (.leaf 974109 976509) (.leaf 976509 978767)) (.leaf 978767 980929))) (.node 84 (.node 83 (.node 82 (.leaf 980929 982948) (.leaf 982948 984908)) (.leaf 984908 986732)) (.node 86 (.node 85 (.leaf 986732 988435) (.leaf 988435 990021)) (.leaf 990021 991521)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 991521 992866) (.leaf 992866 994126)) (.leaf 994126 995248)) (.node 92 (.node 91 (.leaf 995248 996266) (.leaf 996266 997155)) (.leaf 997155 997942))) (.node 96 (.node 95 (.node 94 (.leaf 997942 998560) (.leaf 998560 999110)) (.leaf 999110 999492)) (.node 98 (.node 97 (.leaf 999492 999788) (.leaf 999788 999970)) (.leaf 999970 1000000)))))))

def vKnots_3_t2 : PwlinTree :=
  (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 777883 777965) (.leaf 777965 778162)) (.node 2 (.leaf 778162 778464) (.leaf 778464 778894))) (.node 5 (.node 4 (.leaf 778894 779426) (.leaf 779426 780089)) (.leaf 780089 780856))) (.node 9 (.node 8 (.node 7 (.leaf 780856 781760) (.leaf 781760 782771)) (.leaf 782771 783931)) (.node 11 (.node 10 (.leaf 783931 785185) (.leaf 785185 786597)) (.leaf 786597 788105)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 788105 789787) (.leaf 789787 791555)) (.leaf 791555 793480)) (.node 17 (.node 16 (.leaf 793480 795484) (.leaf 795484 797636)) (.leaf 797636 799842))) (.node 21 (.node 20 (.node 19 (.leaf 799842 802215) (.leaf 802215 804625)) (.leaf 804625 807184)) (.node 23 (.node 22 (.leaf 807184 809780) (.leaf 809780 812514)) (.leaf 812514 815272))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 815272 818165) (.leaf 818165 821070)) (.node 27 (.leaf 821070 824098) (.leaf 824098 827135))) (.node 30 (.node 29 (.leaf 827135 830280) (.leaf 830280 833404)) (.leaf 833404 836622))) (.node 34 (.node 33 (.node 32 (.leaf 836622 839829) (.leaf 839829 843132)) (.leaf 843132 846410)) (.node 36 (.node 35 (.leaf 846410 849786) (.leaf 849786 853125)) (.leaf 853125 856554)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 856554 859940) (.leaf 859940 863391)) (.leaf 863391 866773)) (.node 42 (.node 41 (.leaf 866773 870239) (.leaf 870239 873646)) (.leaf 873646 877127))) (.node 46 (.node 45 (.node 44 (.leaf 877127 880544) (.leaf 880544 884032)) (.leaf 884032 887407)) (.node 48 (.node 47 (.leaf 887407 890853) (.leaf 890853 894221)) (.leaf 894221 897647)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 897647 900995) (.leaf 900995 904393)) (.node 52 (.leaf 904393 907671) (.leaf 907671 910995))) (.node 55 (.node 54 (.leaf 910995 914233) (.leaf 914233 917503)) (.leaf 917503 920692))) (.node 59 (.node 58 (.node 57 (.leaf 920692 923891) (.leaf 923891 926987)) (.leaf 926987 930115)) (.node 61 (.node 60 (.leaf 930115 933140) (.leaf 933140 936197)) (.leaf 936197 939116)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 939116 942052) (.leaf 942052 944888)) (.leaf 944888 947761)) (.node 67 (.node 66 (.leaf 947761 950536) (.leaf 950536 953285)) (.leaf 953285 955951))) (.node 71 (.node 70 (.node 69 (.leaf 955951 958628) (.leaf 958628 961178)) (.leaf 961178 963700)) (.node 73 (.node 72 (.leaf 963700 966115) (.leaf 966115 968505)) (.leaf 968505 970776))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 970776 972997) (.leaf 972997 975119)) (.node 77 (.leaf 975119 977229) (.leaf 977229 979161))) (.node 80 (.node 79 (.leaf 979161 981088) (.leaf 981088 982889)) (.leaf 982889 984632))) (.node 84 (.node 83 (.node 82 (.leaf 984632 986241) (.leaf 986241 987826)) (.leaf 987826 989283)) (.node 86 (.node 85 (.leaf 989283 990660) (.leaf 990660 991934)) (.leaf 991934 993151)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 993151 994228) (.leaf 994228 995254)) (.leaf 995254 996156)) (.node 92 (.node 91 (.leaf 996156 996983) (.leaf 996983 997697)) (.leaf 997697 998340))) (.node 96 (.node 95 (.node 94 (.leaf 998340 998834) (.leaf 998834 999289)) (.leaf 999289 999593)) (.node 98 (.node 97 (.leaf 999593 999833) (.leaf 999833 999980)) (.leaf 999980 1000000)))))))

private lemma vKnots_3_bounds :
    checkTree (fun s => Nat.ble 500 s || (
      Nat.ble 3645530 (pwlinTreeEval vKnots_3_t1 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_3_t1 5 s) 4999970 &&
      Nat.ble 3889415 (pwlinTreeEval vKnots_3_t2 5 s) &&
      Nat.ble (pwlinTreeEval vKnots_3_t2 5 s) 4999980)) 9 0 = true := by
  decide

set_option maxHeartbeats 2000000 in
private lemma cert_3_rows_lo :
    checkTree (fun s => Nat.ble 500 s || checkBothRow 7 6 5 5 4 3 3 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_3_t1 vKnots_3_t2 s) 8 0 = true := by
  decide

set_option maxHeartbeats 2000000 in
private lemma cert_3_rows_hi :
    checkTree (fun s => Nat.ble 500 s || checkBothRow 7 6 5 5 4 3 3 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_3_t1 vKnots_3_t2 s) 8 256 = true := by
  decide

private lemma cert_3_rows_sound (s : ℕ) (hs : s < 500) :
    checkBothRow 7 6 5 5 4 3 3 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_3_t1 vKnots_3_t2 s = true := by
  have h : (Nat.ble 500 s || checkBothRow 7 6 5 5 4 3 3 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_3_t1 vKnots_3_t2 s) = true := by
    by_cases hlt : s < 256
    · exact checkTree_sound _ 8 0 cert_3_rows_lo s (Nat.zero_le s) (by omega)
    · exact checkTree_sound _ 8 256 cert_3_rows_hi s (by omega) (by omega)
  have hble500 : Nat.ble 500 s = false := by
    cases h5 : Nat.ble 500 s
    · rfl
    · have := Nat.ble_eq.mp h5; omega
  rwa [hble500, Bool.false_or] at h

theorem markov_t1_3 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 3 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      ((4999970 : ℝ) / (3645530 : ℝ)) * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_3_bounds
  refine markov_symm_cert (a₀ := 3) (J := 3) (by omega)
    (W_nat := wUpperCheb 7 6 5 5 4 3 3 2 1 10000 12000 tree1)
    (v_nat := fun s => pwlinTreeEval vKnots_3_t1 5 s)
    (lam_nat := 22420700000) (v_min_nat := 3645530) (v_max_nat := 4999970) (t := 1)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 3) (c1 := 7) (c2 := 6) (c3 := 5)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 3) (c8 := 2) (c9 := 1)
      (M := 10000) (sec_err := 12000) (p_num := 1) (p_den := 2) (tr := tree1)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree1_valid
      hc_eq_3 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 6 5 5 4 3 3 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_3_t1 vKnots_3_t2 s (cert_3_rows_sound s hs)).1

theorem markov_t2_3 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 3 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      ((4999980 : ℝ) / (3889415 : ℝ)) * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hb := checkTree_sound _ 9 0 vKnots_3_bounds
  refine markov_symm_cert (a₀ := 3) (J := 3) (by omega)
    (W_nat := wUpperCheb 7 6 5 5 4 3 3 2 1 10000 12000 tree2)
    (v_nat := fun s => pwlinTreeEval vKnots_3_t2 5 s)
    (lam_nat := 13686150000) (v_min_nat := 3889415) (v_max_nat := 4999980) (t := (235 : ℝ) / 154)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    have h := hb s (Nat.zero_le s) (by omega)
    have hble500 : Nat.ble 500 s = false := by
      cases h5 : Nat.ble 500 s
      · rfl
      · have := Nat.ble_eq.mp h5; omega
    rw [hble500, Bool.false_or] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.2, h.2⟩
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 3) (c1 := 7) (c2 := 6) (c3 := 5)
      (c4 := 5) (c5 := 4) (c6 := 3) (c7 := 3) (c8 := 2) (c9 := 1)
      (M := 10000) (sec_err := 12000) (p_num := 235) (p_den := 308) (tr := tree2)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree2_valid
      hc_eq_3 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((235 : ℕ) : ℝ) / ((308 : ℕ) : ℝ)) = (235 : ℝ) / 154 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 6 5 5 4 3 3 2 1 1000 100 10000 12000 5 22420700000 13686150000
      tree1 tree2 vKnots_3_t1 vKnots_3_t2 s (cert_3_rows_sound s hs)).2

end Certs0123

end Maynard2019PrimesMissingDecimalDigit
