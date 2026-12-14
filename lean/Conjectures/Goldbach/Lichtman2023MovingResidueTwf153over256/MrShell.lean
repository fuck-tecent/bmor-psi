import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrShellMask

/-! Summation of the shells down to a short initial interval.
The power in Y is chosen so that the shift and the level still fit
the local hypotheses whenever the upper end of a shell exceeds Y. -/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (save)
open scoped Classical

namespace MR
namespace Completion

private def δ (ε : ℝ) : ℝ := ε / 1000000
private def Y (ε x : ℝ) : ℝ := x ^ (1 - δ ε)

private structure Input (ε x Q : ℝ) (a : ℤ) (lam : ℕ → ℝ) : Prop where
  pos : 0 < ε
  small : ε < 1 / 10
  big : 3 ≤ x
  level : 1 ≤ Q
  total : Q ≤ x ^ ((153 : ℝ) / 256 - ε)
  ne : a ≠ 0
  size : (a.natAbs : ℝ) ≤ x ^ (1 + ε / 4)
  bound : Supported Q lam
  twf : TWF Q lam

variable {ε x Q : ℝ} {a : ℤ} {lam : ℕ → ℝ}

private lemma δ_le (he : ε < 1 / 10) : δ ε ≤ 0.0000001 := by
  unfold δ
  linarith

private lemma dy_range (h : Input ε x Q a lam) : Q ≤ Y ε x ∧ Y ε x ≤ x := by
  have hx : 1 ≤ x := by linarith [h.big]
  unfold Y
  constructor
  · exact h.total.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith [h.pos, δ_le h.small]))
  · exact (Real.rpow_le_rpow_of_exponent_le hx
      (show 1 - δ ε ≤ 1 by unfold δ; linarith [h.pos])).trans_eq (Real.rpow_one _)

private lemma scale {H : ℕ} (h : Input ε x Q a lam) (hy : Y ε x ≤ H)
    {b c : ℝ} (hc : 0 ≤ c) (hbc : b ≤ (1 - δ ε) * c) :
    x ^ b ≤ (H : ℝ) ^ c := by
  have hx : 1 ≤ x := by linarith [h.big]
  refine (Real.rpow_le_rpow_of_exponent_le hx hbc).trans ?_
  rw [Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hy hc

private lemma size_gate {H : ℕ} (hH : 8 ≤ H) (h : Input ε x Q a lam)
    (hy : Y ε x ≤ H) :
    (a.natAbs : ℝ) ≤ (H : ℝ) ^ (1 + 0.30 * ε) ∧ 2 * a.natAbs ≤ H ^ 2 := by
  have hb : 8 ≤ (H : ℝ) := by exact_mod_cast hH
  have hs : (a.natAbs : ℝ) ≤ (H : ℝ) ^ (1 + 0.30 * ε) :=
    h.size.trans (scale h hy (by linarith [h.pos]) (by
      unfold δ
      nlinarith [h.small, h.pos]))
  refine ⟨hs, ?_⟩
  have hi : (2 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hj : (a.natAbs : ℝ) ≤ (H : ℝ) ^ (1.5 : ℝ) :=
    hs.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [h.small]))
  have he := mul_le_mul hi hj (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 2 + 1.5 = 2 by norm_num,
    Real.rpow_two] at he
  exact_mod_cast he

private lemma local_level {H : ℕ} (h : Input ε x Q a lam) (hy : Y ε x ≤ H) :
    Q ≤ (H : ℝ) ^ theta ε ∧ Q ≤ (H : ℝ) ^ (0.598 : ℝ) ∧ Q ≤ H := by
  have hb : 1 ≤ (H : ℝ) := h.level.trans ((dy_range h).1.trans hy)
  have ht : 0.59766 - ε ≤ theta ε := le_max_right _ _
  have ht' : theta ε ≤ 0.598 := max_le (by norm_num) (by linarith [h.pos])
  have hc : 0 ≤ theta ε := by linarith [h.small]
  have ht0 : Q ≤ (H : ℝ) ^ theta ε := h.total.trans (scale h hy hc (by
    calc
      _ ≤ (1 - δ ε) * (0.59766 - ε) := by
        unfold δ
        nlinarith [h.pos, h.small, sq_nonneg ε]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by linarith [δ_le h.small])))
  exact ⟨ht0, ht0.trans (Real.rpow_le_rpow_of_exponent_le hb ht'), (dy_range h).1.trans hy⟩

private lemma site {H l u : ℕ} (h : Input ε x Q a lam) (hy : Y ε x ≤ H)
    (hH : 8 ≤ H) (hl : H / 4 ≤ l) (hu : u ≤ H / 2) (hlu : l < u) :
    ∃ J, Site ε H ⟨a, J, l, u, Q, lam⟩ := by
  obtain ⟨J, hj, hr, hh⟩ := representative H a
  obtain ⟨hs, hg⟩ := size_gate hH h hy
  obtain ⟨ht, hc, hb⟩ := local_level h hy
  exact ⟨J, h.pos, h.small, hH, hl, hu, hlu, h.ne, hs, hg, hj, hr, hh,
    h.level, ht, hc, hb, h.bound, h.twf⟩

private def Uniform (ε x : ℝ) (p : ℕ) : Prop :=
  ∀ k : ℕ, Y ε x ≤ ((2^k : ℕ) : ℝ) →
    8 ≤ (2^k : ℕ) ∧ ∀ z : Shell, Site ε (2^k) z →
      |amount z.D z.a z.lam z.lo z.hi| ≤ 3 * save (2^k) p

private lemma uniform_late (he : ε < 1/10) (h : ShellBound ε) (p : ℕ) :
    ∀ᶠ x : ℝ in atTop, Uniform ε x p := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (local_bound h p)
  have ht : Tendsto (Y ε) atTop atTop := tendsto_rpow_atTop (by linarith [δ_le he])
  filter_upwards [ht.eventually_ge_atTop 8, ht.eventually_ge_atTop ((2^K : ℕ) : ℝ)]
    with x hx hKx
  intro k hk
  have hm : K ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.cast_le.mp (hKx.trans hk))
  exact ⟨by exact_mod_cast hx.trans hk, hK k hm⟩

private lemma price {H : ℕ} (h : Input ε x Q a lam) (hy : Y ε x ≤ H)
    (hH : 8 ≤ H) (p : ℕ) :
    3 * save H p ≤ 3 * 2^p * H / Real.log x^p := by
  have hx : 1 < x := by linarith [h.big]
  have hs : 1 < (H : ℝ) := by exact_mod_cast (show 1 < H by omega)
  have hl := Real.log_pos hx
  have hh := Real.log_pos hs
  have he : Real.log x ≤ 2 * Real.log H := by
    have hm := Real.log_le_log (show 0 < Y ε x by unfold Y; positivity) hy
    rw [Y, Real.log_rpow (by positivity)] at hm
    nlinarith [δ_le h.small]
  unfold save
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 3 * H * (2 * Real.log H)^p := by gcongr
    _ = _ := by rw [mul_pow]; ring

private lemma one_step {p k N : ℕ} (h : Input ε x Q a lam) (hc : Uniform ε x p)
    (hy : Y ε x < N) (hl : 2^k < N) (hu : N ≤ 2^(k+1)) :
    |amount Q a lam (2^k) N| ≤ 12 * 2^p * 2^k / Real.log x^p := by
  let H := (2^(k+2) : ℕ)
  have he : H = 2^k * 4 := by unfold H; rw [pow_add]; rfl
  rw [pow_succ] at hu
  have hh : Y ε x ≤ (H : ℝ) := hy.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨hH, hb⟩ := hc (k+2) hh
  obtain ⟨J, hj⟩ := site h hh hH (by omega) (by omega) hl
  refine ((hb _ hj).trans (price h hh hH p)).trans_eq ?_
  rw [he, Nat.cast_mul, Nat.cast_pow]
  push_cast
  ring

private lemma steps {p : ℕ} (h : Input ε x Q a lam) (hc : Uniform ε x p) :
    ∀ k N : ℕ, N ≤ 2^k →
      |amount Q a lam 0 N| ≤ 2 * Y ε x * (1 + Real.log x)^3 +
        12 * 2^p * 2^k / Real.log x^p := by
  have hx : 1 ≤ x := by linarith [h.big]
  have hl := Real.log_nonneg hx
  obtain ⟨hQy, hyx⟩ := dy_range h
  have hi (k N : ℕ) (hy : (N : ℝ) ≤ Y ε x) :
      |amount Q a lam 0 N| ≤ 2 * Y ε x * (1 + Real.log x)^3 +
        12 * 2^p * 2^k / Real.log x^p :=
    (initial a hx hy hyx h.level hQy h.bound).trans (le_add_of_nonneg_right (by positivity))
  intro k
  induction k with
  | zero =>
    intro N hN
    apply hi
    exact (Nat.cast_le_one.mpr (by simpa using hN)).trans (h.level.trans hQy)
  | succ k ih =>
    intro N hN
    by_cases hn : N ≤ 2^k
    · apply (ih N hn).trans
      gcongr <;> norm_num
    by_cases hy : (N : ℝ) ≤ Y ε x
    · exact hi _ _ hy
    have hp := one_step h hc (lt_of_not_ge hy) (lt_of_not_ge hn) hN
    rw [← amount_add Q a lam (Nat.zero_le _) (le_of_not_ge hn)]
    refine (abs_add_le _ _).trans ((add_le_add (ih _ le_rfl) hp).trans_eq ?_)
    rw [pow_succ]
    ring

private lemma initial_late (hε : 0 < ε) (p : ℕ) :
    ∀ᶠ x : ℝ in atTop, 2 * Y ε x * (1 + Real.log x)^3 ≤ x / Real.log x^p := by
  have hd : 0 < δ ε := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    abl_eventually_logPower_mul_le_rpow (p+3) (by norm_num : (0:ℝ) < 16) hd] with x hx hl hb
  have hy : 0 ≤ Y ε x := by unfold Y; positivity
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * Y ε x * (2 * Real.log x)^3 * Real.log x^p := by gcongr; linarith
    _ = Y ε x * (16 * Real.log x^(p+3)) := by rw [pow_add]; ring
    _ ≤ Y ε x * x^(δ ε) := mul_le_mul_of_nonneg_left hb hy
    _ = x := by
      rw [Y, ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

private lemma full_late (hε : 0 < ε) (he : ε < 1/10) (h : ShellBound ε) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (Q : ℝ) (a : ℤ) (lam : ℕ → ℝ), Input ε x Q a lam →
      |amount Q a lam 0 ⌊x⌋₊| ≤ (1 + 24 * 2^⌈A⌉₊) * x / Real.log x^A := by
  let p := ⌈A⌉₊
  filter_upwards [uniform_late he h p, initial_late hε p,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hc hi hl
  intro Q a lam r
  have hx : 1 ≤ x := by linarith [r.big]
  let k := Nat.log 2 ⌊x⌋₊ + 1
  have hn : ⌊x⌋₊ ≠ 0 := Nat.one_le_iff_ne_zero.mp (Nat.le_floor (by simpa using hx))
  have hk : ⌊x⌋₊ ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) _).le
  have hxk : (2:ℝ)^k ≤ 2 * x := by
    have hu : ((2 : ℝ) ^ Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn
    rw [show k = Nat.log 2 ⌊x⌋₊ + 1 by rfl, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (hu.trans (Nat.floor_le (by positivity))) (by norm_num)
  have ha : Real.log x^A ≤ Real.log x^p :=
    (Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A)).trans_eq (Real.rpow_natCast _ _)
  calc
    _ ≤ _ := steps r hc k _ hk
    _ ≤ x / Real.log x^p + 12 * 2^p * (2*x) / Real.log x^p := by
      refine add_le_add hi ?_
      gcongr
    _ = (1 + 24 * 2^p) * x / Real.log x^p := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) ha

private lemma global_bound (hε : 0 < ε) (he : ε < 1/10) (h : ShellBound ε)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x Q : ℝ) (a : ℤ) (lam : ℕ → ℝ), Input ε x Q a lam →
      |amount Q a lam 0 ⌊x⌋₊| ≤ C * x / Real.log x^A := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (full_late hε he h A)
  let D : ℝ := 1 + 24 * 2^⌈A⌉₊
  let E := 2 * (1 + Real.log X)^3 * Real.log X^A
  refine ⟨max D E, lt_of_lt_of_le (by unfold D; positivity) (le_max_left _ _), ?_⟩
  intro x Q a lam r
  have hx : 1 < x := by linarith [r.big]
  have hl := Real.log_pos hx
  by_cases hxX : X ≤ x
  · refine (hX x hxX Q a lam r).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left D E) (by positivity)) (by positivity)
  have hlX := Real.log_le_log (by positivity : 0 < x) (le_of_not_ge hxX)
  have hXp := hl.trans_le hlX
  obtain ⟨hQy, hyx⟩ := dy_range r
  refine (initial a hx.le (Nat.floor_le (by positivity)) le_rfl r.level (hQy.trans hyx)
    r.bound).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (1 + Real.log x)^3 * Real.log x^A * x := by ring
    _ ≤ E * x := by unfold E; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Completion

open Completion

theorem target {ε : ℝ} (hε : 0 < ε) (he : ε < 1/10) (h : ShellBound ε) (A : ℝ) (hA : 0 < A) :
  (letI := Classical.propDecidable;
  ∃ C_mr : ℝ, 0 < C_mr ∧
    ∀ (x Q : ℝ) (a : ℤ) (lam : ℕ → ℝ),
      3 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((153 : ℝ) / 256) - ε)) →
      a ≠ 0 → (Int.natAbs a : ℝ) ≤ (x ^ (1 + ε / 4)) →
      (∀ q : ℕ, (q = 0 ∨ Q < (q : ℝ)) → lam q = 0) →
      (∀ (R S T : ℝ), 1 ≤ R → 1 ≤ S → 1 ≤ T → R * S * T = Q →
        ∃ (α β γ : ℕ → ℝ),
          (∀ n : ℕ, |α n| ≤ 1 ∧ ((n = 0 ∨ R < (n : ℝ)) → α n = 0)) ∧
          (∀ n : ℕ, |β n| ≤ 1 ∧ ((n = 0 ∨ S < (n : ℝ)) → β n = 0)) ∧
          (∀ n : ℕ, |γ n| ≤ 1 ∧ ((n = 0 ∨ T < (n : ℝ)) → γ n = 0)) ∧
          (∀ q : ℕ, 1 ≤ q →
            lam q = ∑ r ∈ q.divisors, ∑ s ∈ (q / r).divisors,
              α r * β s * γ (q / (r * s)))) →
      |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        lam q *
          ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
               ArithmeticFunction.vonMangoldt n))| ≤
        C_mr * x / ((Real.log x) ^ A)) := by
  obtain ⟨C, hc, hb⟩ := global_bound hε he h A hA
  refine ⟨C, hc, ?_⟩
  intro x Q a lam hx hQ hQx ha hax hz ht
  have hsup := supported hQ hz ht
  have hh := hb x Q a lam ⟨hε, he, hx, hQ, hQx, ha, hax, hsup, ht⟩
  have hi (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [amount, allMods, ABL.original_eq, hi] at hh
  convert hh using 1
  congr!

end MR
end
