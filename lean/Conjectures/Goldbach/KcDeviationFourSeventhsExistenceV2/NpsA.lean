import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.SqCount
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.VmPart2

/-!
Near-point two-sided bounds along the sparse family M - 2 r^d (frozen statement
KcDeviationNearPointBoundsShift).

Route.  For delta at most 21/40 the hypotheses on h are contradictory.  Otherwise every
admissible interval contains the integers of ((1-delta) h, delta h) and lies in [1, h], so it
suffices that for all but few primes r both initial-segment sums R^-(n, X), R^+(n, X) with
n = M - 2 r^d are within theta h of X S(n) for three values of X (CoreK).

CoreK is proved by a circle method on the thin set: P = prime sum of length X (sign s),
W = prime sum over the window [M - 2H, M + 2H], with major-arc models Pmod, Qmod at
Q0 = floor(M^(1/200)) and width tau0 = M^(1/200)/h.  D = P W - Pmod Qmod has
sup norm at most h^2 M^(-1/300) and L1 norm at most C h (log M)^2; the model coefficient is
X S(n) up to h M^(-1/1000).  Dualising against K = sum over bad r of e(-n_r alpha), a
pointwise Young inequality and the 2j-th moment bound for d-th powers give a power saving.
-/

-- @@ defs
namespace KcNPS

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

/-- Prime weight: log p on primes. -/
noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Twin-prime local factor. -/
noncomputable def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1

/-- Twin-prime constant. -/
noncomputable def C2 : ℝ := ∏' p : ℕ, twin p

/-- Goldbach singular series. -/
noncomputable def S (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

/-- Prefix sums: s = false gives sum of w t w (n - t), s = true gives sum of w t w (n + t). -/
noncomputable def Rs (s : Bool) (n X : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 X, w t * w (if s then n + t else n - t)

/-- The scale Y of the frozen statement. -/
noncomputable def Yof (d : ℕ) (h : ℝ) : ℝ := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ))

/-- Primes of the frozen statement in (Y, 2Y]. -/
noncomputable def prs (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (2 * Y))).filter
    (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r)

/-- Sign of the short variable. -/
noncomputable def sg (s : Bool) : ℝ := if s then -1 else 1

/-- Short prime sum, sign s: primeSum X (sg s * alpha). -/
noncomputable def Psum (s : Bool) (X : ℕ) (α : ℝ) : ℂ := primeSum X (sg s * α)

/-- Window exponential sum (no weights). -/
noncomputable def vW (A B : ℕ) (β : ℝ) : ℂ := ∑ m ∈ Finset.Icc A B, phase ((m : ℝ) * β)

/-- Window prime sum. -/
noncomputable def Wsum (A B : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc A B, (w m : ℂ) * phase ((m : ℝ) * α)

/-- Distance to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- alpha lies on a major arc of level Q and width tau. -/
def onArcs (Q : ℕ) (τ α : ℝ) : Prop :=
  ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    dZ (α - (a : ℝ) / q) ≤ τ

/-- Generic major-arc model: on the arc around a/q, unitMean q a * f (alpha - a/q). -/
noncomputable def arcSum (Q : ℕ) (τ α : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    if dZ (α - (a : ℝ) / q) ≤ τ then unitMean q a * f (α - (a : ℝ) / q) else 0

/-- Model of Psum. -/
noncomputable def Pmod (s : Bool) (X Q : ℕ) (τ α : ℝ) : ℂ := arcSum Q τ (sg s * α) (kernel X)

/-- Model of Wsum. -/
noncomputable def Qmod (A B Q : ℕ) (τ α : ℝ) : ℂ := arcSum Q τ α (vW A B)

/-- Singular integral over one arc. -/
noncomputable def Ikern (s : Bool) (X A B : ℕ) (τ : ℝ) (n : ℕ) : ℂ :=
  ∫ β in (-τ)..τ, kernel X (sg s * β) * vW A B β * phase (-((n : ℝ) * β))

/-- Truncated singular series (library coefficients mu^2 c_q(n) / phi(q)^2). -/
noncomputable def Tr (Q n : ℕ) : ℂ := ∑ q ∈ Finset.Icc 1 Q, coefficient q n

/-- Arc level. -/
noncomputable def Q0 (M : ℕ) : ℕ := ⌊(M : ℝ) ^ (1/200 : ℝ)⌋₊

/-- Arc width. -/
noncomputable def τ0 (M : ℕ) (h : ℝ) : ℝ := (M : ℝ) ^ (1/200 : ℝ) / h

/-- The difference function of the circle method. -/
noncomputable def Dfun (s : Bool) (X M : ℕ) (h α : ℝ) : ℂ :=
  Psum s X α * Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α -
    Pmod s X (Q0 M) (τ0 M h) α * Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α

/-- Dual polynomial of a set of primes r (targets M - 2 r^d). -/
noncomputable def Kfun (M d : ℕ) (B : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ B, phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))

/-- Core claim: few primes r with a deviating initial-segment sum. -/
def CoreK : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ϑ : ℝ, 0 < ϑ → ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ,
    ∀ (M : ℕ) (h : ℝ) (X : ℕ) (s : Bool), C ≤ (M : ℝ) → Even M →
      (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
      (((prs (Yof d h)).filter (fun r =>
          ϑ * h < |Rs s (M - 2 * r ^ d) X - (X : ℝ) * S (M - 2 * r ^ d)|)).card : ℝ) ≤
        Yof d h * (M : ℝ) ^ (-κ)

-- @@ coef
theorem coef_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem coef_phase_cont (r : ℝ) : Continuous (fun α : ℝ => phase (r * α)) := by
  unfold phase
  fun_prop

theorem coef_int (j : ℤ) :
    (∫ α in (0:ℝ)..1, phase ((j : ℝ) * α)) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj
    simp [phase]
  · have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    have hc : (2 * (Real.pi : ℂ) * j * Complex.I) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, hj', Complex.I_ne_zero]
    have e : ∀ α : ℝ, phase ((j : ℝ) * α) =
        Complex.exp ((2 * (Real.pi : ℂ) * j * Complex.I) * α) := by
      intro α
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * j * Complex.I * ((1:ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    rw [h1]
    simp

/-- Fourier coefficient of the product of the two prime sums. -/
theorem coef_R (s : Bool) (X A B n : ℕ) (h1 : A + X ≤ n) (h2 : n + X ≤ B) :
    (∫ α in (0:ℝ)..1, Psum s X α * Wsum A B α * phase (-((n : ℝ) * α))) =
      ((Rs s n X : ℝ) : ℂ) := by
  classical
  have key : ∀ α : ℝ, Psum s X α * Wsum A B α * phase (-((n : ℝ) * α)) =
      ∑ k ∈ Finset.range (X + 1), ∑ m ∈ Finset.Icc A B,
        ((w k * w m : ℝ) : ℂ) *
          phase ((((m : ℤ) + (if s then -(k : ℤ) else (k : ℤ)) - (n : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold Psum Wsum primeSum
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hx : ((((m : ℤ) + (if s then -(k : ℤ) else (k : ℤ)) - (n : ℤ) : ℤ) : ℝ) * α) =
        (k : ℝ) * (sg s * α) + ((m : ℝ) * α + (-((n : ℝ) * α))) := by
      cases s <;> simp [sg] <;> ring
    rw [hx, coef_phase_add, coef_phase_add]
    have hw : Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight k = w k := rfl
    rw [hw]
    push_cast
    ring
  simp_rw [key]
  rw [intervalIntegral.integral_finsetSum (fun k _ => ?_)]
  swap
  · refine (continuous_finsetSum _ (fun m _ => ?_)).intervalIntegrable _ _
    exact continuous_const.mul (coef_phase_cont _)
  have step : ∀ k ∈ Finset.range (X + 1),
      (∫ α in (0:ℝ)..1, ∑ m ∈ Finset.Icc A B, ((w k * w m : ℝ) : ℂ) *
          phase ((((m : ℤ) + (if s then -(k : ℤ) else (k : ℤ)) - (n : ℤ) : ℤ) : ℝ) * α)) =
        ((w k * w (if s then n + k else n - k) : ℝ) : ℂ) := by
    intro k hk
    have hkX : k ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_finsetSum (fun m _ => ?_)]
    swap
    · exact (continuous_const.mul (coef_phase_cont _)).intervalIntegrable _ _
    simp_rw [intervalIntegral.integral_const_mul, coef_int]
    have hmem : (if s then n + k else n - k) ∈ Finset.Icc A B := by
      rw [Finset.mem_Icc]
      cases s <;> simp <;> omega
    have hj : ∀ m : ℕ, (((m : ℤ) + (if s then -(k : ℤ) else (k : ℤ)) - (n : ℤ)) = 0 ↔
        m = (if s then n + k else n - k)) := by
      intro m
      cases s <;> simp <;> omega
    simp_rw [hj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.Icc A B) (if s then n + k else n - k)]
    simp only [hmem, ↓reduceIte]
  rw [Finset.sum_congr rfl step]
  unfold Rs
  push_cast
  symm
  apply Finset.sum_subset
  · intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  · intro t ht ht'
    have : t = 0 := by
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc] at ht'
      omega
    subst this
    simp [w]

-- @@ arcsplit
theorem arcsplit_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem arcsplit_phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem arcsplit_phase_add_int (x : ℝ) (k : ℤ) : phase (x + k) = phase x := by
  rw [arcsplit_phase_add, arcsplit_phase_int, mul_one]

theorem arcsplit_kernel_add_int (X : ℕ) (y : ℝ) (k : ℤ) : kernel X (y + k) = kernel X y := by
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (j : ℝ) * (y + k) = j * y + ((j * k : ℤ) : ℝ) by push_cast; ring,
    arcsplit_phase_add_int]

theorem arcsplit_vW_add_int (A B : ℕ) (y : ℝ) (k : ℤ) : vW A B (y + k) = vW A B y := by
  unfold vW
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (j : ℝ) * (y + k) = j * y + ((j * k : ℤ) : ℝ) by push_cast; ring,
    arcsplit_phase_add_int]

theorem arcsplit_sg_int (s : Bool) : sg s = ((if s then -1 else 1 : ℤ) : ℝ) := by
  cases s <;> simp [sg]

theorem arcsplit_dZ_le (x : ℝ) (z : ℤ) : dZ x ≤ |x - z| := round_le x z

theorem arcsplit_dZ_nonneg (x : ℝ) : 0 ≤ dZ x := abs_nonneg _

theorem arcsplit_dZ_add_int (x : ℝ) (k : ℤ) : dZ (x + k) = dZ x := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

theorem arcsplit_dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  apply le_antisymm
  · refine (arcsplit_dZ_le (-x) (-round x)).trans_eq ?_
    unfold dZ
    push_cast
    rw [← abs_neg]
    congr 1
    ring
  · refine (arcsplit_dZ_le x (-round (-x))).trans_eq ?_
    unfold dZ
    push_cast
    rw [← abs_neg]
    congr 1
    ring

theorem arcsplit_dZ_add_le (x y : ℝ) : dZ (x + y) ≤ dZ x + dZ y := by
  refine (arcsplit_dZ_le (x + y) (round x + round y)).trans ?_
  unfold dZ
  push_cast
  rw [show x + y - ((round x : ℝ) + (round y : ℝ)) = (x - round x) + (y - round y) by ring]
  exact abs_add_le _ _

theorem arcsplit_dZ_sub_le (x y : ℝ) : dZ (x - y) ≤ dZ x + dZ y := by
  rw [sub_eq_add_neg, ← arcsplit_dZ_neg y]
  exact arcsplit_dZ_add_le _ _

theorem arcsplit_dZ_sg (s : Bool) (x : ℝ) : dZ (sg s * x) = dZ x := by
  cases s
  · simp [sg]
  · simp [sg, arcsplit_dZ_neg]

theorem arcsplit_dZ_small {x τ : ℝ} (hτ : τ < 1/2) (hx : |x| ≤ 1/2) (h : dZ x ≤ τ) :
    |x| ≤ τ := by
  unfold dZ at h
  by_cases hr : round x = 0
  · rw [hr] at h
    simpa using h
  · exfalso
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs hr
      exact_mod_cast this
    have h2 : |(round x : ℝ)| ≤ |x - round x| + |x| := by
      calc |(round x : ℝ)| = |x - (x - round x)| := by ring_nf
        _ ≤ |x| + |x - round x| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith

theorem arcsplit_dZ_meas : Measurable dZ := by
  have hr : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((⌊x + 1/2⌋ : ℤ) : ℝ) := by
    funext x
    rw [round_eq]
  have hm : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    rw [hr]
    exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add_const _))
  exact continuous_abs.measurable.comp (measurable_id.sub hm)

theorem arcsplit_unique {Q q q' a a' : ℕ} {τ x : ℝ} (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hq : q ∈ Finset.Icc 1 Q) (hq' : q' ∈ Finset.Icc 1 Q)
    (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (ha' : a' ∈ (Finset.range q').filter (fun a => a.Coprime q'))
    (h1 : dZ (x - (a : ℝ) / q) ≤ τ) (h2 : dZ (x - (a' : ℝ) / q') ≤ τ) : q = q' ∧ a = a' := by
  rw [Finset.mem_Icc] at hq hq'
  rw [Finset.mem_filter, Finset.mem_range] at ha ha'
  have h3 : dZ ((a' : ℝ) / q' - a / q) ≤ 2 * τ := by
    have := arcsplit_dZ_sub_le (x - (a : ℝ) / q) (x - (a' : ℝ) / q')
    rw [show x - (a : ℝ) / q - (x - (a' : ℝ) / q') = (a' : ℝ) / q' - a / q by ring] at this
    linarith
  have hτ0 : 0 ≤ τ := by linarith [arcsplit_dZ_nonneg ((a' : ℝ) / q' - a / q)]
  set k : ℤ := round ((a' : ℝ) / q' - a / q)
  have hk : |(a' : ℝ) / q' - a / q - k| ≤ 2 * τ := h3
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  have hqQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : q * q' ≤ Q * Q := Nat.mul_le_mul hq.2 hq'.2
    rw [sq]; exact_mod_cast this
  have hN : |((a' * q - a * q' - k * q * q' : ℤ) : ℝ)| < 1 := by
    have he : ((a' * q - a * q' - k * q * q' : ℤ) : ℝ) =
        ((a' : ℝ) / q' - a / q - k) * (q * q') := by
      push_cast
      field_simp
    rw [he, abs_mul, abs_of_pos (mul_pos hq0 hq0')]
    calc |(a' : ℝ) / q' - a / q - k| * (q * q') ≤ 2 * τ * (q * q') :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ 2 * τ * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hqQ (by linarith)
      _ < 1 := hsep
  have hN0 : (a' * q - a * q' - k * q * q' : ℤ) = 0 := by
    have : |(a' * q - a * q' - k * q * q' : ℤ)| < 1 := by exact_mod_cast hN
    rw [abs_lt] at this
    omega
  have hd1 : q' ∣ a' * q := by
    have : (q' : ℤ) ∣ ((a' * q : ℕ) : ℤ) := ⟨a + k * q, by push_cast; linear_combination hN0⟩
    exact_mod_cast this
  have hd2 : q ∣ a * q' := by
    have : (q : ℤ) ∣ ((a * q' : ℕ) : ℤ) := ⟨a' - k * q', by push_cast; linear_combination -hN0⟩
    exact_mod_cast this
  have hqq1 : q' ∣ q := (Nat.Coprime.dvd_of_dvd_mul_left ha'.2.symm hd1)
  have hqq2 : q ∣ q' := (Nat.Coprime.dvd_of_dvd_mul_left ha.2.symm hd2)
  have hqq : q = q' := Nat.dvd_antisymm hqq2 hqq1
  subst hqq
  refine ⟨rfl, ?_⟩
  have hqz : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlin : (a' : ℤ) = a + k * q := by
    have : ((a' : ℤ) - (a + k * q)) * q = 0 := by linear_combination hN0
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · omega
  have ha1 : (a : ℤ) < q := by exact_mod_cast ha.1
  have ha2 : (a' : ℤ) < q := by exact_mod_cast ha'.1
  have hk1 : k < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk2 : -1 < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have : k = 0 := by omega
  rw [this] at hlin
  exact_mod_cast (by simpa using hlin.symm : (a : ℤ) = a')

/-- Pmod label paired with a Qmod label (q, a). -/
def arcsplit_star (s : Bool) (q a : ℕ) : ℕ := if s then (q - a) % q else a

theorem arcsplit_star_spec (s : Bool) {q a : ℕ}
    (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
    arcsplit_star s q a ∈ (Finset.range q).filter (fun a => a.Coprime q) ∧
      ∃ j : ℤ, ((arcsplit_star s q a : ℕ) : ℝ) / q = sg s * ((a : ℝ) / q) + j := by
  cases s
  · exact ⟨ha, 0, by simp [arcsplit_star, sg]⟩
  · rw [Finset.mem_filter, Finset.mem_range] at ha
    by_cases h0 : a = 0
    · subst h0
      refine ⟨?_, 0, ?_⟩
      · simp only [arcsplit_star, if_true, Nat.sub_zero, Nat.mod_self]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha.1, ha.2⟩
      · simp [arcsplit_star]
    · have hlt : q - a < q := by omega
      have hst : arcsplit_star true q a = q - a := by
        simp only [arcsplit_star, if_true]
        exact Nat.mod_eq_of_lt hlt
      rw [hst]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
        (Nat.coprime_self_sub_left ha.1.le).mpr ha.2⟩, 1, ?_⟩
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      rw [Nat.cast_sub ha.1.le]
      simp only [sg, if_true]
      field_simp
      push_cast
      ring

theorem arcsplit_pin (s : Bool) (X Q q a : ℕ) (τ α : ℝ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (hα : dZ (α - (a : ℝ) / q) ≤ τ) :
    Pmod s X Q τ α = unitMean q a * kernel X (sg s * (α - (a : ℝ) / q)) := by
  obtain ⟨hst, j, hj⟩ := arcsplit_star_spec s ha
  have hσ : sg s * α - ((arcsplit_star s q a : ℕ) : ℝ) / q =
      sg s * (α - (a : ℝ) / q) + ((-j : ℤ) : ℝ) := by
    rw [hj]; push_cast; ring
  have hd : dZ (sg s * α - ((arcsplit_star s q a : ℕ) : ℝ) / q) ≤ τ := by
    rw [hσ, arcsplit_dZ_add_int, arcsplit_dZ_sg]
    exact hα
  unfold Pmod arcSum
  rw [Finset.sum_eq_single_of_mem q hq ?_]
  · rw [Finset.sum_eq_single_of_mem (arcsplit_star s q a) hst ?_]
    · rw [if_pos hd, hσ, arcsplit_kernel_add_int,
        Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.unitMean_eq_ram
          (Finset.mem_filter.mp hst).2,
        Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.unitMean_eq_ram
          (Finset.mem_filter.mp ha).2]
    · intro a' ha' hne
      rw [if_neg]
      intro hc
      exact hne (arcsplit_unique hsep hq hq hst ha' hd hc).2.symm
  · intro q' hq' hne
    apply Finset.sum_eq_zero
    intro a' ha'
    rw [if_neg]
    intro hc
    exact hne (arcsplit_unique hsep hq hq' hst ha' hd hc).1.symm

/-- The single-arc integrand. -/
noncomputable def arcsplit_psi (s : Bool) (X A B n : ℕ) (τ : ℝ) (β : ℝ) : ℂ :=
  if dZ β ≤ τ then kernel X (sg s * β) * vW A B β * phase (-((n : ℝ) * β)) else 0

theorem arcsplit_psi_periodic (s : Bool) (X A B n : ℕ) (τ : ℝ) :
    Function.Periodic (arcsplit_psi s X A B n τ) 1 := by
  intro β
  unfold arcsplit_psi
  have e1 : dZ (β + 1) = dZ β := by
    have := arcsplit_dZ_add_int β 1
    simpa using this
  have e2 : kernel X (sg s * (β + 1)) = kernel X (sg s * β) := by
    rw [show sg s * (β + 1) = sg s * β + ((if s then -1 else 1 : ℤ) : ℝ) by
      rw [← arcsplit_sg_int]; ring, arcsplit_kernel_add_int]
  have e3 : vW A B (β + 1) = vW A B β := by
    have := arcsplit_vW_add_int A B β 1
    simpa using this
  have e4 : phase (-((n : ℝ) * (β + 1))) = phase (-((n : ℝ) * β)) := by
    rw [show -((n : ℝ) * (β + 1)) = -((n : ℝ) * β) + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
      arcsplit_phase_add_int]
  rw [e1, e2, e3, e4]

theorem arcsplit_psi_cont (s : Bool) (X A B n : ℕ) :
    Continuous (fun β : ℝ => kernel X (sg s * β) * vW A B β * phase (-((n : ℝ) * β))) := by
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel vW
    Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
  fun_prop

theorem arcsplit_psi_ii (s : Bool) (X A B n : ℕ) (τ : ℝ) (a b : ℝ) :
    IntervalIntegrable (arcsplit_psi s X A B n τ) MeasureTheory.volume a b := by
  have heq : arcsplit_psi s X A B n τ = Set.indicator {β : ℝ | dZ β ≤ τ}
      (fun β : ℝ => kernel X (sg s * β) * vW A B β * phase (-((n : ℝ) * β))) := by
    funext β
    unfold arcsplit_psi
    by_cases h : dZ β ≤ τ
    · rw [if_pos h, Set.indicator_of_mem (show β ∈ {β : ℝ | dZ β ≤ τ} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show β ∉ {β : ℝ | dZ β ≤ τ} from h)]
  have hm : MeasurableSet {β : ℝ | dZ β ≤ τ} := measurableSet_le arcsplit_dZ_meas measurable_const
  have hc := (arcsplit_psi_cont s X A B n).intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [heq]
  exact ⟨hc.1.indicator hm, hc.2.indicator hm⟩

theorem arcsplit_window (s : Bool) (X A B n : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ2 : τ < 1/2) :
    (∫ β in (-(1/2 : ℝ))..(1/2), arcsplit_psi s X A B n τ β) = Ikern s X A B τ n := by
  have hii := arcsplit_psi_ii s X A B n τ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-(1/2)) (-τ)) (hii (-τ) (1/2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (-τ) τ) (hii τ (1/2))]
  have hzero : ∀ x : ℝ, x ∈ Set.Ioc τ (1/2) → arcsplit_psi s X A B n τ x = 0 ∧
      arcsplit_psi s X A B n τ (-x) = 0 := by
    intro x hx
    have hx1 : |x| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hnot : ¬ dZ x ≤ τ := by
      intro h
      have := arcsplit_dZ_small hτ2 hx1 h
      rw [abs_of_pos (by linarith [hx.1])] at this
      linarith [hx.1]
    refine ⟨?_, ?_⟩
    · unfold arcsplit_psi; rw [if_neg hnot]
    · unfold arcsplit_psi; rw [arcsplit_dZ_neg, if_neg hnot]
  have hR : (∫ β in τ..(1/2), arcsplit_psi s X A B n τ β) = 0 := by
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    exact (hzero x hx).1
  have hL : (∫ β in (-(1/2 : ℝ))..(-τ), arcsplit_psi s X A B n τ β) = 0 := by
    rw [← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    exact (hzero x hx).2
  have hM : (∫ β in (-τ)..τ, arcsplit_psi s X A B n τ β) = Ikern s X A B τ n := by
    unfold Ikern
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : dZ x ≤ τ := by
      refine (arcsplit_dZ_le x 0).trans ?_
      simpa using abs_le.mpr ⟨hx.1, hx.2⟩
    unfold arcsplit_psi
    rw [if_pos this]
  rw [hR, hL, hM]
  ring

theorem arcsplit_shift (s : Bool) (X A B n : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ2 : τ < 1/2) (c : ℝ) :
    (∫ α in (0:ℝ)..1, arcsplit_psi s X A B n τ (α - c)) = Ikern s X A B τ n := by
  rw [intervalIntegral.integral_comp_sub_right, show (1 : ℝ) - c = (0 - c) + 1 by ring,
    (arcsplit_psi_periodic s X A B n τ).intervalIntegral_add_eq (0 - c) (-(1/2)),
    show -(1/2 : ℝ) + 1 = 1/2 by norm_num]
  exact arcsplit_window s X A B n τ hτ hτ2

/-- Fourier coefficient of the product of the two models: the arcs are disjoint. -/
theorem coef_model (s : Bool) (X A B Q n : ℕ) (τ : ℝ) (hQ : 1 ≤ Q) (hτ : 0 < τ)
    (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) :
    (∫ α in (0:ℝ)..1, Pmod s X Q τ α * Qmod A B Q τ α * phase (-((n : ℝ) * α))) =
      Tr Q n * Ikern s X A B τ n := by
  have hτ2 : τ < 1/2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      nlinarith
    nlinarith
  have hpt : ∀ α : ℝ, Pmod s X Q τ α * Qmod A B Q τ α * phase (-((n : ℝ) * α)) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (unitMean q a ^ 2 * phase (-(n : ℝ) * ((a : ℝ) / q))) *
          arcsplit_psi s X A B n τ (α - (a : ℝ) / q) := by
    intro α
    unfold Qmod arcSum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    unfold arcsplit_psi
    by_cases h : dZ (α - (a : ℝ) / q) ≤ τ
    · rw [if_pos h, if_pos h, arcsplit_pin s X Q q a τ α hsep hq ha h]
      have hph : phase (-((n : ℝ) * α)) =
          phase (-(n : ℝ) * ((a : ℝ) / q)) * phase (-((n : ℝ) * (α - (a : ℝ) / q))) := by
        rw [← arcsplit_phase_add]
        congr 1
        ring
      rw [hph]
      ring
    · rw [if_neg h, if_neg h]
      simp
  have hii : ∀ c : ℝ, IntervalIntegrable (fun α => arcsplit_psi s X A B n τ (α - c))
      MeasureTheory.volume 0 1 := by
    intro c
    have := (arcsplit_psi_ii s X A B n τ (0 - c) (1 - c)).comp_sub_right c
    simpa using this
  rw [intervalIntegral.integral_congr (fun α _ => hpt α)]
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    have h := IntervalIntegrable.sum ((Finset.range q).filter (fun a => a.Coprime q))
      (fun a _ => (hii ((a : ℝ) / q)).const_mul
        (unitMean q a ^ 2 * phase (-(n : ℝ) * ((a : ℝ) / q))))
    rw [Finset.sum_fn] at h
    exact h)]
  unfold Tr
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun a _ => (hii _).const_mul _)]
  rw [← Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.sum_centers_eq_coefficient q n,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_const_mul, arcsplit_shift s X A B n τ hτ hτ2]

-- @@ kern
theorem kern_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem kern_phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem kern_harmonic (k : ℤ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), phase ((k:ℝ)*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    norm_num [phase]
  rw [ite_eq_right hk]
  let c : ℂ := k * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero hk' (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hv (t : ℝ) : phase ((k:ℝ)*t) = Complex.exp (c*t) := by
    unfold phase c
    push_cast
    congr 1
    ring
  simp_rw [hv]
  rw [integral_exp_mul_complex hc]
  have he : Complex.exp (c*((1/2:ℝ):ℂ)) = Complex.exp (c*((-(1/2:ℝ)):ℂ)) := by
    calc
      _ = Complex.exp (c*((-(1/2:ℝ)):ℂ)+c) := by congr 1; push_cast; ring
      _ = _ := by rw [Complex.exp_add, show Complex.exp c = 1 from
        Complex.exp_int_mul_two_pi_mul_I k, mul_one]
  rw [he, Complex.ofReal_neg, sub_self, zero_div]

theorem kern_vW_eq (A B : ℕ) (hAB : A ≤ B) (β : ℝ) :
    vW A B β = phase ((A : ℝ) * β) * kernel (B - A) β := by
  unfold vW kernel
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
    show B + 1 - A = B - A + 1 by omega]
  apply Finset.sum_congr rfl
  intro k _
  rw [← kern_phase_add]
  congr 1
  push_cast
  ring

theorem kern_pointwise (s : Bool) (X A B n : ℕ) (hAB : A ≤ B) (t : ℝ) (ht : |t| ≤ 1/2)
    (h0 : t ≠ 0) :
    ‖kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t))‖ ≤ (1/4) * t ^ (-2:ℤ) := by
  have hst : |sg s * t| = |t| := by
    unfold sg; split_ifs <;> simp
  have h1 := GoldbachSharpMajorModel.kernel_decay X (sg s * t) (by rw [hst]; exact ht)
    (by rw [← abs_ne_zero, hst]; exact abs_ne_zero.mpr h0)
  rw [hst] at h1
  have h2 := GoldbachSharpMajorModel.kernel_decay (B - A) t ht h0
  rw [norm_mul, norm_mul, kern_phase_norm, mul_one, kern_vW_eq A B hAB, norm_mul,
    kern_phase_norm, one_mul]
  have hp : 0 < |t| := abs_pos.mpr h0
  calc _ ≤ 1/(2*|t|) * (1/(2*|t|)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [zpow_neg, zpow_two]
      field_simp
      rw [← sq_abs t]
      ring

theorem kern_tail (s : Bool) (X A B n : ℕ) (hAB : A ≤ B) {a b : ℝ} (hab : a ≤ b)
    (hsmall : ∀ t ∈ Set.Icc a b, |t| ≤ 1/2) (hzero : (0:ℝ) ∉ Set.Icc a b) :
    ‖∫ t in a..b, kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t))‖ ≤
      (1/4) * (a⁻¹ - b⁻¹) := by
  have hc : Continuous (fun t : ℝ => kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t))) := by
    unfold kernel vW phase; fun_prop
  have hz : (0:ℝ) ∉ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  calc
    _ ≤ ∫ t in a..b, ‖kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, (1/4) * t^(-2:ℤ) := intervalIntegral.integral_mono_on hab
      (hc.norm.intervalIntegrable _ _)
      ((intervalIntegral.intervalIntegrable_zpow (.inr hz)).const_mul _)
      (fun t ht => kern_pointwise s X A B n hAB t (hsmall t ht) (fun he => hzero (he ▸ ht)))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
      norm_num
      ring

theorem kern_full (s : Bool) (X A B n : ℕ) (h1 : A + X ≤ n) (h2 : n + X ≤ B) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t))) =
      (X : ℂ) + 1 := by
  let e : ℤ := if s then -1 else 1
  have he : (e : ℝ) = sg s := by unfold e sg; split_ifs <;> simp
  have hex (t : ℝ) : kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t)) =
      ∑ k ∈ Finset.range (X + 1), ∑ m ∈ Finset.Icc A B,
        phase (((e * k + m - n : ℤ) : ℝ) * t) := by
    unfold kernel vW
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← kern_phase_add, ← kern_phase_add, ← he]
    congr 1
    push_cast
    ring
  simp_rw [hex]
  have hint (k m : ℕ) : IntervalIntegrable (fun t : ℝ => phase (((e * k + m - n : ℤ) : ℝ) * t))
      MeasureTheory.volume (-(1/2:ℝ)) (1/2:ℝ) := by
    apply Continuous.intervalIntegrable; unfold phase; fun_prop
  have houter (k : ℕ) : IntervalIntegrable (fun t : ℝ => ∑ m ∈ Finset.Icc A B,
      phase (((e * k + m - n : ℤ) : ℝ) * t)) MeasureTheory.volume (-(1/2:ℝ)) (1/2:ℝ) := by
    apply Continuous.intervalIntegrable; unfold phase; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ => houter k)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => hint _ m), kern_harmonic]
  have inner (k : ℕ) (hk : k ∈ Finset.range (X + 1)) :
      (∑ m ∈ Finset.Icc A B, if e * k + m - n = 0 then (1:ℂ) else 0) = 1 := by
    rw [Finset.mem_range] at hk
    let m0 : ℕ := if s then n + k else n - k
    rw [Finset.sum_eq_single_of_mem m0]
    · unfold e m0; cases s <;> simp <;> omega
    · rw [Finset.mem_Icc]; unfold m0; cases s <;> (simp; omega)
    · intro m _ hm
      unfold e m0 at *; cases s <;> simp at * <;> omega
  rw [Finset.sum_congr rfl inner]
  simp

/-- The singular integral counts X + 1 pairs, up to the tail beyond tau. -/
theorem Ikern_close (s : Bool) (X A B n : ℕ) (τ : ℝ) (h1 : A + X ≤ n) (h2 : n + X ≤ B)
    (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) :
    ‖Ikern s X A B τ n - ((X : ℂ) + 1)‖ ≤ 1 / τ := by
  have hAB : A ≤ B := by omega
  let f := fun t : ℝ => kernel X (sg s * t) * vW A B t * phase (-((n : ℝ) * t))
  have hc : Continuous f := by unfold f kernel vW phase; fun_prop
  have low : -(1/2:ℝ) ≤ -τ := by linarith
  have ht1 := kern_tail s X A B n hAB low
    (fun t ht => abs_le.mpr ⟨ht.1, by linarith only [ht.2, hτ]⟩)
    (show (0:ℝ) ∉ Set.Icc (-(1/2:ℝ)) (-τ) from fun h => (by linarith only [h.2, hτ]))
  have ht2 := kern_tail s X A B n hAB hτ2
    (fun t ht => abs_le.mpr ⟨by linarith only [ht.1, hτ], ht.2⟩)
    (show (0:ℝ) ∉ Set.Icc τ (1/2) from fun h => (by linarith only [h.1, hτ]))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-(1/2:ℝ)) (-τ))
    (hc.intervalIntegrable (-τ) τ)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-(1/2:ℝ)) τ)
    (hc.intervalIntegrable τ (1/2))
  have hfull : (∫ t in -(1/2:ℝ)..(1/2:ℝ), f t) = (X : ℂ) + 1 := kern_full s X A B n h1 h2
  have hs : Ikern s X A B τ n - ((X : ℂ) + 1) =
      -((∫ t in -(1/2:ℝ)..(-τ), f t) + (∫ t in τ..(1/2:ℝ), f t)) := by
    change (∫ t in -τ..τ, f t) - _ = _
    linear_combination hs1 + hs2 + hfull
  rw [hs, norm_neg]
  apply (norm_add_le _ _).trans
  have h := add_le_add ht1 ht2
  have hi : (1:ℝ) / τ = τ⁻¹ := one_div τ
  have hp : 0 < τ⁻¹ := inv_pos.mpr hτ
  simp only [inv_neg] at h
  norm_num at h
  rw [hi]
  linarith only [h, hp]

-- @@ singbasic
theorem singbasic_C2_eq : C2 = KcSq.kC2 := rfl

theorem singbasic_C2_le_one : C2 ≤ 1 := by
  rw [singbasic_C2_eq]
  refine le_trans (KcSq.kC2_le_kC2P 0) (le_of_eq ?_)
  simp [KcSq.kC2P, KcSq.kTwin]

theorem singbasic_fac_ge (p : ℕ) (hp : 2 < p) : (1 : ℝ) ≤ ((p : ℝ)-1)/((p : ℝ)-2) := by
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem singbasic_fac_le (p : ℕ) (hp : 2 < p) : ((p : ℝ)-1)/((p : ℝ)-2) ≤ 2 := by
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem C2_pos : 0 < C2 := by
  rw [singbasic_C2_eq]
  have h := KcSq.kC2P_mul_le_kC2 3 (by norm_num)
  have h0 := KcSq.kC2P_pos 3
  have h1 : (0 : ℝ) < 1 - 2 / ((3 : ℕ) : ℝ) := by norm_num
  exact lt_of_lt_of_le (mul_pos h0 h1) h

theorem S_ge (n : ℕ) : 2 * C2 ≤ S n := by
  unfold S
  have hc : 0 ≤ 2 * C2 := by linarith [C2_pos]
  have hp : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    exact singbasic_fac_ge p (Finset.mem_filter.mp hp).2
  nlinarith

theorem singbasic_prod_le_card (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) ≤
      (n.divisors.card : ℝ) := by
  have e1 : ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((n.factorization p + 1 : ℕ) : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have := singbasic_fac_ge p (Finset.mem_filter.mp hp).2
      linarith
    · intro p hp
      have hpf := (Finset.mem_filter.mp hp).1
      have hpos : 1 ≤ n.factorization p :=
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpf) hn
          (Nat.dvd_of_mem_primeFactors hpf))
      have h2 : (2 : ℝ) ≤ ((n.factorization p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ n.factorization p + 1)
      exact le_trans (singbasic_fac_le p (Finset.mem_filter.mp hp).2) h2
  refine le_trans e1 ?_
  rw [← Nat.cast_prod, Nat.card_divisors hn]
  exact_mod_cast Nat.le_of_dvd
    (Finset.prod_pos (fun p _ => Nat.succ_pos _))
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))

theorem S_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → S n ≤ C * (n : ℝ) ^ (1/1000 : ℝ) := by
  obtain ⟨A, hA, hdiv⟩ := DigitGoldbachGridDivisorBound.divisor_bound (1/1000) (by norm_num)
  refine ⟨2 * A, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hc0 : 0 ≤ C2 := C2_pos.le
  have hc1 := singbasic_C2_le_one
  have hP := singbasic_prod_le_card n hn0
  have hd := hdiv n
  have hP0 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.prod_nonneg
    intro p hp
    have := singbasic_fac_ge p (Finset.mem_filter.mp hp).2
    linarith
  unfold S
  calc 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
      ≤ 2 * 1 * (n.divisors.card : ℝ) := by
        apply mul_le_mul (by linarith) hP hP0 (by norm_num)
    _ ≤ 2 * A * (n : ℝ) ^ (1/1000 : ℝ) := by linarith

-- @@ singtrunc
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem singtrunc_coef_nsf {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem singtrunc_coef_prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((GoldbachDensity.localProduct n s : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one, GoldbachDensity.localProduct]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    have hloc : localCoefficient p n = GoldbachDensity.localTerm n p := by
      unfold localCoefficient GoldbachDensity.localTerm
      split_ifs <;> ring
    rw [Finset.prod_insert hp, coefficient_mul hprime.pos
      (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', GoldbachDensity.localProduct, GoldbachDensity.localProduct,
      Finset.prod_insert hp, hloc, Complex.ofReal_mul]

theorem singtrunc_Tr_eq (Q n : ℕ) :
    KcNPS.Tr Q n = ((GoldbachDensity.truncatedSingular n Q : ℝ) : ℂ) := by
  classical
  unfold KcNPS.Tr GoldbachDensity.truncatedSingular
  push_cast
  have hprime {t : Finset ℕ} (ht : t ∈ (GoldbachDensity.primesThrough Q).powerset) :
      ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos, ?_⟩
    by_contra hc
    exact hnz (by rw [if_neg (show ¬ GoldbachDensity.modulusOf t ≤ Q from hc), Complex.ofReal_zero])
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := Finset.mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (singtrunc_coef_nsf n hq'.1 hh)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ (GoldbachDensity.primesThrough Q).powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hc := singtrunc_coef_prod n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    refine ⟨q.primeFactors, hsub, ?_, hprod⟩
    have hm : GoldbachDensity.modulusOf q.primeFactors ≤ Q := by
      simpa [GoldbachDensity.modulusOf, hprod] using hq'.2
    rw [if_pos hm, ← hc]
    exact hnz
  · intro t ht hnz
    have hm : GoldbachDensity.modulusOf t ≤ Q := by
      by_contra hc
      exact hnz (by rw [if_neg hc, Complex.ofReal_zero])
    rw [if_pos hm, singtrunc_coef_prod n t (hprime ht)]

/-- Rankin bound for the Euler product through P against the truncation at Q. -/
theorem singtrunc_rankin (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (n P : ℕ), 0 < n →
      (∏ p ∈ GoldbachDensity.primesThrough P, (1+Real.sqrt p*|GoldbachDensity.localTerm n p|))
        ≤ C*(n:ℝ)^(1/1000 : ℝ))
    (n P Q : ℕ) (hn : 0 < n) (hQ : 1 ≤ Q) (hPQ : Q ≤ P) :
    |(∏ p ∈ GoldbachDensity.primesThrough P, (1+GoldbachDensity.localTerm n p)) -
        GoldbachDensity.truncatedSingular n Q| ≤ C*(n:ℝ)^(1/1000 : ℝ)/Real.sqrt Q := by
  classical
  have hsp : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  have hT : GoldbachDensity.truncatedSingular n Q =
      ∑ s ∈ (GoldbachDensity.primesThrough P).powerset,
        if GoldbachDensity.modulusOf s ≤ Q then GoldbachDensity.localProduct n s else 0 := by
    unfold GoldbachDensity.truncatedSingular
    apply Finset.sum_subset
    · apply Finset.powerset_mono.mpr
      intro p hp
      have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := Finset.mem_range.mp h.1; omega), h.2⟩
    · intro s hs hns
      rw [if_neg]
      intro hle
      apply hns
      apply Finset.mem_powerset.mpr
      intro p hp
      have hpP := Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)
      have hprimes : ∀ r ∈ s, r.Prime := fun r hr =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hr)).2
      have hpos : 0 < GoldbachDensity.modulusOf s :=
        Finset.prod_pos fun r hr => (hprimes r hr).pos
      have hdvd : p ∣ GoldbachDensity.modulusOf s := Finset.dvd_prod_of_mem _ hp
      have := Nat.le_of_dvd hpos hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpP.2⟩
  rw [Finset.prod_one_add, hT, ← Finset.sum_sub_distrib]
  apply (le_div_iff₀' hsp).2
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hsp.le)
  rw [Finset.mul_sum]
  apply le_trans _ ((GoldbachDensity.weighted_singular_sum n P).le.trans (hbound n P hn))
  apply Finset.sum_le_sum
  intro s _
  change Real.sqrt Q * |GoldbachDensity.localProduct n s -
    (if GoldbachDensity.modulusOf s ≤ Q then GoldbachDensity.localProduct n s else 0)| ≤ _
  split_ifs with h
  · simp only [sub_self, abs_zero, mul_zero]; positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp h).le)) (abs_nonneg _)

/-- The Euler products through P tend to S n. -/
theorem singtrunc_tendsto (n : ℕ) (hn : 0 < n) (he : Even n) :
    Filter.Tendsto (fun P : ℕ =>
      ∏ p ∈ GoldbachDensity.primesThrough P, (1+GoldbachDensity.localTerm n p))
      Filter.atTop (nhds (KcNPS.S n)) := by
  have hS : KcNPS.S n = 2 * KcSq.kC2 *
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) := rfl
  rw [hS]
  have ht : Filter.Tendsto (fun P : ℕ => KcSq.kC2P P) Filter.atTop (nhds KcSq.kC2) :=
    KcSq.twin_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  refine Filter.Tendsto.congr' ?_ ((ht.const_mul 2).mul_const _)
  filter_upwards [Filter.eventually_ge_atTop (max n 2)] with P hP
  rw [KcSq.finite_singular_identity n P hn he (le_of_max_le_right hP)]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  symm
  apply Finset.filter_true_of_mem
  intro p hp
  have := Nat.le_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have := le_of_max_le_left hP
  omega

/-- Truncation error of the singular series. -/
theorem sing_trunc : ∃ C : ℝ, 0 < C ∧ ∀ n Q : ℕ, 2 ≤ n → Even n → 1 ≤ Q →
    ‖Tr Q n - ((S n : ℝ) : ℂ)‖ ≤ C * (n : ℝ) ^ (1/1000 : ℝ) / Real.sqrt (Q : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := GoldbachDensity.weighted_euler_bound (by norm_num : (0:ℝ) < 1/1000)
  refine ⟨C, hC, ?_⟩
  intro n Q hn he hQ
  rw [singtrunc_Tr_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hlim := ((singtrunc_tendsto n (by omega) he).sub_const
    (GoldbachDensity.truncatedSingular n Q)).abs
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop Q] with P hP
  exact singtrunc_rankin C hC hbound n P Q (by omega) hQ hP

-- @@ majorP
theorem majorP_phase_int (x : ℝ) (k : ℕ) (n : ℤ) :
    phase ((k : ℝ) * (x + n)) = phase ((k : ℝ) * x) := by
  unfold phase
  have e : ((2 * Real.pi * ((k : ℝ) * (x + n)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I +
        (((k : ℤ) * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem majorP_primeSum_int (X : ℕ) (x : ℝ) (n : ℤ) : primeSum X (x + n) = primeSum X x := by
  unfold primeSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [majorP_phase_int]

theorem majorP_kernel_int (X : ℕ) (x : ℝ) (n : ℤ) : kernel X (x + n) = kernel X x := by
  unfold kernel
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [majorP_phase_int]

theorem majorP_kernel_le (X : ℕ) (β : ℝ) : ‖kernel X β‖ ≤ (X : ℝ) + 1 := by
  unfold kernel
  refine (norm_sum_le _ _).trans_eq ?_
  simp [phase, Complex.norm_exp]

theorem majorP_primeSum_le (X : ℕ) (α : ℝ) : ‖primeSum X α‖ ≤ ((X : ℝ) + 1) ^ 2 := by
  unfold primeSum
  refine (norm_sum_le _ _).trans ?_
  have hk : ∀ k ∈ Finset.range (X + 1),
      ‖((Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight k : ℝ) : ℂ) *
        phase ((k : ℝ) * α)‖ ≤ (X : ℝ) + 1 := by
    intro k hk
    have hkX : (k : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, Complex.norm_real, phase, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
    unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeWeight
    split_ifs
    · rw [abs_of_nonneg (Real.log_natCast_nonneg k)]
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < k by
        have := (‹Nat.Prime k›).pos; exact_mod_cast this)]
    · simp; positivity
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem majorP_unitMean_le {q a : ℕ} (hq : 0 < q) (hc : a.Coprime q) :
    ‖unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  rw [← DigitGoldbachGridArchive.model_eq_unitMean]
  exact DigitGoldbachRationalGrid.norm_model_coprime hc

theorem majorP_unitMean_le_one {q a : ℕ} (hq : 0 < q) (hc : a.Coprime q) :
    ‖unitMean q a‖ ≤ 1 := by
  refine (majorP_unitMean_le hq hc).trans ?_
  have : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_one (by linarith)]; exact this

theorem majorP_arcSum_le (Q : ℕ) (τ α B : ℝ) (f : ℝ → ℂ) (hB : 0 ≤ B) (hf : ∀ β, ‖f β‖ ≤ B) :
    ‖arcSum Q τ α f‖ ≤ (Q : ℝ) * Q * B := by
  unfold arcSum
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ q ∈ Finset.Icc 1 Q, ‖∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      (if dZ (α - (a : ℝ) / q) ≤ τ then unitMean q a * f (α - (a : ℝ) / q) else 0)‖ ≤
        (Q : ℝ) * B := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖(if dZ (α - (a : ℝ) / q) ≤ τ then unitMean q a * f (α - (a : ℝ) / q) else 0)‖ ≤ B := by
      intro a ha
      have hc := (Finset.mem_filter.mp ha).2
      split_ifs
      · rw [norm_mul]
        have hu := majorP_unitMean_le_one hq1 hc
        calc _ ≤ 1 * B := mul_le_mul hu (hf _) (norm_nonneg _) zero_le_one
          _ = B := one_mul B
      · simpa using hB
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((((Finset.range q).filter (fun a => a.Coprime q)).card : ℕ) : ℝ) ≤ Q := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simpa using hqQ)
    exact mul_le_mul_of_nonneg_right hcard hB
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (((Finset.Icc 1 Q).card : ℕ) : ℝ) = Q := by simp
  rw [this]; ring_nf; exact le_refl _

theorem majorP_unique {Q q a r b : ℕ} {τ α : ℝ} (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (haq : a < q) (hac : a.Coprime q)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hbr : b < r) (hbc : b.Coprime r)
    (h1 : dZ (α - (a : ℝ) / q) ≤ τ) (h2 : dZ (α - (b : ℝ) / r) ≤ τ) : q = r ∧ a = b := by
  unfold dZ at h1 h2
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hrp : (0:ℝ) < r := by exact_mod_cast hr
  have hqr : (q:ℝ) * r ≤ (Q:ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hqQ) (by exact_mod_cast hrQ) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  generalize hk1 : round (α - (a : ℝ) / q) = k1 at h1
  generalize hk2 : round (α - (b : ℝ) / r) = k2 at h2
  have hτ : 0 ≤ τ := le_trans (abs_nonneg _) h1
  let z : ℤ := (a:ℤ) * r - (b:ℤ) * q - (k2 - k1) * ((q:ℤ) * r)
  have hid : (z:ℝ) = ((α - (b:ℝ) / r - k2) - (α - (a:ℝ) / q - k1)) * ((q:ℝ) * r) := by
    simp only [z]; push_cast; field_simp; ring
  have hz : |(z:ℝ)| < 1 := by
    rw [hid, abs_mul, abs_of_pos (mul_pos hqp hrp)]
    have hd : |(α - (b:ℝ) / r - k2) - (α - (a:ℝ) / q - k1)| ≤ 2 * τ := by
      have := abs_sub (α - (b:ℝ) / r - k2) (α - (a:ℝ) / q - k1)
      linarith
    calc _ ≤ 2 * τ * (Q:ℝ) ^ 2 := mul_le_mul hd hqr (by positivity) (by positivity)
      _ < 1 := hsep
  have hz0 : z = 0 := by
    have hh : |z| < 1 := by exact_mod_cast hz
    rw [abs_lt] at hh; omega
  have e : (a:ℤ) * r - (b:ℤ) * q = (k2 - k1) * ((q:ℤ) * r) := by
    have : z = 0 := hz0
    simp only [z] at this; linarith
  have hK : k2 - k1 = 0 := by
    have ha' : (a:ℤ) < q := by exact_mod_cast haq
    have hb' : (b:ℤ) < r := by exact_mod_cast hbr
    have hq' : (0:ℤ) < q := by exact_mod_cast hq
    have hr' : (0:ℤ) < r := by exact_mod_cast hr
    have ha0 : (0:ℤ) ≤ a := by positivity
    have hb0 : (0:ℤ) ≤ b := by positivity
    rcases lt_trichotomy (k2 - k1) 0 with hlt | heq | hgt
    · have : k2 - k1 ≤ -1 := by omega
      nlinarith [mul_pos hq' hr']
    · exact heq
    · have : 1 ≤ k2 - k1 := by omega
      nlinarith [mul_pos hq' hr']
  rw [hK, zero_mul] at e
  have hcross : a * r = b * q := by
    have : (a:ℤ) * r = (b:ℤ) * q := by linarith
    exact_mod_cast this
  have hqr' : q ∣ r := hac.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q b)
  have hrq' : r ∣ q := hbc.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr' hrq'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq hcross⟩

theorem majorP_arcSum_single {Q q a : ℕ} {τ α : ℝ} (f : ℝ → ℂ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (haq : a < q) (hac : a.Coprime q)
    (h1 : dZ (α - (a : ℝ) / q) ≤ τ) :
    arcSum Q τ α f = unitMean q a * f (α - (a : ℝ) / q) := by
  unfold arcSum
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · rw [if_pos h1]
    · intro b hb hba
      obtain ⟨hbl, hbc⟩ := Finset.mem_filter.mp hb
      rw [if_neg]
      intro h2
      exact hba (majorP_unique hsep hq hqQ haq hac hq hqQ (Finset.mem_range.mp hbl) hbc h1 h2).2.symm
    · intro ha
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haq, hac⟩) ha
  · intro r hr hrq
    obtain ⟨hr1, hrQ⟩ := Finset.mem_Icc.mp hr
    refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨hbl, hbc⟩ := Finset.mem_filter.mp hb
    rw [if_neg]
    intro h2
    exact hrq (majorP_unique hsep hq hqQ haq hac hr1 hrQ (Finset.mem_range.mp hbl) hbc h1 h2).1.symm
  · intro hq'
    exact absurd (Finset.mem_Icc.mpr ⟨hq, hqQ⟩) hq'

theorem majorP_arcSum_zero {Q : ℕ} {τ α : ℝ} (f : ℝ → ℂ) (h : ¬ onArcs Q τ α) :
    arcSum Q τ α f = 0 := by
  unfold arcSum
  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun a ha => ?_
  rw [if_neg]
  intro h1
  exact h ⟨q, hq, a, ha, h1⟩

theorem majorP_dZ_le (α β : ℝ) (q a : ℕ)
    (he : ((α : ℝ) : AddCircle (1:ℝ)) = ((β + (a:ℝ) / q : ℝ) : AddCircle (1:ℝ))) :
    dZ (α - (a:ℝ) / q) ≤ |β| := by
  unfold dZ
  have k1 : |α - (a:ℝ) / q - (round (α - (a:ℝ) / q) : ℝ)| =
      ‖((α - (a:ℝ) / q : ℝ) : AddCircle (1:ℝ))‖ := by
    rw [AddCircle.norm_eq]; simp
  have k2 : ((α - (a:ℝ) / q : ℝ) : AddCircle (1:ℝ)) = ((β : ℝ) : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_sub, he, ← AddCircle.coe_sub]
    congr 1; ring
  rw [k1, k2, AddCircle.norm_eq]
  simpa using round_le β 0

theorem majorP_core : ∃ M0 : ℝ, ∀ (M : ℕ) (h : ℝ) (X : ℕ) (α : ℝ), M0 ≤ (M : ℝ) →
    (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
    ‖primeSum X α - arcSum (Q0 M) (τ0 M h) α (kernel X)‖ ≤ h * (M : ℝ) ^ (-(1/250 : ℝ)) := by
  obtain ⟨D, hD, HD⟩ := GoldbachSharpMinor.rational_pointwise_of_grh LFunction_ne_zero_of_half_lt_re
  obtain ⟨R, hR, HR⟩ := GoldbachDensity.totient_ratio_bound (show (0:ℝ) < 1/10 by norm_num)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 8 * (2001:ℝ) ^ 4 * D + 4 * R + 2 := ⟨_, rfl⟩
  have hU2 : 2 ≤ U := by rw [hU]; nlinarith [hD, hR]
  have hU0 : 0 < U := by linarith
  refine ⟨U ^ 2000, ?_⟩
  intro M h X α hM hh hhM hX
  have hM0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (M:ℝ) ^ (1/2000 : ℝ) := ⟨_, rfl⟩
  have hu_pos : 0 < u := by rw [hu_def]; exact Real.rpow_pos_of_pos hM0 _
  have hpow : ∀ n : ℕ, (M:ℝ) ^ ((1/2000 : ℝ) * n) = u ^ n :=
    fun n => by rw [hu_def]; exact Real.rpow_mul_natCast hM0.le _ n
  have huU : U ≤ u := by
    have h1 := Real.rpow_le_rpow (by positivity) hM (show (0:ℝ) ≤ 1/2000 by norm_num)
    have e : ((U:ℝ) ^ (2000:ℕ)) ^ (1/2000:ℝ) = U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]; norm_num
    rw [e, ← hu_def] at h1; exact h1
  have hu2 : 2 ≤ u := le_trans hU2 huU
  have hu1 : 1 ≤ u := by linarith
  have hMu : (M:ℝ) = u ^ 2000 := by
    have e := hpow 2000
    rw [show (1/2000:ℝ) * ((2000:ℕ):ℝ) = 1 by norm_num, Real.rpow_one] at e
    exact e
  have hm : (M:ℝ) ^ (1/200:ℝ) = u ^ 10 := by
    rw [show (1/200:ℝ) = (1/2000) * ((10:ℕ):ℝ) by norm_num, hpow]
  have h250 : (M:ℝ) ^ (-(1/250:ℝ)) = 1 / u ^ 8 := by
    rw [Real.rpow_neg hM0.le, show (1/250:ℝ) = (1/2000) * ((8:ℕ):ℝ) by norm_num, hpow, one_div]
  have hhu : u ^ 1050 ≤ h := by
    have h1 : (M:ℝ) ^ (21/40:ℝ) ≤ (2 * M) ^ (21/40:ℝ) :=
      Real.rpow_le_rpow hM0.le (by linarith) (by norm_num)
    rw [show (21/40:ℝ) = (1/2000) * ((1050:ℕ):ℝ) by norm_num, hpow] at h1
    linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hhu
  have hτ : τ0 M h = u ^ 10 / h := by unfold τ0; rw [hm]
  have hQ : Q0 M = ⌊u ^ 10⌋₊ := by unfold Q0; rw [hm]
  have hQle : (Q0 M : ℝ) ≤ u ^ 10 := by rw [hQ]; exact Nat.floor_le (by positivity)
  have hupow : ∀ a b : ℕ, a ≤ b → u ^ a ≤ u ^ b := fun a b hab => pow_le_pow_right₀ hu1 hab
  have hsep : 2 * τ0 M h * (Q0 M : ℝ) ^ 2 < 1 := by
    rw [hτ]
    have h1 : (Q0 M : ℝ) ^ 2 ≤ u ^ 20 := by
      calc _ ≤ (u ^ 10) ^ 2 := pow_le_pow_left₀ (by positivity) hQle 2
        _ = u ^ 20 := by ring
    have h2 : 4 * u ^ 30 ≤ h := by
      have h4 : 4 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hu2 2
        norm_num at this; exact this
      calc 4 * u ^ 30 ≤ u ^ 2 * u ^ 30 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = u ^ 32 := by ring
        _ ≤ u ^ 1050 := hupow 32 1050 (by norm_num)
        _ ≤ h := hhu
    rw [show 2 * (u ^ 10 / h) * (Q0 M : ℝ) ^ 2 = 2 * u ^ 10 * (Q0 M : ℝ) ^ 2 / h by ring,
      div_lt_one hh0]
    calc 2 * u ^ 10 * (Q0 M : ℝ) ^ 2 ≤ 2 * u ^ 10 * u ^ 20 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * u ^ 30 := by ring
      _ < 4 * u ^ 30 := by linarith only [pow_pos hu_pos 30]
      _ ≤ h := h2
  rw [h250]
  by_cases hXs : (X:ℝ) < u ^ 20
  · have hA := majorP_primeSum_le X α
    have hB := majorP_arcSum_le (Q0 M) (τ0 M h) α ((X:ℝ) + 1) (kernel X) (by positivity)
      (majorP_kernel_le X)
    have hX1 : (X:ℝ) + 1 ≤ 2 * u ^ 20 := by
      have : 1 ≤ u ^ 20 := one_le_pow₀ hu1
      linarith
    have hQQ : (Q0 M : ℝ) * Q0 M ≤ u ^ 20 := by
      calc _ ≤ u ^ 10 * u ^ 10 := mul_le_mul hQle hQle (by positivity) (by positivity)
        _ = u ^ 20 := by ring
    have h48 : 6 * u ^ 48 ≤ h := by
      have h1 := hupow 51 1050 (by norm_num)
      have h3 : 8 ≤ u ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hu2 3
        norm_num at this; linarith
      calc 6 * u ^ 48 ≤ u ^ 3 * u ^ 48 := mul_le_mul_of_nonneg_right (by linarith only [h3])
            (by positivity)
        _ = u ^ 51 := by ring
        _ ≤ u ^ 1050 := h1
        _ ≤ h := hhu
    calc _ ≤ ‖primeSum X α‖ + ‖arcSum (Q0 M) (τ0 M h) α (kernel X)‖ := norm_sub_le _ _
      _ ≤ (2 * u ^ 20) ^ 2 + u ^ 20 * (2 * u ^ 20) :=
          (add_le_add (hA.trans (pow_le_pow_left₀ (by positivity) hX1 2))
            (hB.trans (mul_le_mul hQQ hX1 (by positivity) (by positivity))))
      _ = 6 * u ^ 40 := by ring
      _ ≤ h * (1 / u ^ 8) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          calc 6 * u ^ 40 * u ^ 8 = 6 * u ^ 48 := by ring
            _ ≤ h := h48
  push_neg at hXs
  have hX4r : (4:ℝ) ≤ X := by
    have : (2:ℝ) ^ 20 ≤ u ^ 20 := pow_le_pow_left₀ (by norm_num) hu2 20
    linarith
  have hX4 : 4 ≤ X := by exact_mod_cast hX4r
  have hXpos : (0:ℝ) < X := by linarith
  -- logarithm bound
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = 1 + Real.log X := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL_def]; linarith [Real.log_nonneg (show (1:ℝ) ≤ X by linarith)]
  have hLu : L ≤ 2001 * u := by
    have h1 : Real.log X ≤ Real.log M := Real.log_le_log hXpos (by linarith)
    have h2 : Real.log M = 2000 * Real.log u := by rw [hMu, Real.log_pow]; norm_num
    have h3 := Real.log_le_sub_one_of_pos hu_pos
    rw [hL_def]; linarith
  have hL4 : L ^ 4 ≤ 2001 ^ 4 * u ^ 4 := by
    calc L ^ 4 ≤ (2001 * u) ^ 4 := pow_le_pow_left₀ (by linarith) hLu 4
      _ = _ := by ring
  obtain ⟨sh, hsh_def⟩ : ∃ sh : ℝ, sh = Real.sqrt h := ⟨_, rfl⟩
  have hsh : sh * sh = h := by rw [hsh_def]; exact Real.mul_self_sqrt hh0.le
  have hsh0 : 0 ≤ sh := by rw [hsh_def]; exact Real.sqrt_nonneg _
  have hshu : u ^ 525 ≤ sh := by
    rw [hsh_def]; apply Real.le_sqrt_of_sq_le
    calc (u ^ 525) ^ 2 = u ^ 1050 := by ring
      _ ≤ h := hhu
  have hsX : Real.sqrt X ≤ sh := by rw [hsh_def]; exact Real.sqrt_le_sqrt hX
  have hsXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
  have hsX0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  by_cases hon : onArcs (Q0 M) (τ0 M h) α
  · obtain ⟨q, hq, a, ha, h1⟩ := hon
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hal, hac⟩ := Finset.mem_filter.mp ha
    have haq := Finset.mem_range.mp hal
    rw [majorP_arcSum_single (kernel X) hsep hq1 hqQ haq hac h1]
    have hdz : |α - (a:ℝ) / q - (round (α - (a:ℝ) / q) : ℝ)| ≤ τ0 M h := h1
    generalize round (α - (a:ℝ) / q) = k at hdz
    have hP : primeSum X α = primeSum X ((a:ℝ) / q + (α - (a:ℝ) / q - k)) := by
      rw [← majorP_primeSum_int X ((a:ℝ) / q + (α - (a:ℝ) / q - k)) k]; congr 1; ring
    have hK : kernel X (α - (a:ℝ) / q) = kernel X (α - (a:ℝ) / q - k) := by
      rw [← majorP_kernel_int X (α - (a:ℝ) / q - k) k]; congr 1; ring
    rw [hP, hK]
    generalize α - (a:ℝ) / q - k = β at hdz ⊢
    haveI : NeZero q := ⟨by omega⟩
    have hqr : (q:ℝ) ≤ u ^ 10 := (Nat.cast_le.mpr hqQ).trans hQle
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
    have hqs : (q:ℝ) ≤ Real.sqrt X := by
      apply Real.le_sqrt_of_sq_le
      calc (q:ℝ) ^ 2 ≤ (u ^ 10) ^ 2 := pow_le_pow_left₀ hq0.le hqr 2
        _ = u ^ 20 := by ring
        _ ≤ X := hXs
    rw [hτ] at hdz
    have hβs : |β| ≤ 1 / ((q:ℝ) * Real.sqrt X) := by
      refine hdz.trans ?_
      rw [div_le_div_iff₀ hh0 (by positivity), one_mul]
      have h20 : u ^ 20 ≤ sh := (hupow 20 525 (by norm_num)).trans hshu
      calc u ^ 10 * ((q:ℝ) * Real.sqrt X) ≤ u ^ 10 * (u ^ 10 * sh) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hqr hsX hsX0 (by positivity)) (by positivity)
        _ = u ^ 20 * sh := by ring
        _ ≤ sh * sh := mul_le_mul_of_nonneg_right h20 hsh0
        _ = h := hsh
    have hp := HD X hX4 q a haq hac hqs β hβs
    rw [DigitGoldbachGridArchive.model_eq_unitMean] at hp
    have hXb : (X:ℝ) * |β| ≤ u ^ 10 := by
      calc (X:ℝ) * |β| ≤ h * (u ^ 10 / h) := mul_le_mul hX hdz (abs_nonneg _) hh0.le
        _ = u ^ 10 := by field_simp
    have hone : 1 + (X:ℝ) * |β| ≤ 2 * u ^ 10 := by
      have : 1 ≤ u ^ 10 := one_le_pow₀ hu1
      linarith
    have hbound : D * (X:ℝ) * q * (1 + (X:ℝ) * |β|) * (1 + Real.log X) ^ 4 ≤
        D * h * u ^ 10 * (2 * u ^ 10) * (2001 ^ 4 * u ^ 4) := by
      have e : (1 + Real.log X) = L := hL_def.symm
      rw [e]
      gcongr
    have hfin : D * h * u ^ 10 * (2 * u ^ 10) * (2001 ^ 4 * u ^ 4) ≤ (h * (1 / u ^ 8)) ^ 2 := by
      have hu41 : u * u ^ 40 ≤ h := by
        calc u * u ^ 40 = u ^ 41 := by ring
          _ ≤ u ^ 1050 := hupow 41 1050 (by norm_num)
          _ ≤ h := hhu
      have hc : 2 * 2001 ^ 4 * D ≤ u := by linarith
      have key : 2 * 2001 ^ 4 * D * u ^ 40 ≤ h :=
        le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hu41
      rw [mul_one_div, div_pow, le_div_iff₀ (by positivity)]
      calc D * h * u ^ 10 * (2 * u ^ 10) * (2001 ^ 4 * u ^ 4) * (u ^ 8) ^ 2 =
          h * (2 * 2001 ^ 4 * D * u ^ 40) := by ring
        _ ≤ h * h := mul_le_mul_of_nonneg_left key hh0.le
        _ = h ^ 2 := by ring
    have hsq := hp.trans (hbound.trans hfin)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq
  · rw [majorP_arcSum_zero _ hon, sub_zero]
    set N := ⌊Real.sqrt X⌋₊ with hN_def
    have hs2 : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
    have hN : 0 < N := (Nat.one_le_floor_iff _).mpr (by linarith)
    obtain ⟨⟨q, a⟩, hqa, β, he, hβ⟩ :=
      GoldbachDensityCircle.exists_rational_arc_approximation ((α : ℝ) : AddCircle (1:ℝ)) N hN
    obtain ⟨hq, hqM, ha, hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hqa
    dsimp only at hq hqM ha hcop hβ
    haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have he' : ((α : ℝ) : AddCircle (1:ℝ)) = ((β + (a:ℝ) / q : ℝ) : AddCircle (1:ℝ)) := he
    have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hqs : (q:ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr hqM).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hβ' : |β| ≤ 1 / ((q:ℝ) * Real.sqrt X) :=
      hβ.trans (one_div_le_one_div_of_le (by positivity) (by
        have ht := Nat.lt_floor_add_one (Real.sqrt X)
        change (q:ℝ) * Real.sqrt X ≤ ((N:ℝ) + 1) * q
        nlinarith only [mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α:=ℝ) q)]))
    have hhalf : |β| ≤ 1/2 := hβ'.trans (one_div_le_one_div_of_le (by norm_num) (by
      nlinarith only [mul_le_mul_of_nonneg_right hqr (Real.sqrt_nonneg (X:ℝ)), hs2]))
    have hP : primeSum X α = primeSum X ((a:ℝ) / q + β) := by
      rw [← GoldbachCircleMajor.primePoly_eq X α, he', GoldbachCircleMajor.primePoly_eq, add_comm β]
    rw [hP]
    have hp := HD X hX4 q a ha hcop hqs β hβ'
    have hden := (le_div_iff₀ (by positivity : 0 < (q:ℝ) * Real.sqrt X)).mp hβ'
    have hbudget : (q:ℝ) * (1 + (X:ℝ) * |β|) ≤ 2 * Real.sqrt X := by
      have heq : (q:ℝ) * (X:ℝ) * |β| = (|β| * ((q:ℝ) * Real.sqrt X)) * Real.sqrt X := by
        rw [show (q:ℝ) * (X:ℝ) * |β| = (q:ℝ) * (Real.sqrt X * Real.sqrt X) * |β| by
          rw [hsXX]]
        ring
      nlinarith only [heq, mul_le_mul_of_nonneg_right hden (Real.sqrt_nonneg (X:ℝ)), hqs]
    -- error term
    have herr : ‖primeSum X ((a:ℝ) / q + β) - DigitGoldbachRationalGrid.model q (a : ZMod q) *
        kernel X β‖ ≤ h * (1 / u ^ 8) / 2 := by
      have hb1 : D * (X:ℝ) * q * (1 + (X:ℝ) * |β|) * (1 + Real.log X) ^ 4 ≤
          D * h * (2 * sh) * (2001 ^ 4 * u ^ 4) := by
        have e : (1 + Real.log X) = L := hL_def.symm
        rw [e]
        have e2 : D * (X:ℝ) * q * (1 + (X:ℝ) * |β|) * L ^ 4 =
            D * X * ((q:ℝ) * (1 + (X:ℝ) * |β|)) * L ^ 4 := by ring
        rw [e2]
        have : (q:ℝ) * (1 + (X:ℝ) * |β|) ≤ 2 * sh := hbudget.trans (by linarith)
        gcongr
      have hb2 : D * h * (2 * sh) * (2001 ^ 4 * u ^ 4) ≤ (h * (1 / u ^ 8) / 2) ^ 2 := by
        have hc : 8 * 2001 ^ 4 * D ≤ u := by linarith
        have h21 : u * u ^ 20 ≤ sh := by
          calc u * u ^ 20 = u ^ 21 := by ring
            _ ≤ u ^ 525 := hupow 21 525 (by norm_num)
            _ ≤ sh := hshu
        have key : 8 * 2001 ^ 4 * D * u ^ 20 ≤ sh :=
          le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) h21
        rw [mul_one_div, div_div, div_pow, le_div_iff₀ (by positivity)]
        calc D * h * (2 * sh) * (2001 ^ 4 * u ^ 4) * (u ^ 8 * 2) ^ 2 =
            h * sh * (8 * 2001 ^ 4 * D * u ^ 20) := by ring
          _ ≤ h * sh * sh := mul_le_mul_of_nonneg_left key (by positivity)
          _ = h ^ 2 := by rw [mul_assoc, hsh]; ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp
        (hp.trans (hb1.trans hb2))
    -- main term
    have hmain : ‖DigitGoldbachRationalGrid.model q (a : ZMod q) * kernel X β‖ ≤
        h * (1 / u ^ 8) / 2 := by
      have hM1 := DigitGoldbachRationalGrid.norm_model_coprime (q:=q) hcop
      have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      rw [norm_mul]
      by_cases hqQ : q ≤ Q0 M
      · have hβbig : τ0 M h < |β| := by
          by_contra hcon
          push_neg at hcon
          exact hon ⟨q, Finset.mem_Icc.mpr ⟨hq, hqQ⟩, a,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcop⟩,
            (majorP_dZ_le α β q a he').trans hcon⟩
        rw [hτ] at hβbig
        have hτpos : 0 < u ^ 10 / h := by positivity
        have hb0 : 0 < |β| := hτpos.trans hβbig
        have hk := GoldbachSharpMajorModel.kernel_decay X β hhalf (abs_pos.mp hb0)
        have hm1 : ‖DigitGoldbachRationalGrid.model q (a : ZMod q)‖ ≤ 1 :=
          hM1.trans ((div_le_one (by linarith)).mpr hφ1)
        have hk2 : ‖kernel X β‖ ≤ h / (2 * u ^ 10) := by
          refine hk.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have := (div_lt_iff₀ hh0).mp hβbig
          nlinarith only [this]
        calc _ ≤ 1 * (h / (2 * u ^ 10)) := mul_le_mul hm1 hk2 (norm_nonneg _) zero_le_one
          _ ≤ h * (1 / u ^ 8) / 2 := by
            rw [one_mul, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : u ^ 8 ≤ u ^ 10 := hupow 8 10 (by norm_num)
            nlinarith only [mul_le_mul_of_nonneg_left this hh0.le]
      · push_neg at hqQ
        rw [hQ] at hqQ
        have hqu : u ^ 10 < q := Nat.lt_of_floor_lt hqQ
        have hq0 : (0:ℝ) < q := by linarith
        obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = (q:ℝ) ^ (1/10:ℝ) := ⟨_, rfl⟩
        have hv0 : 0 < v := by rw [hv_def]; exact Real.rpow_pos_of_pos hq0 _
        have hv10 : v ^ 10 = q := by
          rw [hv_def, ← Real.rpow_mul_natCast hq0.le]; norm_num
        have hvu : u < v := by
          by_contra hcon
          push_neg at hcon
          have := pow_le_pow_left₀ hv0.le hcon 10
          linarith
        have hRq := HR q hq
        rw [← hv_def] at hRq
        have hφ0 : (0:ℝ) < q.totient := by linarith
        have hmod : ‖DigitGoldbachRationalGrid.model q (a : ZMod q)‖ ≤ R / u ^ 9 := by
          refine hM1.trans ?_
          have h1 : 1 / (q.totient : ℝ) ≤ R * v / q := by
            rw [div_le_div_iff₀ hφ0 hq0, one_mul]
            have := (div_le_iff₀ hφ0).mp hRq
            linarith
          refine h1.trans ?_
          rw [← hv10, div_le_div_iff₀ (by positivity) (by positivity)]
          have hv9 : u ^ 9 ≤ v ^ 9 := pow_le_pow_left₀ hu_pos.le hvu.le 9
          calc R * v * u ^ 9 ≤ R * v * v ^ 9 := by gcongr
            _ = R * v ^ 10 := by ring
        have hk := majorP_kernel_le X β
        have hX2 : (X:ℝ) + 1 ≤ 2 * h := by
          have : 1 ≤ h := le_trans (one_le_pow₀ hu1) hhu
          linarith
        calc _ ≤ R / u ^ 9 * (2 * h) :=
              mul_le_mul hmod (hk.trans hX2) (norm_nonneg _) (by positivity)
          _ ≤ h * (1 / u ^ 8) / 2 := by
            have hc : 4 * R ≤ u := by linarith
            rw [mul_one_div, div_div, div_mul_eq_mul_div,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have e1 : R * (2 * h) * (u ^ 8 * 2) = (4 * R) * h * u ^ 8 := by ring
            have e2 : h * u ^ 9 = u * h * u ^ 8 := by ring
            rw [e1, e2]
            gcongr
    rw [DigitGoldbachGridArchive.model_eq_unitMean] at herr hmain
    calc _ ≤ ‖primeSum X ((a:ℝ) / q + β) - unitMean q a * kernel X β‖ +
          ‖unitMean q a * kernel X β‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (primeSum X ((a:ℝ) / q + β) - unitMean q a * kernel X β)
              (unitMean q a * kernel X β)
      _ ≤ h * (1 / u ^ 8) / 2 + h * (1 / u ^ 8) / 2 := add_le_add herr hmain
      _ = h * (1 / u ^ 8) := by ring

/-- Short prime sum minus its model, uniformly in alpha (major and minor arcs). -/
theorem supP : ∃ M0 : ℝ, ∀ (M : ℕ) (h : ℝ) (X : ℕ) (s : Bool) (α : ℝ), M0 ≤ (M : ℝ) →
    (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → (X : ℝ) ≤ h →
    ‖Psum s X α - Pmod s X (Q0 M) (τ0 M h) α‖ ≤ h * (M : ℝ) ^ (-(1/250 : ℝ)) := by
  obtain ⟨M0, H⟩ := majorP_core
  exact ⟨M0, fun M h X s α hM hh1 hh2 hX => H M h X (sg s * α) hM hh1 hh2 hX⟩

-- @@ majorQ
theorem majorQ_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem majorQ_phase_int (j : ℤ) : phase (j : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

theorem majorQ_norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem majorQ_phase_step (k : ℕ) (β : ℝ) :
    ‖phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have shift : ((k + 1 : ℕ) : ℝ) * β = k * β + β := by push_cast; ring
  rw [shift, majorQ_phase_add, ← mul_sub_one, norm_mul, majorQ_norm_phase, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem majorQ_phase_shift (m : ℕ) (x : ℝ) (j : ℤ) :
    phase ((m : ℝ) * (x + j)) = phase ((m : ℝ) * x) := by
  rw [mul_add, majorQ_phase_add,
    show (m : ℝ) * (j : ℝ) = (((m : ℤ) * j : ℤ) : ℝ) by push_cast; ring, majorQ_phase_int, mul_one]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (classError classMass primeWeight) in
theorem majorQ_class_bound : ∃ C : ℝ, 0 < C ∧ ∀ q b m N : ℕ, 0 < q → b < q → 2 ≤ N →
    m ≤ N + 1 →
    |classError m q b| ≤ C * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 +
      2 * Real.sqrt N * Real.log N + 2 + 3 * q := by
  obtain ⟨C, hC, H⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C, hC, ?_⟩
  intro q b m N hq hb hN hm
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (2 * q * N) := Real.log_nonneg (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hpw0 : ∀ k, 0 ≤ primeWeight k := by
    intro k; unfold primeWeight; split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
    · exact le_rfl
  have hT1 : 0 ≤ C * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 := by positivity
  have hT2 : 0 ≤ 2 * Real.sqrt N * Real.log N := by positivity
  by_cases hcop : b.Coprime q
  · unfold classError
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
    by_cases hm2 : m ≤ 2
    · have h0 : classMass m q b = 0 := by
        unfold classMass
        apply Finset.sum_eq_zero
        intro k hk
        have hk2 : k < 2 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
        unfold primeWeight
        have hnp : ¬ k.Prime := by intro hp; have := hp.two_le; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
      rw [h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      have : (m : ℝ) / q.totient ≤ m := div_le_self (by positivity) hphi
      linarith
    · obtain ⟨X, rfl⟩ : ∃ X, m = X + 1 := ⟨m - 1, by omega⟩
      have hX : 2 ≤ X := by omega
      have hXN : X ≤ N := by omega
      have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
      have hXNR : (X : ℝ) ≤ N := by exact_mod_cast hXN
      have hG := H q b X hq hcop hX
      rw [Nat.mod_eq_of_lt hb] at hG
      set F := (Finset.range (X + 1)).filter (fun k => k % q = b) with hF
      have hdiff0 : 0 ≤ ∑ k ∈ F, (ArithmeticFunction.vonMangoldt k - primeWeight k) := by
        apply Finset.sum_nonneg
        intro k _
        exact sub_nonneg.mpr (KcSq.primepower_kW_le k)
      have hdiff1 : ∑ k ∈ F, (ArithmeticFunction.vonMangoldt k - primeWeight k) ≤
          2 * Real.sqrt X * Real.log X := by
        calc _ ≤ ∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - primeWeight k) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intro k _ _
                exact sub_nonneg.mpr (KcSq.primepower_kW_le k)
          _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := KcSq.primepower_np_sum X
          _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
      have hcm : classMass (X + 1) q b = ∑ k ∈ F, primeWeight k := rfl
      have hsplit : classMass (X + 1) q b - ((X + 1 : ℕ) : ℝ) / q.totient =
          ((∑ k ∈ F, ArithmeticFunction.vonMangoldt k) - (X : ℝ) / q.totient) -
            (∑ k ∈ F, (ArithmeticFunction.vonMangoldt k - primeWeight k)) - 1 / q.totient := by
        rw [hcm, Finset.sum_sub_distrib]
        push_cast
        ring
      have hinv : 0 ≤ 1 / (q.totient : ℝ) ∧ 1 / (q.totient : ℝ) ≤ 1 := by
        constructor
        · positivity
        · exact (div_le_one (by linarith)).mpr hphi
      have hsq : Real.sqrt X ≤ Real.sqrt N := Real.sqrt_le_sqrt hXNR
      have hl1 : Real.log (2 * q * X) ≤ Real.log (2 * q * N) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hl0 : 0 ≤ Real.log (2 * q * X) := Real.log_nonneg (by nlinarith)
      have hl2 : Real.log X ≤ Real.log N := Real.log_le_log (by linarith) hXNR
      have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have hA : C * Real.sqrt X * Real.log (2 * q * X) ^ 2 ≤
          C * Real.sqrt N * Real.log (2 * q * N) ^ 2 := by gcongr
      have hB : 2 * Real.sqrt X * Real.log X ≤ 2 * Real.sqrt N * Real.log N := by gcongr
      rw [hsplit]
      rw [abs_le] at hG ⊢
      constructor <;> nlinarith [hG.1, hG.2, hinv.1, hinv.2]
  · unfold classError
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), sub_zero]
    have hmass0 : 0 ≤ classMass m q b := Finset.sum_nonneg (fun k _ => hpw0 k)
    rw [abs_of_nonneg hmass0]
    have hsub : classMass m q b ≤ ∑ k ∈ Finset.range (q + 1), primeWeight k := by
      unfold classMass
      rw [← Finset.sum_filter_of_ne (p := fun k => k ≤ q)]
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
        · intro k _ _; exact hpw0 k
      · intro k hk hne
        have hkp : k.Prime := by
          unfold primeWeight at hne; split_ifs at hne with h
          · exact h
          · exact absurd rfl hne
        have hkb : k % q = b := (Finset.mem_filter.mp hk).2
        have hnc : ¬ k.Coprime q := by
          intro hc
          apply hcop
          unfold Nat.Coprime at hc ⊢
          rw [← hkb, Nat.gcd_comm, Nat.gcd_rec] at *
          rw [Nat.gcd_comm] at hc
          simpa [Nat.gcd_comm] using hc
        exact Nat.le_of_dvd hq ((Nat.Prime.dvd_iff_not_coprime hkp).mpr hnc)
    have htheta : ∑ k ∈ Finset.range (q + 1), primeWeight k = Chebyshev.theta (q : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]
      rfl
    have hth := Chebyshev.theta_le_log4_mul_x (x := (q : ℝ)) (by positivity)
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    nlinarith

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (classError prefixError
  center_prefix_bound) in
theorem majorQ_prefix_bound (q a N : ℕ) (hq : 0 < q) (E : ℝ)
    (hE : ∀ b m : ℕ, b < q → m ≤ N + 1 → |classError m q b| ≤ E) :
    prefixError N ((a : ℝ) / q) (unitMean q a) ≤ q * E := by
  unfold prefixError
  apply Finset.sup'_le
  intro m hm
  refine (center_prefix_bound hq a m).trans ?_
  calc _ ≤ ∑ _b ∈ Finset.range q, E := by
        apply Finset.sum_le_sum
        intro b hb
        exact hE b m (Finset.mem_range.mp hb) (by have := Finset.mem_range.mp hm; omega)
    _ = _ := by simp

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (prefixError centerErrorTerm
  primeWeight) in
theorem majorQ_window_abel (A B q a : ℕ) (hAB : A ≤ B + 1) (β : ℝ) :
    ‖Wsum A B ((a : ℝ) / q + β) - unitMean q a * vW A B β‖ ≤
      2 * prefixError B ((a : ℝ) / q) (unitMean q a) *
        (1 + 2 * Real.pi * ((B + 1 - A : ℕ) : ℝ) * |β|) := by
  set r : ℝ := (a : ℝ) / q
  set U := unitMean q a
  set D := prefixError B r U
  let g := centerErrorTerm r U
  let P : ℕ → ℂ := fun m => ∑ k ∈ Finset.range m, g k
  have hP : ∀ m, m ≤ B + 1 → ‖P m‖ ≤ D := by
    intro m hm
    unfold D prefixError
    exact Finset.le_sup' (fun m => ‖∑ k ∈ Finset.range m, centerErrorTerm r U k‖)
      (Finset.mem_range.mpr (by omega))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hP 0 (by omega))
  set n := B + 1 - A with hn
  let v : ℕ → ℂ := fun j => phase (((A + j : ℕ) : ℝ) * β)
  let g' : ℕ → ℂ := fun j => g (A + j)
  have hIcc : Finset.Icc A B = Finset.Ico A (B + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have expand : Wsum A B (r + β) - U * vW A B β = ∑ j ∈ Finset.range n, v j • g' j := by
    unfold Wsum vW
    rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, g', g, centerErrorTerm, smul_eq_mul]
    rw [mul_add, majorQ_phase_add]
    have hw : w (A + j) = primeWeight (A + j) := rfl
    rw [hw]
    ring
  have hG : ∀ k, A + k ≤ B + 1 → ‖∑ i ∈ Finset.range k, g' i‖ ≤ 2 * D := by
    intro k hk
    have hsplit : ∑ i ∈ Finset.range k, g' i = P (A + k) - P A := by
      simp only [P, g']
      rw [Finset.sum_range_add]
      ring
    rw [hsplit]
    calc _ ≤ ‖P (A + k)‖ + ‖P A‖ := norm_sub_le _ _
      _ ≤ D + D := add_le_add (hP _ hk) (hP _ (by omega))
      _ = 2 * D := by ring
  rw [expand, Finset.sum_range_by_parts]
  have hfirst : ‖v (n - 1) • ∑ i ∈ Finset.range n, g' i‖ ≤ 2 * D := by
    rw [smul_eq_mul, norm_mul, majorQ_norm_phase, one_mul]
    exact hG n (by omega)
  have htail : ‖∑ i ∈ Finset.range (n - 1), (v (i + 1) - v i) • ∑ k ∈ Finset.range (i + 1), g' k‖
      ≤ (n : ℝ) * (2 * Real.pi * |β| * (2 * D)) := by
    calc _ ≤ ∑ i ∈ Finset.range (n - 1), ‖(v (i + 1) - v i) • ∑ k ∈ Finset.range (i + 1), g' k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n - 1), 2 * Real.pi * |β| * (2 * D) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [smul_eq_mul, norm_mul]
          have hstep : ‖v (i + 1) - v i‖ ≤ 2 * Real.pi * |β| := by
            have := majorQ_phase_step (A + i) β
            simpa only [v, Nat.add_assoc] using this
          exact mul_le_mul hstep (hG _ (by have := Finset.mem_range.mp hi; omega))
            (norm_nonneg _) (by positivity)
      _ = ((n - 1 : ℕ) : ℝ) * (2 * Real.pi * |β| * (2 * D)) := by simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le n 1
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * D + (n : ℝ) * (2 * Real.pi * |β| * (2 * D)) := add_le_add hfirst htail
    _ = _ := by ring

theorem majorQ_int_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

theorem majorQ_arc_unique (Q : ℕ) (τ α : ℝ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) (q a q' a' : ℕ)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (hq' : q' ∈ Finset.Icc 1 Q) (ha' : a' ∈ (Finset.range q').filter (fun a => a.Coprime q'))
    (h1 : dZ (α - (a : ℝ) / q) ≤ τ) (h2 : dZ (α - (a' : ℝ) / q') ≤ τ) : q' = q ∧ a' = a := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hq1', hqQ'⟩ := Finset.mem_Icc.mp hq'
  obtain ⟨haq, hcop⟩ := Finset.mem_filter.mp ha
  obtain ⟨haq', hcop'⟩ := Finset.mem_filter.mp ha'
  have haq := Finset.mem_range.mp haq
  have haq' := Finset.mem_range.mp haq'
  set k := round (α - (a : ℝ) / q)
  set k' := round (α - (a' : ℝ) / q')
  unfold dZ at h1 h2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h1
  set z : ℤ := (a : ℤ) * q' + k * q * q' - a' * q - k' * q * q' with hz
  have hzR : (z : ℝ) = (q : ℝ) * q' * (((α - (a' : ℝ) / q') - k') - ((α - (a : ℝ) / q) - k)) := by
    rw [hz]; push_cast; field_simp; ring
  have hQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  have hzlt : |(z : ℝ)| < 1 := by
    rw [hzR, abs_mul, abs_of_pos (by positivity)]
    have hd : |((α - (a' : ℝ) / q') - k') - ((α - (a : ℝ) / q) - k)| ≤ 2 * τ := by
      calc _ ≤ |(α - (a' : ℝ) / q') - k'| + |(α - (a : ℝ) / q) - k| := abs_sub _ _
        _ ≤ τ + τ := add_le_add h2 h1
        _ = 2 * τ := by ring
    calc _ ≤ (q : ℝ) * q' * (2 * τ) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ (Q : ℝ) ^ 2 * (2 * τ) := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ < 1 := by linarith
  have hz0 := majorQ_int_zero z hzlt
  have hrel : (a : ℤ) * q' - a' * q = (k' - k) * q * q' := by rw [hz] at hz0; linarith
  have hc1 : IsCoprime (q : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
  have hc2 : IsCoprime (q' : ℤ) (a' : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop').symm
  have hd1 : (q : ℤ) ∣ (q' : ℤ) := by
    apply hc1.dvd_of_dvd_mul_left
    exact ⟨a' + (k' - k) * q', by linarith⟩
  have hd2 : (q' : ℤ) ∣ (q : ℤ) := by
    apply hc2.dvd_of_dvd_mul_left
    exact ⟨a - (k' - k) * q, by linarith⟩
  have hqq : q' = q := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd2)
    (Int.natCast_dvd_natCast.mp hd1)
  refine ⟨hqq, ?_⟩
  subst hqq
  have hrel2 : (a : ℤ) - a' = (k' - k) * q' := by
    have hq0 : (q' : ℤ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
    apply mul_right_cancel₀ hq0
    linarith
  have ha1 : (a : ℤ) < q' := by exact_mod_cast haq
  have ha2 : (a' : ℤ) < q' := by exact_mod_cast haq'
  have ha3 : (0 : ℤ) ≤ a := by positivity
  have ha4 : (0 : ℤ) ≤ a' := by positivity
  have hd0 : k' - k = 0 := by
    rcases lt_trichotomy (k' - k) 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hd0, zero_mul] at hrel2
  exact_mod_cast (by linarith : (a' : ℤ) = a)

theorem majorQ_Qmod_eq (A B Q : ℕ) (τ α : ℝ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) (q a : ℕ)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (h1 : dZ (α - (a : ℝ) / q) ≤ τ) :
    Qmod A B Q τ α = unitMean q a * vW A B (α - (a : ℝ) / q) := by
  unfold Qmod arcSum
  rw [Finset.sum_eq_single_of_mem q hq]
  · rw [Finset.sum_eq_single_of_mem a ha]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    · intro a' ha' hne
      have hn2 : ¬ dZ (α - (a' : ℝ) / q) ≤ τ := fun h2 =>
        hne (majorQ_arc_unique Q τ α hsep q a q a' hq ha hq ha' h1 h2).2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn2)]
  · intro q' hq' hne
    apply Finset.sum_eq_zero
    intro a' ha'
    have hn2 : ¬ dZ (α - (a' : ℝ) / q') ≤ τ := fun h2 =>
      hne (majorQ_arc_unique Q τ α hsep q a q' a' hq ha hq' ha' h1 h2).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn2)]

/-- Window prime sum minus its model on the major arcs. -/
theorem supQ : ∃ M0 : ℝ, ∀ (M : ℕ) (h α : ℝ), M0 ≤ (M : ℝ) →
    (2 * (M : ℝ)) ^ (21/40 : ℝ) ≤ h → h ≤ (M : ℝ) / 10 → onArcs (Q0 M) (τ0 M h) α →
    ‖Wsum (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) α -
      Qmod (M - 2 * ⌊h⌋₊) (M + 2 * ⌊h⌋₊) (Q0 M) (τ0 M h) α‖ ≤ (M : ℝ) ^ (103/200 : ℝ) := by
  obtain ⟨C, hC, HC⟩ := majorQ_class_bound
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1300000 * C + 3300 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 66 * K + 1 := ⟨_, rfl⟩
  have hKpos : 3300 ≤ K := by rw [hK]; linarith
  have hK01 : 1 ≤ K0 := by rw [hK0]; linarith
  refine ⟨K0 ^ 800, ?_⟩
  intro M h α hM hh1 hh2 harc
  have hMK : K0 ≤ (M : ℝ) := by
    have : K0 ≤ K0 ^ 800 := le_self_pow₀ hK01 (by norm_num)
    linarith
  have hM2 : (2 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  set u : ℝ := (M : ℝ) ^ (1 / 800 : ℝ) with hu
  have hupos : 0 < u := Real.rpow_pos_of_pos hM0 _
  have hpow : ∀ k : ℕ, u ^ k = (M : ℝ) ^ ((k : ℝ) / 800) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    congr 1
    ring
  have huK : K0 ≤ u := by
    have := Real.rpow_le_rpow (by positivity) hM (show (0 : ℝ) ≤ 1 / 800 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((800 : ℕ) : ℝ) * (1 / 800) = 1 by norm_num, Real.rpow_one] at this
  have hu1 : 1 ≤ u := hK01.trans huK
  have hu2 : 66 * K ≤ u ^ 2 := by nlinarith
  have hu4 : (M : ℝ) ^ (1 / 200 : ℝ) = u ^ 4 := by rw [hpow]; norm_num
  have hu412 : (M : ℝ) ^ (103 / 200 : ℝ) = u ^ 412 := by rw [hpow]; norm_num
  have hM800 : (M : ℝ) = u ^ 800 := by rw [hpow]; norm_num
  have hu420 : u ^ 420 ≤ h := by
    rw [hpow]
    refine le_trans ?_ hh1
    norm_num
    exact Real.rpow_le_rpow hM0.le (by linarith) (by norm_num)
  have hh0 : 1 ≤ h := (one_le_pow₀ hu1).trans hu420
  obtain ⟨q, hq, a, ha, hdz⟩ := harc
  have hq1 : 0 < q := (Finset.mem_Icc.mp hq).1
  have hQ0 : ((Q0 M : ℕ) : ℝ) ≤ u ^ 4 := by
    rw [← hu4]; unfold Q0; exact Nat.floor_le (by positivity)
  have hqu : (q : ℝ) ≤ u ^ 4 :=
    (show (q : ℝ) ≤ (Q0 M : ℕ) by exact_mod_cast (Finset.mem_Icc.mp hq).2).trans hQ0
  have hτ : τ0 M h = u ^ 4 / h := by unfold τ0; rw [hu4]
  have hsep : 2 * τ0 M h * ((Q0 M : ℕ) : ℝ) ^ 2 < 1 := by
    rw [hτ]
    have hQ2 : ((Q0 M : ℕ) : ℝ) ^ 2 ≤ (u ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hQ0 2
    have h13 : u ^ 13 ≤ u ^ 420 := pow_le_pow_right₀ hu1 (by norm_num)
    have h12 : 2 * u ^ 12 < u ^ 13 := by
      have : (2 : ℝ) < u := by linarith
      calc 2 * u ^ 12 < u * u ^ 12 := by
            apply mul_lt_mul_of_pos_right this (by positivity)
        _ = u ^ 13 := by ring
    calc 2 * (u ^ 4 / h) * ((Q0 M : ℕ) : ℝ) ^ 2 ≤ 2 * (u ^ 4 / h) * (u ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = 2 * u ^ 12 / h := by ring
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [majorQ_Qmod_eq _ _ _ _ _ hsep q a hq ha hdz]
  obtain ⟨β, k, hαβ, hβ⟩ : ∃ β : ℝ, ∃ k : ℤ, α = (a : ℝ) / q + β + k ∧ |β| ≤ τ0 M h :=
    ⟨α - (a : ℝ) / q - round (α - (a : ℝ) / q), round (α - (a : ℝ) / q), by ring, hdz⟩
  subst hαβ
  set H := ⌊h⌋₊ with hHdef
  have hHh : (H : ℝ) ≤ h := Nat.floor_le (by linarith)
  have h10 : 10 * H ≤ M := by
    have : (10 * H : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMnat : 2 ≤ M := by exact_mod_cast hM2
  set A := M - 2 * H with hA
  set B := M + 2 * H with hB
  have hW : Wsum A B ((a : ℝ) / q + β + k) = Wsum A B ((a : ℝ) / q + β) := by
    unfold Wsum
    exact Finset.sum_congr rfl fun m _ => by rw [majorQ_phase_shift]
  have hV : vW A B ((a : ℝ) / q + β + k - (a : ℝ) / q) = vW A B β := by
    unfold vW
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (a : ℝ) / q + β + k - (a : ℝ) / q = β + k by ring, majorQ_phase_shift]
  rw [hW, hV]
  have hAB : A ≤ B + 1 := by omega
  have hn : B + 1 - A = 4 * H + 1 := by omega
  have hB2 : 2 ≤ B := by omega
  have hBM : (B : ℝ) ≤ 2 * M := by
    have : B ≤ 2 * M := by omega
    exact_mod_cast this
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have habel := majorQ_window_abel A B q a hAB β
  set E : ℝ := C * Real.sqrt B * (Real.log (2 * q * B)) ^ 2 +
      2 * Real.sqrt B * Real.log B + 2 + 3 * q with hE
  have hpre := majorQ_prefix_bound q a B hq1 E
    (fun b m hb hm => HC q b m B hq1 hb hB2 hm)
  rw [hn] at habel
  -- the amplification factor
  set n : ℝ := ((4 * H + 1 : ℕ) : ℝ) with hndef
  have hn5 : n ≤ 5 * h := by
    rw [hndef]; push_cast; linarith
  have hnβ : n * |β| ≤ 5 * u ^ 4 := by
    rw [hτ] at hβ
    calc n * |β| ≤ (5 * h) * (u ^ 4 / h) :=
          mul_le_mul hn5 hβ (abs_nonneg _) (by positivity)
      _ = 5 * u ^ 4 := by field_simp
  have hu4one : 1 ≤ u ^ 4 := one_le_pow₀ hu1
  have hn0 : 0 ≤ n := by rw [hndef]; positivity
  have hF : 1 + 2 * Real.pi * n * |β| ≤ 33 * u ^ 4 := by
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have h1 : Real.pi * (n * |β|) ≤ 3.15 * (5 * u ^ 4) :=
      mul_le_mul hpi.le hnβ (by positivity) (by norm_num)
    have : 2 * Real.pi * n * |β| = 2 * (Real.pi * (n * |β|)) := by ring
    rw [this]
    linarith only [h1, hu4one]
  have hF0 : 0 ≤ 1 + 2 * Real.pi * n * |β| := by positivity
  -- bounds on E
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = u ^ 400 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by rw [hVdef]; exact one_le_pow₀ hu1
  have hV0 : 0 ≤ V := by linarith only [hV1]
  have hsB : Real.sqrt B ≤ 2 * V := by
    have hB4 : (B : ℝ) ≤ (2 * V) ^ 2 := by
      calc (B : ℝ) ≤ 2 * M := hBM
        _ ≤ 4 * u ^ 800 := by rw [hM800]; linarith only [show (0 : ℝ) ≤ u ^ 800 by positivity]
        _ = (2 * V) ^ 2 := by rw [hVdef]; ring
    calc Real.sqrt B ≤ Real.sqrt ((2 * V) ^ 2) := Real.sqrt_le_sqrt hB4
      _ = 2 * V := Real.sqrt_sq (by linarith only [hV1])
  have hqB1 : 1 ≤ 2 * (q : ℝ) * B := by nlinarith only [hqR, hBR]
  have hlog0 : 0 ≤ Real.log (2 * q * B) := Real.log_nonneg hqB1
  have h4 : 4 ≤ u ^ 2 := by nlinarith only [hu2, hKpos]
  have hlogu : Real.log (2 * q * B) ≤ 806 * u := by
    have h1 : 2 * (q : ℝ) * B ≤ u ^ 806 := by
      have h2 : (2 : ℝ) * q * B ≤ 2 * u ^ 4 * (2 * M) :=
        mul_le_mul (by linarith only [hqu]) hBM (by positivity) (by positivity)
      calc _ ≤ 2 * u ^ 4 * (2 * M) := h2
        _ = 4 * u ^ 804 := by rw [hM800]; ring
        _ ≤ u ^ 2 * u ^ 804 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = u ^ 806 := by ring
    calc _ ≤ Real.log (u ^ 806) := Real.log_le_log (by linarith only [hqB1]) h1
      _ = 806 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 806 * u := by have := Real.log_le_self hupos.le; linarith only [this]
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith only [hBR])
  have hlogB : Real.log B ≤ 806 * u :=
    (Real.log_le_log (by linarith only [hBR]) (by nlinarith only [hqR, hBR])).trans hlogu
  have hs0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have hE1 : C * Real.sqrt B * (Real.log (2 * q * B)) ^ 2 ≤ C * (2 * V) * (806 * u) ^ 2 := by
    have hl2 : (Real.log (2 * q * B)) ^ 2 ≤ (806 * u) ^ 2 := pow_le_pow_left₀ hlog0 hlogu 2
    have hc : C * Real.sqrt B ≤ C * (2 * V) := mul_le_mul_of_nonneg_left hsB hC.le
    exact mul_le_mul hc hl2 (by positivity) (by positivity)
  have hE2 : 2 * Real.sqrt B * Real.log B ≤ 2 * (2 * V) * (806 * u) :=
    mul_le_mul (by linarith only [hsB]) hlogB hlogB0 (by positivity)
  have hVu : V * u ≤ V * u ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hu1]) hV0
  have hVu4 : u ^ 4 ≤ V * u ^ 2 := by
    rw [hVdef, ← pow_add]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hVu1 : 1 ≤ V * u ^ 2 := by linarith only [hVu4, hu4one]
  have hCV : 0 ≤ C * (V * u ^ 2) := by positivity
  have hEK : E ≤ K * (V * u ^ 2) := by
    have e1 : C * (2 * V) * (806 * u) ^ 2 = 1299272 * (C * (V * u ^ 2)) := by ring
    have e2 : 2 * (2 * V) * (806 * u) = 3224 * (V * u) := by ring
    have e3 : K * (V * u ^ 2) = 1300000 * (C * (V * u ^ 2)) + 3300 * (V * u ^ 2) := by
      rw [hK]; ring
    rw [hE, e3]
    rw [e1] at hE1
    rw [e2] at hE2
    linarith only [hE1, hE2, hqu, hCV, hVu, hVu1, hVu4]
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hqE : (q : ℝ) * E ≤ u ^ 4 * (K * (V * u ^ 2)) :=
    mul_le_mul hqu hEK hE0 (by positivity)
  have hqE0 : 0 ≤ (q : ℝ) * E := by positivity
  have htarget : (M : ℝ) ^ (103 / 200 : ℝ) = V * u ^ 10 * u ^ 2 := by
    rw [hu412, hVdef]; ring
  rw [htarget]
  calc _ ≤ _ := habel
    _ ≤ 2 * ((q : ℝ) * E) * (1 + 2 * Real.pi * n * |β|) :=
        mul_le_mul_of_nonneg_right (by linarith only [hpre]) hF0
    _ ≤ 2 * (u ^ 4 * (K * (V * u ^ 2))) * (33 * u ^ 4) :=
        mul_le_mul (by linarith only [hqE]) hF hF0 (by positivity)
    _ = V * u ^ 10 * (66 * K) := by ring
    _ ≤ V * u ^ 10 * u ^ 2 := mul_le_mul_of_nonneg_left hu2 (by positivity)

end KcNPS
