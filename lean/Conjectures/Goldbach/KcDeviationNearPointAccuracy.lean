import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationNearPointAccuracy.B

/-!
Near point accuracy for the one small prime Goldbach counts (GRH is a theorem, via Main).

Route.  For an interval I the counts R of the statement are differences of the truncated sums
Apre pl n X (sum over t in [1, X]); the truncated sums are monotone in X, so it suffices to
control them at a grid of about M^(kappa/2) points X.  For each X the circle method with
F = Fsgn pl X (primes up to X), G = Gw N1 N2 (primes in a window of length 5h around M) gives
Apre pl n X = integral of F G e(-n).  On the major arcs Maj P (P/h), P = M^((theta-1/2)/8),
the integral is (X+1) * coefSum n P up to a power saving (GRH: rational_pointwise_of_grh for F,
GrhProgressionError plus Abel summation for G), and coefSum n P is S n up to n^eps/sqrt P.
On the minor arcs sup |F| is a power saving (rational_pointwise_of_grh + Dirichlet).
Part (i): Bessel.  Part (ii): Hoelder with the 2s-th moment of the dual sum over the bad
targets M' -+ 2 r^d, s = 2^(d-1), bounded by Hua's lemma.
-/

namespace KcNPA

-- @@ core1

theorem core1_w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with hk
  · exact Real.log_nonneg (by exact_mod_cast hk.one_lt.le)
  · exact le_rfl

theorem core1_w_le (k : ℕ) (B : ℝ) (hB : 1 ≤ B) (hk : (k : ℝ) ≤ B) : w k ≤ Real.log B := by
  unfold w
  split_ifs with hp
  · have : (0 : ℝ) < k := by exact_mod_cast hp.pos
    exact Real.log_le_log this hk
  · exact Real.log_nonneg hB

theorem core1_Fsgn_cont (pl : Bool) (X : ℕ) : Continuous (Fsgn pl X) := by
  unfold Fsgn
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul (fourier _).continuous

theorem core1_Gw_cont (N1 N2 : ℕ) : Continuous (Gw N1 N2) := by
  unfold Gw
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul (fourier _).continuous

theorem core1_Fsgn_norm (pl : Bool) (X : ℕ) (α : AddCircle (1:ℝ)) :
    ‖Fsgn pl X α‖ ≤ ∑ t ∈ Finset.Icc 1 X, w t := by
  unfold Fsgn
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
  rw [norm_mul]
  simp [abs_of_nonneg (core1_w_nonneg t)]

theorem core1_Gw_norm (N1 N2 : ℕ) (α : AddCircle (1:ℝ)) :
    ‖Gw N1 N2 α‖ ≤ ∑ m ∈ Finset.Icc N1 N2, w m := by
  unfold Gw
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
  rw [norm_mul]
  simp [abs_of_nonneg (core1_w_nonneg t)]

theorem core1_ev_ge (a : ℝ) (ha : 0 < a) (K : ℝ) : ∀ᶠ M : ℝ in Filter.atTop, K ≤ M ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop K

theorem core1_ev_log (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ M : ℝ in Filter.atTop, 1 + Real.log (2 * M) ≤ M ^ δ := by
  have hε : 0 < δ / 2 := by linarith
  filter_upwards [core1_ev_ge (δ/2) hε (1 + 2 / (δ/2)), Filter.eventually_ge_atTop (1:ℝ)] with M h1 hM
  have hM0 : (0:ℝ) ≤ M := by linarith
  have hl := Real.log_le_rpow_div (x := 2 * M) (by linarith) hε
  rw [Real.mul_rpow (by norm_num) hM0] at hl
  have h2 : (2:ℝ) ^ (δ/2) ≤ 2 := by
    calc (2:ℝ) ^ (δ/2) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hp : 0 ≤ M ^ (δ/2) := Real.rpow_nonneg hM0 _
  have hsplit : M ^ δ = M ^ (δ/2) * M ^ (δ/2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hq : 2 ^ (δ/2) * M ^ (δ/2) / (δ/2) ≤ 2 * M ^ (δ/2) / (δ/2) := by
    apply div_le_div_of_nonneg_right _ hε.le
    exact mul_le_mul_of_nonneg_right h2 hp
  have h3 : 2 * M ^ (δ/2) / (δ/2) = (2 / (δ/2)) * M ^ (δ/2) := by ring
  have h1' : 1 ≤ M ^ (δ/2) := by
    have : 0 ≤ 2 / (δ/2) := by positivity
    linarith
  rw [hsplit]
  nlinarith

theorem core1_contain (pl : Bool) (X N1 N2 n : ℕ) (M h : ℝ) (hh : 1 ≤ h) (hX : (X:ℝ) ≤ h)
    (hn1 : M ≤ n) (hn2 : (n:ℝ) ≤ M + h) (hN1b : (N1:ℝ) < M - 2*h + 1) (hN2 : N2 = Nat.floor (M + 3*h)) : Contain pl X N1 N2 n := by
  unfold Contain
  cases pl
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · have : (N1:ℝ) + X ≤ n := by linarith
      exact_mod_cast this
    · rw [hN2]; exact Nat.le_floor (by linarith)
  · simp only [ite_true]
    constructor
    · have : (N1:ℝ) ≤ n := by linarith
      exact_mod_cast this
    · rw [hN2]; exact Nat.le_floor (by push_cast; linarith)

theorem core1_coeff (pl : Bool) (X N1 N2 n P : ℕ) (h E T : ℝ) (hC : Contain pl X N1 N2 n)
    (hdev : ‖(∫ α in Maj P ((P : ℝ) / h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
            ∂AddCircle.haarAddCircle) - (((X : ℝ) * S n : ℝ) : ℂ)‖ ≤ E)
    (hbad : T < |Apre pl n X - (X : ℝ) * S n|) :
    T - E < ‖∫ α, ((Maj P ((P:ℝ)/h))ᶜ.indicator (fun α => Fsgn pl X α * Gw N1 N2 α)) α *
      fourier (-(n:ℤ)) α ∂AddCircle.haarAddCircle‖ := by
  have hmeas : MeasurableSet (Maj P ((P:ℝ)/h))ᶜ := (GoldbachSharpMajorArcs.measurable_major _ _).compl
  have hFc : Continuous (fun α => Fsgn pl X α * Gw N1 N2 α) :=
    (core1_Fsgn_cont pl X).mul (core1_Gw_cont N1 N2)
  have hci := circle_identity pl X N1 N2 n hC
  have hint : MeasureTheory.Integrable (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α)
      AddCircle.haarAddCircle :=
    (hFc.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit := MeasureTheory.integral_add_compl
    (GoldbachSharpMajorArcs.measurable_major P ((P:ℝ)/h)) hint
  have hmin : (∫ α in (Maj P ((P:ℝ)/h))ᶜ, Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
      ∂AddCircle.haarAddCircle) = ∫ α, ((Maj P ((P:ℝ)/h))ᶜ.indicator
        (fun α => Fsgn pl X α * Gw N1 N2 α)) α * fourier (-(n:ℤ)) α ∂AddCircle.haarAddCircle := by
    rw [← MeasureTheory.integral_indicator hmeas]
    congr 1
    funext α
    rw [Set.indicator_mul_left]
  have heq : (((Apre pl n X - (X:ℝ) * S n : ℝ)) : ℂ) =
      ((∫ α in Maj P ((P:ℝ)/h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
        ∂AddCircle.haarAddCircle) - (((X:ℝ) * S n : ℝ) : ℂ)) +
      (∫ α in (Maj P ((P:ℝ)/h))ᶜ, Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
        ∂AddCircle.haarAddCircle) := by
    rw [Complex.ofReal_sub, hci, ← hsplit]; ring
  have hnorm : |Apre pl n X - (X:ℝ) * S n| ≤ E +
      ‖∫ α, ((Maj P ((P:ℝ)/h))ᶜ.indicator (fun α => Fsgn pl X α * Gw N1 N2 α)) α *
        fourier (-(n:ℤ)) α ∂AddCircle.haarAddCircle‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, heq, ← hmin]
    exact (norm_add_le _ _).trans (by linarith)
  linarith

theorem core1_l2 (pl : Bool) (X N1 N2 P : ℕ) (h Bm : ℝ)
    (hBm : ∀ α, α ∉ Maj P ((P:ℝ)/h) → ‖Fsgn pl X α‖ ≤ Bm) :
    (∫ α, ‖((Maj P ((P:ℝ)/h))ᶜ.indicator (fun α => Fsgn pl X α * Gw N1 N2 α)) α‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ Bm ^ 2 * ∑ m ∈ Finset.Icc N1 N2, w m ^ 2 := by
  have hG2 : MeasureTheory.Integrable (fun α => ‖Gw N1 N2 α‖^2) AddCircle.haarAddCircle :=
    ((core1_Gw_cont N1 N2).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← (parseval_FG pl X N1 N2).2, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => by simp only [Pi.zero_apply]; positivity) (hG2.const_mul _)
  refine Filter.Eventually.of_forall fun α => ?_
  dsimp only
  by_cases hα : α ∈ (Maj P ((P:ℝ)/h))ᶜ
  · rw [Set.indicator_of_mem hα, norm_mul, mul_pow]
    have := hBm α hα
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) this 2) (by positivity)
  · rw [Set.indicator_of_notMem hα]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem core1_Bm (Cm h V ℓ : ℝ) (P : ℕ) (hCm : 0 < Cm) (hh : 1 ≤ h) (hV : 0 < V)
    (hVP : V ≤ 2 * P) (hVh : V ≤ h ^ (1/2:ℝ)) (hℓ : 1 + Real.log h ≤ ℓ) :
    (Cm * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h) ^ 2)) ^ 2 * V ≤
      6 * Cm ^ 2 * h ^ 2 * ℓ ^ 4 := by
  have hP : (0:ℝ) < P := by linarith
  have hh0 : 0 < h := by linarith
  have hlog : 0 ≤ Real.log h := Real.log_nonneg hh
  have hℓ1 : 1 ≤ ℓ := by linarith
  have ha : (h / Real.sqrt P) ^ 2 * V ≤ 2 * h ^ 2 := by
    rw [div_pow, Real.sq_sqrt hP.le]
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    have : h ^ 2 * V ≤ h ^ 2 * (2 * P) := mul_le_mul_of_nonneg_left hVP (by positivity)
    linarith
  have hb : (h ^ (3/4:ℝ) * (1 + Real.log h) ^ 2) ^ 2 * V ≤ h ^ 2 * ℓ ^ 4 := by
    have e1 : (h ^ (3/4:ℝ)) ^ 2 = h ^ (3/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
    have e2 : h ^ (3/2:ℝ) * h ^ (1/2:ℝ) = h ^ 2 := by
      rw [← Real.rpow_add hh0]; norm_num
    have h4 : ((1 + Real.log h) ^ 2) ^ 2 ≤ ℓ ^ 4 := by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) hℓ 4
    have h32 : 0 ≤ h ^ (3/2:ℝ) := Real.rpow_nonneg hh0.le _
    rw [mul_pow, e1]
    calc h ^ (3/2:ℝ) * ((1 + Real.log h) ^ 2) ^ 2 * V
        = (h ^ (3/2:ℝ) * V) * ((1 + Real.log h) ^ 2) ^ 2 := by ring
      _ ≤ (h ^ (3/2:ℝ) * h ^ (1/2:ℝ)) * ℓ ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVh h32) h4 (by positivity) (by positivity)
      _ = h ^ 2 * ℓ ^ 4 := by rw [e2]
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hab := hsq (h / Real.sqrt P) (h ^ (3/4:ℝ) * (1 + Real.log h) ^ 2)
  have hh2 : 0 ≤ h ^ 2 := by positivity
  calc (Cm * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h) ^ 2)) ^ 2 * V
      = Cm ^ 2 * ((h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h) ^ 2) ^ 2 * V) := by ring
    _ ≤ Cm ^ 2 * (2 * ((h / Real.sqrt P) ^ 2 * V) +
          2 * ((h ^ (3/4:ℝ) * (1 + Real.log h) ^ 2) ^ 2 * V)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hab hV.le
        linarith
    _ ≤ Cm ^ 2 * (2 * (2 * h ^ 2) + 2 * (h ^ 2 * ℓ ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ 6 * Cm ^ 2 * h ^ 2 * ℓ ^ 4 := by
        have : h ^ 2 ≤ h ^ 2 * ℓ ^ 4 := le_mul_of_one_le_right hh2 hl4
        have hc : 0 ≤ Cm ^ 2 := by positivity
        nlinarith

theorem core1_arith (h u V Cm ℓ Bm Sg I lam : ℝ) (hh : 0 < h) (hu : 0 < u) (hV : 0 < V)
    (hlam : lam = h * u / 2) (hBmV : Bm ^ 2 * V ≤ 6 * Cm ^ 2 * h ^ 2 * ℓ ^ 4)
    (hSg : Sg ≤ 6 * h * ℓ ^ 2) (hI : I ≤ Bm ^ 2 * Sg) (hc6 : 144 * Cm ^ 2 * ℓ ^ 6 ≤ u ^ 3 * V) :
    I / lam ^ 2 ≤ h * u := by
  have hl : 0 < lam := by rw [hlam]; positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : I ≤ Bm ^ 2 * (6 * h * ℓ ^ 2) := hI.trans (mul_le_mul_of_nonneg_left hSg (by positivity))
  have h2 : (Bm ^ 2 * (6 * h * ℓ ^ 2)) * V ≤ (h * u * lam ^ 2) * V := by
    have e : (Bm ^ 2 * (6 * h * ℓ ^ 2)) * V = (Bm ^ 2 * V) * (6 * h * ℓ ^ 2) := by ring
    have e2 : (h * u * lam ^ 2) * V = (h ^ 3 / 4) * (u ^ 3 * V) := by rw [hlam]; ring
    rw [e, e2]
    have hh3 : 0 ≤ h ^ 3 / 4 := by positivity
    calc (Bm ^ 2 * V) * (6 * h * ℓ ^ 2) ≤ (6 * Cm ^ 2 * h ^ 2 * ℓ ^ 4) * (6 * h * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hBmV (by positivity)
      _ = (h ^ 3 / 4) * (144 * Cm ^ 2 * ℓ ^ 6) := by ring
      _ ≤ (h ^ 3 / 4) * (u ^ 3 * V) := mul_le_mul_of_nonneg_left hc6 hh3
  exact h1.trans (le_of_mul_le_mul_right h2 hV)

theorem core1_small (θ κ η CS M h : ℝ) (X : ℕ) (pl : Bool) (hCS : 0 < CS)
    (hM100 : 100 ≤ M) (hMh : M ^ θ ≤ h) (hhM : h ≤ M / 10) (hXh : (X:ℝ) ≤ h)
    (hθh : M ^ (1/2:ℝ) ≤ M ^ θ) (hMhalf : 4 ≤ M ^ (1/2:ℝ))
    (hℓ8 : 1 + Real.log (2 * M) ≤ M ^ (1/8:ℝ)) (hM5 : 1 + 2*CS ≤ M ^ (θ - κ - 2*η - 1/4))
    (hPle : (Pc M θ : ℝ) ≤ M ^ η) (hX : ¬ (Pc M θ) ^ 2 ≤ X)
    (hS0 : ∀ n, 0 ≤ S n) (HS : ∀ n : ℕ, 1 ≤ n → S n ≤ CS * (n : ℝ) ^ (1/4:ℝ)) :
    (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
        Even n ∧ h * M ^ (-κ) < |Apre pl n X - (X : ℝ) * S n|)).card : ℝ) ≤ h * M ^ (-κ) := by
  have hM0 : 0 < M := by linarith
  have hlog2 : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ 1 + Real.log (2 * M) := by linarith
  have hh4 : 4 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hu0 : 0 < M ^ (-κ) := Real.rpow_pos_of_pos hM0 _
  have hw : ∀ k : ℕ, (k:ℝ) ≤ 2 * M → w k ≤ 1 + Real.log (2 * M) :=
    fun k hk => (core1_w_le k (2*M) (by linarith) hk).trans (by linarith)
  have hXle : (X:ℝ) ≤ M ^ (2*η) := by
    have h1 : X ≤ (Pc M θ)^2 := by push Not at hX; omega
    have h2 : (X:ℝ) ≤ (Pc M θ : ℝ)^2 := by exact_mod_cast h1
    have h3 : (M ^ η)^2 = M ^ (2*η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; ring_nf
    have h4 : (Pc M θ : ℝ)^2 ≤ (M ^ η)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPle 2
    linarith
  have hl2 : (1 + Real.log (2 * M))^2 ≤ M ^ (1/4:ℝ) := by
    have := pow_le_pow_left₀ (by linarith) hℓ8 2
    have e : (M ^ (1/8:ℝ))^2 = M ^ (1/4:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    linarith
  have h2M : (2*M) ^ (1/4:ℝ) ≤ 2 * M ^ (1/4:ℝ) := by
    rw [Real.mul_rpow (by norm_num) hM0.le]
    have : (2:ℝ) ^ (1/4:ℝ) ≤ 2 := by
      calc (2:ℝ) ^ (1/4:ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hM0.le _)
  have hexp : M ^ (2*η) * M ^ (θ - κ - 2*η - 1/4) * M ^ (1/4:ℝ) = M ^ θ * M ^ (-κ) := by
    rw [← Real.rpow_add hM0, ← Real.rpow_add hM0, ← Real.rpow_add hM0]; ring_nf
  have hkey : ∀ n ∈ Finset.Icc (Nat.ceil M) (Nat.floor (M + h)),
      |Apre pl n X - (X:ℝ) * S n| ≤ h * M ^ (-κ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : M ≤ n := Nat.ceil_le.1 hn.1
    have hn2 : (n:ℝ) ≤ M + h := (Nat.le_floor_iff (by linarith)).1 hn.2
    have hA0 : 0 ≤ Apre pl n X :=
      Finset.sum_nonneg fun t _ => mul_nonneg (core1_w_nonneg _) (core1_w_nonneg _)
    have hA1 : Apre pl n X ≤ X * (1 + Real.log (2 * M))^2 := by
      unfold Apre
      calc _ ≤ ∑ t ∈ Finset.Icc 1 X, (1 + Real.log (2 * M))^2 := by
            apply Finset.sum_le_sum
            intro t ht
            rw [Finset.mem_Icc] at ht
            have ht' : (t:ℝ) ≤ X := by exact_mod_cast ht.2
            have hwt := hw t (by linarith)
            have hwn : w (if pl then n + t else n - t) ≤ 1 + Real.log (2 * M) := by
              apply hw
              cases pl
              · simp only [Bool.false_eq_true, ite_false]
                have : ((n - t : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
                linarith
              · simp only [ite_true]; push_cast; linarith
            rw [sq]; exact mul_le_mul hwt hwn (core1_w_nonneg _) (by linarith)
        _ = X * (1 + Real.log (2 * M))^2 := by simp
    have hS1 : S n ≤ CS * (2 * M ^ (1/4:ℝ)) := by
      have hn1' : 1 ≤ n := by
        have : (1:ℝ) ≤ n := by linarith
        exact_mod_cast this
      refine (HS n hn1').trans (mul_le_mul_of_nonneg_left ?_ hCS.le)
      exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans h2M
    have hXS0 : 0 ≤ (X:ℝ) * S n := mul_nonneg (Nat.cast_nonneg _) (hS0 n)
    have hM4 : 0 ≤ M ^ (1/4:ℝ) := Real.rpow_nonneg hM0.le _
    have hsum : (1 + Real.log (2 * M))^2 + CS * (2 * M ^ (1/4:ℝ)) ≤
        M ^ (θ - κ - 2*η - 1/4) * M ^ (1/4:ℝ) := by
      have := mul_le_mul_of_nonneg_right hM5 hM4
      linarith
    have hM2η : 0 ≤ M ^ (2*η) := Real.rpow_nonneg hM0.le _
    have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg _
    calc |Apre pl n X - (X:ℝ) * S n| ≤ Apre pl n X + (X:ℝ) * S n :=
          abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      _ ≤ X * ((1 + Real.log (2 * M))^2 + CS * (2 * M ^ (1/4:ℝ))) := by
          have := mul_le_mul_of_nonneg_left hS1 hX0
          linarith
      _ ≤ M ^ (2*η) * (M ^ (θ - κ - 2*η - 1/4) * M ^ (1/4:ℝ)) :=
          mul_le_mul hXle hsum (by positivity) hM2η
      _ = M ^ θ * M ^ (-κ) := by rw [← hexp]; ring
      _ ≤ h * M ^ (-κ) := mul_le_mul_of_nonneg_right hMh hu0.le
  have hempty : (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
      Even n ∧ h * M ^ (-κ) < |Apre pl n X - (X : ℝ) * S n|) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro n hn hc
    exact absurd (hkey n hn) (not_le.2 hc.2)
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  positivity

theorem core1_large (θ κ κd η Cm M h : ℝ) (X : ℕ) (pl : Bool) (hCm : 0 < Cm)
    (hη1 : η < 1/16) (hM100 : 100 ≤ M) (hMh : M ^ θ ≤ h) (hhM : h ≤ M / 10) (hXh : (X:ℝ) ≤ h)
    (hθh : M ^ (1/2:ℝ) ≤ M ^ θ) (hMhalf : 4 ≤ M ^ (1/2:ℝ))
    (hMκ : 2 ≤ M ^ (κd - κ)) (hℓη : 1 + Real.log (2 * M) ≤ M ^ (η/16))
    (hM6 : 144 * Cm^2 ≤ M ^ (η - 3*κ - 6*(η/16)))
    (hPge : M ^ η / 2 ≤ (Pc M θ : ℝ)) (hP1 : 1 ≤ Pc M θ) (hX : (Pc M θ) ^ 2 ≤ X)
    (Hd : ∀ (pl : Bool) (X N1 N2 n : ℕ), (Pc M θ) ^ 2 ≤ X → (X : ℝ) ≤ h → M / 2 ≤ (N1 : ℝ) →
        N1 ≤ N2 → (N2 : ℝ) ≤ N1 + 6 * h → (N2 : ℝ) ≤ 2 * M → Even n → Contain pl X N1 N2 n →
        ‖(∫ α in Maj (Pc M θ) ((Pc M θ : ℝ) / h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
            ∂AddCircle.haarAddCircle) - (((X : ℝ) * S n : ℝ) : ℂ)‖ ≤ h * M ^ (-κd))
    (Hm : ∀ (pl : Bool) (X P : ℕ) (h : ℝ), 1 ≤ P → 1 ≤ h → (X : ℝ) ≤ h →
      ∀ α, α ∉ Maj P ((P : ℝ) / h) →
        ‖Fsgn pl X α‖ ≤ Cm * (h / Real.sqrt P + h ^ (3/4 : ℝ) * (1 + Real.log h) ^ 2)) :
    (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
        Even n ∧ h * M ^ (-κ) < |Apre pl n X - (X : ℝ) * S n|)).card : ℝ) ≤ h * M ^ (-κ) := by
  have hM0 : 0 < M := by linarith
  have hlog2 : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ 1 + Real.log (2 * M) := by linarith
  have hh4 : 4 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hu0 : 0 < M ^ (-κ) := Real.rpow_pos_of_pos hM0 _
  have hw : ∀ k : ℕ, (k:ℝ) ≤ 2 * M → w k ≤ 1 + Real.log (2 * M) :=
    fun k hk => (core1_w_le k (2*M) (by linarith) hk).trans (by linarith)
  have hXr : (X:ℝ) ≤ h := hXh
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, N1 = Nat.ceil (M - 2*h) := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ, N2 = Nat.floor (M + 3*h) := ⟨_, rfl⟩
  have hN1a : M - 2*h ≤ N1 := by rw [hN1]; exact Nat.le_ceil _
  have hN1b : (N1:ℝ) < M - 2*h + 1 := by rw [hN1]; exact Nat.ceil_lt_add_one (by linarith)
  have hN2a : (N2:ℝ) ≤ M + 3*h := by rw [hN2]; exact Nat.floor_le (by linarith)
  have hN2b : M + 3*h < N2 + 1 := by rw [hN2]; exact Nat.lt_floor_add_one _
  have hN12 : N1 ≤ N2 := by
    have : (N1:ℝ) ≤ N2 := by linarith
    exact_mod_cast this
  obtain ⟨P, hPd⟩ : ∃ P : ℕ, P = Pc M θ := ⟨_, rfl⟩
  rw [← hPd] at hX hP1 hPge
  have hmeas : MeasurableSet (Maj P ((P:ℝ)/h))ᶜ := (GoldbachSharpMajorArcs.measurable_major _ _).compl
  have hFc : Continuous (fun α => Fsgn pl X α * Gw N1 N2 α) :=
    (core1_Fsgn_cont pl X).mul (core1_Gw_cont N1 N2)
  obtain ⟨f, hf⟩ : ∃ f : AddCircle (1:ℝ) → ℂ,
      f = (Maj P ((P:ℝ)/h))ᶜ.indicator (fun α => Fsgn pl X α * Gw N1 N2 α) := ⟨_, rfl⟩
  have hfm : Measurable f := by rw [hf]; exact hFc.measurable.indicator hmeas
  have hfB : ∀ x, ‖f x‖ ≤ (∑ t ∈ Finset.Icc 1 X, w t) * ∑ m ∈ Finset.Icc N1 N2, w m := by
    intro x
    rw [hf]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul]
    exact mul_le_mul (core1_Fsgn_norm _ _ _) (core1_Gw_norm _ _ _) (norm_nonneg _)
      (Finset.sum_nonneg fun t _ => core1_w_nonneg t)
  obtain ⟨lam, hlamd⟩ : ∃ lam : ℝ, lam = h * M ^ (-κ) / 2 := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamd]; positivity
  have hBes := bessel_count f _ hfm hfB (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))) lam hlam
  have hκd' : h * M ^ (-κd) ≤ lam := by
    have e : M ^ (-κ) = M ^ (κd - κ) * M ^ (-κd) := by
      rw [← Real.rpow_add hM0]; ring_nf
    have h1 : 2 * M ^ (-κd) ≤ M ^ (-κ) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hMκ (Real.rpow_nonneg hM0.le _)
    rw [hlamd]; nlinarith
  have hXP : (Pc M θ) ^ 2 ≤ X := by rw [← hPd]; exact hX
  have hc1 : M / 2 ≤ (N1:ℝ) := by linarith
  have hc2 : (N2:ℝ) ≤ N1 + 6 * h := by linarith
  have hc3 : (N2:ℝ) ≤ 2 * M := by linarith
  have hsub : (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
      Even n ∧ h * M ^ (-κ) < |Apre pl n X - (X : ℝ) * S n|) ⊆
      (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun k : ℕ =>
        lam < ‖∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle‖) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hnI, hev, hbad⟩ := hn
    refine ⟨hnI, ?_⟩
    have hn' := Finset.mem_Icc.1 hnI
    have hn1 : M ≤ n := Nat.ceil_le.1 hn'.1
    have hn2 : (n:ℝ) ≤ M + h := (Nat.le_floor_iff (by linarith)).1 hn'.2
    have hC : Contain pl X N1 N2 n :=
      core1_contain pl X N1 N2 n M h (by linarith) hXr hn1 hn2 hN1b hN2
    have hdev := Hd pl X N1 N2 n hXP hXr hc1 hN12 hc2 hc3 hev hC
    rw [← hPd] at hdev
    have hco := core1_coeff pl X N1 N2 n P h _ _ hC hdev hbad
    rw [hf]
    have : lam ≤ h * M ^ (-κ) - h * M ^ (-κd) := by rw [hlamd] at hκd' ⊢; linarith
    exact lt_of_le_of_lt this hco
  have hl2 := core1_l2 pl X N1 N2 P h _ (fun α hα => Hm pl X P h hP1 (by linarith) hXr α hα)
  rw [← hf] at hl2
  have hSg : ∑ m ∈ Finset.Icc N1 N2, w m ^ 2 ≤ 6 * h * (1 + Real.log (2 * M)) ^ 2 := by
    calc _ ≤ ∑ m ∈ Finset.Icc N1 N2, (1 + Real.log (2 * M)) ^ 2 := by
          apply Finset.sum_le_sum
          intro m hm
          have hm2 : (m:ℝ) ≤ N2 := by exact_mod_cast (Finset.mem_Icc.1 hm).2
          exact pow_le_pow_left₀ (core1_w_nonneg m) (hw m (by linarith)) 2
      _ = ((N2 + 1 - N1 : ℕ) : ℝ) * (1 + Real.log (2 * M)) ^ 2 := by simp [Nat.card_Icc]
      _ ≤ 6 * h * (1 + Real.log (2 * M)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.cast_sub (by omega)]
          push_cast
          linarith
  have hVh : M ^ η ≤ h ^ (1/2:ℝ) := by
    have h1 : M ^ η ≤ M ^ (1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : M ^ (1/4:ℝ) = (M ^ (1/2:ℝ)) ^ (1/2:ℝ) := by
      rw [← Real.rpow_mul hM0.le]; norm_num
    have h3 : (M ^ (1/2:ℝ)) ^ (1/2:ℝ) ≤ h ^ (1/2:ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) (by linarith) (by norm_num)
    linarith
  have hℓh : 1 + Real.log h ≤ 1 + Real.log (2 * M) := by
    have := Real.log_le_log hh0 (show h ≤ 2 * M by linarith)
    linarith
  have hVpos : 0 < M ^ η := Real.rpow_pos_of_pos hM0 _
  have hBmV := core1_Bm Cm h (M ^ η) (1 + Real.log (2 * M)) P hCm (by linarith) hVpos
    (by linarith) hVh hℓh
  have hc6 : 144 * Cm ^ 2 * (1 + Real.log (2 * M)) ^ 6 ≤ (M ^ (-κ)) ^ 3 * M ^ η := by
    have h1 : (1 + Real.log (2 * M)) ^ 6 ≤ (M ^ (η/16)) ^ 6 := pow_le_pow_left₀ (by linarith) hℓη 6
    have e1 : (M ^ (η/16)) ^ 6 = M ^ (6 * (η/16)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; ring_nf
    have e2 : (M ^ (-κ)) ^ 3 * M ^ η = M ^ (η - 3*κ - 6*(η/16)) * M ^ (6 * (η/16)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0, ← Real.rpow_add hM0]
      ring_nf
    rw [e2, ← e1]
    exact mul_le_mul hM6 h1 (by positivity) (Real.rpow_nonneg hM0.le _)
  have hfin := core1_arith h (M ^ (-κ)) (M ^ η) Cm (1 + Real.log (2 * M)) _ _ _ lam hh0 hu0 hVpos
    hlamd hBmV hSg hl2 hc6
  calc (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
          Even n ∧ h * M ^ (-κ) < |Apre pl n X - (X : ℝ) * S n|)).card : ℝ)
      ≤ (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun k : ℕ =>
        lam < ‖∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle‖)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := hBes
    _ ≤ h * M ^ (-κ) := hfin


/-- Part (i) for one truncated count: power saving threshold and count. -/
theorem core_window (θ : ℝ) (hθ1 : 1/2 < θ) (hθ2 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M0 : ℝ, ∀ (M h : ℝ), M0 ≤ M → M ^ θ ≤ h → h ≤ M / 10 →
      ∀ (X : ℕ), (X : ℝ) ≤ h → ∀ pl : Bool,
        (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
            Even n ∧ h * M ^ (-κ) < |Apre pl n X - (X : ℝ) * S n|)).card : ℝ) ≤ h * M ^ (-κ) := by
  obtain ⟨κd, hκd, Md, Hd⟩ := major_dev θ hθ1 hθ2
  obtain ⟨hS0, hSb⟩ := S_bounds
  obtain ⟨CS, hCS, HS⟩ := hSb (1/4) (by norm_num)
  obtain ⟨Cm, hCm, Hm⟩ := minor_sup
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (θ - 1/2)/8 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < 1/16 := by rw [hη]; linarith
  have hθη : θ = 1/2 + 8 * η := by rw [hη]; ring
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (κd/2) (η/16) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min (by linarith) (by linarith)
  have hκ1 : κ ≤ κd/2 := by rw [hκ]; exact min_le_left _ _
  have hκ2 : κ ≤ η/16 := by rw [hκ]; exact min_le_right _ _
  have hev := (Filter.eventually_ge_atTop (max Md 100)).and
    ((core1_ev_ge η hη0 2).and
    ((core1_ev_ge (κd - κ) (by linarith) 2).and
    ((core1_ev_log (1/8) (by norm_num) (by norm_num)).and
    ((core1_ev_ge (θ - κ - 2*η - 1/4) (by linarith) (1 + 2*CS)).and
    ((core1_ev_log (η/16) (by linarith) (by linarith)).and
    ((core1_ev_ge (η - 3*κ - 6*(η/16)) (by linarith) (144 * Cm^2)).and
    (core1_ev_ge (1/2) (by norm_num) 4)))))))
  obtain ⟨M0, H0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨κ, hκ0, M0, ?_⟩
  intro M h hM hMh hhM X hXh pl
  obtain ⟨hM1, hMη, hMκ, hℓ8, hM5, hℓη, hM6, hMhalf⟩ := H0 M hM
  have hMd : Md ≤ M := le_trans (le_max_left _ _) hM1
  have hM100 : (100:ℝ) ≤ M := le_trans (le_max_right _ _) hM1
  have hM0 : 0 < M := by linarith
  have hlog2 : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ 1 + Real.log (2 * M) := by linarith
  have hθh : M ^ (1/2:ℝ) ≤ M ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1.le
  have hh4 : 4 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hu0 : 0 < M ^ (-κ) := Real.rpow_pos_of_pos hM0 _
  have hw : ∀ k : ℕ, (k:ℝ) ≤ 2 * M → w k ≤ 1 + Real.log (2 * M) :=
    fun k hk => (core1_w_le k (2*M) (by linarith) hk).trans (by linarith)
  have hPle : (Pc M θ : ℝ) ≤ M ^ η := by
    unfold Pc; rw [← hη]; exact Nat.floor_le (Real.rpow_nonneg hM0.le _)
  have hPge : M ^ η / 2 ≤ (Pc M θ : ℝ) := by
    unfold Pc; rw [← hη]; have := Nat.lt_floor_add_one (M ^ η); linarith
  have hP1 : 1 ≤ Pc M θ := by
    have : (1:ℝ) ≤ Pc M θ := by linarith
    exact_mod_cast this
  by_cases hX : (Pc M θ) ^ 2 ≤ X
  · exact core1_large θ κ κd η Cm M h X pl hCm hη1 hM100 hMh hhM hXh hθh hMhalf hMκ hℓη hM6
      hPge hP1 hX (Hd M h hMd hMh hhM) Hm
  · exact core1_small θ κ η CS M h X pl hCS hM100 hMh hhM hXh hθh hMhalf hℓ8 hM5 hPle hX hS0 HS

-- @@ core2

theorem core2_large (C δ : ℝ) (hδ : 0 < δ) :
    ∃ M0 : ℝ, 1 ≤ M0 ∧ ∀ x : ℝ, M0 ≤ x → C ≤ x ^ δ := by
  refine ⟨max 1 (|C| ^ (1/δ)), le_max_left _ _, fun x hx => ?_⟩
  have h1 : |C| ^ (1/δ) ≤ x := le_trans (le_max_right _ _) hx
  calc C ≤ |C| := le_abs_self C
    _ = (|C| ^ (1/δ)) ^ δ := by
        rw [← Real.rpow_mul (abs_nonneg C), one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    _ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le

theorem core2_logpow (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ k ≤ C * x ^ δ := by
  set e : ℝ := δ / (k + 1) with he
  have he0 : 0 < e := by positivity
  refine ⟨(1 + 1/e) ^ k, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx he0.le
  have h1 : 1 + Real.log x ≤ (1 + 1/e) * x ^ e := by
    have h2 := Real.log_le_rpow_div hx0.le he0
    have h3 : x ^ e / e = (1/e) * x ^ e := by ring
    have h4 : 0 ≤ 1/e := by positivity
    nlinarith
  have hek : e * k ≤ δ := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc (1 + Real.log x) ^ k ≤ ((1 + 1/e) * x ^ e) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = (1 + 1/e) ^ k * x ^ (e * k) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ e), ← Real.rpow_mul hx0.le]
    _ ≤ (1 + 1/e) ^ k * x ^ δ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hek) (by positivity)

theorem core2_sol (s d M' N : ℕ) (pl : Bool) (R : Finset ℕ) (hR : R ⊆ Finset.Icc 1 N)
    (hle : ∀ r ∈ R, 2 * r ^ d ≤ M') :
    solCount s (R.image (fun r => if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)) id ≤
      solCount s (Finset.Icc 1 N) (fun x => x ^ d) := by
  classical
  set g : ℕ → ℕ := fun r => if pl then M' + 2 * r ^ d else M' - 2 * r ^ d with hg
  set c : ℤ := if pl then (2:ℤ) else -2 with hc
  have hc0 : c ≠ 0 := by rw [hc]; split_ifs <;> norm_num
  have hgz : ∀ r ∈ R, ((g r : ℕ) : ℤ) = (M' : ℤ) + c * ((r : ℤ) ^ d) := by
    intro r hr
    cases pl
    · simp only [hg, hc, Bool.false_eq_true, ite_false]
      push_cast [hle r hr]
      ring
    · simp only [hg, hc, ite_true]
      push_cast
      ring
  let ginv : ℕ → ℕ := fun n => if h : ∃ r ∈ R, g r = n then h.choose else 0
  have hginv : ∀ n ∈ R.image g, ginv n ∈ R ∧ g (ginv n) = n := by
    intro n hn
    have h : ∃ r ∈ R, g r = n := by simpa using hn
    simp only [ginv]
    rw [dif_pos h]
    exact h.choose_spec
  unfold solCount
  refine Finset.card_le_card_of_injOn
    (fun xy => ((fun i => ginv (xy.1 i)), (fun i => ginv (xy.2 i)))) ?_ ?_
  · intro xy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Fintype.mem_piFinset] at hxy ⊢
    obtain ⟨⟨h1, h2⟩, hsum⟩ := hxy
    refine ⟨⟨fun i => hR (hginv _ (h1 i)).1, fun i => hR (hginv _ (h2 i)).1⟩, ?_⟩
    have e1 : ∀ i, ((xy.1 i : ℕ) : ℤ) = (M' : ℤ) + c * ((ginv (xy.1 i) : ℤ) ^ d) := by
      intro i
      have := hgz _ (hginv _ (h1 i)).1
      rwa [(hginv _ (h1 i)).2] at this
    have e2 : ∀ i, ((xy.2 i : ℕ) : ℤ) = (M' : ℤ) + c * ((ginv (xy.2 i) : ℤ) ^ d) := by
      intro i
      have := hgz _ (hginv _ (h2 i)).1
      rwa [(hginv _ (h2 i)).2] at this
    have hz : ((∑ i, xy.1 i : ℕ) : ℤ) = ((∑ i, xy.2 i : ℕ) : ℤ) := by
      simpa using congrArg (Nat.cast (R := ℤ)) hsum
    push_cast at hz
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hz
    have hz2 : c * ∑ i, ((ginv (xy.1 i) : ℤ) ^ d) = c * ∑ i, ((ginv (xy.2 i) : ℤ) ^ d) := by
      linarith
    have hz3 := mul_left_cancel₀ hc0 hz2
    exact_mod_cast hz3
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Fintype.mem_piFinset] at hp hq
    simp only [Prod.mk.injEq, funext_iff] at hpq
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [← (hginv _ (hp.1.1 i)).2, ← (hginv _ (hq.1.1 i)).2, hpq.1 i]
    · rw [← (hginv _ (hp.1.2 i)).2, ← (hginv _ (hq.1.2 i)).2, hpq.2 i]

theorem core2_w (m : ℕ) (B : ℝ) (hm : (m:ℝ) ≤ B) (hB : 1 ≤ B) :
    0 ≤ w m ∧ w m ≤ Real.log B := by
  unfold w
  split_ifs with hp
  · have h2 : (2:ℝ) ≤ m := by exact_mod_cast hp.two_le
    exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) hm⟩
  · exact ⟨le_rfl, Real.log_nonneg hB⟩

theorem core2_contF (pl : Bool) (X : ℕ) : Continuous (Fsgn pl X) := by
  unfold Fsgn
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (fourier _).continuous

theorem core2_contG (N1 N2 : ℕ) : Continuous (Gw N1 N2) := by
  unfold Gw
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (fourier _).continuous

theorem core2_coef (pl : Bool) (X N1 N2 n : ℕ) (hC : Contain pl X N1 N2 n)
    (A : Set (AddCircle (1:ℝ))) (hA : MeasurableSet A) :
    (∫ α, Set.indicator Aᶜ (fun α => Fsgn pl X α * Gw N1 N2 α) α * fourier (-(n:ℤ)) α
        ∂AddCircle.haarAddCircle) =
      ((Apre pl n X : ℝ) : ℂ) - ∫ α in A, Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
        ∂AddCircle.haarAddCircle := by
  have hcont : Continuous (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α) :=
    ((core2_contF pl X).mul (core2_contG N1 N2)).mul (fourier _).continuous
  have hint : MeasureTheory.Integrable (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α)
      AddCircle.haarAddCircle :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (fun α => Set.indicator Aᶜ (fun α => Fsgn pl X α * Gw N1 N2 α) α * fourier (-(n:ℤ)) α)
      = Set.indicator Aᶜ (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α) := by
    funext α
    exact (Set.indicator_mul_left _ _ _).symm
  rw [h1, MeasureTheory.integral_indicator hA.compl, circle_identity pl X N1 N2 n hC,
    ← MeasureTheory.integral_add_compl hA hint]
  ring

theorem core2_Gw_norm (N1 N2 : ℕ) (B : ℝ) (hN : (N2:ℝ) ≤ B) (hB : 1 ≤ B)
    (α : AddCircle (1:ℝ)) :
    ‖Gw N1 N2 α‖ ≤ ((N2 + 1 - N1 : ℕ) : ℝ) * Real.log B := by
  unfold Gw
  calc _ ≤ ∑ m ∈ Finset.Icc N1 N2, ‖((w m : ℝ) : ℂ) * fourier (m:ℤ) α‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc N1 N2, Real.log B := by
        apply Finset.sum_le_sum
        intro m hm
        have hm2 : (m:ℝ) ≤ B := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hN
        obtain ⟨h0, h1⟩ := core2_w m B hm2 hB
        rw [norm_mul]
        simp [abs_of_nonneg h0]
        exact h1
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

theorem core2_sumsq (N1 N2 : ℕ) (B : ℝ) (hN : (N2:ℝ) ≤ B) (hB : 1 ≤ B) :
    ∑ m ∈ Finset.Icc N1 N2, w m ^ 2 ≤ ((N2 + 1 - N1 : ℕ) : ℝ) * Real.log B ^ 2 := by
  calc _ ≤ ∑ m ∈ Finset.Icc N1 N2, Real.log B ^ 2 := by
        apply Finset.sum_le_sum
        intro m hm
        have hm2 : (m:ℝ) ≤ B := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hN
        obtain ⟨h0, h1⟩ := core2_w m B hm2 hB
        exact pow_le_pow_left₀ h0 h1 2
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

theorem core2_Apre (pl : Bool) (n X : ℕ) (B : ℝ) (hB : 1 ≤ B) (hX : ((n + X : ℕ) : ℝ) ≤ B) :
    0 ≤ Apre pl n X ∧ Apre pl n X ≤ X * Real.log B ^ 2 := by
  have key : ∀ t ∈ Finset.Icc 1 X, 0 ≤ w t * w (if pl then n + t else n - t) ∧
      w t * w (if pl then n + t else n - t) ≤ Real.log B ^ 2 := by
    intro t ht
    have ht2 := (Finset.mem_Icc.mp ht).2
    have ht3 : t ≤ n + X := by omega
    have h1 : (t:ℝ) ≤ B := le_trans (by exact_mod_cast ht3) hX
    have ht4 : (if pl then n + t else n - t) ≤ n + X := by split_ifs <;> omega
    have h2 : ((if pl then n + t else n - t : ℕ) : ℝ) ≤ B := le_trans (by exact_mod_cast ht4) hX
    obtain ⟨a0, a1⟩ := core2_w t B h1 hB
    obtain ⟨b0, b1⟩ := core2_w _ B h2 hB
    exact ⟨mul_nonneg a0 b0, by rw [sq]; exact mul_le_mul a1 b1 b0 (le_trans a0 a1)⟩
  unfold Apre
  refine ⟨Finset.sum_nonneg fun t ht => (key t ht).1, ?_⟩
  calc _ ≤ ∑ t ∈ Finset.Icc 1 X, Real.log B ^ 2 := Finset.sum_le_sum fun t ht => (key t ht).2
    _ = _ := by simp

theorem core2_n (M' r d : ℕ) (h' : ℝ) (pl : Bool) (hev : Even M')
    (hr : 2 * (r:ℝ) ^ d ≤ h' / 4) (hh : h' ≤ (M':ℝ) / 10) :
    2 * r ^ d ≤ M' ∧ Even (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) ∧
      (M':ℝ) - h' / 4 ≤ ((if pl then M' + 2 * r ^ d else M' - 2 * r ^ d : ℕ) : ℝ) ∧
      ((if pl then M' + 2 * r ^ d else M' - 2 * r ^ d : ℕ) : ℝ) ≤ (M':ℝ) + h' / 4 := by
  have h0 : (0:ℝ) ≤ 2 * (r:ℝ) ^ d := by positivity
  have hle : 2 * r ^ d ≤ M' := by
    have : (2 * (r:ℝ) ^ d) ≤ (M':ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hle, ?_, ?_⟩
  · cases pl
    · simp only [Bool.false_eq_true, ite_false]
      exact hev.tsub (even_two_mul _)
    · simp only [ite_true]
      exact hev.add (even_two_mul _)
  · cases pl
    · simp only [Bool.false_eq_true, ite_false]
      push_cast [hle]
      constructor <;> linarith
    · simp only [ite_true]
      push_cast
      constructor <;> linarith

theorem core2_contain (pl : Bool) (X n : ℕ) (x h' : ℝ) (hx2 : 2 * h' ≤ x) (hh2 : 2 ≤ h')
    (hX : (X:ℝ) ≤ h') (hn1 : x - h' / 4 ≤ n) (hn2 : (n:ℝ) ≤ x + h' / 4) :
    Contain pl X ⌈x - 2 * h'⌉₊ ⌊x + 3 * h'⌋₊ n := by
  have hc1 : ((⌈x - 2 * h'⌉₊ : ℕ) : ℝ) < x - 2 * h' + 1 := Nat.ceil_lt_add_one (by linarith)
  have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg X
  unfold Contain
  cases pl
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · have : ((⌈x - 2 * h'⌉₊ + X : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    · exact Nat.le_floor (by linarith)
  · simp only [ite_true]
    constructor
    · exact Nat.ceil_le.mpr (by linarith)
    · exact Nat.le_floor (by push_cast; linarith)

theorem core2_sqrtP (y : ℝ) (hy : 1 ≤ y) : Real.sqrt y ≤ 2 * Real.sqrt (⌊y⌋₊ : ℝ) := by
  have h1 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h2 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hy)
  have h3 : y ≤ 4 * (⌊y⌋₊ : ℝ) := by linarith
  calc Real.sqrt y ≤ Real.sqrt (4 * (⌊y⌋₊ : ℝ)) := Real.sqrt_le_sqrt h3
    _ = 2 * Real.sqrt (⌊y⌋₊ : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

theorem core2_minorF (θ : ℝ) (hθ1 : 1/2 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (pl : Bool) (X : ℕ) (x h' : ℝ), 1 ≤ x → x ^ θ ≤ h' → h' ≤ x →
      (X : ℝ) ≤ h' → ∀ α, α ∉ Maj (Pc x θ) ((Pc x θ : ℝ) / h') →
        ‖Fsgn pl X α‖ ≤ C * h' * x ^ (-((θ - 1/2) / 8 / 2)) * (1 + Real.log x) ^ 2 := by
  obtain ⟨Cm, hCm, Hmin⟩ := minor_sup
  refine ⟨3 * Cm, by positivity, ?_⟩
  intro pl X x h' hx hh1 hh2 hX α hα
  set a : ℝ := (θ - 1/2) / 8 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hx0 : 0 < x := by linarith
  have hxθ : 1 ≤ x ^ θ := Real.one_le_rpow hx (by linarith)
  have hh0 : 1 ≤ h' := le_trans hxθ hh1
  have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx ha0.le
  have hP1 : 1 ≤ Pc x θ := by
    unfold Pc
    exact Nat.le_floor (by rw [← ha]; simpa using hxa1)
  have hsq : x ^ (a/2) ≤ 2 * Real.sqrt (Pc x θ : ℝ) := by
    have e : x ^ (a/2) = Real.sqrt (x ^ a) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      ring_nf
    rw [e]
    unfold Pc
    exact core2_sqrtP _ hxa1
  have hxa : 0 < x ^ (a/2) := Real.rpow_pos_of_pos hx0 _
  have hq : x ^ (-(a/2)) = (x ^ (a/2))⁻¹ := Real.rpow_neg hx0.le _
  have H := Hmin pl X (Pc x θ) h' hP1 hh0 hX α hα
  set L := 1 + Real.log x with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith [Real.log_nonneg hx]
  have hs : 0 < Real.sqrt (Pc x θ : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast hP1
  have e1 : h' / Real.sqrt (Pc x θ) ≤ 2 * h' * x ^ (-(a/2)) := by
    rw [hq, div_le_iff₀ hs]
    have h3 : 0 ≤ h' * (x ^ (a/2))⁻¹ := by positivity
    calc h' = h' * (x ^ (a/2))⁻¹ * x ^ (a/2) := by field_simp
      _ ≤ h' * (x ^ (a/2))⁻¹ * (2 * Real.sqrt (Pc x θ)) := mul_le_mul_of_nonneg_left hsq h3
      _ = _ := by ring
  have e2 : h' ^ (3/4 : ℝ) ≤ h' * x ^ (-(a/2)) := by
    have hp : 0 < h' := by linarith
    rw [show (3/4:ℝ) = 1 + (-1/4) by norm_num, Real.rpow_add hp, Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc h' ^ (-1/4:ℝ) ≤ (x ^ θ) ^ (-1/4:ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hh1 (by norm_num)
      _ = x ^ (θ * (-1/4)) := by rw [← Real.rpow_mul hx0.le]
      _ ≤ x ^ (-(a/2)) := Real.rpow_le_rpow_of_exponent_le hx (by rw [ha]; linarith)
  have e3 : (1 + Real.log h') ^ 2 ≤ L ^ 2 := by
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hh0])
    rw [hL]
    linarith [Real.log_le_log (by linarith) hh2]
  have e4 : h' ^ (3/4 : ℝ) * (1 + Real.log h') ^ 2 ≤ h' * x ^ (-(a/2)) * L ^ 2 :=
    mul_le_mul e2 e3 (by positivity) (by positivity)
  have e5 : 2 * h' * x ^ (-(a/2)) ≤ 2 * h' * x ^ (-(a/2)) * L ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
  calc ‖Fsgn pl X α‖ ≤ Cm * (h' / Real.sqrt (Pc x θ) + h' ^ (3/4 : ℝ) * (1 + Real.log h') ^ 2) := H
    _ ≤ Cm * (2 * h' * x ^ (-(a/2)) * L ^ 2 + h' * x ^ (-(a/2)) * L ^ 2) := by
        gcongr
        linarith
    _ = 3 * Cm * h' * x ^ (-(a/2)) * L ^ 2 := by ring

theorem core2_I1 (pl : Bool) (X N1 N2 : ℕ) (A : Set (AddCircle (1:ℝ))) (x h' L : ℝ)
    (hx1 : 1 ≤ x) (hX : (X:ℝ) ≤ h') (hh : 0 < h') (hhx : h' ≤ x) (hN2x : (N2:ℝ) ≤ 2 * x)
    (hcard : ((N2 + 1 - N1 : ℕ) : ℝ) ≤ 6 * h') (hl0 : 0 ≤ Real.log (2 * x))
    (hl : Real.log (2 * x) ≤ L) :
    (∫ α, ‖Set.indicator Aᶜ (fun α => Fsgn pl X α * Gw N1 N2 α) α‖ ∂AddCircle.haarAddCircle)
      ≤ 3 * h' * L ^ 2 := by
  have hlog2x2 : Real.log (2 * x) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hcFG : Continuous (fun α => ‖Fsgn pl X α * Gw N1 N2 α‖) :=
    ((core2_contF pl X).mul (core2_contG N1 N2)).norm
  have hint : MeasureTheory.Integrable (fun α => ‖Fsgn pl X α * Gw N1 N2 α‖)
      AddCircle.haarAddCircle :=
    hcFG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : (∫ α, ‖Set.indicator Aᶜ (fun α => Fsgn pl X α * Gw N1 N2 α) α‖
      ∂AddCircle.haarAddCircle) ≤
      ∫ α, ‖Fsgn pl X α * Gw N1 N2 α‖ ∂AddCircle.haarAddCircle := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun α => norm_nonneg _
    · exact hint
    · exact Filter.Eventually.of_forall fun α => norm_indicator_le_norm_self _ _
  have e2 := l1_product pl X N1 N2
  have e3 : ∑ t ∈ Finset.Icc 1 X, w t ^ 2 ≤ h' * L ^ 2 := by
    have := core2_sumsq 1 X (2 * x) (by linarith) (by linarith)
    have e : ((X + 1 - 1 : ℕ) : ℝ) = X := by simp
    rw [e] at this
    calc _ ≤ (X:ℝ) * Real.log (2 * x) ^ 2 := this
      _ ≤ h' * L ^ 2 := mul_le_mul hX hlog2x2 (by positivity) hh.le
  have e4 : ∑ m ∈ Finset.Icc N1 N2, w m ^ 2 ≤ 6 * h' * L ^ 2 := by
    have := core2_sumsq N1 N2 (2 * x) hN2x (by linarith)
    calc _ ≤ ((N2 + 1 - N1 : ℕ) : ℝ) * Real.log (2 * x) ^ 2 := this
      _ ≤ 6 * h' * L ^ 2 := mul_le_mul hcard hlog2x2 (by positivity) (by positivity)
  have e5 : Real.sqrt (∑ t ∈ Finset.Icc 1 X, w t ^ 2) *
      Real.sqrt (∑ m ∈ Finset.Icc N1 N2, w m ^ 2) ≤ 3 * h' * L ^ 2 := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun t _ => sq_nonneg _)]
    have e6 : (∑ t ∈ Finset.Icc 1 X, w t ^ 2) * (∑ m ∈ Finset.Icc N1 N2, w m ^ 2) ≤
        (3 * h' * L ^ 2) ^ 2 := by
      calc _ ≤ (h' * L ^ 2) * (6 * h' * L ^ 2) :=
            mul_le_mul e3 e4 (Finset.sum_nonneg fun t _ => sq_nonneg _) (by positivity)
        _ ≤ (3 * h' * L ^ 2) ^ 2 := by
            have : 0 ≤ (h' * L ^ 2) ^ 2 := sq_nonneg _
            nlinarith
    calc _ ≤ Real.sqrt ((3 * h' * L ^ 2) ^ 2) := Real.sqrt_le_sqrt e6
      _ = 3 * h' * L ^ 2 := Real.sqrt_sq (by positivity)
  linarith only [e1, e2, e5]

theorem core2_alg (m : ℕ) (lam card I1 B sol W Y h' L q z p CF CH : ℝ)
    (hdual : (lam * card) ^ (m + 1) ≤ I1 ^ m * B * sol)
    (hI0 : 0 ≤ I1) (hI1 : I1 ≤ 3 * h' * L ^ 2) (hB : B = 6 * CF * h' ^ 2 * q * L ^ 3)
    (hsol0 : 0 ≤ sol) (hsol : sol ≤ CH * W) (hW : h' * W = 8 * ((2 * Y) ^ (m + 1) * z))
    (hlam : lam = h' * p / 2) (hK : 3 ^ m * 6 * 8 * CF * CH * L ^ (2 * m + 3) * q * z ≤
      (p ^ 2 / 4) ^ (m + 1))
    (hlam0 : 0 < lam) (hcard : 0 ≤ card) (hh : 0 < h') (hCF : 0 ≤ CF) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (hY : 0 < Y) (hp : 0 < p) :
    card ≤ Y * p := by
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have e1 : I1 ^ m * B * sol ≤ (3 * h' * L ^ 2) ^ m * B * (CH * W) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hI0 hI1 m) hB0) hsol hsol0
    exact mul_nonneg (pow_nonneg (by positivity) _) hB0
  have e2 : (3 * h' * L ^ 2) ^ m * B * (CH * W) =
      (3 ^ m * 6 * 8 * CF * CH * L ^ (2 * m + 3) * q * z) * (h' ^ (m + 1) * (2 * Y) ^ (m + 1)) := by
    calc (3 * h' * L ^ 2) ^ m * B * (CH * W) =
        (3 * h' * L ^ 2) ^ m * (6 * CF * h' * q * L ^ 3 * CH) * (h' * W) := by rw [hB]; ring
      _ = _ := by rw [hW]; ring
  have e3 : (3 ^ m * 6 * 8 * CF * CH * L ^ (2 * m + 3) * q * z) * (h' ^ (m + 1) * (2 * Y) ^ (m + 1))
      ≤ (p ^ 2 / 4) ^ (m + 1) * (h' ^ (m + 1) * (2 * Y) ^ (m + 1)) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have e4 : (p ^ 2 / 4) ^ (m + 1) * (h' ^ (m + 1) * (2 * Y) ^ (m + 1)) =
      (lam * (Y * p)) ^ (m + 1) := by
    rw [← mul_pow, ← mul_pow, hlam]
    congr 1
    ring
  have e5 : (lam * card) ^ (m + 1) ≤ (lam * (Y * p)) ^ (m + 1) := by
    rw [← e4]
    linarith only [hdual, e1, e2, e3]
  have e6 : lam * card ≤ lam * (Y * p) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp e5
  exact le_of_mul_le_mul_left e6 hlam0

theorem core2_asym (m : ℕ) (x a κ K0 CL2 L q z : ℝ) (hx1 : 1 ≤ x) (hK0 : 0 ≤ K0)
    (hCL2 : 0 < CL2) (hL : L ^ (2 * m + 3) ≤ CL2 * x ^ (a/8)) (hq : q = x ^ (-(a/2)))
    (hz0 : 0 ≤ z) (hz : z ≤ x ^ (a/8)) (hκ : κ * (2 * ((m + 1 : ℕ) : ℝ)) ≤ a/8)
    (hc : 4 ^ (m+1) * K0 * CL2 ≤ x ^ (a/8)) :
    K0 * L ^ (2 * m + 3) * q * z ≤ ((x ^ (-κ)) ^ 2 / 4) ^ (m + 1) := by
  have hx0 : 0 < x := by linarith
  subst hq
  have e1 : K0 * L ^ (2 * m + 3) * x ^ (-(a/2)) * z ≤
      K0 * (CL2 * x ^ (a/8)) * x ^ (-(a/2)) * x ^ (a/8) := by
    have h1 : K0 * L ^ (2 * m + 3) ≤ K0 * (CL2 * x ^ (a/8)) := mul_le_mul_of_nonneg_left hL hK0
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hx0 (-(a/2))))
    have h3 : 0 ≤ K0 * (CL2 * x ^ (a/8)) * x ^ (-(a/2)) := by positivity
    calc _ ≤ K0 * (CL2 * x ^ (a/8)) * x ^ (-(a/2)) * z := mul_le_mul_of_nonneg_right h2 hz0
      _ ≤ _ := mul_le_mul_of_nonneg_left hz h3
  have e2 : x ^ (a/8) * x ^ (-(a/2)) * x ^ (a/8) = x ^ (-(a/4)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    ring_nf
  have e3 : K0 * (CL2 * x ^ (a/8)) * x ^ (-(a/2)) * x ^ (a/8) = (K0 * CL2) * x ^ (-(a/4)) := by
    rw [← e2]
    ring
  have e4 : x ^ (a/8) * x ^ (-(a/4)) = x ^ (-(a/8)) := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have h4 : (0:ℝ) < 4 ^ (m + 1) := by positivity
  have e5 : (K0 * CL2) * x ^ (-(a/4)) ≤ x ^ (-(a/8)) / 4 ^ (m + 1) := by
    rw [le_div_iff₀ h4, ← e4]
    have := mul_le_mul_of_nonneg_right hc (le_of_lt (Real.rpow_pos_of_pos hx0 (-(a/4))))
    linarith only [this]
  have e6 : x ^ (-(a/8)) ≤ x ^ (-κ * ((2 * (m + 1) : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    push_cast
    push_cast at hκ
    linarith only [hκ]
  have e7 : ((x ^ (-κ)) ^ 2 / 4) ^ (m + 1) = x ^ (-κ * ((2 * (m + 1) : ℕ) : ℝ)) / 4 ^ (m + 1) := by
    rw [div_pow, ← pow_mul, Real.rpow_mul hx0.le, Real.rpow_natCast]
  rw [e7]
  have e8 : x ^ (-(a/8)) / 4 ^ (m + 1) ≤ x ^ (-κ * ((2 * (m + 1) : ℕ) : ℝ)) / 4 ^ (m + 1) :=
    div_le_div_of_nonneg_right e6 h4.le
  linarith only [e1, e3, e5, e8]


/-- Part (ii) for one truncated count: the sparse family M' -+ 2 r^d. -/
theorem core_family (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (hθ1 : 1/2 < θ) (hθ2 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M0 : ℝ, ∀ (M' : ℕ) (h' : ℝ), M0 ≤ (M' : ℝ) → Even M' →
      (M' : ℝ) ^ θ ≤ h' → h' ≤ (M' : ℝ) / 10 →
      ∀ (X : ℕ), (X : ℝ) ≤ h' → ∀ pl : Bool,
        (((Finset.Icc 1 (Nat.floor (2 * ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ))))).filter
          (fun r : ℕ => ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)) < (r : ℝ) ∧
            (r : ℝ) ≤ 2 * ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)) ∧ Nat.Prime r ∧
            h' * (M' : ℝ) ^ (-κ) <
              |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) X -
                (X : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|)).card : ℝ) ≤
          ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)) * (M' : ℝ) ^ (-κ) := by
  classical
  have hd1 : 1 ≤ d := by omega
  set a : ℝ := (θ - 1/2) / 8 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1/16 := by rw [ha]; linarith
  obtain ⟨κ0, hκ0, M1, Hmaj⟩ := major_dev θ hθ1 hθ2
  obtain ⟨CF, hCF, HF⟩ := core2_minorF θ hθ1
  obtain ⟨CS, hCS, HS⟩ := S_bounds.2 a ha0
  obtain ⟨CH, hCH, Hhua⟩ := hua_general d d hd1 hd1 le_rfl (a/8) (by positivity)
  set s : ℕ := 2 ^ (d-1) with hs
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have h2s : 2 ^ d = 2 * s := by
    rw [hs, ← pow_succ']
    congr 1
    omega
  set m : ℕ := 2 * s - 1 with hm
  have hm' : 2 * s = m + 1 := by omega
  obtain ⟨CL1, hCL1, HL1⟩ := core2_logpow 2 a ha0
  obtain ⟨CL2, hCL2, HL2⟩ := core2_logpow (2*m+3) (a/8) (by positivity)
  set K0 : ℝ := 3 ^ m * 6 * 8 * CF * CH with hK0
  have hK0p : 0 < K0 := by positivity
  obtain ⟨Ma, hMa1, HMa⟩ := core2_large 2 (κ0/2) (by positivity)
  obtain ⟨Mb, hMb1, HMb⟩ := core2_large (CL1 + 2 * CS) (θ - 4 * a) (by rw [ha]; linarith)
  obtain ⟨Mc, hMc1, HMc⟩ := core2_large (4 ^ (m+1) * K0 * CL2) (a/8) (by positivity)
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs1
  set κ : ℝ := min (κ0/2) (a / (32 * s)) with hκ
  have hκpos : 0 < κ := lt_min (by positivity) (by positivity)
  have hκa : κ ≤ a / (32 * s) := min_le_right _ _
  have hκκ0 : κ ≤ κ0 / 2 := min_le_left _ _
  have hκa' : κ * (2 * (m + 1 : ℕ)) ≤ a / 8 := by
    have e : ((m + 1 : ℕ) : ℝ) = 2 * s := by rw [← hm']; push_cast; ring
    rw [e]
    have : a / (32 * s) * (2 * (2 * s)) = a / 8 := by field_simp; ring
    calc κ * (2 * (2 * (s:ℝ))) ≤ a / (32 * s) * (2 * (2 * s)) :=
          mul_le_mul_of_nonneg_right hκa (by positivity)
      _ = a / 8 := this
  have hκle : κ ≤ a := by
    have : a / (32 * s) ≤ a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨κ, hκpos, max (max M1 16) (max Ma (max Mb Mc)), ?_⟩
  intro M' h' hM' hev hh1 hh2 X hX pl
  set x : ℝ := (M' : ℝ) with hxdef
  have hxM1 : M1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM'
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM'
  have hxMa : Ma ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM'
  have hxMb : Mb ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hM'
  have hxMc : Mc ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hM'
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hh2' : 2 ≤ h' := by
    have e1 : x ^ (1/2 : ℝ) ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have e2 : x ^ (1/2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    have e3 : (4:ℝ) ≤ Real.sqrt x := by
      rw [show (4:ℝ) = Real.sqrt 16 by
        rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx16
    linarith
  have hhpos : 0 < h' := by linarith
  set L : ℝ := 1 + Real.log x with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith [Real.log_nonneg hx1]
  have hlog2x : 0 ≤ Real.log (2 * x) ∧ Real.log (2 * x) ≤ L := by
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    rw [Real.log_mul (by norm_num) hx0.ne', hL]
    linarith [Real.log_two_lt_d9]
  have hlog2x2 : Real.log (2 * x) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlog2x.1 hlog2x.2 2
  -- Y
  set Y : ℝ := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)) with hY
  have hYpos : 0 < Y := by positivity
  have hYd : Y ^ d = (2:ℝ) ^ (-(d:ℝ) - 3) * h' := by
    rw [hY, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hZd : (2 * Y) ^ d = h' / 8 := by
    rw [mul_pow, hYd, ← mul_assoc, ← Real.rpow_natCast 2 d, ← Real.rpow_add (by norm_num)]
    have e : (d:ℝ) + (-(d:ℝ) - 3) = -((3:ℕ):ℝ) := by push_cast; ring
    rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    ring
  have hZx : 2 * Y ≤ x := by
    by_cases hZ : 2 * Y ≤ 1
    · linarith
    · push_neg at hZ
      calc 2 * Y ≤ (2 * Y) ^ d := le_self_pow₀ hZ.le (by omega)
        _ = h' / 8 := hZd
        _ ≤ x := by linarith
  -- the window
  set N1 : ℕ := ⌈x - 2 * h'⌉₊ with hN1
  set N2 : ℕ := ⌊x + 3 * h'⌋₊ with hN2
  have hN1a : x - 2 * h' ≤ N1 := Nat.le_ceil _
  have hN1b : (N1 : ℝ) < x - 2 * h' + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN2a : (N2 : ℝ) ≤ x + 3 * h' := Nat.floor_le (by linarith)
  have hN2b : x + 3 * h' < N2 + 1 := Nat.lt_floor_add_one _
  have hN12 : N1 ≤ N2 := Nat.le_floor (by linarith)
  have hcard : ((N2 + 1 - N1 : ℕ) : ℝ) ≤ 6 * h' := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hN2x : (N2 : ℝ) ≤ 2 * x := by linarith
  -- facts for each member of the filter
  have hmem : ∀ r ∈ (Finset.Icc 1 (Nat.floor (2 * Y))).filter
      (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r ∧
        h' * x ^ (-κ) < |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) X -
          (X : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|),
      2 * r ^ d ≤ M' ∧ Even (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) ∧
      x - h' / 4 ≤ ((if pl then M' + 2 * r ^ d else M' - 2 * r ^ d : ℕ) : ℝ) ∧
      ((if pl then M' + 2 * r ^ d else M' - 2 * r ^ d : ℕ) : ℝ) ≤ x + h' / 4 ∧
      Contain pl X N1 N2 (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) ∧
      h' * x ^ (-κ) < |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) X -
          (X : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)| := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨_, _, hr2, _, hbad⟩ := hr
    have hrd : 2 * (r:ℝ) ^ d ≤ h' / 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr2 d
      rw [hZd] at this
      linarith
    obtain ⟨h1, h2, h3, h4⟩ := core2_n M' r d h' pl hev hrd (by rw [← hxdef]; exact hh2)
    exact ⟨h1, h2, h3, h4, core2_contain pl X _ x h' (by linarith) hh2' hX h3 h4, hbad⟩
  set R := (Finset.Icc 1 (Nat.floor (2 * Y))).filter
      (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r ∧
        h' * x ^ (-κ) < |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) X -
          (X : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|) with hR
  have hRHS : 0 ≤ Y * x ^ (-κ) := by positivity
  by_cases hXP : X < (Pc x θ) ^ 2
  · -- small X: nothing is bad
    have hempty : R.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr
      obtain ⟨_, _, hn1, hn2, _, hbad⟩ := hmem r hr
      set n := (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) with hn
      have hnX : ((n + X : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
      obtain ⟨hA0, hA1⟩ := core2_Apre pl n X (2 * x) (by linarith) hnX
      have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg X
      have hS0 : 0 ≤ S n := S_bounds.1 n
      have hn1' : 1 ≤ n := by
        have : (1:ℝ) ≤ n := by linarith
        exact_mod_cast this
      have hSn : S n ≤ 2 * CS * x ^ a := by
        have e1 := HS n hn1'
        have e2 : (n:ℝ) ^ a ≤ (2 * x) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) ha0.le
        have e3 : (2 * x) ^ a ≤ 2 * x ^ a := by
          rw [Real.mul_rpow (by norm_num) hx0.le]
          have : (2:ℝ) ^ a ≤ 2 ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (by positivity)
        calc S n ≤ CS * (n:ℝ) ^ a := e1
          _ ≤ CS * (2 * x ^ a) := mul_le_mul_of_nonneg_left (le_trans e2 e3) hCS.le
          _ = 2 * CS * x ^ a := by ring
      have hXa : (X : ℝ) ≤ x ^ (2 * a) := by
        have e1 : ((Pc x θ : ℕ) : ℝ) ≤ x ^ a := by
          unfold Pc
          rw [← ha]
          exact Nat.floor_le (by positivity)
        have e2 : (X : ℝ) ≤ ((Pc x θ : ℕ) : ℝ) ^ 2 := by exact_mod_cast hXP.le
        calc (X : ℝ) ≤ (x ^ a) ^ 2 := le_trans e2 (pow_le_pow_left₀ (Nat.cast_nonneg _) e1 2)
          _ = x ^ (2 * a) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
            ring_nf
      have hL2 := HL1 x hx1
      have habs : |Apre pl n X - (X : ℝ) * S n| ≤ X * L ^ 2 + X * (2 * CS * x ^ a) := by
        have e1 : Apre pl n X ≤ X * L ^ 2 :=
          le_trans hA1 (mul_le_mul_of_nonneg_left hlog2x2 hX0)
        have e2 : (X : ℝ) * S n ≤ X * (2 * CS * x ^ a) := mul_le_mul_of_nonneg_left hSn hX0
        have e3 : 0 ≤ (X : ℝ) * S n := mul_nonneg hX0 hS0
        have e4 : 0 ≤ (X : ℝ) * L ^ 2 := by positivity
        have e5 : 0 ≤ (X : ℝ) * (2 * CS * x ^ a) := by positivity
        rw [abs_le]
        constructor
        · linarith only [e1, e2, e3, e4, e5, hA0]
        · linarith only [e1, e2, e3, e4, e5, hA0]
      have hfin : (X : ℝ) * L ^ 2 + X * (2 * CS * x ^ a) ≤ h' * x ^ (-κ) := by
        have e1 : (X : ℝ) * L ^ 2 + X * (2 * CS * x ^ a) ≤ X * ((CL1 + 2 * CS) * x ^ a) := by
          have := mul_le_mul_of_nonneg_left hL2 hX0
          have e0 : (X : ℝ) * ((CL1 + 2 * CS) * x ^ a) = X * (CL1 * x ^ a) + X * (2 * CS * x ^ a) := by
            ring
          rw [e0]
          linarith only [this]
        have e2 : CL1 + 2 * CS ≤ x ^ (θ - 4 * a) := HMb x hxMb
        have e3 : (X : ℝ) * ((CL1 + 2 * CS) * x ^ a) ≤ x ^ (2 * a) * (x ^ (θ - 4 * a) * x ^ a) :=
          mul_le_mul hXa (mul_le_mul_of_nonneg_right e2 (by positivity)) (by positivity)
            (by positivity)
        have e4 : x ^ (2 * a) * (x ^ (θ - 4 * a) * x ^ a) = x ^ (θ - a) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          ring
        have e5 : x ^ (θ - a) ≤ x ^ θ * x ^ (-κ) := by
          rw [← Real.rpow_add hx0]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have e6 : x ^ θ * x ^ (-κ) ≤ h' * x ^ (-κ) :=
          mul_le_mul_of_nonneg_right hh1 (by positivity)
        linarith only [e1, e3, e4, e5, e6]
      linarith only [habs, hfin, hbad]
    rw [hempty]
    simpa using hRHS
  · push_neg at hXP
    set P : ℕ := Pc x θ with hP
    set A : Set (AddCircle (1:ℝ)) := Maj P ((P : ℝ) / h') with hA
    have hAm : MeasurableSet A := GoldbachSharpMajorArcs.measurable_major _ _
    set f : AddCircle (1:ℝ) → ℂ := Set.indicator Aᶜ (fun α => Fsgn pl X α * Gw N1 N2 α) with hf
    set q : ℝ := x ^ (-((θ - 1/2) / 8 / 2)) with hq
    have hq0 : 0 < q := by positivity
    set B : ℝ := 6 * CF * h' ^ 2 * q * L ^ 3 with hB
    have hB0 : 0 ≤ B := by positivity
    have hfm : Measurable f :=
      (((core2_contF pl X).mul (core2_contG N1 N2)).measurable).indicator hAm.compl
    have hfB : ∀ α, ‖f α‖ ≤ B := by
      intro α
      by_cases hα : α ∈ A
      · have : f α = 0 := by
          rw [hf]
          exact Set.indicator_of_notMem (by simpa using hα) _
        rw [this, norm_zero]
        exact hB0
      · have : f α = Fsgn pl X α * Gw N1 N2 α := by
          rw [hf]
          exact Set.indicator_of_mem (by simpa using hα) _
        rw [this, norm_mul]
        have e1 : ‖Fsgn pl X α‖ ≤ CF * h' * q * L ^ 2 :=
          HF pl X x h' hx1 hh1 (by linarith) hX α hα
        have e2 : ‖Gw N1 N2 α‖ ≤ 6 * h' * L := by
          have := core2_Gw_norm N1 N2 (2 * x) hN2x (by linarith) α
          calc ‖Gw N1 N2 α‖ ≤ ((N2 + 1 - N1 : ℕ) : ℝ) * Real.log (2 * x) := this
            _ ≤ 6 * h' * L := mul_le_mul hcard hlog2x.2 hlog2x.1 (by positivity)
        calc ‖Fsgn pl X α‖ * ‖Gw N1 N2 α‖ ≤ (CF * h' * q * L ^ 2) * (6 * h' * L) :=
              mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
          _ = B := by rw [hB]; ring
    set lam : ℝ := h' * x ^ (-κ) / 2 with hlam
    have hlam0 : 0 < lam := by positivity
    have hκ0x : x ^ (-κ0) ≤ x ^ (-κ) / 2 := by
      have e1 : x ^ (-κ0) ≤ x ^ (-κ + -(κ0/2)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hκκ0])
      have e2 : x ^ (-κ + -(κ0/2)) = x ^ (-κ) * (x ^ (κ0/2))⁻¹ := by
        rw [Real.rpow_add hx0, Real.rpow_neg hx0.le (κ0/2)]
      have e3 : 2 ≤ x ^ (κ0/2) := HMa x hxMa
      have e4 : (x ^ (κ0/2))⁻¹ ≤ 1/2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith only [e3]
      have e5 : x ^ (-κ) * (x ^ (κ0/2))⁻¹ ≤ x ^ (-κ) * (1/2) :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
      linarith only [e1, e2, e5]
    set T : Finset ℕ := R.image (fun r => if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) with hT
    have hTbad : ∀ k ∈ T, lam < ‖∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle‖ := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨_, hev', hn1, hn2, hC, hbad⟩ := hmem r hr
      set n := (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) with hn
      rw [hf, core2_coef pl X N1 N2 n hC A hAm]
      have hmd := Hmaj x h' hxM1 hh1 hh2 pl X N1 N2 n hXP hX (by linarith only [hN1a, hh2, hx0])
        hN12 (by linarith only [hN1a, hN2a, hhpos]) hN2x hev' hC
      set IA := ∫ α in A, Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α ∂AddCircle.haarAddCircle
      have e1 : ((Apre pl n X : ℝ) : ℂ) - IA =
          (((Apre pl n X - (X : ℝ) * S n : ℝ)) : ℂ) - (IA - (((X : ℝ) * S n : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [e1]
      have e2 := norm_sub_norm_le (((Apre pl n X - (X : ℝ) * S n : ℝ)) : ℂ)
        (IA - (((X : ℝ) * S n : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs] at e2
      have e3 : h' * x ^ (-κ0) ≤ h' * (x ^ (-κ) / 2) :=
        mul_le_mul_of_nonneg_left hκ0x hhpos.le
      have e4 : h' * (x ^ (-κ) / 2) = lam := by rw [hlam]; ring
      linarith only [e2, e3, e4, hmd, hbad]
    have hI1 : (∫ α, ‖f α‖ ∂AddCircle.haarAddCircle) ≤ 3 * h' * L ^ 2 := by
      rw [hf]
      exact core2_I1 pl X N1 N2 A x h' L hx1 hX hhpos (by linarith only [hh2, hx0]) hN2x hcard
        hlog2x.1 hlog2x.2
    have hI0 : 0 ≤ (∫ α, ‖f α‖ ∂AddCircle.haarAddCircle) :=
      MeasureTheory.integral_nonneg fun α => norm_nonneg _
    -- card and solutions
    have hcardT : T.card = R.card := by
      apply Finset.card_image_of_injOn
      intro r1 hr1 r2 hr2 heq
      have h1 := (hmem r1 hr1).1
      have h2 := (hmem r2 hr2).1
      simp only at heq
      have hpow : r1 ^ d = r2 ^ d := by
        cases pl
        · simp only [Bool.false_eq_true, ite_false] at heq
          omega
        · simp only [ite_true] at heq
          omega
      exact Nat.pow_left_injective (by omega) hpow
    have hsol := core2_sol s d M' (Nat.floor (2 * Y)) pl R (Finset.filter_subset _ _)
      (fun r hr => (hmem r hr).1)
    have hhua := Hhua (Nat.floor (2 * Y))
    have hdual := dual_moment f B hfm hfB s hs1 T lam hlam0 hTbad
    rw [hcardT, ← hm, hm'] at hdual
    set e : ℝ := ((2 ^ d - d : ℕ) : ℝ) + a / 8 with he
    have hZ0 : 0 < 2 * Y := by positivity
    have hsolW : (solCount s T id : ℝ) ≤ CH * (2 * Y) ^ e := by
      have e0 : (0:ℝ) ≤ e := by positivity
      calc (solCount s T id : ℝ) ≤ solCount s (Finset.Icc 1 (Nat.floor (2 * Y))) (fun x => x ^ d) := by
            exact_mod_cast hsol
        _ ≤ CH * ((Nat.floor (2 * Y) : ℕ) : ℝ) ^ e := hhua
        _ ≤ CH * (2 * Y) ^ e :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
              (Nat.floor_le hZ0.le) e0) hCH.le
    have hd2 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    have hed : e + d = ((m + 1 : ℕ) : ℝ) + a / 8 := by
      rw [he, add_right_comm, ← Nat.cast_add, Nat.sub_add_cancel hd2, h2s, hm']
    have hW : h' * (2 * Y) ^ e = 8 * ((2 * Y) ^ (m + 1) * (2 * Y) ^ (a / 8)) := by
      have h'eq : h' = 8 * (2 * Y) ^ d := by rw [hZd]; ring
      calc h' * (2 * Y) ^ e = 8 * ((2 * Y) ^ e * (2 * Y) ^ ((d : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast]
            nth_rewrite 1 [h'eq]
            ring
        _ = 8 * ((2 * Y) ^ (m + 1) * (2 * Y) ^ (a / 8)) := by
            rw [← Real.rpow_add hZ0, hed, Real.rpow_add hZ0, Real.rpow_natCast]
    have hK := core2_asym m x a κ K0 CL2 L q ((2 * Y) ^ (a / 8)) hx1 hK0p.le hCL2 (HL2 x hx1)
      (by rw [hq]) (by positivity)
      (Real.rpow_le_rpow hZ0.le hZx (by positivity)) hκa' (HMc x hxMc)
    rw [hK0] at hK
    exact core2_alg m lam (R.card : ℝ) _ B _ ((2 * Y) ^ e) Y h' L q ((2 * Y) ^ (a / 8))
      (x ^ (-κ)) CF CH hdual hI0 hI1 hB (Nat.cast_nonneg _) hsolW hW hlam hK hlam0
      (Nat.cast_nonneg _) hhpos hCF.le (by positivity) hq0.le hYpos (by positivity)

-- @@ assemble

theorem assemble_w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w; split_ifs
  · exact Real.log_natCast_nonneg p
  · exact le_rfl

theorem assemble_mono (pl : Bool) (n : ℕ) : Monotone (Apre pl n) := by
  intro X Y hXY
  unfold Apre
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hXY)
  intro t _ _
  exact mul_nonneg (assemble_w_nonneg _) (assemble_w_nonneg _)

theorem assemble_ioc (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ioc a b, g t = ∑ t ∈ Finset.Icc 1 b, g t - ∑ t ∈ Finset.Icc 1 a, g t := by
  have e : ∀ X : ℕ, Finset.Icc 1 X = Finset.Ioc 0 X := fun X => by
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e, e, ← Finset.sum_Ioc_consecutive g (Nat.zero_le a) hab]; ring

theorem assemble_interval (pl : Bool) (n : ℕ) (g : ℕ → ℝ)
    (hA : ∀ X, Apre pl n X = ∑ t ∈ Finset.Icc 1 X, g t)
    (h : ℝ) (J : ℕ) (hJ : 1 ≤ J) (η : ℝ)
    (hg : ∀ i ≤ J, |Apre pl n (i * ⌊h⌋₊ / J) - ((i * ⌊h⌋₊ / J : ℕ) : ℝ) * S n| ≤ η)
    (lo hi : ℝ) (lc rc : Bool) (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ h)
    (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ t : ℕ, p t ↔ ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) :
    |(∑ t ∈ (Finset.Icc 1 ⌊h⌋₊).filter p, g t) - (hi - lo) * S n| ≤
      2 * (η + ((⌊h⌋₊ : ℝ) / J + 1) * S n) + S n := by
  obtain ⟨a, b, hab, hbH, hTS', hlen⟩ := interval_ioc h lo hi lc rc h0 h1 h2
  have hTSe : (Finset.Icc 1 ⌊h⌋₊).filter p = Finset.Ioc a b := by
    rw [← hTS']; ext t; rw [Finset.mem_filter, Finset.mem_filter, hp]
  rw [hTSe, assemble_ioc g a b hab, ← hA, ← hA]
  have hgd := grid_dev (Apre pl n) (S n) η ⌊h⌋₊ J (assemble_mono pl n) (S_bounds.1 n) hJ hg
  have hb := hgd b hbH
  have ha := hgd a (hab.trans hbH)
  have hS := S_bounds.1 n
  rw [abs_le] at hb ha hlen ⊢
  have e1 := mul_le_mul_of_nonneg_right hlen.2 hS
  have e2 := mul_le_mul_of_nonneg_right hlen.1 hS
  constructor <;> nlinarith

/-- Final constant bookkeeping: a bound K * (h / m) with log log M at most m / δ. -/
theorem assemble_final (K δ m L C h X : ℝ) (hδ : 0 < δ) (hm : 0 < m) (hL : 0 < L)
    (hLm : δ * L ≤ m) (hK : K / δ ≤ C) (hh : 0 ≤ h) (hK0 : 0 ≤ K) (hX : X ≤ K * (h / m)) :
    X ≤ C * h * L ^ (-(1:ℝ)) := by
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hL]
  have h1 : K * (h / m) * L ≤ K * h / δ := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hm hδ]
    nlinarith [mul_le_mul_of_nonneg_left hLm (mul_nonneg hK0 hh)]
  have h2 : K * h / δ ≤ C * h := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hK hh
  nlinarith [mul_le_mul_of_nonneg_right hX hL.le]

/-- Size facts in the M scale. -/
theorem assemble_scale (κ δ θ M h : ℝ) (hδ0 : 0 < δ) (hδκ : δ ≤ κ / 4)
    (hδq : δ ≤ 1 / 4) (hθ : 1 / 2 < θ) (hM3 : 3 ≤ M) (hh1 : M ^ θ ≤ h) :
    1 ≤ M ^ δ ∧ (M ^ δ) ^ 2 ≤ M ^ (κ / 2) ∧ (M ^ δ) ^ 2 ≤ h ∧
      M ^ (-κ) = 1 / (M ^ (κ / 2)) ^ 2 ∧ 0 < Real.log (Real.log M) ∧
      δ * Real.log (Real.log M) ≤ M ^ δ := by
  have hMpos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hm2 : (M ^ δ) ^ 2 = M ^ (δ * 2) := by
    rw [← Real.rpow_mul_natCast hMpos.le]; norm_num
  have hA2 : (M ^ (κ / 2)) ^ 2 = M ^ κ := by
    rw [← Real.rpow_mul_natCast hMpos.le]; norm_num
  have hlogM : 1 < Real.log M := by
    rw [Real.lt_log_iff_exp_lt hMpos]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨Real.one_le_rpow hM1 hδ0.le, ?_, ?_, ?_, Real.log_pos hlogM, ?_⟩
  · rw [hm2]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  · rw [hm2]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)) hh1
  · rw [hA2, Real.rpow_neg hMpos.le, one_div]
  · have e1 := Real.log_le_sub_one_of_pos (show 0 < Real.log M by linarith)
    have e2 := Real.log_le_rpow_div hMpos.le hδ0
    rw [le_div_iff₀ hδ0] at e2
    nlinarith

theorem assemble_Sn (n : ℕ) (δ CS M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCS : 0 < CS)
    (hSb : ∀ n : ℕ, 1 ≤ n → S n ≤ CS * (n : ℝ) ^ δ) (hn1 : 1 ≤ n) (hMpos : 0 < M)
    (hnle : (n : ℝ) ≤ 2 * M) : S n ≤ 2 * CS * M ^ δ := by
  have e1 := hSb n hn1
  have e2 : (n : ℝ) ^ δ ≤ (2 * M) ^ δ := Real.rpow_le_rpow (by positivity) hnle hδ0.le
  have e3 : (2 * M) ^ δ = (2 : ℝ) ^ δ * M ^ δ := Real.mul_rpow (by norm_num) hMpos.le
  have e4 : (2 : ℝ) ^ δ ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hδ1
    simpa using this
  have e5 : (2 : ℝ) ^ δ * M ^ δ ≤ 2 * M ^ δ :=
    mul_le_mul_of_nonneg_right e4 (Real.rpow_nonneg hMpos.le _)
  have e6 := mul_le_mul_of_nonneg_left (le_trans (le_trans e2 e3.le) e5) hCS.le
  linarith

theorem assemble_dev (h m CS s η HJ : ℝ) (hh0 : 0 ≤ h) (hmpos : 0 < m) (hmh : m ^ 2 ≤ h)
    (hS0 : 0 ≤ s) (hSn : s ≤ 2 * CS * m) (hη : η ≤ h / m) (hHJ : HJ ≤ h / m ^ 2)
    (hCS : 0 < CS) :
    2 * (η + (HJ + 1) * s) + s ≤ 12 * (1 + CS) * (h / m) := by
  have f2 : HJ * s ≤ 2 * CS * (h / m) := by
    calc HJ * s ≤ h / m ^ 2 * (2 * CS * m) :=
          mul_le_mul hHJ hSn hS0 (by positivity)
      _ = 2 * CS * (h / m) := by field_simp
  have f3 : m ≤ h / m := by rw [le_div_iff₀ hmpos]; nlinarith
  have f4 : s ≤ 2 * CS * (h / m) :=
    le_trans hSn (mul_le_mul_of_nonneg_left f3 (by linarith))
  have f5 : 0 ≤ h / m := div_nonneg hh0 hmpos.le
  nlinarith

theorem assemble_eta (h m A : ℝ) (hh0 : 0 ≤ h) (hmpos : 0 < m) (hA1 : 1 ≤ A)
    (hmA : m ^ 2 ≤ A) (hm1 : 1 ≤ m) : h * (1 / A ^ 2) ≤ h / m := by
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left hh0 hmpos
  nlinarith

theorem assemble_Y (d : ℕ) (hd : 2 ≤ d) (θ M h : ℝ) (hθ : 1 / 2 < θ) (hM : 4 ^ (d + 3) + 1 ≤ M)
    (hh1 : M ^ θ ≤ h) (hh2 : h ≤ M / 10) :
    1 < ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)) ∧
      ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)) ≤ M ∧
      ∀ r : ℕ, (r : ℝ) ≤ 2 * ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)) →
        2 * (r : ℝ) ^ d ≤ h / 4 := by
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ 4 ^ (d + 3) := one_le_pow₀ (by norm_num)
    linarith
  have hMpos : 0 < M := by linarith
  have hh0 : 0 ≤ h := le_trans (Real.rpow_nonneg hMpos.le _) hh1
  have h2 : (2 : ℝ) ^ (-(d : ℝ) - 3) = 1 / (2 ^ d * 8) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num; ring
  set c := (2 : ℝ) ^ (-(d : ℝ) - 3) * h with hc
  have hc' : c = h / (2 ^ d * 8) := by rw [hc, h2]; ring
  have hc0 : 0 ≤ c := by rw [hc']; positivity
  have hd0 : d ≠ 0 := by omega
  set Y := c ^ (1 / (d : ℝ)) with hYdef
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hc0 _
  have hYd : Y ^ d = c := by
    rw [hYdef, one_div]; exact Real.rpow_inv_natCast_pow hc0 hd0
  -- h > 2^(d+3)
  have hbig : (2 : ℝ) ^ d * 8 < h := by
    have e1 : M ^ (1 / 2 : ℝ) ≤ M ^ θ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have e2 : (2 : ℝ) ^ d * 8 < Real.sqrt M := by
      rw [Real.lt_sqrt (by positivity)]
      have : ((2 : ℝ) ^ d * 8) ^ 2 = 4 ^ (d + 3) := by
        rw [pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        rw [mul_pow, ← pow_mul]; norm_num; ring
      linarith
    rw [Real.sqrt_eq_rpow] at e2
    linarith
  have hc1 : 1 < c := by
    rw [hc', one_lt_div (by positivity)]; exact hbig
  have hY1 : 1 < Y := by
    by_contra hle
    rw [not_lt] at hle
    have := pow_le_one₀ (n := d) hY0 hle
    linarith
  refine ⟨hY1, ?_, ?_⟩
  · have e1 : Y ≤ Y ^ d := le_self_pow₀ hY1.le hd0
    have e2 : c ≤ h := by
      rw [hc', div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 2 ^ d * 8 := by
        have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := d) (by norm_num); linarith
      nlinarith
    linarith
  · intro r hr
    have e1 : (r : ℝ) ^ d ≤ (2 * Y) ^ d := pow_le_pow_left₀ (by positivity) hr d
    rw [mul_pow, hYd, hc'] at e1
    have e2 : (2 : ℝ) ^ d * (h / (2 ^ d * 8)) = h / 8 := by field_simp
    linarith

theorem assemble_final2 (C L A Y lY δ m X : ℝ) (hL : 0 < L) (hlY : 0 < lY) (hY : 0 < Y)
    (hδ : 0 < δ) (hlYm : δ * lY ≤ m) (hLm : δ * L ≤ m) (hmA : m ^ 2 ≤ A) (hA : 0 < A)
    (hC : 6 / δ ^ 2 ≤ C) (hX : X ≤ 6 * Y / A) :
    X ≤ C * L ^ (-(1:ℝ)) * Y / lY := by
  rw [Real.rpow_neg_one, le_div_iff₀ hlY]
  have hp : lY * L ≤ A / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul hlYm hLm (by positivity) (by linarith [mul_pos hδ hlY])
    nlinarith
  have k1 : X * (lY * L) ≤ (6 * Y / A) * (A / δ ^ 2) :=
    mul_le_mul hX hp (by positivity) (by positivity)
  have k2 : (6 * Y / A) * (A / δ ^ 2) = 6 / δ ^ 2 * Y := by field_simp
  have k3 : X * (lY * L) ≤ C * Y := by
    rw [k2] at k1; exact le_trans k1 (mul_le_mul_of_nonneg_right hC hY.le)
  have k4 : X * lY = X * (lY * L) / L := by field_simp
  rw [k4, div_le_iff₀ hL]
  calc X * (lY * L) ≤ C * Y := k3
    _ = C * L⁻¹ * Y * L := by field_simp

theorem assemble_q (J A : ℝ) (hA1 : 1 ≤ A) (hJA' : J < A + 1) :
    2 * (J + 1) / A ^ 2 ≤ 6 / A := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

open Classical in
/-- Part (i) of the statement with c = 1, for every C beyond a threshold. -/
theorem part_one (θ : ℝ) (hθ1 : 7/12 < θ) (hθ2 : θ < 1) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C → ∀ (M h : ℝ), C ≤ M → M ^ θ ≤ h → h ≤ M / 10 →
      let err := C * h * (Real.log (Real.log M)) ^ (-(1:ℝ)); let frac := C * (Real.log (Real.log M)) ^ (-(1:ℝ)); ((((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > err ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > err)))).card : ℝ) ≤ frac * h) := by
  obtain ⟨κ, hκ, M0, hcore⟩ := core_window θ (by linarith) hθ2
  set δ : ℝ := min (κ / 4) (1 / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδκ : δ ≤ κ / 4 := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨CS, hCS, hSb⟩ := S_bounds.2 δ hδ0
  refine ⟨max (max M0 3) (12 * (1 + CS) / δ),
    le_trans (by norm_num) (le_trans (le_max_right M0 3) (le_max_left _ _)), ?_⟩
  intro C hC M h hM hh1 hh2
  dsimp only
  have hCK : 12 * (1 + CS) / δ ≤ C := le_trans (le_max_right _ _) hC
  have hM0 : M0 ≤ M := by
    have := le_trans (le_trans (le_max_left M0 3) (le_max_left _ _)) hC; linarith
  have hM3 : 3 ≤ M := by
    have := le_trans (le_trans (le_max_right M0 3) (le_max_left _ _)) hC; linarith
  have hMpos : 0 < M := by linarith
  have hh0 : 0 ≤ h := le_trans (Real.rpow_nonneg hMpos.le _) hh1
  obtain ⟨hm1, hmA, hmh, hAk, hL, hLm⟩ :=
    assemble_scale κ δ θ M h hδ0 hδκ hδq (by linarith) hM3 hh1
  set m := M ^ δ with hmdef
  set A := M ^ (κ / 2) with hAdef
  set L := Real.log (Real.log M) with hLdef
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) hmA
  have hmpos : 0 < m := by linarith
  set H := ⌊h⌋₊ with hHdef
  set J := ⌈A⌉₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.ceil_pos.mpr (by linarith)
  have hJA : A ≤ (J : ℝ) := Nat.le_ceil A
  have hJA' : (J : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hHJ : (H : ℝ) / J ≤ h / m ^ 2 :=
    div_le_div₀ hh0 (Nat.floor_le hh0) (by positivity) (le_trans hmA hJA)
  -- exceptional set
  set E : Finset ℕ := (Finset.range (J + 1)).biUnion (fun i => (Finset.univ : Finset Bool).biUnion
    (fun pl => (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
      Even n ∧ h * M ^ (-κ) < |Apre pl n (i * H / J) - ((i * H / J : ℕ) : ℝ) * S n|))) with hEdef
  have hEcard : (E.card : ℝ) ≤ 2 * ((J : ℝ) + 1) * (h * M ^ (-κ)) := by
    have c1 := Finset.card_biUnion_le (s := Finset.range (J + 1)) (t := fun i =>
      (Finset.univ : Finset Bool).biUnion
      (fun pl => (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
        Even n ∧ h * M ^ (-κ) < |Apre pl n (i * H / J) - ((i * H / J : ℕ) : ℝ) * S n|)))
    have c2 : ((E.card : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (J + 1), ∑ pl : Bool,
        (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
        Even n ∧ h * M ^ (-κ) < |Apre pl n (i * H / J) - ((i * H / J : ℕ) : ℝ) * S n|)).card : ℝ) := by
      refine le_trans (Nat.cast_le.2 c1) ?_
      push_cast
      apply Finset.sum_le_sum
      intro i _
      exact_mod_cast Finset.card_biUnion_le
    refine le_trans c2 ?_
    have c3 : ∀ i ∈ Finset.range (J + 1), ∑ pl : Bool,
        (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ =>
        Even n ∧ h * M ^ (-κ) < |Apre pl n (i * H / J) - ((i * H / J : ℕ) : ℝ) * S n|)).card : ℝ)
          ≤ 2 * (h * M ^ (-κ)) := by
      intro i _
      have hX : ((i * H / J : ℕ) : ℝ) ≤ h := by
        have : i * H / J ≤ H := by
          rcases Nat.eq_zero_or_pos i with hi | hi
          · simp [hi]
          · exact Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_right H (show i ≤ J from by
              have := Finset.mem_range.1 ‹i ∈ Finset.range (J + 1)›; omega)])
        exact le_trans (Nat.cast_le.2 this) (Nat.floor_le hh0)
      rw [Fintype.sum_bool]
      have b1 := hcore M h hM0 hh1 hh2 (i * H / J) hX true
      have b2 := hcore M h hM0 hh1 hh2 (i * H / J) hX false
      linarith
    refine le_trans (Finset.sum_le_sum c3) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)
  have hcount : 2 * ((J : ℝ) + 1) * (h * M ^ (-κ)) ≤ 12 * (1 + CS) * (h / m) := by
    rw [hAk]
    have q1 : 2 * ((J : ℝ) + 1) * (h * (1 / A ^ 2)) = (2 * ((J : ℝ) + 1) / A ^ 2) * h := by ring
    have q2 : 2 * ((J : ℝ) + 1) / A ^ 2 ≤ 6 / m := by
      rw [div_le_div_iff₀ (by positivity) hmpos]
      nlinarith
    rw [q1]
    have q3 : 0 ≤ h / m := div_nonneg hh0 hmpos.le
    calc (2 * ((J : ℝ) + 1) / A ^ 2) * h ≤ 6 / m * h := mul_le_mul_of_nonneg_right q2 hh0
      _ = 6 * (h / m) := by ring
      _ ≤ 12 * (1 + CS) * (h / m) := mul_le_mul_of_nonneg_right (by linarith) q3
  have hsub : ((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧
      ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      (|(∑ t ∈ ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ)
        else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))),
          w t * w (n - t)) - (hi - lo) * S n| > C * h * L ^ (-(1:ℝ)) ∨
       |(∑ t ∈ ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ)
        else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))),
          w t * w (n + t)) - (hi - lo) * S n| > C * h * L ^ (-(1:ℝ))))) ⊆ E := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hev, lo, hi, lc, rc, h0, h1, h2, hd⟩ := hn
    by_contra hnE
    have good : ∀ pl : Bool, ∀ i ≤ J,
        |Apre pl n (i * H / J) - ((i * H / J : ℕ) : ℝ) * S n| ≤ h * M ^ (-κ) := by
      intro pl i hi
      by_contra hlt
      rw [not_le] at hlt
      apply hnE
      rw [hEdef, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_range.2 (by omega), Finset.mem_biUnion.2
        ⟨pl, Finset.mem_univ _, Finset.mem_filter.2 ⟨hnI, hev, hlt⟩⟩⟩
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Icc.1 hnI).1
      have : 0 < Nat.ceil M := Nat.ceil_pos.mpr hMpos
      omega
    have hnle : (n : ℝ) ≤ 2 * M := by
      have := (Finset.mem_Icc.1 hnI).2
      have := le_trans (Nat.cast_le.2 this) (Nat.floor_le (by linarith : 0 ≤ M + h))
      linarith
    have hSn : S n ≤ 2 * CS * m :=
      assemble_Sn n δ CS M hδ0 (by linarith) hCS hSb hn1 hMpos hnle
    have hS0 := S_bounds.1 n
    have hdev : 2 * (h * M ^ (-κ) + ((H : ℝ) / J + 1) * S n) + S n ≤ 12 * (1 + CS) * (h / m) := by
      have f1 : h * M ^ (-κ) ≤ h / m := by
        rw [hAk]; exact assemble_eta h m A hh0 hmpos hA1 hmA hm1
      exact assemble_dev h m CS (S n) _ _ hh0 hmpos hmh hS0 hSn f1 hHJ hCS
    have hfin : ∀ X : ℝ, X ≤ 2 * (h * M ^ (-κ) + ((H : ℝ) / J + 1) * S n) + S n →
        ¬ (X > C * h * L ^ (-(1:ℝ))) := by
      intro X hX
      exact not_lt.2 (assemble_final (12 * (1 + CS)) δ m L C h X hδ0 hmpos hL hLm hCK hh0
        (by linarith) (le_trans hX hdev))
    rcases hd with hd | hd
    · exact hfin _ (assemble_interval false n (fun t => w t * w (n - t)) (fun X => rfl) h J hJ1 _
        (good false) lo hi lc rc h0 h1 h2 _ (fun t => Iff.rfl)) hd
    · exact hfin _ (assemble_interval true n (fun t => w t * w (n + t)) (fun X => rfl) h J hJ1 _
        (good true) lo hi lc rc h0 h1 h2 _ (fun t => Iff.rfl)) hd
  have hfinal := assemble_final (12 * (1 + CS)) δ m L C h _ hδ0 hmpos hL hLm hCK hh0 (by linarith)
    (le_trans hEcard hcount)
  calc _ ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * h * L ^ (-(1:ℝ)) := hfinal
    _ = C * L ^ (-(1:ℝ)) * h := by ring

open Classical in
/-- Part (ii) of the statement with c = 1, for every C beyond a threshold. -/
theorem part_two (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) (hθ1 : 7/12 < θ) (hθ2 : θ < 1) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C → ∀ (M' : ℕ), C ≤ (M' : ℝ) → Even M' → ∀ h' : ℝ, (M' : ℝ) ^ θ ≤ h' → h' ≤ (M' : ℝ) / 10 → let err' := C * h' * (Real.log (Real.log (M' : ℝ))) ^ (-(1:ℝ)); let frac' := C * (Real.log (Real.log (M' : ℝ))) ^ (-(1:ℝ)); let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h' ∧ (let TS := ((Finset.Icc 1 (Nat.floor h')).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (let n : ℤ := (M' : ℤ) - 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat - t)) - (hi - lo) * S n.toNat| > err') ∨ (let n : ℤ := (M' : ℤ) + 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat + t)) - (hi - lo) * S n.toNat| > err')))).card : ℝ) ≤ frac' * Y / Real.log Y := by
  obtain ⟨κ, hκ, M0, hcore⟩ := core_family d hd θ (by linarith) hθ2
  set δ : ℝ := min (κ / 4) (1 / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδκ : δ ≤ κ / 4 := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨CS, hCS, hSb⟩ := S_bounds.2 δ hδ0
  have h4 : (3 : ℝ) ≤ 4 ^ (d + 3) + 1 := by
    have : (4 : ℝ) ≤ 4 ^ (d + 3) := le_self_pow₀ (by norm_num) (by omega)
    linarith
  refine ⟨max (max M0 (4 ^ (d + 3) + 1)) (max (12 * (1 + CS) / δ) (6 / δ ^ 2)),
    le_trans (by linarith) (le_trans (le_max_right M0 _) (le_max_left _ _)), ?_⟩
  intro C hC M' hM' hev h' hh1 hh2
  dsimp only
  have hCK : 12 * (1 + CS) / δ ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC6 : 6 / δ ^ 2 ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hM0 : M0 ≤ (M' : ℝ) := by
    have := le_trans (le_trans (le_max_left M0 _) (le_max_left _ _)) hC; linarith
  have hM4 : 4 ^ (d + 3) + 1 ≤ (M' : ℝ) := by
    have := le_trans (le_trans (le_max_right M0 _) (le_max_left _ _)) hC; linarith
  have hM3 : 3 ≤ (M' : ℝ) := by linarith
  have hMpos : 0 < (M' : ℝ) := by linarith
  have hh0 : 0 ≤ h' := le_trans (Real.rpow_nonneg hMpos.le _) hh1
  obtain ⟨hY1, hYM, hr⟩ := assemble_Y d hd θ (M' : ℝ) h' (by linarith) hM4 hh1 hh2
  obtain ⟨hm1, hmA, hmh, hAk, hL, hLm⟩ :=
    assemble_scale κ δ θ (M' : ℝ) h' hδ0 hδκ hδq (by linarith) hM3 hh1
  set Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)) with hYdef
  set m := (M' : ℝ) ^ δ with hmdef
  set A := (M' : ℝ) ^ (κ / 2) with hAdef
  set L := Real.log (Real.log (M' : ℝ)) with hLdef
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) hmA
  have hmpos : 0 < m := by linarith
  have hlYm : δ * Real.log Y ≤ m := by
    have e1 := Real.log_le_rpow_div hMpos.le hδ0
    rw [le_div_iff₀ hδ0] at e1
    have e2 := Real.log_le_log (by linarith) hYM
    nlinarith
  have hlY : 0 < Real.log Y := Real.log_pos hY1
  set H := ⌊h'⌋₊ with hHdef
  set J := ⌈A⌉₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.ceil_pos.mpr (by linarith)
  have hJA : A ≤ (J : ℝ) := Nat.le_ceil A
  have hJA' : (J : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hHJ : (H : ℝ) / J ≤ h' / m ^ 2 :=
    div_le_div₀ hh0 (Nat.floor_le hh0) (by positivity) (le_trans hmA hJA)
  set E : Finset ℕ := (Finset.range (J + 1)).biUnion (fun i => (Finset.univ : Finset Bool).biUnion
    (fun pl => (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧
      (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r ∧ h' * (M' : ℝ) ^ (-κ) <
        |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) (i * H / J) -
          ((i * H / J : ℕ) : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|))) with hEdef
  have hEcard : (E.card : ℝ) ≤ 2 * ((J : ℝ) + 1) * (Y * (M' : ℝ) ^ (-κ)) := by
    have c1 := Finset.card_biUnion_le (s := Finset.range (J + 1)) (t := fun i =>
      (Finset.univ : Finset Bool).biUnion
      (fun pl => (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧
        (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r ∧ h' * (M' : ℝ) ^ (-κ) <
          |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) (i * H / J) -
            ((i * H / J : ℕ) : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|)))
    have c2 : ((E.card : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (J + 1), ∑ pl : Bool,
        (((Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧
        (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r ∧ h' * (M' : ℝ) ^ (-κ) <
          |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) (i * H / J) -
            ((i * H / J : ℕ) : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|)).card
              : ℝ) := by
      refine le_trans (Nat.cast_le.2 c1) ?_
      push_cast
      apply Finset.sum_le_sum
      intro i _
      exact_mod_cast Finset.card_biUnion_le
    refine le_trans c2 ?_
    have c3 : ∀ i ∈ Finset.range (J + 1), ∑ pl : Bool,
        (((Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧
        (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r ∧ h' * (M' : ℝ) ^ (-κ) <
          |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) (i * H / J) -
            ((i * H / J : ℕ) : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)|)).card
              : ℝ) ≤ 2 * (Y * (M' : ℝ) ^ (-κ)) := by
      intro i _
      have hX : ((i * H / J : ℕ) : ℝ) ≤ h' := by
        have : i * H / J ≤ H := by
          rcases Nat.eq_zero_or_pos i with hi | hi
          · simp [hi]
          · exact Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_right H (show i ≤ J from by
              have := Finset.mem_range.1 ‹i ∈ Finset.range (J + 1)›; omega)])
        exact le_trans (Nat.cast_le.2 this) (Nat.floor_le hh0)
      rw [Fintype.sum_bool]
      have b1 := hcore M' h' hM0 hev hh1 hh2 (i * H / J) hX true
      have b2 := hcore M' h' hM0 hev hh1 hh2 (i * H / J) hX false
      linarith
    refine le_trans (Finset.sum_le_sum c3) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)
  have hcount : 2 * ((J : ℝ) + 1) * (Y * (M' : ℝ) ^ (-κ)) ≤ 6 * Y / A := by
    rw [hAk]
    have q1 : 2 * ((J : ℝ) + 1) * (Y * (1 / A ^ 2)) = (2 * ((J : ℝ) + 1) / A ^ 2) * Y := by ring
    have q2 : 2 * ((J : ℝ) + 1) / A ^ 2 ≤ 6 / A := assemble_q J A hA1 hJA'
    rw [q1]
    calc (2 * ((J : ℝ) + 1) / A ^ 2) * Y ≤ 6 / A * Y := mul_le_mul_of_nonneg_right q2 (by linarith)
      _ = 6 * Y / A := by ring
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := E) ?_)) ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_filter] at hr
    obtain ⟨⟨hrI, hYr, hr2Y, hpr⟩, lo, hi, lc, rc, h0, h1, h2, hd⟩ := hr
    by_contra hnE
    have good : ∀ pl : Bool, ∀ i ≤ J,
        |Apre pl (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d) (i * H / J) -
          ((i * H / J : ℕ) : ℝ) * S (if pl then M' + 2 * r ^ d else M' - 2 * r ^ d)| ≤
          h' * (M' : ℝ) ^ (-κ) := by
      intro pl i hi
      by_contra hlt
      rw [not_le] at hlt
      apply hnE
      rw [hEdef, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_range.2 (by omega), Finset.mem_biUnion.2
        ⟨pl, Finset.mem_univ _, Finset.mem_filter.2 ⟨hrI, hYr, hr2Y, hpr, hlt⟩⟩⟩
    have hrd := hr r hr2Y
    have hlt : 2 * r ^ d < M' := by
      have : ((2 * r ^ d : ℕ) : ℝ) < (M' : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have e1 : ((M' : ℤ) - 2 * (r : ℤ) ^ d).toNat = M' - 2 * r ^ d := by
      rw [show (2 : ℤ) * (r : ℤ) ^ d = ((2 * r ^ d : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_sub _ _
    have e2 : ((M' : ℤ) + 2 * (r : ℤ) ^ d).toNat = M' + 2 * r ^ d := by
      rw [show (M' : ℤ) + 2 * (r : ℤ) ^ d = ((M' + 2 * r ^ d : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [e1, e2] at hd
    have hfin : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * (M' : ℝ) → ∀ X : ℝ,
        X ≤ 2 * (h' * (M' : ℝ) ^ (-κ) + ((H : ℝ) / J + 1) * S n) + S n →
        ¬ (X > C * h' * L ^ (-(1:ℝ))) := by
      intro n hn1 hnle X hX
      have hSn : S n ≤ 2 * CS * m :=
        assemble_Sn n δ CS (M' : ℝ) hδ0 (by linarith) hCS hSb hn1 hMpos hnle
      have hS0 := S_bounds.1 n
      have f1 : h' * (M' : ℝ) ^ (-κ) ≤ h' / m := by
        rw [hAk]; exact assemble_eta h' m A hh0 hmpos hA1 hmA hm1
      have hdev := assemble_dev h' m CS (S n) _ _ hh0 hmpos hmh hS0 hSn f1 hHJ hCS
      exact not_lt.2 (assemble_final (12 * (1 + CS)) δ m L C h' X hδ0 hmpos hL hLm hCK hh0
        (by linarith) (le_trans hX hdev))
    rcases hd with hd | hd
    · have hn1 : 1 ≤ M' - 2 * r ^ d := by omega
      have hnle : ((M' - 2 * r ^ d : ℕ) : ℝ) ≤ 2 * (M' : ℝ) := by
        have : ((M' - 2 * r ^ d : ℕ) : ℝ) ≤ (M' : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith
      exact hfin (M' - 2 * r ^ d) hn1 hnle _ (assemble_interval false (M' - 2 * r ^ d)
        (fun t => w t * w (M' - 2 * r ^ d - t)) (fun X => rfl) h' J hJ1 _
        (good false) lo hi lc rc h0 h1 h2 _ (fun t => Iff.rfl)) hd
    · have hn1 : 1 ≤ M' + 2 * r ^ d := by omega
      have hnle : ((M' + 2 * r ^ d : ℕ) : ℝ) ≤ 2 * (M' : ℝ) := by
        push_cast; linarith
      exact hfin (M' + 2 * r ^ d) hn1 hnle _ (assemble_interval true (M' + 2 * r ^ d)
        (fun t => w t * w (M' + 2 * r ^ d + t)) (fun X => rfl) h' J hJ1 _
        (good true) lo hi lc rc h0 h1 h2 _ (fun t => Iff.rfl)) hd
  · exact assemble_final2 C L A Y (Real.log Y) δ m _ hL hlY (by linarith) hδ0 hlYm hLm hmA
      (by linarith) hC6 (le_trans hEcard hcount)

end KcNPA

theorem Conjectures.Goldbach.KcDeviationNearPointAccuracy : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∀ θ : ℝ, 7/12 < θ → θ < 1 → ∃ (c C : ℝ), 0 < c ∧ 1 ≤ C ∧ ∀ (M h : ℝ), C ≤ M → M ^ θ ≤ h → h ≤ M / 10 → let err := C * h * (Real.log (Real.log M)) ^ (-c); let frac := C * (Real.log (Real.log M)) ^ (-c); ((((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > err ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > err)))).card : ℝ) ≤ frac * h ∧ (∀ (M' : ℕ), C ≤ (M' : ℝ) → Even M' → ∀ h' : ℝ, (M' : ℝ) ^ θ ≤ h' → h' ≤ (M' : ℝ) / 10 → let err' := C * h' * (Real.log (Real.log (M' : ℝ))) ^ (-c); let frac' := C * (Real.log (Real.log (M' : ℝ))) ^ (-c); let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h' ∧ (let TS := ((Finset.Icc 1 (Nat.floor h')).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (let n : ℤ := (M' : ℤ) - 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat - t)) - (hi - lo) * S n.toNat| > err') ∨ (let n : ℤ := (M' : ℤ) + 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat + t)) - (hi - lo) * S n.toNat| > err')))).card : ℝ) ≤ frac' * Y / Real.log Y))) := by
  intro w twin C2 S d hd θ hθ1 hθ2
  obtain ⟨C1, hC1, H1⟩ := KcNPA.part_one θ hθ1 hθ2
  obtain ⟨C3, hC3, H2⟩ := KcNPA.part_two d hd θ hθ1 hθ2
  refine ⟨1, max C1 C3, one_pos, le_max_of_le_left hC1, ?_⟩
  intro M h hM hh1 hh2
  exact ⟨H1 (max C1 C3) (le_max_left _ _) M h hM hh1 hh2,
    fun M' hM' hev h' hh1' hh2' => H2 (max C1 C3) (le_max_right _ _) M' hM' hev h' hh1' hh2'⟩
