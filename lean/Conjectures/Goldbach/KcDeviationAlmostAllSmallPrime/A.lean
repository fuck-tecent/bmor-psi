import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.GrhProgressionError

/-!
Skeleton for KcDeviationAlmostAllSmallPrime (GRH is a theorem: LFunction_eq_zero_re from Main).

Route (variance against a fixed-modulus model, Bessel on the circle):
fix eta, choose a prime cutoff z, V = primorial z. For N large put M = 3N,
P = floor (N ^ (1/16)), X = P / (log N)^2, Q = floor ((log N)^5), Delta = (log N)^3 / X.
a(t) = Lambda(t) exp(-t/X) for t in [1, N]; b(m) = W(m/M) log m on primes; the model
bt(m) = W(m/M) (V/phi V) [gcd(m,V) = 1]; W is a smooth bump, 1 on [1/4,3/4], support in [1/5,4/5].
For an exceptional even n in [N+1, 2N+2]:  r(n) = (a*b)(n) is at most X/12 while the model
(a*bt)(n) is at least X/3, so the coefficient of A*D (D the sum of b - bt) is at least X/4.
Bessel then bounds the number of exceptions by the energy of A*D, which is
split into minor arcs (A small), Gallagher arcs (B close to mu/phi times VW) and the model
arcs (bt close to mu/phi times VW when q divides V, totient tail when q does not).
-/

open scoped BigOperators

namespace KcAAS

-- @@ defs

/-- Additive character e(x) = exp(2 pi i x). -/
noncomputable def eF (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Finite exponential sum with coefficients c on [1, L]. -/
noncomputable def expSum (c : ℕ → ℂ) (L : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 L, c k * eF ((k : ℝ) * α)

/-- Coefficient of e(n alpha) in expSum a L * expSum d M. -/
noncomputable def conv (a d : ℕ → ℂ) (L M n : ℕ) : ℂ :=
  ∑ t ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 M, if t + m = n then a t * d m else 0

/-- Damped von Mangoldt weight of the short sum. -/
noncomputable def aW (X : ℝ) (t : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt t * Real.exp (-(t : ℝ) / X) : ℝ) : ℂ)

/-- Smoothed prime weight of the long sum. -/
noncomputable def bW (W : ℝ → ℝ) (M : ℕ) (m : ℕ) : ℂ :=
  ((W ((m : ℝ) / (M : ℝ)) * (if Nat.Prime m then Real.log (m : ℝ) else 0) : ℝ) : ℂ)

/-- Fixed-modulus model of the long sum. -/
noncomputable def mW (W : ℝ → ℝ) (M V : ℕ) (m : ℕ) : ℂ :=
  ((W ((m : ℝ) / (M : ℝ)) * ((V : ℝ) / (Nat.totient V : ℝ)) *
    (if Nat.Coprime m V then 1 else 0) : ℝ) : ℂ)

/-- Plain smooth weight. -/
noncomputable def vW (W : ℝ → ℝ) (M : ℕ) (m : ℕ) : ℂ := ((W ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ)

/-- Difference of the long sum and its model. -/
noncomputable def dW (W : ℝ → ℝ) (M V : ℕ) (m : ℕ) : ℂ := bW W M m - mW W M V m

/-- mu(q)/phi(q). -/
noncomputable def muPhi (q : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)

/-- The smooth bump: 1 on [1/4, 3/4], support the open ball of radius 3/10 around 1/2. -/
noncomputable def bumpData : ContDiffBump (1/2 : ℝ) := ⟨1/4, 3/10, by norm_num, by norm_num⟩

noncomputable def bump (x : ℝ) : ℝ := bumpData x

/-- Parameters as functions of N. -/
noncomputable def PN (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (1/16 : ℝ))
noncomputable def XN (N : ℕ) : ℝ := (PN N : ℝ) / (Real.log (N : ℝ)) ^ 2
noncomputable def QN (N : ℕ) : ℕ := Nat.floor ((Real.log (N : ℝ)) ^ 5)
noncomputable def DN (N : ℕ) : ℝ := (Real.log (N : ℝ)) ^ 3 / XN N

/-- Exceptional set of the window (the even n in [N+1, 2N+2] with no prime t up to PN N
and n - t prime). -/
noncomputable def excSet (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (N+1) (2*N+2)).filter (fun n : ℕ => Even n ∧
    ∀ t ∈ Finset.Icc 1 (PN N), ¬ (Nat.Prime t ∧ Nat.Prime (n - t)))

/-! Glue copied from the compiled Reduction.lean (dyadic summation and the window interface). -/

/-- Trivial bound for the count up to X. -/
theorem count_le (bad : ℕ → Prop) [DecidablePred bad] (X : ℝ) (hX : 0 ≤ X) :
    (((Finset.Icc 4 (Nat.floor X)).filter bad).card : ℝ) ≤ X := by
  have h1 : ((Finset.Icc 4 (Nat.floor X)).filter bad).card ≤ Nat.floor X := by
    calc ((Finset.Icc 4 (Nat.floor X)).filter bad).card
        ≤ (Finset.Icc 4 (Nat.floor X)).card := Finset.card_filter_le _ _
      _ = Nat.floor X + 1 - 4 := Nat.card_Icc _ _
      _ ≤ Nat.floor X := by omega
  calc (((Finset.Icc 4 (Nat.floor X)).filter bad).card : ℝ) ≤ (Nat.floor X : ℝ) := by
        exact_mod_cast h1
    _ ≤ X := Nat.floor_le hX

/-- Splitting the count up to X at X / 2. -/
theorem count_split (bad : ℕ → Prop) [DecidablePred bad] (X : ℝ) :
    ((Finset.Icc 4 (Nat.floor X)).filter bad).card ≤
      ((Finset.Icc 4 (Nat.floor (X/2))).filter bad).card +
      ((Finset.Icc (Nat.floor (X/2) + 1) (Nat.floor (2 * (X/2)))).filter bad).card := by
  have h2 : 2 * (X/2) = X := by ring
  rw [h2]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro n hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
  by_cases h : n ≤ Nat.floor (X/2)
  · exact Or.inl ⟨⟨hn.1.1, h⟩, hn.2⟩
  · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩

/-- Dyadic summation: if the bad set has relative density tending to zero in every window
(N, 2N], then it has density zero in [4, X]. -/
theorem dyadic_glue (bad : ℕ → Prop) [DecidablePred bad]
    (h : ∀ η : ℝ, 0 < η → ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
      (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter bad).card : ℝ) ≤ η * N) :
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      (((Finset.Icc 4 (Nat.floor X)).filter bad).card : ℝ) ≤ ε * X := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h (ε/2) (by positivity)
  obtain ⟨N0, hN0def⟩ : ∃ N0 : ℝ, N0 = max N1 1 := ⟨_, rfl⟩
  have hN01 : 1 ≤ N0 := by rw [hN0def]; exact le_max_right _ _
  have hN10 : N1 ≤ N0 := by rw [hN0def]; exact le_max_left _ _
  have key : ∀ k : ℕ, ∀ X : ℝ, N0 ≤ X → X ≤ N0 * 2 ^ k →
      (((Finset.Icc 4 (Nat.floor X)).filter bad).card : ℝ) ≤ 2 * N0 + ε / 2 * X := by
    intro k
    induction k with
    | zero =>
      intro X hX1 hX2
      have hX0 : 0 ≤ X := by linarith
      have hcl := count_le bad X hX0
      have hpos : 0 ≤ ε / 2 * X := by positivity
      simp only [pow_zero, mul_one] at hX2
      linarith
    | succ k ih =>
      intro X hX1 hX2
      have hX0 : 0 ≤ X := by linarith
      by_cases hc : X ≤ 2 * N0
      · have hcl := count_le bad X hX0
        have hpos : 0 ≤ ε / 2 * X := by positivity
        linarith
      · have hc2 : 2 * N0 < X := lt_of_not_ge hc
        have h1 : N0 ≤ X / 2 := by linarith
        have h2 : X / 2 ≤ N0 * 2 ^ k := by
          rw [pow_succ] at hX2
          linarith
        have e1 := ih (X / 2) h1 h2
        have e2 := hN1 (X / 2) (by linarith)
        have e3 := count_split bad X
        have e4 : (((Finset.Icc 4 (Nat.floor X)).filter bad).card : ℝ) ≤
            (((Finset.Icc 4 (Nat.floor (X/2))).filter bad).card : ℝ) +
            (((Finset.Icc (Nat.floor (X/2) + 1) (Nat.floor (2 * (X/2)))).filter bad).card : ℝ) := by
          exact_mod_cast e3
        linarith
  refine ⟨max N0 (4 * N0 / ε), ?_⟩
  intro X hX
  have hX1 : N0 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 4 * N0 / ε ≤ X := le_trans (le_max_right _ _) hX
  have hX3 : 4 * N0 ≤ ε * X := by
    rw [div_le_iff₀ hε] at hX2
    linarith
  have hN0pos : 0 < N0 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (X / N0) (by norm_num : (1:ℝ) < 2)
  have hk2 : X ≤ N0 * 2 ^ k := by
    rw [div_lt_iff₀ hN0pos] at hk
    linarith
  have hfin := key k X hX1 hk2
  linarith
/-- Minimal interface: a density-zero statement in each dyadic window (N, 2N], for the primes
up to N ^ θ' with θ' in (1/15, 1/2], implies the frozen statement of the task. -/
theorem task_of_window
    (hW : ∀ θ' : ℝ, 1/15 < θ' → θ' ≤ 1/2 → ∀ η : ℝ, 0 < η → ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
      (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
        ∀ t ∈ Finset.Icc 1 (Nat.floor (N ^ θ')), ¬ (Nat.Prime t ∧ Nat.Prime (n - t)))).card : ℝ)
        ≤ η * N) :
    (by
      classical
      exact
        ∀ θ : ℝ, 1/15 < θ → ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → (((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ (p : ℝ) ≤ (n : ℝ) ^ θ)).card : ℝ) ≤ ε * X) := by
  classical
  intro θ hθ
  obtain ⟨θ', hθdef⟩ : ∃ θ' : ℝ, θ' = min θ (1/2) := ⟨_, rfl⟩
  have hθ1 : 1/15 < θ' := by rw [hθdef]; exact lt_min hθ (by norm_num)
  have hθ2 : θ' ≤ 1/2 := by rw [hθdef]; exact min_le_right _ _
  have hθ3 : θ' ≤ θ := by rw [hθdef]; exact min_le_left _ _
  apply dyadic_glue
  intro η hη
  obtain ⟨N0, hN0⟩ := hW θ' hθ1 hθ2 η hη
  refine ⟨max N0 1, ?_⟩
  intro N hNge
  have hN1 : (1:ℝ) ≤ N := le_trans (le_max_right _ _) hNge
  have hNpos : 0 < N := by linarith
  refine le_trans ?_ (hN0 N (le_trans (le_max_left _ _) hNge))
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  obtain ⟨hnI, hnE, hnB⟩ := hn
  refine ⟨hnI, hnE, ?_⟩
  intro t ht
  rintro ⟨ht1, ht2⟩
  apply hnB
  have hnI2 := Finset.mem_Icc.mp hnI
  have hNn : N < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one N
    have h2 : ((Nat.floor N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnI2.1
    push_cast at h2
    linarith
  have hhpos : 0 < N ^ θ' := Real.rpow_pos_of_pos hNpos _
  have hnθ : N ^ θ' ≤ (n : ℝ) ^ θ := by
    calc N ^ θ' ≤ (n:ℝ) ^ θ' := Real.rpow_le_rpow hNpos.le hNn.le (by linarith)
      _ ≤ (n:ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ3
  have hhle : N ^ θ' ≤ N := by
    calc N ^ θ' ≤ N ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one N
  have htI := Finset.mem_Icc.mp ht
  have hth : (t : ℝ) ≤ N ^ θ' := le_trans (by exact_mod_cast htI.2) (Nat.floor_le hhpos.le)
  have htn : t ≤ n := by
    have h3 : (t : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h3
  exact ⟨t, n - t, ht1, ht2, by omega, le_trans hth hnθ⟩


-- @@ bump

theorem bump_props : (∀ j : ℕ, ContDiff ℝ j bump) ∧ (∀ x, 0 ≤ bump x) ∧ (∀ x, bump x ≤ 1) ∧
    Function.support bump ⊆ Set.Icc (1/5 : ℝ) (4/5) ∧
    (∀ x ∈ Set.Icc (1/4 : ℝ) (3/4), bump x = 1) := by
  have hb : bump = fun x => bumpData x := rfl
  refine ⟨fun j => ?_, fun x => bumpData.nonneg, fun x => bumpData.le_one, ?_, ?_⟩
  · rw [hb]
    exact bumpData.contDiff
  · intro x hx
    have hx' : x ∈ Function.support (fun y => bumpData y) := hx
    rw [bumpData.support_eq, Real.ball_eq_Ioo] at hx'
    have h1 : bumpData.rOut = 3/10 := rfl
    rw [h1] at hx'
    obtain ⟨h2, h3⟩ := hx'
    constructor <;> linarith
  · intro x hx
    apply bumpData.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    have h1 : bumpData.rIn = 1/4 := rfl
    rw [h1]
    obtain ⟨h2, h3⟩ := hx
    constructor <;> linarith

-- @@ parseval

theorem parseval_eF_add (x y : ℝ) : eF x * eF y = eF (x + y) := by
  unfold eF
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem parseval_eF_conj (x : ℝ) : (starRingEnd ℂ) (eF x) = eF (-x) := by
  unfold eF
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem parseval_eF_cont (k : ℝ) : Continuous (fun α : ℝ => eF (k * α)) := by
  unfold eF
  fun_prop

theorem parseval_orth (k : ℤ) (c : ℝ) :
    ∫ α in c..(c + 1), eF ((k : ℝ) * α) = if k = 0 then 1 else 0 := by
  have hrw : ∀ α : ℝ, eF ((k : ℝ) * α) =
      Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (α : ℂ)) := by
    intro α
    unfold eF
    congr 1
    push_cast
    ring
  simp_rw [hrw]
  split_ifs with hk
  · subst hk
    simp
  · have hne : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 := by
      have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [h1, h2, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hne]
    have h3 : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * ((c + 1 : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (c : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem parseval_sq_expand (d : ℕ → ℂ) (M : ℕ) (α : ℝ) :
    ((‖expSum d M α‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
      d j * (starRingEnd ℂ) (d k) * eF ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold expSum
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [map_mul, parseval_eF_conj]
  have : d j * eF ((j : ℝ) * α) * ((starRingEnd ℂ) (d k) * eF (-((k : ℝ) * α))) =
      d j * (starRingEnd ℂ) (d k) * (eF ((j : ℝ) * α) * eF (-((k : ℝ) * α))) := by ring
  rw [this, parseval_eF_add]
  congr 2
  push_cast
  ring

theorem parseval_mul (a d : ℕ → ℂ) (L M : ℕ) (α : ℝ) :
    expSum a L α * expSum d M α = expSum (fun n => conv a d L M n) (L + M) α := by
  unfold expSum conv
  rw [Finset.sum_mul_sum, eq_comm]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  rw [Finset.mem_Icc] at ht hm
  have hmem : t + m ∈ Finset.Icc 1 (L + M) := by rw [Finset.mem_Icc]; omega
  simp only [hmem, ↓reduceIte]
  have : a t * eF ((t : ℝ) * α) * (d m * eF ((m : ℝ) * α)) =
      a t * d m * (eF ((t : ℝ) * α) * eF ((m : ℝ) * α)) := by ring
  rw [this, parseval_eF_add]
  congr 2
  push_cast
  ring

theorem parseval_conv_zero (a d : ℕ → ℂ) (L M n : ℕ) (hn : n ∉ Finset.Icc 1 (L + M)) :
    conv a d L M n = 0 := by
  unfold conv
  refine Finset.sum_eq_zero (fun t ht => Finset.sum_eq_zero (fun m hm => ?_))
  rw [Finset.mem_Icc] at ht hm hn
  have hne : t + m ≠ n := by omega
  simp only [hne, ↓reduceIte]


theorem parseval_sum (d : ℕ → ℂ) (M : ℕ) (c : ℝ) :
    ∫ α in c..(c + 1), ‖expSum d M α‖ ^ 2 = ∑ m ∈ Finset.Icc 1 M, ‖d m‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [parseval_sq_expand]
  rw [intervalIntegral.integral_finsetSum (fun j _ => ?_)]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [intervalIntegral.integral_finsetSum (fun k _ => ?_)]
    · simp_rw [intervalIntegral.integral_const_mul, parseval_orth]
      simp only [sub_eq_zero, Nat.cast_inj, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [hj, ↓reduceIte]
      rw [Complex.mul_conj', Complex.ofReal_pow]
    · exact (continuous_const.mul (parseval_eF_cont _)).intervalIntegrable _ _
  · exact (continuous_finsetSum _ (fun k _ =>
      continuous_const.mul (parseval_eF_cont _))).intervalIntegrable _ _

theorem parseval_conv (a d : ℕ → ℂ) (L M : ℕ) (S : Finset ℕ) (c : ℝ) :
    ∑ n ∈ S, ‖conv a d L M n‖ ^ 2 ≤
      ∫ α in c..(c + 1), ‖expSum a L α‖ ^ 2 * ‖expSum d M α‖ ^ 2 := by
  have h1 : ∀ α, ‖expSum a L α‖ ^ 2 * ‖expSum d M α‖ ^ 2 =
      ‖expSum (fun n => conv a d L M n) (L + M) α‖ ^ 2 := by
    intro α
    rw [← parseval_mul, norm_mul, mul_pow]
  simp_rw [h1]
  rw [parseval_sum]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n ∈ Finset.Icc 1 (L + M))]
  have h2 : ∑ n ∈ S.filter (fun n => n ∉ Finset.Icc 1 (L + M)), ‖conv a d L M n‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    rw [Finset.mem_filter] at hn
    rw [parseval_conv_zero a d L M n hn.2]
    simp
  rw [h2, add_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  exact (Finset.mem_filter.mp hn).2

-- @@ split

theorem split_arc_eq (F : ℝ → ℝ) (c Δ : ℝ) (hΔ : 0 < Δ)
    (h1 : 2 * Δ ≤ c) (h2 : c ≤ 1) :
    ∫ α in Δ..(1 + Δ), Set.indicator (Set.Ioo (c - Δ) (c + Δ)) F α =
      ∫ β in (-Δ)..Δ, F (c + β) := by
  rw [intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_indicator measurableSet_Ioo,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Set.Ioo (c - Δ) (c + Δ) ⊆ Set.Ioc Δ (1 + Δ) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Set.inter_eq_left.mpr hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left (fun x => F x) c, sub_eq_add_neg]

theorem split_pointwise (f g : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (Q : ℕ) (Δ B : ℝ) (hB : 0 ≤ B) (α : ℝ)
    (hmin : (∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Icc 1 q,
      Nat.Coprime a q → Δ ≤ |α - (a : ℝ) / (q : ℝ)|) → f α ≤ B) :
    f α * g α ≤ B * g α +
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ) ((a : ℝ) / (q : ℝ) + Δ))
          (fun x => f x * g x) α := by
  have hnn : ∀ q a : ℕ, 0 ≤ Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ) ((a : ℝ) / (q : ℝ) + Δ))
          (fun x => f x * g x) α :=
    fun q a => Set.indicator_nonneg (fun x _ => mul_nonneg (hf0 x) (hg0 x)) α
  have hS : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ) ((a : ℝ) / (q : ℝ) + Δ))
          (fun x => f x * g x) α :=
    Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => hnn q a))
  by_cases hc : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Icc 1 q,
      Nat.Coprime a q → Δ ≤ |α - (a : ℝ) / (q : ℝ)|
  · have := mul_le_mul_of_nonneg_right (hmin hc) (hg0 α)
    linarith
  · push Not at hc
    obtain ⟨q, hq, a, ha, hcop, hlt⟩ := hc
    have hin : α ∈ Set.Ioo ((a : ℝ) / (q : ℝ) - Δ) ((a : ℝ) / (q : ℝ) + Δ) := by
      rw [abs_lt] at hlt
      exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    have hterm : f α * g α = Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ)
        ((a : ℝ) / (q : ℝ) + Δ)) (fun x => f x * g x) α := by
      rw [Set.indicator_of_mem hin]
    have ha' : a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q) :=
      Finset.mem_filter.mpr ⟨ha, hcop⟩
    have h1 := Finset.single_le_sum (f := fun a : ℕ => Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ)
        ((a : ℝ) / (q : ℝ) + Δ)) (fun x => f x * g x) α) (fun a _ => hnn q a) ha'
    have h2 := Finset.single_le_sum (f := fun q : ℕ => ∑ a ∈ (Finset.Icc 1 q).filter
        (fun a => Nat.Coprime a q), Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ)
        ((a : ℝ) / (q : ℝ) + Δ)) (fun x => f x * g x) α)
        (fun q _ => Finset.sum_nonneg (fun a _ => hnn q a)) hq
    have := mul_nonneg hB (hg0 α)
    linarith

theorem split_arc_split_fixed (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (Q : ℕ) (Δ B : ℝ) (hΔ : 0 < Δ)
    (hQΔ : 2 * (Q : ℝ) * Δ ≤ 1) (hB : 0 ≤ B)
    (hmin : ∀ α ∈ Set.Icc Δ (1 + Δ), (∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Icc 1 q,
      Nat.Coprime a q → Δ ≤ |α - (a : ℝ) / (q : ℝ)|) → f α ≤ B) :
    ∫ α in Δ..(1 + Δ), f α * g α ≤ (B * ∫ α in Δ..(1 + Δ), g α) +
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-Δ)..Δ, f ((a : ℝ) / (q : ℝ) + β) * g ((a : ℝ) / (q : ℝ) + β) := by
  have hfg : Continuous (fun x => f x * g x) := hf.mul hg
  have hle : Δ ≤ 1 + Δ := by linarith
  have hind : ∀ q a : ℕ, IntervalIntegrable (Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ)
      ((a : ℝ) / (q : ℝ) + Δ)) (fun x => f x * g x)) MeasureTheory.volume Δ (1 + Δ) := by
    intro q a
    rw [intervalIntegrable_iff]
    exact ((hfg.intervalIntegrable Δ (1 + Δ)).def'.indicator measurableSet_Ioo)
  have hinner : ∀ q : ℕ, IntervalIntegrable (fun α => ∑ a ∈ (Finset.Icc 1 q).filter
      (fun a => Nat.Coprime a q), Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ)
      ((a : ℝ) / (q : ℝ) + Δ)) (fun x => f x * g x) α) MeasureTheory.volume Δ (1 + Δ) := by
    intro q
    have h := IntervalIntegrable.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a _ => hind q a)
    convert h using 1
    ext α
    simp [Finset.sum_apply]
  have hsum : IntervalIntegrable (fun α => ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter
      (fun a => Nat.Coprime a q), Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ)
      ((a : ℝ) / (q : ℝ) + Δ)) (fun x => f x * g x) α) MeasureTheory.volume Δ (1 + Δ) := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 Q) (fun q _ => hinner q)
    convert h using 1
    ext α
    simp [Finset.sum_apply]
  have hmono : ∫ α in Δ..(1 + Δ), f α * g α ≤ ∫ α in Δ..(1 + Δ), (B * g α +
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        Set.indicator (Set.Ioo ((a : ℝ) / (q : ℝ) - Δ) ((a : ℝ) / (q : ℝ) + Δ))
          (fun x => f x * g x) α) := by
    apply intervalIntegral.integral_mono_on hle (hfg.intervalIntegrable _ _)
    · exact ((hg.intervalIntegrable _ _).const_mul B).add hsum
    · intro α hα
      exact split_pointwise f g hf0 hg0 Q Δ B hB α (hmin α hα)
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add ((hg.intervalIntegrable _ _).const_mul B) hsum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun q _ => hinner q)]
  congr 1
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [intervalIntegral.integral_finsetSum (fun a _ => hind q a)]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haqr : (a : ℝ) ≤ q := by exact_mod_cast haq
  have h1 : 2 * Δ ≤ (a : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    nlinarith
  have h2 : (a : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hqpos]; exact haqr
  exact split_arc_eq (fun x => f x * g x) _ Δ hΔ h1 h2

theorem arc_split (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (Q : ℕ) (Δ B : ℝ) (hΔ : 0 < Δ)
    (hQΔ : 2 * (Q : ℝ) * Δ ≤ 1) (hB : 0 ≤ B)
    (hmin : ∀ α ∈ Set.Icc Δ (1 + Δ), (∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Icc 1 q,
      Nat.Coprime a q → Δ ≤ |α - (a : ℝ) / (q : ℝ)|) → f α ≤ B) :
    ∫ α in Δ..(1 + Δ), f α * g α ≤ (B * ∫ α in Δ..(1 + Δ), g α) +
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-Δ)..Δ, f ((a : ℝ) / (q : ℝ) + β) * g ((a : ℝ) / (q : ℝ) + β) := by
  exact split_arc_split_fixed f g hf hg hf0 hg0 Q Δ B hΔ hQΔ hB hmin

-- @@ primesum

theorem primesum_wb {X : ℝ} (hX : 1 ≤ X) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n * Real.exp (-(n:ℝ)/X) ≤
      (Real.log X + 2) * Real.exp (-1/(2*X)) ^ n := by
  have hx : 0 < X := by linarith
  have hlog := Real.log_nonneg hX
  have hr : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hpow : Real.exp (-1/(2*X)) ^ n = Real.exp (-(n:ℝ)/(2*X)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow]
  by_cases hn : n=0
  · subst n; simp; linarith
  have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  set u := (n:ℝ)/(2*X) with hu_def
  have hu : 0 ≤ u := by positivity
  have ha := Real.log_le_sub_one_of_pos (div_pos hpos hx)
  rw [Real.log_div hpos.ne' hx.ne'] at ha
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log X + 2*u := by
    have eq : 2*u = (n:ℝ)/X := by rw [hu_def]; field_simp
    rw [eq]; linarith [ArithmeticFunction.vonMangoldt_le_log (n:=n)]
  have hau : ArithmeticFunction.vonMangoldt n ≤ (Real.log X+2)*Real.exp u := by
    have hge : 1 ≤ Real.exp u := Real.one_le_exp hu
    nlinarith [Real.add_one_le_exp u,mul_le_mul_of_nonneg_left hge hlog]
  have harg : -(n:ℝ)/X = -u+-u := by rw [hu_def]; field_simp; ring
  rw [harg,Real.exp_add]
  have heq : -(n:ℝ)/(2*X) = -u := by rw [hu_def]; ring
  rw [heq]
  calc
    _ ≤ ((Real.log X+2)*Real.exp u) * (Real.exp (-u)*Real.exp (-u)) :=
      mul_le_mul_of_nonneg_right hau (by positivity)
    _ = _ := by rw [Real.exp_neg]; field_simp

theorem primesum_geom {X : ℝ} (hX : 1 ≤ X) :
    Real.exp (-1/(2*X)) < 1 ∧ (1 - Real.exp (-1/(2*X)))⁻¹ ≤ 1 + 2*X := by
  have hx : 0 < X := by linarith
  set t := 1/(2*X) with ht
  have htp : 0 < t := by positivity
  have h1 : -1/(2*X) = -t := by rw [ht]; ring
  rw [h1]
  have hlt : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine ⟨hlt, ?_⟩
  have he : (1 + t) * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have hpos : 0 < 1 - Real.exp (-t) := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  have h2X : 2 * X * t = 1 := by rw [ht]; field_simp
  nlinarith

theorem primesum_aW_norm (X : ℝ) (k : ℕ) (x : ℝ) :
    ‖aW X k * eF x‖ = ArithmeticFunction.vonMangoldt k * Real.exp (-(k:ℝ)/X) := by
  rw [norm_mul, aW, eF, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.exp_nonneg _))]

theorem primesum_sum_le {X : ℝ} (hX : 1 ≤ X) (L : ℕ) (α : ℝ) :
    ‖expSum (aW X) L α‖ ≤ (Real.log X + 2) * (1 + 2*X) := by
  obtain ⟨hr1, hr2⟩ := primesum_geom hX
  set r := Real.exp (-1/(2*X)) with hr
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hlog := Real.log_nonneg hX
  unfold expSum
  refine (norm_sum_le _ _).trans ?_
  simp_rw [primesum_aW_norm]
  calc ∑ k ∈ Finset.Icc 1 L, ArithmeticFunction.vonMangoldt k * Real.exp (-(k:ℝ)/X)
      ≤ ∑ k ∈ Finset.Icc 1 L, (Real.log X + 2) * r ^ k :=
        Finset.sum_le_sum (fun k _ => primesum_wb hX k)
    _ = (Real.log X + 2) * ∑ k ∈ Finset.Icc 1 L, r ^ k := by rw [Finset.mul_sum]
    _ ≤ (Real.log X + 2) * (1 - r)⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)
          (summable_geometric_of_lt_one hr0 hr1)
    _ ≤ _ := by gcongr

theorem primesum_fourier (n : ℕ) (α : ℝ) :
    have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
    fourier (n : ℤ) ((α : ℝ) : AddCircle (1:ℝ)) = eF ((n : ℝ) * α) := by
  rw [fourier_coe_apply, eF]
  congr 1
  push_cast
  ring

theorem primesum_link {X : ℝ} (hX : 1 ≤ X) (N : ℕ) (α : ℝ) :
    have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
    ‖expSum (aW X) N α -
      GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight X)
        ((α : ℝ) : AddCircle (1:ℝ))‖ ≤
      (Real.log X + 2) * (1 + 2*X) * Real.exp (-1/(2*X)) ^ N := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨hr1, hr2⟩ := primesum_geom hX
  set r := Real.exp (-1/(2*X)) with hr
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hlog := Real.log_nonneg hX
  set f : ℕ → ℂ := fun n => GoldbachDensityCircle.mangoldtWeight X n *
    fourier (n : ℤ) ((α : ℝ) : AddCircle (1:ℝ)) with hf
  have hfn : ∀ n, ‖f n‖ = ArithmeticFunction.vonMangoldt n * Real.exp (-(n:ℝ)/X) := by
    intro n
    rw [hf]
    dsimp only
    rw [primesum_fourier]
    exact primesum_aW_norm X n _
  have hfs : Summable (fun n => ‖f n‖) := by
    have := GoldbachDensityCircle.mangoldtWeight_summable hX
    refine this.congr (fun n => ?_)
    rw [hfn, GoldbachDensityCircle.mangoldtWeight, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _))]
  have hsplit := (hfs.of_norm).sum_add_tsum_nat_add (N+1)
  have hfin : expSum (aW X) N α = ∑ i ∈ Finset.range (N+1), f i := by
    rw [Finset.sum_range_succ', expSum]
    have h0 : f 0 = 0 := by
      rw [hf]; simp [GoldbachDensityCircle.mangoldtWeight]
    rw [h0, add_zero, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hf]
    dsimp only
    rw [primesum_fourier]
    rw [add_comm 1 k]
    rfl
  have hser : GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight X)
        ((α : ℝ) : AddCircle (1:ℝ)) = ∑' n, f n := rfl
  rw [hfin, hser, ← hsplit]
  rw [sub_add_cancel_left, norm_neg]
  have hts : Summable (fun i => ‖f (i + (N+1))‖) :=
    (summable_nat_add_iff (N+1)).mpr hfs
  refine (norm_tsum_le_tsum_norm hts).trans ?_
  have hb : ∀ i, ‖f (i + (N+1))‖ ≤ (Real.log X + 2) * r ^ (N+1) * r ^ i := by
    intro i
    rw [hfn]
    refine (primesum_wb hX _).trans (le_of_eq ?_)
    rw [pow_add]; ring
  have hgs : Summable (fun i : ℕ => (Real.log X + 2) * r ^ (N+1) * r ^ i) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine (hts.tsum_le_tsum hb hgs).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hrN : r ^ (N+1) ≤ r ^ N := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  have hi0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  calc (Real.log X + 2) * r ^ (N+1) * (1 - r)⁻¹ ≤ (Real.log X + 2) * r ^ N * (1 + 2*X) := by
        gcongr
    _ = _ := by ring

theorem primesum_prof {X : ℝ} (hX : 0 < X) {q : ℕ} (hq : 0 < q) (b : ℝ) :
    ‖GoldbachDensity.majorProfile X q b‖ ≤ X / (Nat.totient q : ℝ) ∧
      (b ≠ 0 → ‖GoldbachDensity.majorProfile X q b‖ ≤ 1 / |b|) := by
  set z : ℂ := ((X⁻¹:ℝ):ℂ) - 2*(Real.pi:ℂ)*(b:ℂ)*Complex.I with hz
  have hzr : z.re = X⁻¹ := by simp [z, Complex.mul_re, Complex.mul_im]
  have hzi : z.im = -(2*Real.pi*b) := by simp [z, Complex.mul_re, Complex.mul_im]
  have hz₁ : X⁻¹ ≤ ‖z‖ := hzr ▸ Complex.re_le_norm z
  have hz₂ : |b| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hzi, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
    exact (le_mul_of_one_le_left (abs_nonneg b) (by linarith [Real.pi_gt_three])).trans h
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hφ1 : 1 ≤ (q.totient:ℝ) := by
    have : 1 ≤ q.totient := Nat.totient_pos.mpr hq
    exact_mod_cast this
  have hzpos : 0 < ‖z‖ := (inv_pos.mpr hX).trans_le hz₁
  have heq : ‖GoldbachDensity.majorProfile X q b‖ =
      ‖((ArithmeticFunction.moebius q:ℤ):ℂ)‖ / (q.totient:ℝ) / ‖z‖ := by
    rw [GoldbachDensity.majorProfile, norm_div, norm_div, Complex.norm_natCast]
  have hm := GoldbachDensity.norm_moebius_le q
  have hm0 := norm_nonneg ((ArithmeticFunction.moebius q:ℤ):ℂ)
  constructor
  · rw [heq, div_div, div_le_div_iff₀ (by positivity) hφ]
    have h1 : 1 ≤ X * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hz₁ hX.le
      rwa [mul_inv_cancel₀ hX.ne'] at this
    nlinarith
  · intro hb
    have hbp : 0 < |b| := abs_pos.mpr hb
    rw [heq, div_div, div_le_div_iff₀ (by positivity) hbp]
    nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg b), mul_le_mul_of_nonneg_right hφ1 (norm_nonneg z)]

theorem primesum_circ {x y : ℝ} (h : (x : AddCircle (1:ℝ)) = (y : AddCircle (1:ℝ))) :
    ∃ k : ℤ, y = x + k := by
  have h' : -x + y ∈ AddSubgroup.zmultiples (1:ℝ) := QuotientAddGroup.eq.mp h
  rw [AddSubgroup.mem_zmultiples_iff] at h'
  obtain ⟨k, hk⟩ := h'
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hk
  linarith

theorem primesum_far (Q : ℕ) (Δ α β : ℝ) (q a : ℕ) (k : ℤ) (hΔ : 0 < Δ)
    (h2 : 2 * (Q : ℝ) * Δ < 1) (hα : α ∈ Set.Icc Δ (1 + Δ))
    (hH : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
      Δ ≤ |α - (a : ℝ) / (q : ℝ)|)
    (hq : 0 < q) (hqQ : q ≤ Q) (ha : a < q) (hcop : Nat.Coprime a q)
    (hk : β + (a : ℝ) / (q : ℝ) = α + k) : Δ ≤ |β| := by
  by_contra hlt
  rw [not_le] at hlt
  have hb := abs_lt.mp hlt
  obtain ⟨hα1, hα2⟩ := hα
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hc0 : 0 ≤ (a : ℝ) / (q : ℝ) := by positivity
  have hc1 : (a : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one hqr]; exact_mod_cast ha
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast (le_trans hq hqQ)
  have hΔ2 : 2 * Δ < 1 := by nlinarith
  have hk1 : (k:ℝ) < 1 := by linarith
  have hk2 : (-2:ℝ) < k := by linarith
  have hk1' : k < 1 := by exact_mod_cast hk1
  have hk2' : -2 < k := by exact_mod_cast hk2
  have hcases : k = 0 ∨ k = -1 := by omega
  rcases hcases with h0 | h0
  · subst h0
    simp only [Int.cast_zero, add_zero] at hk
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp at hk; linarith
      · exact h
    have := hH q (Finset.mem_Icc.mpr ⟨hq, hqQ⟩) a (Finset.mem_Icc.mpr ⟨ha1, ha.le⟩) hcop
    have he : α - (a : ℝ) / (q : ℝ) = β := by linarith
    rw [he] at this
    linarith
  · subst h0
    push_cast at hk
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      have hq1 : q = 1 := by simpa using hcop
      subst hq1
      have := hH 1 (Finset.mem_Icc.mpr ⟨le_refl _, hqQ⟩) 1 (Finset.mem_Icc.mpr ⟨le_refl _, le_refl _⟩)
        (Nat.coprime_one_left 1)
      have he : α - ((1:ℕ) : ℝ) / ((1:ℕ) : ℝ) = β := by push_cast at hk ⊢; linarith
      rw [he] at this
      linarith
    · have hcq : 1 / (Q:ℝ) ≤ (a : ℝ) / (q : ℝ) := by
        have h1 : (1:ℝ) ≤ a := by exact_mod_cast h
        have h2 : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
        calc 1 / (Q:ℝ) ≤ 1 / (q:ℝ) := one_div_le_one_div_of_le hqr h2
          _ ≤ _ := by gcongr
      have hQΔ : 2 * Δ < 1 / (Q:ℝ) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      linarith

set_option maxRecDepth 20000 in
theorem primesum_event (L0 : ℝ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    L0 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (N : ℝ) ∧ (Real.log (N : ℝ)) ^ 80 ≤ XN N ∧
    (Real.log (XN N) + 2) * (1 + 2 * XN N) * Real.exp (-1/(2 * XN N)) ^ N ≤ 1 := by
  set U : ℝ := max ((1600:ℝ)^5) (Real.exp (L0/1600)) with hUdef
  have hU1 : (1600:ℝ)^5 ≤ U := le_max_left _ _
  have hU2 : Real.exp (L0/1600) ≤ U := le_max_right _ _
  have hU0 : 0 < U := lt_of_lt_of_le (by norm_num) hU1
  refine ⟨Nat.ceil (U ^ 1600), fun N hN => ?_⟩
  have hNU : U ^ 1600 ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  set u : ℝ := (N:ℝ) ^ (((1600:ℕ):ℝ)⁻¹) with hudef
  have huN : u ^ 1600 = (N:ℝ) := Real.rpow_inv_natCast_pow hN0 (by norm_num)
  have huU : U ≤ u := by
    have h1 : (U ^ 1600) ^ (((1600:ℕ):ℝ)⁻¹) = U := Real.pow_rpow_inv_natCast hU0.le (by norm_num)
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hNU (by positivity)
  have hu5 : (1600:ℝ)^5 ≤ u := hU1.trans huU
  have hu2 : (2:ℝ) ≤ u := le_trans (by norm_num) hu5
  have hu0 : 0 < u := by linarith
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hL : Real.log (N:ℝ) = 1600 * Real.log u := by
    rw [← huN, Real.log_pow]; push_cast; ring
  have hlu1 : L0/1600 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos _) (hU2.trans huU)
    rwa [Real.log_exp] at this
  have hlu2 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu2
  have hl2 := Real.log_two_gt_d9
  have hlu3 : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
  set L := Real.log (N:ℝ) with hLdef
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hL0 : L0 ≤ L := by rw [hL]; linarith
  have hLu : L ≤ 1600 * u := by rw [hL]; linarith
  have hY : (N:ℝ) ^ (1/16:ℝ) = u ^ 100 := by
    rw [← huN, ← Real.rpow_natCast u 1600, ← Real.rpow_mul hu0.le,
      show (((1600:ℕ):ℝ) * (1/16:ℝ)) = ((100:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hPdef : PN N = Nat.floor (u ^ 100) := by rw [PN, hY]
  have hP1 : (PN N : ℝ) ≤ u ^ 100 := by rw [hPdef]; exact Nat.floor_le (by positivity)
  have hP2 : u ^ 100 - 1 < (PN N : ℝ) := by rw [hPdef]; exact Nat.sub_one_lt_floor _
  have hu18 : 2 * (1600:ℝ)^82 ≤ u ^ 18 := by
    have h1 : ((1600:ℝ)^5) ^ 18 ≤ u ^ 18 := pow_le_pow_left₀ (by norm_num) hu5 18
    have h2 : 2 * (1600:ℝ)^82 ≤ ((1600:ℝ)^5) ^ 18 := by norm_num
    linarith
  have hu100 : 2 ≤ u ^ 100 := by
    have := pow_le_pow_left₀ (by norm_num) hu2 100
    have h2 : (2:ℝ) ≤ 2 ^ 100 := by norm_num
    linarith
  have hL82 : L ^ 82 ≤ (PN N : ℝ) := by
    have h1 : L ^ 82 ≤ (1600 * u) ^ 82 := pow_le_pow_left₀ (by linarith) hLu 82
    have h2 : (1600 * u) ^ 82 * 2 ≤ u ^ 100 := by
      rw [mul_pow, show u ^ 100 = u ^ 18 * u ^ 82 by rw [← pow_add]]
      have h3 : 0 ≤ u ^ 82 := by positivity
      nlinarith
    linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hX80 : L ^ 80 ≤ XN N := by
    rw [XN, ← hLdef, le_div_iff₀ (by positivity), ← pow_add]
    exact hL82
  have hX1 : 1 ≤ XN N := le_trans (one_le_pow₀ hL1) hX80
  have hXu : XN N ≤ u ^ 100 := by
    rw [XN, ← hLdef]
    exact (div_le_self (by positivity) hL2).trans hP1
  refine ⟨hL0, hL1, hX80, ?_⟩
  set X := XN N with hXdef
  have hX0 : 0 < X := by linarith
  set t := (N:ℝ) / (2 * X) with htdef
  have hexp : Real.exp (-1/(2 * X)) ^ N = (Real.exp t)⁻¹ := by
    have hm : (N:ℝ) * (-1/(2 * X)) = -t := by rw [htdef]; ring
    rw [← Real.exp_nat_mul, hm, Real.exp_neg]
  rw [hexp]
  have het : 0 < Real.exp t := Real.exp_pos t
  rw [← div_eq_mul_inv, div_le_one het]
  have hlx : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX0]
  have hb1 : (Real.log X + 2) * (1 + 2 * X) ≤ 9 * X ^ 2 := by
    have hlx0 := Real.log_nonneg hX1
    have h1 : Real.log X + 2 ≤ 3 * X := by linarith
    have h2 : 1 + 2 * X ≤ 3 * X := by linarith
    calc (Real.log X + 2) * (1 + 2 * X) ≤ (3 * X) * (3 * X) :=
          mul_le_mul h1 h2 (by linarith) (by linarith)
      _ = 9 * X ^ 2 := by ring
  have hX3 : 18 * X ^ 3 ≤ (N:ℝ) := by
    have h1 : X ^ 3 ≤ (u ^ 100) ^ 3 := pow_le_pow_left₀ hX0.le hXu 3
    have h2 : (18:ℝ) ≤ u ^ 1300 := by
      have := le_self_pow₀ hu1 (show 1300 ≠ 0 by norm_num)
      linarith
    have h4 : (N:ℝ) = (u ^ 100) ^ 3 * u ^ 1300 := by
      rw [← huN, ← pow_mul, ← pow_add]
    rw [h4]
    generalize hv : (u ^ 100) ^ 3 = v at h1
    generalize hw : u ^ 1300 = w at h2
    have hv0 : 0 ≤ X ^ 3 := by positivity
    have := mul_le_mul h1 h2 (by norm_num) (by linarith)
    linarith
  have ht : 9 * X ^ 2 ≤ t := by
    rw [htdef, le_div_iff₀ (by positivity)]
    have : 9 * X ^ 2 * (2 * X) = 18 * X ^ 3 := by ring
    linarith
  have := Real.add_one_le_exp t
  linarith

theorem primesum_w {X : ℝ} (hX : 0 ≤ X) : ∃ w : ℝ, 0 ≤ w ∧ X = w ^ 40 ∧
    X ^ (3/4 + 1/40 : ℝ) = w ^ 31 ∧ X ^ (4/5 : ℝ) = w ^ 32 ∧ Real.sqrt X = w ^ 20 := by
  refine ⟨X ^ (((40:ℕ):ℝ)⁻¹), by positivity, ?_, ?_, ?_, ?_⟩
  · exact (Real.rpow_inv_natCast_pow hX (by norm_num)).symm
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num

theorem primesum_core {X C : ℝ} (hX : 1 ≤ X) (N : ℕ) (i : ℕ × ℕ) (b α : ℝ)
    (H : have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
      ‖GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight X)
        ((b + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1:ℝ)) -
        GoldbachDensity.majorProfile X i.1 b‖ ≤ C)
    (hα : ((α : ℝ) : AddCircle (1:ℝ)) =
      ((b + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1:ℝ))) :
    ‖expSum (aW X) N α‖ ≤ ‖GoldbachDensity.majorProfile X i.1 b‖ + C +
      (Real.log X + 2) * (1 + 2*X) * Real.exp (-1/(2*X)) ^ N := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  have hl := primesum_link hX N α
  rw [hα] at hl
  set S := GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight X)
        ((b + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1:ℝ))
  have he : expSum (aW X) N α = (expSum (aW X) N α - S) + (S - GoldbachDensity.majorProfile X i.1 b)
      + GoldbachDensity.majorProfile X i.1 b := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (expSum (aW X) N α - S) (S - GoldbachDensity.majorProfile X i.1 b)
  linarith

theorem A_sup : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ (L : ℕ) (α : ℝ),
    ‖expSum (aW X) L α‖ ≤ C * X * Real.log (X + 2) := by
  refine ⟨9, by norm_num, ?_⟩
  intro X hX L α
  refine (primesum_sum_le hX L α).trans ?_
  have h3 : (1:ℝ) ≤ Real.log (X + 2) := by
    have h1 : Real.log 3 ≤ Real.log (X + 2) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : (1:ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have h4 : Real.log X ≤ Real.log (X + 2) := Real.log_le_log (by linarith) (by linarith)
  have hlog := Real.log_nonneg hX
  have h5 : Real.log X + 2 ≤ 3 * Real.log (X + 2) := by linarith
  have h6 : 1 + 2 * X ≤ 3 * X := by linarith
  calc (Real.log X + 2) * (1 + 2 * X) ≤ (3 * Real.log (X + 2)) * (3 * X) := by
        apply mul_le_mul h5 h6 (by linarith) (by linarith)
    _ = 9 * X * Real.log (X + 2) := by ring

theorem A_minor : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ α ∈ Set.Icc (DN N) (1 + DN N),
    (∀ q ∈ Finset.Icc 1 (QN N), ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
      DN N ≤ |α - (a : ℝ) / (q : ℝ)|) →
    ‖expSum (aW (XN N)) N α‖ ≤ XN N / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := GoldbachDensity.rational_arc_error LFunction_eq_zero_re
    (η := 1/40) (by norm_num)
  obtain ⟨Cφ, hCφ, Hφ⟩ := GoldbachDensity.totient_ratio_bound (ε := 1/2) (by norm_num)
  obtain ⟨N0, hN0⟩ := primesum_event (max 2 (max (2 * (C₀ + 1)) (4 * Cφ ^ 2)))
  refine ⟨N0, fun N hN α hα hH => ?_⟩
  obtain ⟨hL0, hL1, hX80, htail⟩ := hN0 N hN
  have hL2 : 2 ≤ Real.log (N:ℝ) := le_trans (le_max_left _ _) hL0
  have hLC : 2 * (C₀ + 1) ≤ Real.log (N:ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0
  have hLφ : 4 * Cφ ^ 2 ≤ Real.log (N:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL0
  set L := Real.log (N:ℝ) with hLdef
  set X := XN N with hXdef
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hL1) hX80
  have hX0 : 0 < X := by linarith
  obtain ⟨w, hw0, hXw, h31, h45, hsq⟩ := primesum_w hX0.le
  have hLw : L ^ 2 ≤ w := by
    have h1 : (L ^ 2) ^ 40 ≤ w ^ 40 := by rw [← pow_mul, ← hXw]; exact hX80
    exact (pow_le_pow_iff_left₀ (by positivity) hw0 (by norm_num)).mp h1
  have hLL : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
  have hw2 : 2 ≤ w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hwC : 2 * (C₀ + 1) ≤ w := by linarith
  have hL0' : 0 < L := by linarith
  have hL20 : 0 < L ^ 2 := by positivity
  have hw20 : 2 ≤ w ^ 20 := le_trans hw2 (le_self_pow₀ hw1 (by norm_num))
  have h256 : (256:ℝ) ≤ X := by
    rw [hXw]
    have := pow_le_pow_left₀ (by norm_num) hw2 40
    have h2 : (256:ℝ) ≤ 2 ^ 40 := by norm_num
    linarith
  -- Dirichlet approximation
  set M' : ℕ := Nat.floor (Real.sqrt X / 2) with hM'
  have hM'pos : 0 < M' := by
    rw [hM', hsq]; apply Nat.floor_pos.mpr; linarith
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨i, hi, β, hx, hβ⟩ :=
    GoldbachDensityCircle.exists_rational_arc_approximation ((α : ℝ) : AddCircle (1:ℝ)) M' hM'pos
  obtain ⟨hq0, hqM, haq, hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
  have hqr : (0:ℝ) < i.1 := by exact_mod_cast hq0
  have hM'le : (M' : ℝ) ≤ Real.sqrt X / 2 := Nat.floor_le (by positivity)
  have hM'gt : Real.sqrt X / 2 < (M' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqs : (i.1 : ℝ) ≤ Real.sqrt X := by
    have : (i.1 : ℝ) ≤ M' := by exact_mod_cast hqM
    have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    linarith
  have hβ2 : |β| ≤ (2 / Real.sqrt X) / i.1 := by
    refine hβ.trans ?_
    rw [div_div, one_div]
    rw [show 2 / (Real.sqrt X * (i.1:ℝ)) = (Real.sqrt X / 2 * (i.1:ℝ))⁻¹ by field_simp]
    apply inv_anti₀ (by rw [hsq]; positivity)
    exact mul_le_mul_of_nonneg_right hM'gt.le hqr.le
  have hE := H X i β h256 hq0 hcop hqs hβ2
  rw [h31] at hE
  have hc := primesum_core hX1 N i β α hE hx
  -- the profile is at most X / (2 L^2)
  have hprof : ‖GoldbachDensity.majorProfile X i.1 β‖ ≤ X / (2 * L ^ 2) := by
    obtain ⟨hp1, hp2⟩ := primesum_prof hX0 hq0 β
    by_cases hQq : QN N < i.1
    · refine hp1.trans ?_
      have hφ0 : 0 < (Nat.totient i.1 : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
      have hratio := Hφ i.1 hq0
      set s := (i.1 : ℝ) ^ (1/2 : ℝ) with hs
      have hs0 : 0 ≤ s := by positivity
      have hss : s ^ 2 = (i.1 : ℝ) := by
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hqr.le]; norm_num
      have hqL : L ^ 5 ≤ (i.1 : ℝ) := by
        have h1 := Nat.lt_floor_add_one (L ^ 5)
        have h2 : ((QN N : ℕ) : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hQq
        rw [QN] at h2
        linarith
      have hsL : 2 * Cφ * L ^ 2 ≤ s := by
        have h1 : (2 * Cφ * L ^ 2) ^ 2 ≤ s ^ 2 := by
          rw [hss]
          have e : (2 * Cφ * L ^ 2) ^ 2 = (4 * Cφ ^ 2) * L ^ 4 := by ring
          rw [e]
          have e5 : L ^ 5 = L * L ^ 4 := by ring
          have := mul_le_mul_of_nonneg_right hLφ (by positivity : (0:ℝ) ≤ L ^ 4)
          linarith
        exact (pow_le_pow_iff_left₀ (by positivity) hs0 (by norm_num)).mp h1
      have hs1 : 0 < s := by
        have : 0 < 2 * Cφ * L ^ 2 := by positivity
        linarith
      -- 1 / φ(q) ≤ Cφ / s
      have hinv : 1 / (Nat.totient i.1 : ℝ) ≤ Cφ / s := by
        rw [div_le_div_iff₀ hφ0 hs1]
        rw [div_le_iff₀ hφ0] at hratio
        rw [← hss] at hratio
        have e : s ^ 2 = s * s := by ring
        rw [e] at hratio
        have : s * (1 * s) ≤ s * (Cφ * Nat.totient i.1) := by
          have e1 : s * (1 * s) = s * s := by ring
          have e2 : s * (Cφ * Nat.totient i.1) = Cφ * s * Nat.totient i.1 := by ring
          rw [e1, e2]; exact hratio
        exact le_of_mul_le_mul_left this hs1
      have hfin : Cφ / s ≤ 1 / (2 * L ^ 2) := by
        rw [div_le_div_iff₀ hs1 (by positivity)]
        have : Cφ * (2 * L ^ 2) = 2 * Cφ * L ^ 2 := by ring
        linarith
      calc X / (Nat.totient i.1 : ℝ) = X * (1 / (Nat.totient i.1 : ℝ)) := by ring
        _ ≤ X * (1 / (2 * L ^ 2)) := mul_le_mul_of_nonneg_left (hinv.trans hfin) hX0.le
        _ = X / (2 * L ^ 2) := by ring
    · rw [not_lt] at hQq
      obtain ⟨k, hk⟩ := primesum_circ hx
      have hΔ0 : 0 < DN N := by rw [DN]; positivity
      have hQL : (QN N : ℝ) ≤ L ^ 5 := by
        rw [QN]; exact Nat.floor_le (by positivity)
      have h2QΔ : 2 * (QN N : ℝ) * DN N < 1 := by
        rw [DN, ← hLdef, ← hXdef, hXw]
        have hL8 : L ^ 8 ≤ w ^ 4 := by
          have := pow_le_pow_left₀ (by positivity) hLw 4
          rw [← pow_mul] at this; exact this
        have h1 : 2 * (QN N : ℝ) * (L ^ 3 / w ^ 40) ≤ 2 * w ^ 4 / w ^ 40 := by
          rw [mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := mul_le_mul_of_nonneg_right hQL (by positivity : (0:ℝ) ≤ L ^ 3)
          have e : L ^ 5 * L ^ 3 = L ^ 8 := by ring
          linarith
        have h2 : 2 * w ^ 4 / w ^ 40 < 1 := by
          rw [div_lt_one (by positivity)]
          have e : w ^ 40 = w ^ 4 * w ^ 36 := by rw [← pow_add]
          rw [e]
          have h36 : 2 ^ 36 ≤ w ^ 36 := pow_le_pow_left₀ (by norm_num) hw2 36
          have h4 : 0 < w ^ 4 := by positivity
          have := mul_le_mul_of_nonneg_left h36 h4.le
          have h3 : (2:ℝ) < 2 ^ 36 := by norm_num
          have h5 := mul_lt_mul_of_pos_left h3 h4
          linarith
        linarith
      have hk' : β + (i.2 : ℝ) / (i.1 : ℝ) = α + k := by
        rw [← GoldbachDensityCircle.arcCenter]; exact hk
      have hfar := primesum_far (QN N) (DN N) α β i.1 i.2 k hΔ0 h2QΔ hα hH hq0 hQq haq hcop hk'
      have hb0 : β ≠ 0 := by
        intro h; rw [h, abs_zero] at hfar; linarith
      refine (hp2 hb0).trans ?_
      have h1 : 1 / |β| ≤ 1 / DN N := one_div_le_one_div_of_le hΔ0 hfar
      have e : 1 / DN N = X / L ^ 3 := by rw [DN, ← hLdef, ← hXdef]; field_simp
      rw [e] at h1
      refine h1.trans ?_
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 2 * L ^ 2 ≤ L ^ 3 := by
          have e : L ^ 3 = L * L ^ 2 := by ring
          rw [e]; exact mul_le_mul_of_nonneg_right hL2 hL20.le
        exact mul_le_mul_of_nonneg_left this hX0.le
  -- the error is at most X / (2 L^2)
  have herr : C₀ * w ^ 31 + 1 ≤ X / (2 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity), hXw]
    have hw31 : 1 ≤ w ^ 31 := one_le_pow₀ hw1
    have h8 : w ≤ w ^ 8 := le_self_pow₀ hw1 (by norm_num)
    have e : w ^ 40 = w ^ 8 * w * w ^ 31 := by rw [← pow_succ, ← pow_add]
    rw [e]
    have h1 : (C₀ * w ^ 31 + 1) * (2 * L ^ 2) ≤ (C₀ + 1) * w ^ 31 * (2 * w) := by
      apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
      linarith
    have h2 : (C₀ + 1) * w ^ 31 * (2 * w) = (2 * (C₀ + 1)) * w * w ^ 31 := by ring
    have h3 : (2 * (C₀ + 1)) * w ≤ w ^ 8 * w := mul_le_mul_of_nonneg_right (hwC.trans h8) hw0
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ w ^ 31)
    linarith
  have hsplit : X / L ^ 2 = X / (2 * L ^ 2) + X / (2 * L ^ 2) := by field_simp; ring
  rw [hsplit]
  linarith

theorem A_major : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ q ∈ Finset.Icc 1 (QN N),
    ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ DN N →
    ‖expSum (aW (XN N)) N ((a : ℝ) / (q : ℝ) + β)‖ ≤
      XN N / (Nat.totient q : ℝ) + (XN N) ^ (4/5 : ℝ) := by
  obtain ⟨C₀, hC₀, H⟩ := GoldbachDensity.rational_arc_error LFunction_eq_zero_re
    (η := 1/40) (by norm_num)
  obtain ⟨N0, hN0⟩ := primesum_event (max 2 (C₀ + 2))
  refine ⟨N0, fun N hN q hq a ha hcop β hβ => ?_⟩
  obtain ⟨hL0, hL1, hX80, htail⟩ := hN0 N hN
  have hL2 : 2 ≤ Real.log (N:ℝ) := le_trans (le_max_left _ _) hL0
  have hLC : C₀ + 2 ≤ Real.log (N:ℝ) := le_trans (le_max_right _ _) hL0
  set L := Real.log (N:ℝ) with hLdef
  set X := XN N with hXdef
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hL1) hX80
  have hX0 : 0 < X := by linarith
  obtain ⟨w, hw0, hXw, h31, h45, hsq⟩ := primesum_w hX0.le
  have hLw : L ^ 2 ≤ w := by
    have h1 : (L ^ 2) ^ 40 ≤ w ^ 40 := by rw [← pow_mul, ← hXw]; exact hX80
    exact (pow_le_pow_iff_left₀ (by positivity) hw0 (by norm_num)).mp h1
  have hLL : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
  have hw2 : 2 ≤ w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hwC : C₀ + 2 ≤ w := by linarith
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
  have hqpos : 0 < q := hq1
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hQL : (QN N : ℝ) ≤ L ^ 5 := by
    rw [QN]; exact Nat.floor_le (by positivity)
  have hqL : (q:ℝ) ≤ L ^ 5 := le_trans (by exact_mod_cast hqQ) hQL
  have hL8 : L ^ 8 ≤ w ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hLw 4
    rw [← pow_mul] at this; exact this
  have hw4 : w ^ 4 ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
  have hL58 : L ^ 5 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have hqs : (q:ℝ) ≤ Real.sqrt X := by rw [hsq]; linarith
  have hw20 : 0 < w ^ 20 := by positivity
  have hβ2 : |β| ≤ (2 / Real.sqrt X) / q := by
    refine hβ.trans ?_
    rw [hsq, DN, ← hLdef, ← hXdef, hXw]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : w ^ 40 = w ^ 20 * w ^ 20 := by rw [← pow_add]
    rw [e1]
    have h3 : L ^ 3 * (q:ℝ) ≤ L ^ 8 := by
      have : L ^ 3 * (q:ℝ) ≤ L ^ 3 * L ^ 5 := mul_le_mul_of_nonneg_left hqL (by positivity)
      rw [← pow_add] at this; exact this
    have h4 : L ^ 3 * (q:ℝ) * w ^ 20 ≤ w ^ 20 * w ^ 20 :=
      mul_le_mul_of_nonneg_right (by linarith) hw20.le
    have e2 : L ^ 3 * (w ^ 20 * (q:ℝ)) = L ^ 3 * (q:ℝ) * w ^ 20 := by ring
    rw [e2]
    have : 0 ≤ w ^ 20 * w ^ 20 := by positivity
    linarith
  have h256 : (256:ℝ) ≤ X := by
    rw [hXw]
    have := pow_le_pow_left₀ (by norm_num) hw2 40
    have h2 : (256:ℝ) ≤ 2 ^ 40 := by norm_num
    linarith
  -- the rational center
  have key : ∃ i : ℕ × ℕ, i.1 = q ∧ 0 < i.1 ∧ Nat.Coprime i.2 i.1 ∧
      (((a : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1:ℝ)) =
        ((β + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1:ℝ)) := by
    rcases lt_or_eq_of_le haq with hlt | heq
    · refine ⟨(q, a), rfl, hqpos, hcop, ?_⟩
      rw [GoldbachDensityCircle.arcCenter, add_comm]
    · subst heq
      have h1 : a = 1 := by simpa using hcop
      subst h1
      refine ⟨(1, 0), rfl, Nat.one_pos, Nat.coprime_zero_left 1 |>.mpr rfl, ?_⟩
      rw [GoldbachDensityCircle.arcCenter]
      simp only [Nat.cast_one, Nat.cast_zero, div_one, add_zero]
      rw [add_comm]
      exact AddCircle.coe_add_period 1 β
  obtain ⟨i, hi1, hi0, hicop, hcirc⟩ := key
  have hE := H X i β h256 hi0 hicop (by rw [hi1]; exact hqs) (by rw [hi1]; exact hβ2)
  rw [h31] at hE
  have hc := primesum_core hX1 N i β _ hE hcirc
  rw [hi1] at hc
  have hp := (primesum_prof hX0 hqpos β).1
  rw [h45]
  have hw31 : 1 ≤ w ^ 31 := one_le_pow₀ hw1
  have hw32 : w ^ 32 = w * w ^ 31 := by rw [← pow_succ']
  have : C₀ * w ^ 31 + 1 ≤ w ^ 32 := by
    rw [hw32]
    have := mul_le_mul_of_nonneg_right hwC (by positivity : (0:ℝ) ≤ w ^ 31)
    linarith
  linarith

-- @@ gallagher

theorem gallagher_arc : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ (M q : ℕ) (Δ : ℝ), N0 ≤ M → 1 ≤ q →
    q ^ 4 ≤ M → 1 / (M : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-Δ)..Δ, ‖expSum (bW bump M) M ((a : ℝ) / (q : ℝ) + β) -
        (muPhi q : ℂ) * expSum (vW bump M) M β‖ ^ 2 ≤
      C * (q : ℝ) * Δ * (M : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
  obtain ⟨h0, h1, -, h3, -⟩ := bump_props
  obtain ⟨C, hC, N0, -, h⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh LFunction_eq_zero_re bump h0 h1 h3
  refine ⟨C, hC, N0, ?_⟩
  intro M q Δ hM hq hq4 hΔ1 hΔ2
  have key := h M q Δ hM hq hq4 hΔ1 hΔ2
  simp only at key
  rw [intervalIntegral.integral_finsetSum] at key
  · exact key
  · intro a _
    apply Continuous.intervalIntegrable
    fun_prop

-- @@ decay

theorem decay_poly (v : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    (1 - z) ^ 2 * ∑ k ∈ Finset.range n, v k * z ^ k =
      ∑ k ∈ Finset.range n, (v (k+2) - 2 * v (k+1) + v k) * z ^ (k+2) +
      v 0 + v 1 * z - 2 * z * v 0 - v n * z ^ n - v (n+1) * z ^ (n+1) +
      2 * v n * z ^ (n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    ring

theorem decay_K : ∃ K : ℝ, 0 ≤ K ∧ ∀ x h : ℝ, 0 ≤ h →
    |bump (x + 2 * h) - 2 * bump (x + h) + bump x| ≤ K * h ^ 2 := by
  obtain ⟨hcd, -, -, -, -⟩ := bump_props
  have h2 : ContDiff ℝ 2 bump := hcd 2
  have hd0 : Differentiable ℝ bump := h2.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv bump) := by
    have := h2.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_eq_iterate] using this
  have hc2 : Continuous (deriv (deriv bump)) := by
    have := h2.continuous_iteratedDeriv 2 (by norm_num)
    simpa [iteratedDeriv_eq_iterate] using this
  have hcs : HasCompactSupport bump := bumpData.hasCompactSupport
  obtain ⟨K0, hK0⟩ := hc2.bounded_above_of_compact_support hcs.deriv.deriv
  refine ⟨max K0 0, le_max_right _ _, ?_⟩
  intro x h hh
  set K := max K0 0 with hKdef
  have hLip : ∀ a b : ℝ, ‖deriv bump b - deriv bump a‖ ≤ K * ‖b - a‖ := by
    intro a b
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun y _ => hd1 y) (fun y _ => le_trans (hK0 y) (le_max_left _ _)) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
  let g : ℝ → ℝ := fun t => bump (x + h + t) - bump (x + t)
  have hg : ∀ t, HasDerivAt g (deriv bump (x + h + t) - deriv bump (x + t)) t := by
    intro t
    have e1 : HasDerivAt (fun t => bump (x + h + t)) (deriv bump (x + h + t)) t := by
      exact HasDerivAt.comp_const_add (x + h) t (hd0 (x + h + t)).hasDerivAt
    have e2 : HasDerivAt (fun t => bump (x + t)) (deriv bump (x + t)) t := by
      exact HasDerivAt.comp_const_add x t (hd0 (x + t)).hasDerivAt
    exact e1.sub e2
  have hgb : ∀ t, ‖deriv g t‖ ≤ K * h := by
    intro t
    rw [(hg t).deriv]
    have := hLip (x + t) (x + h + t)
    have e : ‖x + h + t - (x + t)‖ = h := by
      rw [show x + h + t - (x + t) = h by ring, Real.norm_eq_abs, abs_of_nonneg hh]
    rw [e] at this
    exact this
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (x := 0) (y := h)
    (fun y _ => (hg y).differentiableAt) (fun y _ => hgb y) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  have e1 : g h - g 0 = bump (x + 2 * h) - 2 * bump (x + h) + bump x := by
    simp only [g]
    rw [show x + h + h = x + 2 * h by ring, add_zero, add_zero]
    ring
  rw [e1, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hh] at key
  calc _ ≤ K * h * h := key
    _ = K * h ^ 2 := by ring

theorem decay_eF_pow (k : ℕ) (γ : ℝ) : eF ((k : ℝ) * γ) = eF γ ^ k := by
  unfold eF
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem decay_norm_eF (x : ℝ) : ‖eF x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem decay_one_sub (γ : ℝ) : ‖1 - eF γ‖ ^ 2 = 4 * (Real.sin (Real.pi * γ)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold eF
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 : Real.cos (2 * Real.pi * γ) = 1 - 2 * Real.sin (Real.pi * γ) ^ 2 := by
    rw [show 2 * Real.pi * γ = 2 * (Real.pi * γ) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * γ)
  nlinarith [h1, h2]

theorem vw_decay : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ γ : ℝ,
    (Real.sin (Real.pi * γ)) ^ 2 * ‖expSum (vW bump M) M γ‖ ≤ C / (M : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := decay_K
  obtain ⟨-, -, hle1, hsupp, -⟩ := bump_props
  have hnn := bump_props.2.1
  have hzero : ∀ x : ℝ, (x < 1/5 ∨ 4/5 < x) → bump x = 0 := by
    intro x hx
    by_contra hne
    have hm := hsupp (Function.mem_support.mpr hne)
    rw [Set.mem_Icc] at hm
    rcases hx with hx | hx <;> linarith [hm.1, hm.2]
  refine ⟨K + 25, by linarith, ?_⟩
  intro M hM γ
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hsin0 : 0 ≤ (Real.sin (Real.pi * γ)) ^ 2 := sq_nonneg _
  have hsin1 : (Real.sin (Real.pi * γ)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
  have hv1 : ∀ k : ℕ, ‖vW bump M k‖ ≤ 1 := by
    intro k
    unfold vW
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    exact hle1 _
  set v : ℕ → ℂ := fun k => vW bump M k with hvdef
  set z := eF γ with hz
  have hSr : expSum (vW bump M) M γ = ∑ k ∈ Finset.range (M + 1), v k * z ^ k := by
    unfold expSum
    have hI : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ']
    have h0 : v 0 = 0 := by
      simp only [hvdef, vW]
      rw [hzero _ (Or.inl (by simp))]
      simp
    rw [h0, zero_mul, add_zero, show M + 1 - 1 = M by omega]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [decay_eF_pow, add_comm 1 k]
  by_cases hM6 : M < 6
  · have hSle : ‖expSum (vW bump M) M γ‖ ≤ M := by
      unfold expSum
      calc ‖∑ k ∈ Finset.Icc 1 M, vW bump M k * eF ((k : ℝ) * γ)‖
          ≤ ∑ k ∈ Finset.Icc 1 M, ‖vW bump M k * eF ((k : ℝ) * γ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 M, (1:ℝ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_mul, decay_norm_eF, mul_one]
          exact hv1 k
        _ = M := by simp
    have hM5 : (M : ℝ) ≤ 5 := by exact_mod_cast (show M ≤ 5 by omega)
    have h25 : (M : ℝ) ≤ (K + 25) / M := by
      rw [le_div_iff₀ hMpos]; nlinarith
    calc _ ≤ 1 * ‖expSum (vW bump M) M γ‖ :=
          mul_le_mul_of_nonneg_right hsin1 (norm_nonneg _)
      _ ≤ M := by linarith
      _ ≤ _ := h25
  · have hM6' : (6:ℝ) ≤ M := by exact_mod_cast (show 6 ≤ M by omega)
    have hvz : ∀ k : ℕ, (k = 0 ∨ k = 1 ∨ M + 1 ≤ k) → v k = 0 := by
      intro k hk
      simp only [hvdef, vW]
      rw [hzero]
      · simp
      rcases hk with hk | hk | hk
      · subst hk; left; simp
      · subst hk; left
        rw [Nat.cast_one, div_lt_iff₀ hMpos]; linarith
      · right
        have : (M : ℝ) + 1 ≤ k := by exact_mod_cast hk
        rw [lt_div_iff₀ hMpos]; linarith
    have hid := decay_poly v z (M + 1)
    rw [hvz 0 (Or.inl rfl), hvz 1 (Or.inr (Or.inl rfl)), hvz (M + 1) (Or.inr (Or.inr le_rfl)),
      hvz (M + 1 + 1) (Or.inr (Or.inr (by omega)))] at hid
    simp only [zero_mul, mul_zero, add_zero, sub_zero] at hid
    have hzn : ‖z‖ = 1 := decay_norm_eF γ
    have hterm : ∀ k : ℕ, ‖(v (k+2) - 2 * v (k+1) + v k) * z ^ (k+2)‖ ≤ K * (1 / (M:ℝ)) ^ 2 := by
      intro k
      rw [norm_mul, norm_pow, hzn, one_pow, mul_one]
      have e : v (k+2) - 2 * v (k+1) + v k =
          ((bump ((k:ℝ)/M + 2 * (1/M)) - 2 * bump ((k:ℝ)/M + 1/M) + bump ((k:ℝ)/M) : ℝ) : ℂ) := by
        simp only [hvdef, vW]
        push_cast
        congr 3 <;> field_simp
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact hK _ _ (by positivity)
    have hbound : ‖(1 - z) ^ 2 * expSum (vW bump M) M γ‖ ≤ (M + 1) * (K * (1 / (M:ℝ)) ^ 2) := by
      rw [hSr, hid]
      calc _ ≤ ∑ k ∈ Finset.range (M + 1), ‖(v (k+2) - 2 * v (k+1) + v k) * z ^ (k+2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (M + 1), K * (1 / (M:ℝ)) ^ 2 :=
            Finset.sum_le_sum (fun k _ => hterm k)
        _ = _ := by simp
    rw [norm_mul, norm_pow, decay_one_sub] at hbound
    have h2 : (M + 1) * (K * (1 / (M:ℝ)) ^ 2) ≤ 4 * ((K + 25) / M) := by
      have e1 : (M + 1) * (K * (1 / (M:ℝ)) ^ 2) = ((M + 1) * K) / (M:ℝ) ^ 2 := by
        field_simp
      have e2 : 4 * ((K + 25) / (M:ℝ)) = (4 * M * (K + 25)) / (M:ℝ) ^ 2 := by
        field_simp
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    nlinarith

-- @@ model

theorem model_eF_add (x y : ℝ) : eF (x + y) = eF x * eF y := by
  unfold eF
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem model_eF_int (n : ℤ) : eF (n : ℝ) = 1 := by
  unfold eF
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem model_eF_nat_mul (j : ℕ) (x : ℝ) : eF ((j : ℝ) * x) = eF x ^ j := by
  unfold eF
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem model_eF_eq_one (x : ℝ) (h : eF x = 1) : ∃ n : ℤ, x = n := by
  unfold eF at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (((x - n : ℝ)) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast at hn ⊢
    rw [sub_mul, ← hn]
    ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have := Complex.ofReal_eq_zero.mp h3
    linarith
  · exfalso
    simp [Complex.I_ne_zero, hpi] at h3

theorem model_geom (d m : ℕ) (hd : 0 < d) :
    ∑ j ∈ Finset.range d, eF ((m : ℝ) * ((j : ℝ) / (d : ℝ))) =
      if d ∣ m then (d : ℂ) else 0 := by
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hpow : ∀ j : ℕ, eF ((m : ℝ) * ((j : ℝ) / (d : ℝ))) = eF ((m : ℝ) / (d : ℝ)) ^ j := by
    intro j
    rw [← model_eF_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hdm
  · obtain ⟨k, rfl⟩ := hdm
    have h1 : ((d * k : ℕ) : ℝ) / (d : ℝ) = ((k : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [h1, model_eF_int]
    simp
  · have hne : eF ((m : ℝ) / (d : ℝ)) ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := model_eF_eq_one _ h
      apply hdm
      have h1 : (m : ℝ) = (d : ℝ) * (n : ℝ) := by
        rw [div_eq_iff hdR] at hn
        linarith
      have h2 : (m : ℤ) = (d : ℤ) * n := by exact_mod_cast h1
      have h3 : (d : ℤ) ∣ (m : ℤ) := ⟨n, h2⟩
      exact Int.natCast_dvd_natCast.mp h3
    rw [geom_sum_eq hne]
    have h4 : eF ((m : ℝ) / (d : ℝ)) ^ d = 1 := by
      rw [← model_eF_nat_mul]
      have h5 : (d : ℝ) * ((m : ℝ) / (d : ℝ)) = ((m : ℤ) : ℝ) := by
        push_cast
        field_simp
      rw [h5, model_eF_int]
    rw [h4]
    simp

theorem model_period (c : ℕ → ℂ) (L : ℕ) (β : ℝ) (n : ℤ) :
    expSum c L (β + n) = expSum c L β := by
  unfold expSum
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h1 : (k : ℝ) * (β + n) = (k : ℝ) * β + ((k * n : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h1, model_eF_add, model_eF_int, mul_one]

theorem model_sin (x δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ n : ℤ, δ ≤ |x - n|) :
    (2 * δ) ^ 2 ≤ (Real.sin (Real.pi * x)) ^ 2 := by
  set y := x - round x with hy
  have hy1 : |y| ≤ 1/2 := abs_sub_round x
  have hy2 : δ ≤ |y| := h (round x)
  have hs1 : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * y) ^ 2 := by
    have h1 : Real.pi * x = Real.pi * y + (round x : ℤ) * Real.pi := by
      rw [hy]
      ring
    rw [h1, Real.sin_add_int_mul_pi, ← sq_abs, abs_mul, abs_neg_one_zpow, one_mul, sq_abs]
  have hs2 : Real.sin (Real.pi * y) ^ 2 = Real.sin (Real.pi * |y|) ^ 2 := by
    rcases abs_choice y with h2 | h2
    · rw [h2]
    · rw [h2, mul_neg, Real.sin_neg, neg_sq]
  have hs3 : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have h3 := Real.mul_le_sin (x := Real.pi * |y|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg y])
    have h4 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by
      field_simp
    linarith
  rw [hs1, hs2]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The coefficient (V/phi V) mu(d)/d, written with the integer quotient V/d. -/
noncomputable def model_c (V d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((V / d : ℕ) : ℝ) / (Nat.totient V : ℝ)

theorem model_musum (n : ℕ) :
    ∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℤ) = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

theorem model_phisum (r : ℕ) (hr : 0 < r) :
    ∑ e ∈ r.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ((r / e : ℕ) : ℝ) =
      (Nat.totient r : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp (by
      intro n _
      have := Nat.sum_totient n
      exact_mod_cast this) r hr
  rw [Nat.sum_divisorsAntidiagonal (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (b : ℝ))]
    at h
  exact h

theorem model_cop_sum (V m : ℕ) (hV : V ≠ 0) :
    ∑ d ∈ V.divisors, model_c V d * (if d ∣ m then (d : ℝ) else 0) =
      (V : ℝ) / (Nat.totient V : ℝ) * (if Nat.Coprime m V then 1 else 0) := by
  have h1 : ∀ d ∈ V.divisors, model_c V d * (if d ∣ m then (d : ℝ) else 0) =
      (V : ℝ) / (Nat.totient V : ℝ) *
        (if d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) := by
    intro d hd
    have hdV := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    split_ifs
    · unfold model_c
      rw [Nat.cast_div hdV hd0]
      field_simp
    · simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  have h2 : V.divisors.filter (fun d => d ∣ m) = (Nat.gcd m V).divisors := by
    ext d
    have hg : Nat.gcd m V ≠ 0 := Nat.gcd_ne_zero_right hV
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [h2]
  have h3 := model_musum (Nat.gcd m V)
  have h4 : ∑ i ∈ (Nat.gcd m V).divisors, ((ArithmeticFunction.moebius i : ℤ) : ℝ) =
      ((∑ i ∈ (Nat.gcd m V).divisors, (ArithmeticFunction.moebius i : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h4, h3]
  unfold Nat.Coprime
  split_ifs <;> simp

theorem model_decomp (M V : ℕ) (hV : V ≠ 0) (α : ℝ) :
    expSum (mW bump M V) M α = ∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
      (model_c V d : ℂ) * expSum (vW bump M) M (α + (j : ℝ) / (d : ℝ)) := by
  unfold expSum
  have hpt : ∀ m ∈ Finset.Icc 1 M, mW bump M V m * eF ((m : ℝ) * α) =
      ∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
        (model_c V d : ℂ) * (vW bump M m * eF ((m : ℝ) * (α + (j : ℝ) / (d : ℝ)))) := by
    intro m _
    have hj : ∀ d ∈ V.divisors, ∑ j ∈ Finset.range d,
        (model_c V d : ℂ) * (vW bump M m * eF ((m : ℝ) * (α + (j : ℝ) / (d : ℝ)))) =
        vW bump M m * eF ((m : ℝ) * α) *
          (((model_c V d * (if d ∣ m then (d : ℝ) else 0)) : ℝ) : ℂ) := by
      intro d hd
      have hdpos := Nat.pos_of_mem_divisors hd
      have hg := model_geom d m hdpos
      have hc : (((model_c V d * (if d ∣ m then (d : ℝ) else 0)) : ℝ) : ℂ) =
          (model_c V d : ℂ) * (if d ∣ m then (d : ℂ) else 0) := by
        split_ifs <;> simp
      rw [hc, ← hg, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_add, model_eF_add]
      ring
    rw [Finset.sum_congr rfl hj, ← Finset.mul_sum, ← Complex.ofReal_sum, model_cop_sum V m hV]
    unfold mW vW
    push_cast
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]

theorem model_count1 (d c : ℕ) (hd : 0 < d) :
    ((Finset.range d).filter (fun j => d ∣ c + j)).card = 1 := by
  rw [Finset.card_eq_one]
  have hr : c % d < d := Nat.mod_lt _ hd
  obtain ⟨r, hrdef⟩ : ∃ r, r = c % d := ⟨_, rfl⟩
  rw [← hrdef] at hr
  have hc : c = r + d * (c / d) := by rw [hrdef]; exact (Nat.mod_add_div c d).symm
  have key : ∀ j, d ∣ c + j ↔ d ∣ r + j := by
    intro j
    have h1 : c + j = (r + j) + d * (c / d) := by omega
    rw [h1]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  refine ⟨if r = 0 then 0 else d - r, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, key]
  constructor
  · rintro ⟨hj, k, hk⟩
    have hk2 : k < 2 := by
      by_contra hcon
      push_neg at hcon
      nlinarith
    interval_cases k <;> split_ifs <;> omega
  · intro hj
    split_ifs at hj with h0
    · subst hj
      exact ⟨hd, 0, by omega⟩
    · exact ⟨by omega, 1, by omega⟩

theorem model_countq (q d a : ℕ) (hq : 0 < q) (hd : 0 < d) (hcop : Nat.Coprime a q) :
    ((Finset.range d).filter (fun j => q * d ∣ a * d + j * q)).card =
      if q ∣ d then 1 else 0 := by
  split_ifs with hqd
  · obtain ⟨e, rfl⟩ := hqd
    have h1 : ∀ j, q * (q * e) ∣ a * (q * e) + j * q ↔ q * e ∣ a * e + j := by
      intro j
      rw [show a * (q * e) + j * q = q * (a * e + j) by ring]
      exact Nat.mul_dvd_mul_iff_left hq
    simp_rw [h1]
    exact model_count1 _ _ hd
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    apply hqd
    have h1 : q ∣ a * d + j * q := (dvd_mul_right q d).trans h
    have h2 : q ∣ a * d := (Nat.dvd_add_left (dvd_mul_left q j)).mp h1
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop) h2

theorem model_coef (V q : ℕ) (hV : Squarefree V) (hq : 0 < q) :
    ∑ d ∈ V.divisors, (if q ∣ d then model_c V d else 0) = if q ∣ V then muPhi q else 0 := by
  split_ifs with hqV
  · obtain ⟨r, rfl⟩ := hqV
    have hV0 : q * r ≠ 0 := hV.ne_zero
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hV0)
    have hcop : Nat.Coprime q r := Nat.coprime_of_squarefree_mul hV
    rw [← Finset.sum_filter]
    have himg : (q * r).divisors.filter (fun d => q ∣ d) = r.divisors.image (fun e => q * e) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, _⟩, e, rfl⟩
        refine ⟨e, ⟨?_, hr.ne'⟩, rfl⟩
        exact Nat.dvd_of_mul_dvd_mul_left hq (by assumption)
      · rintro ⟨e, ⟨he, _⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left q he, hV0⟩, dvd_mul_right q e⟩
    rw [himg, Finset.sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hq h)]
    have hphr : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
    have h1 : ∀ e ∈ r.divisors, model_c (q * r) (q * e) =
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) / (Nat.totient r : ℝ) *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ) * ((r / e : ℕ) : ℝ)) := by
      intro e he
      have hce : Nat.Coprime q e := Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hcop
      unfold model_c
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hce,
        Nat.mul_div_mul_left _ _ hq, Nat.totient_mul hcop]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, model_phisum r hr]
    unfold muPhi
    field_simp
  · apply Finset.sum_eq_zero
    intro d hd
    rw [if_neg]
    intro hqd
    exact hqV (hqd.trans (Nat.dvd_of_mem_divisors hd))

theorem model_c_le (V d : ℕ) (hV : V ≠ 0) : |model_c V d| ≤ (V : ℝ) := by
  have hph : (1 : ℝ) ≤ (Nat.totient V : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hV)
  have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hdiv : ((V / d : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.div_le_self V d
  have h0 : (0 : ℝ) ≤ ((V / d : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold model_c
  rw [abs_div, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0:ℝ) ≤ (Nat.totient V : ℝ)),
    div_le_iff₀ (by linarith)]
  have := abs_nonneg ((ArithmeticFunction.moebius d : ℤ) : ℝ)
  nlinarith

theorem model_arc (Cd : ℝ) (M V Q q a : ℕ) (β : ℝ) (hM : 1 ≤ M)
    (hd : ∀ γ : ℝ, (Real.sin (Real.pi * γ)) ^ 2 * ‖expSum (vW bump M) M γ‖ ≤ Cd / (M : ℝ))
    (hV : Squarefree V) (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ Finset.Icc 1 q)
    (hcop : Nat.Coprime a q) (hβ : 2 * (Q : ℝ) * (V : ℝ) * |β| ≤ 1) :
    ‖expSum (mW bump M V) M ((a : ℝ) / (q : ℝ) + β) -
      (if q ∣ V then (muPhi q : ℂ) else 0) * expSum (vW bump M) M β‖ ≤
      Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 5 / (M : ℝ) := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  have hV0 : V ≠ 0 := hV.ne_zero
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hCd : 0 ≤ Cd := by
    have h1 := hd (1/2)
    rw [show Real.pi * (1/2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
    have h0 : 0 ≤ ‖expSum (vW bump M) M (1/2)‖ := norm_nonneg _
    have h2 : 0 ≤ Cd / (M : ℝ) := by linarith
    by_contra hneg
    push_neg at hneg
    have := div_neg_of_neg_of_pos hneg hMpos
    linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  rw [model_decomp M V hV0]
  have hmain : (if q ∣ V then (muPhi q : ℂ) else 0) = ∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
      (if q * d ∣ a * d + j * q then (model_c V d : ℂ) else 0) := by
    have h1 : ∀ d ∈ V.divisors, ∑ j ∈ Finset.range d,
        (if q * d ∣ a * d + j * q then (model_c V d : ℂ) else 0) =
        (((if q ∣ d then model_c V d else 0) : ℝ) : ℂ) := by
      intro d hd'
      have hdpos := Nat.pos_of_mem_divisors hd'
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        model_countq q d a hq1 hdpos hcop]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Complex.ofReal_sum, model_coef V q hV hq1]
    split_ifs <;> simp
  have hterm : ∀ d ∈ V.divisors, ∀ j ∈ Finset.range d,
      ‖(model_c V d : ℂ) * expSum (vW bump M) M ((a : ℝ) / (q : ℝ) + β + (j : ℝ) / (d : ℝ)) -
        (if q * d ∣ a * d + j * q then (model_c V d : ℂ) else 0) * expSum (vW bump M) M β‖ ≤
      (V : ℝ) * (Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ)) := by
    intro d hd' j _
    have hdpos := Nat.pos_of_mem_divisors hd'
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hdV : (d : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.divisor_le hd'
    have hnn : 0 ≤ (V : ℝ) * (Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ)) := by positivity
    by_cases hP : q * d ∣ a * d + j * q
    · obtain ⟨k, hk⟩ := hP
      have hk' : (a : ℝ) * d + j * q = q * d * k := by exact_mod_cast hk
      have hγ : (a : ℝ) / (q : ℝ) + β + (j : ℝ) / (d : ℝ) = β + ((k : ℤ) : ℝ) := by
        have h2 : (a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) = (k : ℝ) := by
          field_simp
          linarith
        push_cast
        linarith
      rw [if_pos ⟨k, hk⟩, hγ, model_period, sub_self, norm_zero]
      exact hnn
    · rw [if_neg hP, zero_mul, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      set γ := (a : ℝ) / (q : ℝ) + β + (j : ℝ) / (d : ℝ) with hγdef
      set D : ℝ := (q : ℝ) * (d : ℝ) with hD
      have hDpos : 0 < D := by positivity
      have hDle : D ≤ (Q : ℝ) * (V : ℝ) := mul_le_mul hqQR hdV hdR.le (by linarith)
      have hβD : 2 * D * |β| ≤ 1 := by
        have : 2 * D * |β| ≤ 2 * (Q : ℝ) * (V : ℝ) * |β| := by
          have := abs_nonneg β
          nlinarith
        linarith
      have hdist : ∀ n : ℤ, 1 / (2 * D) ≤ |γ - n| := by
        intro n
        have hN : (a : ℤ) * d + j * q - n * (q * d) ≠ 0 := by
          intro h0
          apply hP
          have h3 : ((q * d : ℕ) : ℤ) ∣ ((a * d + j * q : ℕ) : ℤ) := ⟨n, by push_cast; linarith⟩
          exact Int.natCast_dvd_natCast.mp h3
        have h1 := Int.one_le_abs hN
        have h1R : (1 : ℝ) ≤ |(a : ℝ) * d + j * q - n * (q * d)| := by
          have : (1 : ℝ) ≤ |(((a : ℤ) * d + j * q - n * (q * d) : ℤ) : ℝ)| := by exact_mod_cast h1
          push_cast at this
          exact this
        have ht : ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) - n) * D =
            (a : ℝ) * d + j * q - n * (q * d) := by
          rw [hD]
          field_simp
        have ht2 : 1 ≤ |(a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) - n| * D := by
          rw [← abs_of_pos hDpos, ← abs_mul, ht]
          exact h1R
        have h4 : |(a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) - n| - |β| ≤ |γ - n| := by
          have h5 : γ - n = ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) - n) + β := by
            rw [hγdef]
            ring
          rw [h5]
          have := abs_add_le ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) - n + β) (-β)
          rw [add_neg_cancel_right, abs_neg] at this
          linarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hs := model_sin γ (1 / (2 * D)) (by positivity) hdist
      have hdγ := hd γ
      have hS : ‖expSum (vW bump M) M γ‖ ≤ Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ) := by
        have h2 : (2 * (1 / (2 * D))) ^ 2 = 1 / D ^ 2 := by
          field_simp
        rw [h2] at hs
        have h3 : 1 / D ^ 2 * ‖expSum (vW bump M) M γ‖ ≤ Cd / (M : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) hdγ
        have h4 : ‖expSum (vW bump M) M γ‖ ≤ D ^ 2 * (Cd / (M : ℝ)) := by
          have h5 : ‖expSum (vW bump M) M γ‖ = D ^ 2 * (1 / D ^ 2 * ‖expSum (vW bump M) M γ‖) := by
            field_simp
          rw [h5]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        have h6 : D ^ 2 ≤ (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ hDpos.le hDle 2
        have h7 : D ^ 2 * (Cd / (M : ℝ)) ≤ (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Cd / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
        have h8 : (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 * (Cd / (M : ℝ)) =
            Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ) := by ring
        linarith
      exact mul_le_mul (model_c_le V d hV0) hS (norm_nonneg _) (by positivity)
  have hsumd : ∑ d ∈ V.divisors, (d : ℝ) ≤ (V : ℝ) * (V : ℝ) := by
    calc ∑ d ∈ V.divisors, (d : ℝ) ≤ ∑ d ∈ V.divisors, (V : ℝ) := by
          refine Finset.sum_le_sum (fun d hd' => ?_)
          exact_mod_cast Nat.divisor_le hd'
      _ = (V.divisors.card : ℝ) * (V : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V : ℝ) * (V : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Nat.card_divisors_le_self V
  rw [hmain]
  calc ‖∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
          (model_c V d : ℂ) * expSum (vW bump M) M ((a : ℝ) / (q : ℝ) + β + (j : ℝ) / (d : ℝ)) -
        (∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
          (if q * d ∣ a * d + j * q then (model_c V d : ℂ) else 0)) * expSum (vW bump M) M β‖
        = ‖∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
          ((model_c V d : ℂ) * expSum (vW bump M) M ((a : ℝ) / (q : ℝ) + β + (j : ℝ) / (d : ℝ)) -
          (if q * d ∣ a * d + j * q then (model_c V d : ℂ) else 0) * expSum (vW bump M) M β)‖ := by
          congr 1
          simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    _ ≤ ∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
          ‖(model_c V d : ℂ) * expSum (vW bump M) M ((a : ℝ) / (q : ℝ) + β + (j : ℝ) / (d : ℝ)) -
          (if q * d ∣ a * d + j * q then (model_c V d : ℂ) else 0) * expSum (vW bump M) M β‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun d _ => ?_))
          exact norm_sum_le _ _
    _ ≤ ∑ d ∈ V.divisors, ∑ j ∈ Finset.range d,
          (V : ℝ) * (Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ)) :=
          Finset.sum_le_sum (fun d hd' => Finset.sum_le_sum (fun j hj => hterm d hd' j hj))
    _ = (∑ d ∈ V.divisors, (d : ℝ)) * ((V : ℝ) * (Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((V : ℝ) * (V : ℝ)) * ((V : ℝ) * (Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 2 / (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hsumd (by positivity)
    _ = Cd * (Q : ℝ) ^ 2 * (V : ℝ) ^ 5 / (M : ℝ) := by ring

end KcAAS
