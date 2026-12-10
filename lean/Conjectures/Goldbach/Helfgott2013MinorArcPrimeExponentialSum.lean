import Conjectures.Goldbach.VinogradovThreePrimes

open Filter Finset Real
open OAI.Problem337

private noncomputable def arcPrimeSum (N : ℕ) (α : ℝ) : ℂ :=
  Vaughan.weightedSum (Ioc 0 N) (fun n => VaughanBilinear.phase (α*n)) ArithmeticFunction.vonMangoldt

private lemma arc_sum_eq (N : ℕ) (α : ℝ) :
    (∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((α*(n:ℝ):ℝ):ℂ))) = arcPrimeSum N α := by
  have hset : Icc 1 N = Ioc 0 N := by ext n; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [hset]
  unfold arcPrimeSum Vaughan.weightedSum
  apply sum_congr rfl
  intro n _
  congr 2
  push_cast
  ring

private lemma arc_trivial (N : ℕ) (α : ℝ) : ‖arcPrimeSum N α‖ ≤ (Real.log 4 + 4) * N := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * VaughanBilinear.phase (α*n)‖ := norm_sum_le _ _
    _ = Chebyshev.psi (N:ℝ) := by
      simp [Chebyshev.psi, VaughanBilinear.norm_phase, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := _))]
    _ ≤ _ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)

private lemma arc_log_ge_one {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hx)

private lemma arc_envelope_eq (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    Vaughan.approximationEnvelope x q =
      x*q^(-(1/2:ℝ)) + x^(4/5:ℝ) + x^(1/2:ℝ)*q^(1/2:ℝ) := by
  rw [Vaughan.approximationEnvelope, Real.sqrt_mul hx q, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.rpow_neg hq]; ring

/- The source estimate uses an integer endpoint and denominators at most that
endpoint. For larger denominators the square-root term already dominates x. -/
private lemma arc_uniform : ∃ C : ℝ, 0 < C ∧ ∀ (x α : ℝ) (a : ℤ) (q : ℕ),
    3 ≤ x → 1 ≤ q → a.natAbs.Coprime q → |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
    ‖arcPrimeSum ⌊x⌋₊ α‖ ≤ C * (Real.log x)^4 * Vaughan.approximationEnvelope x q := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp Vaughan.eventually_vonMangoldt_sum_log_bound
  let K := Real.log 4 + 4
  have hK : 0 < K := by dsimp [K]; positivity
  let C : ℝ := 16200 + K * ((J:ℝ)+1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : (16200:ℝ) ≤ C := by dsimp [C]; apply le_add_of_nonneg_right; positivity
  have hCK : K ≤ C := by dsimp [C]; nlinarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) J)]
  refine ⟨C,hC,?_⟩
  intro x α a q hx hq hc happ
  let n := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hnle : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL := arc_log_ge_one hx
  have hL4 : 1 ≤ (Real.log x)^4 := one_le_pow₀ hL
  have hE := Vaughan.approximationEnvelope_nonneg x q hx0.le
  by_cases hsmall : n < J
  · have hnj : (n:ℝ) ≤ J := by exact_mod_cast hsmall.le
    have hpow : (1:ℝ) ≤ x^(4/5:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hE1 : 1 ≤ Vaughan.approximationEnvelope x q := by
      unfold Vaughan.approximationEnvelope
      linarith [div_nonneg hx0.le (Real.sqrt_nonneg (q:ℝ)), Real.sqrt_nonneg (x*q)]
    calc
      _ ≤ K * (n:ℝ) := arc_trivial n α
      _ ≤ C := by dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left hnj hK.le]
      _ ≤ C*(Real.log x)^4 * Vaughan.approximationEnvelope x q := by
        calc C = C*1*1 := by ring
             _ ≤ _ := by gcongr
  · by_cases hqn : q ≤ n
    · have hs := hJ n (le_of_not_gt hsmall) α a q hq
          (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)) happ hqn
      have hl : Real.log (n:ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hq.trans hqn) hnle
      have hem : Vaughan.approximationEnvelope n q ≤ Vaughan.approximationEnvelope x q := by
        unfold Vaughan.approximationEnvelope; gcongr
      have hEn := Vaughan.approximationEnvelope_nonneg (n:ℝ) (q:ℝ) hn0
      calc
        _ ≤ 16200 * (Real.log (n:ℝ))^4 * Vaughan.approximationEnvelope n q := hs
        _ ≤ C * (Real.log x)^4 * Vaughan.approximationEnvelope x q := by gcongr
    · have hqx : x ≤ (q:ℝ) := (Nat.lt_of_floor_lt (lt_of_not_ge hqn)).le
      have hbig : x ≤ Vaughan.approximationEnvelope x q := by
        have hs : x ≤ Real.sqrt (x*(q:ℝ)) := by
          calc x = Real.sqrt (x*x) := (Real.sqrt_mul_self hx0.le).symm
               _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqx hx0.le)
        unfold Vaughan.approximationEnvelope
        linarith [Real.rpow_nonneg hx0.le (4/5:ℝ),div_nonneg hx0.le (Real.sqrt_nonneg (q:ℝ))]
      calc
        _ ≤ K * (n:ℝ) := arc_trivial n α
        _ ≤ C * x := by gcongr
        _ = (C * 1) * x := by ring
        _ ≤ _ := by gcongr

theorem Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum : (letI := Classical.propDecidable;
(∃ C_min : ℝ, 0 < C_min ∧
  ∀ (x α : ℝ) (a : ℤ) (q : ℕ),
    3 ≤ x → 1 ≤ q → Nat.Coprime (Int.natAbs a) q →
    |α - ((a : ℝ) / (q : ℝ))| ≤ 1 / ((q : ℝ) ^ 2) →
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))‖ ≤
      C_min * ((Real.log x) ^ 4) *
        (x * ((q : ℝ) ^ (-((1 : ℝ) / 2))) +
         (x ^ ((4 : ℝ) / 5)) +
         (x ^ ((1 : ℝ) / 2)) * ((q : ℝ) ^ ((1 : ℝ) / 2)))) ∧
(∀ B : ℝ, 0 < B →
  ∃ C_arc : ℝ, 0 < C_arc ∧
    ∀ (N : ℕ) (α : ℝ) (a : ℤ) (q : ℕ),
      4 ≤ N → 1 ≤ q → Nat.Coprime (Int.natAbs a) q →
      ((Real.log (N : ℝ)) ^ (2 * B + 10)) ≤ (q : ℝ) →
      (q : ℝ) ≤ (N : ℝ) / ((Real.log (N : ℝ)) ^ (2 * B + 10)) →
      |α - ((a : ℝ) / (q : ℝ))| ≤ 1 / ((q : ℝ) ^ 2) →
      ‖∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))‖ ≤
        C_arc * (N : ℝ) / ((Real.log (N : ℝ)) ^ B))) := by
  classical
  obtain ⟨C,hC,hv⟩ := arc_uniform
  constructor
  · refine ⟨C,hC,?_⟩
    intro x α a q hx hq hc happ
    rw [arc_sum_eq, ← arc_envelope_eq _ _ (by linarith) (Nat.cast_nonneg q)]
    exact hv x α a q hx hq hc happ
  · intro B hB
    have logGrowth := (isLittleO_log_rpow_rpow_atTop (B+4) (show (0:ℝ)<1/5 by norm_num)).bound (by norm_num : (0:ℝ)<1)
    obtain ⟨U,hU⟩ := eventually_atTop.mp logGrowth
    let V := max 4 U
    let K := Real.log 4 + 4
    let A := 3*C + K*(Real.log V)^B
    have hK : 0 < K := by dsimp [K]; positivity
    have hV4 : 4 ≤ V := le_max_left _ _
    have hLV : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
    have hA : 0 < A := by dsimp [A]; positivity
    have hAC : 3*C ≤ A := by dsimp [A]; linarith [mul_nonneg hK.le (Real.rpow_nonneg hLV B)]
    have hAK : K*(Real.log V)^B ≤ A := by dsimp [A]; linarith
    refine ⟨A,hA,?_⟩
    intro N α a q hN hq hc hlow hhigh happ
    have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
    have hn0 : (0:ℝ) < N := by linarith
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    let L := Real.log (N:ℝ)
    have hL : 1 ≤ L := arc_log_ge_one (by linarith)
    have hLpos : 0 < L := by linarith
    have hLB : 0 < L^B := Real.rpow_pos_of_pos hLpos B
    rw [arc_sum_eq]
    by_cases hlarge : V ≤ (N:ℝ)
    · let D := L^(B+4)
      have hD : 0 < D := Real.rpow_pos_of_pos hLpos _
      have hDpow : D ≤ (N:ℝ)^(1/5:ℝ) := by
        have hg := hU N ((le_max_right _ _).trans hlarge)
        change ‖D‖ ≤ 1 * ‖(N:ℝ)^(1/5:ℝ)‖ at hg
        simpa only [Real.norm_eq_abs, abs_of_nonneg hD.le, abs_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] using hg
      have hD2 : D^2 ≤ L^(2*B+10) := by
        calc
          D^2 = L^((B+4)*2) := by rw [Real.rpow_mul hLpos.le,Real.rpow_two]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      have hDsqrt : D ≤ Real.sqrt q := by
        have hdq := hD2.trans hlow
        simpa only [Real.sqrt_sq hD.le] using Real.sqrt_le_sqrt hdq
      have hDq : (q:ℝ)*D^2 ≤ N :=
        (mul_le_mul_of_nonneg_left hD2 hqr.le).trans ((le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)).mp hhigh)
      have hlast : Real.sqrt ((N:ℝ)*q)*D ≤ N := by
        have hs : Real.sqrt q*D ≤ Real.sqrt (N:ℝ) := by
          have hsq : (Real.sqrt q*D)^2 ≤ (N:ℝ) := by simpa only [mul_pow, Real.sq_sqrt hqr.le] using hDq
          simpa only [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hD.le)] using Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul hn0.le,mul_assoc]
        exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans (le_of_eq (Real.mul_self_sqrt hn0.le))
      have hfirst : (N:ℝ)/Real.sqrt q * D ≤ N := by
        calc
          _ ≤ (N:ℝ)/Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_left hDsqrt (by positivity)
          _ = _ := div_mul_cancel₀ _ (Real.sqrt_pos.2 hqr).ne'
      have hmiddle : (N:ℝ)^(4/5:ℝ)*D ≤ N := by
        calc
          _ ≤ (N:ℝ)^(4/5:ℝ)*(N:ℝ)^(1/5:ℝ) := mul_le_mul_of_nonneg_left hDpow (by positivity)
          _ = _ := by rw [← Real.rpow_add hn0]; norm_num
      have henv : Vaughan.approximationEnvelope N q ≤ 3 * (N:ℝ) / D := by
        apply (le_div_iff₀ hD).mpr
        unfold Vaughan.approximationEnvelope
        linarith only [hfirst,hmiddle,hlast]
      have hvN := hv N α a q (by linarith) hq hc happ
      rw [Nat.floor_natCast] at hvN
      have hDsplit : D = L^B * L^4 := by dsimp [D]; rw [Real.rpow_add hLpos]; norm_num
      calc
        _ ≤ C*L^4 * Vaughan.approximationEnvelope N q := hvN
        _ ≤ C*L^4 * (3*(N:ℝ)/D) := mul_le_mul_of_nonneg_left henv (by positivity)
        _ = 3*C*(N:ℝ)/(L^B) := by rw [hDsplit]; field_simp
        _ ≤ _ := by gcongr
    · have hNv : (N:ℝ) ≤ V := le_of_not_ge hlarge
      have hlog : L^B ≤ (Real.log V)^B := Real.rpow_le_rpow hLpos.le (Real.log_le_log hn0 hNv) hB.le
      apply (le_div_iff₀ hLB).mpr
      calc
        _ ≤ (K*(N:ℝ))*L^B := mul_le_mul_of_nonneg_right (arc_trivial _ _) hLB.le
        _ = K*L^B*(N:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlog hK.le).trans hAK) hn0.le
