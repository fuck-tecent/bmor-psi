import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationNearPointAccuracy.A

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

-- @@ majdev

theorem majdev_unit (M a : ℝ) (k : ℕ) (hM : 0 ≤ M) : (M ^ a) ^ k = M ^ (a * k) :=
  (Real.rpow_mul_natCast hM a k).symm

theorem majdev_arith (Cm Ct Cs K h U m Pr sh sN sP L ne X : ℝ)
    (hCm : 0 < Cm) (hCt : 0 < Ct) (hCs : 0 < Cs) (_hK : 0 < K)
    (hm1 : 1 ≤ m) (hU1 : 1 ≤ U) (hP0 : 0 ≤ Pr) (hP1 : Pr ≤ m ^ 16)
    (hsh0 : 0 ≤ sh) (hsh : U * m ^ 64 ≤ sh) (hshh : sh * sh = h)
    (hsN0 : 0 ≤ sN) (hsN : sN ≤ 2 * U ^ 2) (hsP : m ^ 8 / 2 ≤ sP)
    (hL0 : 0 ≤ L) (hL : L ≤ K * m) (hne0 : 0 ≤ ne) (hne : ne ≤ 2 * m ^ 2)
    (_hX0 : 0 ≤ X) (hX : X ≤ h) (hh : U ^ 2 * m ^ 128 ≤ h)
    (hU3 : 5 * Cm * K * m ^ 3 ≤ U) (hA1 : 10 * Cm * K ≤ m) (hA2 : 10 * Cm ≤ m)
    (hA3 : 40 * Ct ≤ m) (hA4 : 10 * Cs ≤ m) :
    Cm * (((Pr ^ 4 * sh + Pr ^ 3 * sN) * L) + h / sP) + (X + 1) * (Ct * ne / sP) + Cs * ne
      ≤ h / m ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hU0 : 0 < U := by linarith
  have hm8 : 0 < m ^ 8 / 2 := by positivity
  have hsP0 : 0 < sP := lt_of_lt_of_le hm8 hsP
  have hh1 : 1 ≤ h := by
    have : (1:ℝ) ≤ U ^ 2 * m ^ 128 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU1) (one_le_pow₀ hm1)
    linarith
  have hh0 : 0 ≤ h := by linarith
  have hP4 : Pr ^ 4 ≤ m ^ 64 := by
    calc Pr ^ 4 ≤ (m ^ 16) ^ 4 := pow_le_pow_left₀ hP0 hP1 4
      _ = m ^ 64 := by ring
  have hP3 : Pr ^ 3 ≤ m ^ 48 := by
    calc Pr ^ 3 ≤ (m ^ 16) ^ 3 := pow_le_pow_left₀ hP0 hP1 3
      _ = m ^ 48 := by ring
  have hmp : ∀ k : ℕ, k ≠ 0 → m ≤ m ^ k := fun k hk => le_self_pow₀ hm1 hk
  have hd : 0 < 5 * m ^ 2 := by positivity
  have T1 : Cm * (Pr ^ 4 * sh * L) ≤ h / (5 * m ^ 2) := by
    rw [le_div_iff₀ hd]
    calc Cm * (Pr ^ 4 * sh * L) * (5 * m ^ 2) ≤ Cm * (m ^ 64 * sh * (K * m)) * (5 * m ^ 2) := by
          gcongr
      _ = (5 * Cm * K * m ^ 3) * (m ^ 64 * sh) := by ring
      _ ≤ U * (m ^ 64 * sh) := by gcongr
      _ = (U * m ^ 64) * sh := by ring
      _ ≤ sh * sh := by gcongr
      _ = h := hshh
  have T2 : Cm * (Pr ^ 3 * sN * L) ≤ h / (5 * m ^ 2) := by
    rw [le_div_iff₀ hd]
    calc Cm * (Pr ^ 3 * sN * L) * (5 * m ^ 2) ≤ Cm * (m ^ 48 * (2 * U ^ 2) * (K * m)) * (5 * m ^ 2) := by
          gcongr
      _ = (10 * Cm * K) * m ^ 51 * U ^ 2 := by ring
      _ ≤ m ^ 77 * m ^ 51 * U ^ 2 := by
          gcongr
          exact le_trans hA1 (hmp 77 (by norm_num))
      _ = U ^ 2 * m ^ 128 := by ring
      _ ≤ h := hh
  have T3 : Cm * (h / sP) ≤ h / (5 * m ^ 2) := by
    calc Cm * (h / sP) ≤ Cm * (h / (m ^ 8 / 2)) := by gcongr
      _ = (10 * Cm) * h / (5 * m ^ 2 * m ^ 6) := by field_simp; ring
      _ ≤ m ^ 6 * h / (5 * m ^ 2 * m ^ 6) := by
          gcongr
          exact le_trans hA2 (hmp 6 (by norm_num))
      _ = h / (5 * m ^ 2) := by field_simp
  have T4 : (X + 1) * (Ct * ne / sP) ≤ h / (5 * m ^ 2) := by
    calc (X + 1) * (Ct * ne / sP) ≤ (2 * h) * (Ct * (2 * m ^ 2) / (m ^ 8 / 2)) := by
          gcongr
          linarith
      _ = (40 * Ct) * h / (5 * m ^ 2 * m ^ 4) := by field_simp; ring
      _ ≤ m ^ 4 * h / (5 * m ^ 2 * m ^ 4) := by
          gcongr
          exact le_trans hA3 (hmp 4 (by norm_num))
      _ = h / (5 * m ^ 2) := by field_simp
  have T5 : Cs * ne ≤ h / (5 * m ^ 2) := by
    calc Cs * ne ≤ Cs * (2 * m ^ 2) := by gcongr
      _ = (10 * Cs) * m ^ 4 / (5 * m ^ 2) := by field_simp; ring
      _ ≤ m ^ 124 * m ^ 4 / (5 * m ^ 2) := by
          gcongr
          exact le_trans hA4 (hmp 124 (by norm_num))
      _ = 1 * m ^ 128 / (5 * m ^ 2) := by ring
      _ ≤ U ^ 2 * m ^ 128 / (5 * m ^ 2) := by
          gcongr
          exact one_le_pow₀ hU1
      _ ≤ h / (5 * m ^ 2) := by gcongr
  have hsum : Cm * (((Pr ^ 4 * sh + Pr ^ 3 * sN) * L) + h / sP) + (X + 1) * (Ct * ne / sP) + Cs * ne
      = Cm * (Pr ^ 4 * sh * L) + Cm * (Pr ^ 3 * sN * L) + Cm * (h / sP) +
        (X + 1) * (Ct * ne / sP) + Cs * ne := by ring
  rw [hsum]
  have : h / m ^ 2 = 5 * (h / (5 * m ^ 2)) := by field_simp
  rw [this]
  linarith

/-- Major arc deviation in the M scale: power saving against h. -/
theorem major_dev (θ : ℝ) (hθ1 : 1/2 < θ) (hθ2 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M0 : ℝ, ∀ (M h : ℝ), M0 ≤ M → M ^ θ ≤ h → h ≤ M / 10 →
      ∀ (pl : Bool) (X N1 N2 n : ℕ), (Pc M θ) ^ 2 ≤ X → (X : ℝ) ≤ h → M / 2 ≤ (N1 : ℝ) →
        N1 ≤ N2 → (N2 : ℝ) ≤ N1 + 6 * h → (N2 : ℝ) ≤ 2 * M → Even n → Contain pl X N1 N2 n →
        ‖(∫ α in Maj (Pc M θ) ((Pc M θ : ℝ) / h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
            ∂AddCircle.haarAddCircle) - (((X : ℝ) * S n : ℝ) : ℂ)‖ ≤ h * M ^ (-κ) := by
  obtain ⟨Cm, hCm, Hm⟩ := major_arc_main
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (θ - 1/2)/8 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : e < 1/16 := by rw [he]; linarith
  obtain ⟨Ct, hCt, Ht⟩ := singular_trunc (e/8) (by positivity)
  obtain ⟨hS0, hS1⟩ := S_bounds
  obtain ⟨Cs, hCs, Hs⟩ := hS1 (e/8) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = e/48 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 + 1/r)^3 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 + 10*Cm*K + 10*Cm + 40*Ct + 10*Cs := ⟨_, rfl⟩
  have hCmK : 0 < Cm * K := mul_pos hCm hK0
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 6 ≤ M ∧ A ≤ M ^ (e/16) ∧ 5*Cm*K ≤ M ^ (1/4 - 3*e/16) :=
    (Filter.eventually_ge_atTop 6).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop A).and
        ((tendsto_rpow_atTop (by linarith)).eventually_ge_atTop (5*Cm*K)))
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨e/8, by positivity, M0, ?_⟩
  intro M h hM hMh hhM pl X N1 N2 n hPX hXh hN1 hN12 hN2h hN2M hn hC
  obtain ⟨hM6, hmA, hUc⟩ := hM0 M hM
  have hMpos : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = M ^ (e/16) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = M ^ (1/4 : ℝ) := ⟨_, rfl⟩
  rw [← hm] at hmA
  have hm2 : 2 ≤ m := by rw [hA] at hmA; linarith [mul_pos hCm hK0, hCm, hCt, hCs]
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hU1 : 1 ≤ U := by rw [hU]; exact Real.one_le_rpow hM1 (by norm_num)
  have hMe : M ^ e = m ^ 16 := by
    rw [hm, majdev_unit M _ 16 hMpos.le]; congr 1; push_cast; ring
  have hMth : M ^ θ = U ^ 2 * m ^ 128 := by
    rw [hm, hU, majdev_unit M _ 2 hMpos.le, majdev_unit M _ 128 hMpos.le, ← Real.rpow_add hMpos]
    congr 1; rw [he]; push_cast; ring
  have hMU : M = U ^ 4 := by
    rw [hU, majdev_unit M _ 4 hMpos.le]; norm_num
  have hMk : M ^ (e/8) = m ^ 2 := by
    rw [hm, majdev_unit M _ 2 hMpos.le]; congr 1; push_cast; ring
  have hU3 : 5*Cm*K*m^3 ≤ U := by
    have : U = M ^ (1/4 - 3*e/16) * m ^ 3 := by
      rw [hU, hm, majdev_unit M _ 3 hMpos.le, ← Real.rpow_add hMpos]; congr 1; push_cast; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hUc (by positivity)
  have hkap : h * M ^ (-(e/8)) = h / m ^ 2 := by
    rw [Real.rpow_neg hMpos.le, hMk, div_eq_mul_inv]
  have hh : U ^ 2 * m ^ 128 ≤ h := hMth ▸ hMh
  have hh1 : 1 ≤ h := by
    have : (1:ℝ) ≤ U ^ 2 * m ^ 128 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU1) (one_le_pow₀ hm1)
    linarith
  have hPc : Pc M θ = ⌊M ^ e⌋₊ := by rw [he]; rfl
  have hm16 : (8:ℝ) ≤ m ^ 16 := by
    calc (8:ℝ) ≤ 2 ^ 16 := by norm_num
      _ ≤ m ^ 16 := pow_le_pow_left₀ (by norm_num) hm2 16
  have hP1 : ((Pc M θ : ℕ) : ℝ) ≤ m ^ 16 := by
    rw [← hMe, hPc]; exact Nat.floor_le (by positivity)
  have hP2 : m ^ 16 / 4 ≤ ((Pc M θ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (M ^ e)
    rw [hPc]; rw [hMe] at this ⊢; linarith
  have hPn2 : 2 ≤ Pc M θ := by
    have : (2:ℝ) ≤ ((Pc M θ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hPn1 : 1 ≤ Pc M θ := by omega
  have hP0 : (0:ℝ) ≤ ((Pc M θ : ℕ) : ℝ) := by positivity
  have hP4 : 4 * ((Pc M θ : ℕ) : ℝ) ^ 4 ≤ h := by
    have h1 : ((Pc M θ : ℕ) : ℝ) ^ 4 ≤ m ^ 64 := by
      calc ((Pc M θ : ℕ) : ℝ) ^ 4 ≤ (m ^ 16) ^ 4 := pow_le_pow_left₀ hP0 hP1 4
        _ = m ^ 64 := by ring
    have h2 : (4:ℝ) ≤ m ^ 64 := by
      calc (4:ℝ) ≤ 2 ^ 64 := by norm_num
        _ ≤ m ^ 64 := pow_le_pow_left₀ (by norm_num) hm2 64
    have h3 : (1:ℝ) ≤ U ^ 2 := one_le_pow₀ hU1
    have h4 : 0 ≤ m ^ 64 := by positivity
    calc 4 * ((Pc M θ : ℕ) : ℝ) ^ 4 ≤ 4 * m ^ 64 := by linarith
      _ ≤ m ^ 64 * m ^ 64 := mul_le_mul_of_nonneg_right h2 h4
      _ = 1 * m ^ 128 := by ring
      _ ≤ U ^ 2 * m ^ 128 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ h := hh
  have hX4 : 4 ≤ X := by
    have : 2 ^ 2 ≤ (Pc M θ) ^ 2 := Nat.pow_le_pow_left hPn2 2
    omega
  have hN13 : 3 ≤ N1 := by
    have : (3:ℝ) ≤ (N1 : ℝ) := by linarith
    exact_mod_cast this
  have hPN1 : Pc M θ < N1 := by
    have hPP : ((Pc M θ : ℕ) : ℝ) ≤ ((Pc M θ : ℕ) : ℝ) ^ 4 := by
      have : (1:ℝ) ≤ ((Pc M θ : ℕ) : ℝ) := by exact_mod_cast hPn1
      exact le_self_pow₀ this (by norm_num)
    have : ((Pc M θ : ℕ) : ℝ) < (N1 : ℝ) := by linarith
    exact_mod_cast this
  have hN12r : (N1 : ℝ) ≤ N2 := by exact_mod_cast hN12
  have hhN2 : h ≤ (N2 : ℝ) := by linarith
  have hmain := Hm pl X N1 N2 n (Pc M θ) h hPn1 hP4 hPX hXh hX4 hN13 hPN1 hN12 hN2h hhN2 hC
  have hnN : N1 ≤ n ∧ n ≤ N2 := by
    unfold Contain at hC; split_ifs at hC <;> omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (n : ℝ) ≤ 2 * M := by
    have : (n : ℝ) ≤ N2 := by exact_mod_cast hnN.2
    linarith
  have hne : (n : ℝ) ^ (e/8) ≤ 2 * m ^ 2 := by
    calc (n : ℝ) ^ (e/8) ≤ (2 * M) ^ (e/8) := Real.rpow_le_rpow (by positivity) hnR (by positivity)
      _ = 2 ^ (e/8) * M ^ (e/8) := Real.mul_rpow (by norm_num) hMpos.le
      _ ≤ 2 * m ^ 2 := by
          rw [hMk]
          gcongr
          calc (2:ℝ) ^ (e/8) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  have hne0 : (0:ℝ) ≤ (n : ℝ) ^ (e/8) := by positivity
  have hT := Ht n (Pc M θ) hn2 hn hPn1
  have hSn := Hs n (by omega)
  have hSn0 := hS0 n
  have hsP : m ^ 8 / 2 ≤ Real.sqrt ((Pc M θ : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) hP0]
    calc (m ^ 8 / 2) ^ 2 = m ^ 16 / 4 := by ring
      _ ≤ _ := hP2
  have hsh : U * m ^ 64 ≤ Real.sqrt h := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    calc (U * m ^ 64) ^ 2 = U ^ 2 * m ^ 128 := by ring
      _ ≤ h := hh
  have hshh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (by linarith)
  have hsN : Real.sqrt (N2 : ℝ) ≤ 2 * U ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h4 : 0 ≤ U ^ 4 := by positivity
    calc (N2 : ℝ) ≤ 2 * M := hN2M
      _ ≤ (2 * U ^ 2) ^ 2 := by
          rw [hMU, show (2 * U ^ 2) ^ 2 = 4 * U ^ 4 by ring]; linarith
  have hL0 : 0 ≤ (1 + Real.log (N2 : ℝ)) ^ 3 := by
    have : 0 ≤ Real.log (N2 : ℝ) := Real.log_nonneg (by linarith)
    positivity
  have hL : (1 + Real.log (N2 : ℝ)) ^ 3 ≤ K * m := by
    have hl0 : 0 ≤ Real.log (N2 : ℝ) := Real.log_nonneg (by linarith)
    have hl1 : Real.log (N2 : ℝ) ≤ Real.log 2 + Real.log M := by
      rw [← Real.log_mul (by norm_num) hMpos.ne']
      exact Real.log_le_log (by linarith) hN2M
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have hl3 : Real.log M ≤ M ^ r / r := Real.log_le_rpow_div hMpos.le hr0
    have hMr : 1 ≤ M ^ r := Real.one_le_rpow hM1 hr0.le
    have hl5 : M ^ r / r = (1 / r) * M ^ r := by ring
    have hl4 : 1 + Real.log (N2 : ℝ) ≤ (2 + 1 / r) * M ^ r := by
      rw [hl5] at hl3; rw [add_mul]; linarith
    have hm3 : (M ^ r) ^ 3 = m := by
      rw [hm, majdev_unit M r 3 hMpos.le, hr]; congr 1; push_cast; ring
    calc (1 + Real.log (N2 : ℝ)) ^ 3 ≤ ((2 + 1 / r) * M ^ r) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hl4 3
      _ = K * m := by rw [mul_pow, hm3, hK]
  have hXn : ‖(X : ℂ) + 1‖ = (X : ℝ) + 1 := by
    rw [show (X : ℂ) + 1 = ((X + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have hA1 : 10 * Cm * K ≤ m := by rw [hA] at hmA; linarith [mul_pos hCm hK0, hCm, hCt, hCs]
  have hA2 : 10 * Cm ≤ m := by rw [hA] at hmA; linarith [mul_pos hCm hK0, hCm, hCt, hCs]
  have hA3 : 40 * Ct ≤ m := by rw [hA] at hmA; linarith [mul_pos hCm hK0, hCm, hCt, hCs]
  have hA4 : 10 * Cs ≤ m := by rw [hA] at hmA; linarith [mul_pos hCm hK0, hCm, hCt, hCs]
  have hfin := majdev_arith Cm Ct Cs K h U m ((Pc M θ : ℕ) : ℝ) (Real.sqrt h) (Real.sqrt (N2 : ℝ))
    (Real.sqrt ((Pc M θ : ℕ) : ℝ)) ((1 + Real.log (N2 : ℝ)) ^ 3) ((n : ℝ) ^ (e/8)) (X : ℝ)
    hCm hCt hCs hK0 hm1 hU1 hP0 hP1 (Real.sqrt_nonneg _) hsh hshh (Real.sqrt_nonneg _) hsN hsP
    hL0 hL hne0 hne (by positivity) hXh hh hU3 hA1 hA2 hA3 hA4
  rw [hkap]
  refine le_trans ?_ hfin
  generalize (∫ α in Maj (Pc M θ) ((Pc M θ : ℝ) / h), Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α
            ∂AddCircle.haarAddCircle) = I at hmain ⊢
  have hdec : I - (((X : ℝ) * S n : ℝ) : ℂ) = (I - ((X : ℂ) + 1) * coefSum n (Pc M θ)) +
      ((X : ℂ) + 1) * (coefSum n (Pc M θ) - ((S n : ℝ) : ℂ)) + ((S n : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdec]
  refine le_trans (norm_add₃_le) ?_
  rw [norm_mul, hXn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSn0]
  gcongr

-- @@ circle

theorem circle_fourier_integrable (k : ℤ) (c : ℂ) :
    MeasureTheory.Integrable (fun α : AddCircle (1:ℝ) => c * fourier (T := (1:ℝ)) k α)
      AddCircle.haarAddCircle :=
  (continuous_const.mul (fourier (T := (1:ℝ)) k).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem circle_integral_term (k : ℤ) (c : ℂ) :
    ∫ α : AddCircle (1:ℝ), c * fourier (T := (1:ℝ)) k α ∂AddCircle.haarAddCircle = if k = 0 then c else 0 := by
  rw [MeasureTheory.integral_const_mul, KcSq.integral_fourier_eq]
  split_ifs <;> simp

theorem circle_integrable_bound {E : Type*} [NormedAddCommGroup E] (g : AddCircle (1:ℝ) → E)
    (hg : MeasureTheory.AEStronglyMeasurable g AddCircle.haarAddCircle) (C : ℝ)
    (h : ∀ x, ‖g x‖ ≤ C) : MeasureTheory.Integrable g AddCircle.haarAddCircle :=
  MeasureTheory.memLp_one_iff_integrable.mp
    (MeasureTheory.MemLp.of_bound hg C (Filter.Eventually.of_forall h))

theorem circle_parseval (S : Finset ℕ) (a : ℕ → ℝ) (φ : ℕ → ℤ) (hφ : Function.Injective φ) :
    (∫ α : AddCircle (1:ℝ), ‖∑ s ∈ S, ((a s : ℝ) : ℂ) * fourier (φ s) α‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ s ∈ S, a s ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hfun : (fun α : AddCircle (1:ℝ) =>
      ((‖∑ s ∈ S, ((a s : ℝ) : ℂ) * fourier (φ s) α‖ ^ 2 : ℝ) : ℂ)) =
      fun α => ∑ s ∈ S, ∑ r ∈ S, ((a s * a r : ℝ) : ℂ) * fourier (φ s - φ r) α := by
    funext α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, fourier_add, fourier_neg]
    push_cast
    ring
  rw [hfun, MeasureTheory.integral_finsetSum _ (fun s _ =>
    MeasureTheory.integrable_finsetSum _ (fun r _ => circle_fourier_integrable _ _))]
  push_cast
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun r _ => circle_fourier_integrable _ _)]
  have key : ∀ r, (φ s - φ r = 0) ↔ r = s := fun r => by
    rw [sub_eq_zero]
    exact ⟨fun h => (hφ h).symm, fun h => by rw [h]⟩
  simp only [circle_integral_term, key, Finset.sum_ite_eq', hs, ite_true]
  ring

theorem circle_fourier_sum {ι : Type*} (S : Finset ι) (g : ι → ℤ) (α : AddCircle (1:ℝ)) :
    ∏ i ∈ S, fourier (g i) α = fourier (∑ i ∈ S, g i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, fourier_add]

theorem circle_pow_pointwise (s : ℕ) (T : Finset ℕ) (u : ℕ → ℂ) (α : AddCircle (1:ℝ)) :
    ((‖KcSq.kPoly T u α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ xy ∈ Fintype.piFinset (fun _ : Fin s => T) ×ˢ Fintype.piFinset (fun _ : Fin s => T),
        ((∏ i, u (xy.1 i)) * ∏ i, (starRingEnd ℂ) (u (xy.2 i))) *
          fourier ((∑ i, (xy.2 i : ℤ)) - ∑ i, (xy.1 i : ℤ)) α := by
  classical
  have hz : ((‖KcSq.kPoly T u α‖ ^ (2 * s) : ℝ) : ℂ) =
      (KcSq.kPoly T u α) ^ s * ((starRingEnd ℂ) (KcSq.kPoly T u α)) ^ s := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    ring
  have hc : (starRingEnd ℂ) (KcSq.kPoly T u α) =
      ∑ n ∈ T, (starRingEnd ℂ) (u n) * fourier (n:ℤ) α := by
    unfold KcSq.kPoly
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, fourier_neg, Complex.conj_conj]
  have h1 : (KcSq.kPoly T u α) ^ s = ∑ x ∈ Fintype.piFinset (fun _ : Fin s => T),
      (∏ i, u (x i)) * fourier (-(∑ i, (x i : ℤ))) α := by
    have e : (KcSq.kPoly T u α) ^ s = ∏ _i : Fin s, ∑ n ∈ T, u n * fourier (-(n:ℤ)) α := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [e, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.prod_mul_distrib, circle_fourier_sum, Finset.sum_neg_distrib]
  have h2 : ((starRingEnd ℂ) (KcSq.kPoly T u α)) ^ s =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin s => T),
        (∏ i, (starRingEnd ℂ) (u (y i))) * fourier (∑ i, (y i : ℤ)) α := by
    have e : ((starRingEnd ℂ) (KcSq.kPoly T u α)) ^ s =
        ∏ _i : Fin s, ∑ n ∈ T, (starRingEnd ℂ) (u n) * fourier (n:ℤ) α := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc]
    rw [e, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.prod_mul_distrib, circle_fourier_sum]
  rw [hz, h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl (fun xy _ => ?_)
  rw [sub_eq_add_neg, add_comm, fourier_add]
  ring

theorem circle_moment (s : ℕ) (T : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ n ∈ T, ‖u n‖ ≤ 1) :
    (∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle) ≤ (solCount s T id : ℝ) := by
  classical
  have hI : ((∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∑ xy ∈ (Fintype.piFinset (fun _ : Fin s => T) ×ˢ Fintype.piFinset (fun _ : Fin s => T)).filter
          (fun xy => ∑ i, id (xy.1 i) = ∑ i, id (xy.2 i)),
        ((∏ i, u (xy.1 i)) * ∏ i, (starRingEnd ℂ) (u (xy.2 i))) := by
    rw [← integral_complex_ofReal]
    have hfun := funext (fun α => circle_pow_pointwise s T u α)
    rw [hfun, MeasureTheory.integral_finsetSum _ (fun xy _ => circle_fourier_integrable _ _),
      Finset.sum_filter]
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    rw [circle_integral_term]
    have key : (∑ i, (xy.2 i : ℤ)) - ∑ i, (xy.1 i : ℤ) = 0 ↔
        ∑ i, id (xy.1 i) = ∑ i, id (xy.2 i) := by
      simp only [id]
      rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj, eq_comm]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (key.mp h1) h2
    · exact absurd (key.mpr h2) h1
    · rfl
  have hle : (∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle) ≤
      ‖((∫ α, ‖KcSq.kPoly T u α‖ ^ (2 * s) ∂AddCircle.haarAddCircle : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact le_abs_self _
  refine hle.trans ?_
  rw [hI]
  refine (norm_sum_le _ _).trans ?_
  unfold solCount
  rw [Finset.card_eq_sum_ones]
  push_cast
  apply Finset.sum_le_sum
  intro xy hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
  rw [Fintype.mem_piFinset] at hx hy
  rw [norm_mul, norm_prod, norm_prod]
  have a1 : ∏ i, ‖u (xy.1 i)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hu _ (hx i))
  have a2 : ∏ i, ‖(starRingEnd ℂ) (u (xy.2 i))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => by rw [RCLike.norm_conj]; exact hu _ (hy i))
  have n2 : 0 ≤ ∏ i, ‖(starRingEnd ℂ) (u (xy.2 i))‖ := Finset.prod_nonneg (fun i _ => norm_nonneg _)
  exact (mul_le_mul a1 a2 n2 zero_le_one).trans_eq (one_mul 1)

theorem circle_tangent (q : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    ((q:ℝ) + 1) * t ^ q * x - (q:ℝ) * t ^ (q + 1) ≤ x ^ (q + 1) := by
  have hb := one_add_mul_le_pow (a := x / t - 1)
    (by have : 0 ≤ x / t := div_nonneg hx ht.le; linarith) (q + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos ht _)] at hb
  have e : (1 + ((q + 1 : ℕ) : ℝ) * (x / t - 1)) * t ^ (q + 1) =
      ((q:ℝ) + 1) * t ^ q * x - (q:ℝ) * t ^ (q + 1) := by
    have htn : t ≠ 0 := ht.ne'
    push_cast
    field_simp
    ring
  linarith

theorem circle_holder (g h : AddCircle (1:ℝ) → ℝ) (M : ℝ) (q : ℕ)
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hhM : ∀ x, h x ≤ M)
    (hgi : MeasureTheory.Integrable g AddCircle.haarAddCircle)
    (hghi : MeasureTheory.Integrable (fun x => g x * h x) AddCircle.haarAddCircle)
    (hgpi : MeasureTheory.Integrable (fun x => g x * h x ^ (q + 1)) AddCircle.haarAddCircle) :
    (∫ x, g x * h x ∂AddCircle.haarAddCircle) ^ (q + 1) ≤
      (∫ x, g x ∂AddCircle.haarAddCircle) ^ q *
        ∫ x, g x * h x ^ (q + 1) ∂AddCircle.haarAddCircle := by
  set A := ∫ x, g x ∂AddCircle.haarAddCircle with hA
  set I := ∫ x, g x * h x ∂AddCircle.haarAddCircle with hI
  set J := ∫ x, g x * h x ^ (q + 1) ∂AddCircle.haarAddCircle with hJ
  have hA0 : 0 ≤ A := MeasureTheory.integral_nonneg hg0
  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg (fun x => mul_nonneg (hg0 x) (hh0 x))
  have hJ0 : 0 ≤ J := MeasureTheory.integral_nonneg
    (fun x => mul_nonneg (hg0 x) (pow_nonneg (hh0 x) _))
  have hIM : I ≤ M * A := by
    rw [hA, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono hghi (hgi.const_mul M) (fun x => ?_)
    change g x * h x ≤ M * g x
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hhM x) (hg0 x)
  rcases hI0.lt_or_eq with hIp | hIz
  · have hAp : 0 < A := by
      rcases hA0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hIM
        linarith
    set t := I / A with ht
    have htp : 0 < t := div_pos hIp hAp
    have hpt : ∀ x, ((q:ℝ) + 1) * t ^ q * (g x * h x) - (q:ℝ) * t ^ (q + 1) * g x ≤
        g x * h x ^ (q + 1) := by
      intro x
      have := mul_le_mul_of_nonneg_left (circle_tangent q (h x) t (hh0 x) htp) (hg0 x)
      nlinarith [this]
    have hint := MeasureTheory.integral_mono
      ((hghi.const_mul (((q:ℝ) + 1) * t ^ q)).sub (hgi.const_mul ((q:ℝ) * t ^ (q + 1))))
      hgpi hpt
    simp only [Pi.sub_apply] at hint
    rw [MeasureTheory.integral_sub (hghi.const_mul _) (hgi.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint
    have htA : t * A = I := by rw [ht]; field_simp
    have hJt : t ^ q * I ≤ J := by
      have e : (q:ℝ) * t ^ (q + 1) * A = (q:ℝ) * t ^ q * I := by rw [← htA]; ring
      rw [← hI, ← hA, ← hJ] at hint
      nlinarith [hint, e]
    calc I ^ (q + 1) = (t * A) ^ q * I := by rw [htA]; ring
      _ = A ^ q * (t ^ q * I) := by ring
      _ ≤ A ^ q * J := mul_le_mul_of_nonneg_left hJt (pow_nonneg hA0 _)
  · rw [← hIz, zero_pow (Nat.succ_ne_zero q)]
    exact mul_nonneg (pow_nonneg hA0 _) hJ0

/-- Circle identity for the truncated counts. -/
theorem circle_identity (pl : Bool) (X N1 N2 n : ℕ) (hC : Contain pl X N1 N2 n) :
    ((Apre pl n X : ℝ) : ℂ) =
      ∫ α, Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α ∂AddCircle.haarAddCircle := by
  classical
  have hfun : (fun α => Fsgn pl X α * Gw N1 N2 α * fourier (-(n:ℤ)) α) =
      fun α => ∑ t ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc N1 N2,
        ((w t : ℂ) * (w m : ℂ)) * fourier ((if pl then -(t:ℤ) else (t:ℤ)) + (m:ℤ) - n) α := by
    funext α
    unfold Fsgn Gw
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e : fourier ((if pl then -(t:ℤ) else (t:ℤ)) + (m:ℤ) - n) α =
        fourier (if pl then -(t:ℤ) else (t:ℤ)) α * fourier (m:ℤ) α * fourier (-(n:ℤ)) α := by
      have e2 : (if pl then -(t:ℤ) else (t:ℤ)) + (m:ℤ) - n =
          (if pl then -(t:ℤ) else (t:ℤ)) + (m:ℤ) + -(n:ℤ) := by ring
      rw [e2, fourier_add, fourier_add]
    rw [e]
    ring
  rw [hfun, MeasureTheory.integral_finsetSum _ (fun t _ =>
    MeasureTheory.integrable_finsetSum _ (fun m _ => circle_fourier_integrable _ _))]
  unfold Apre
  push_cast
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun m _ => circle_fourier_integrable _ _)]
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  have key : ∀ m : ℕ, ((if pl then -(t:ℤ) else (t:ℤ)) + (m:ℤ) - n = 0) ↔
      m = (if pl then n + t else n - t) := by
    intro m
    unfold Contain at hC
    cases pl <;> simp at hC ⊢ <;> omega
  have hmem : (if pl then n + t else n - t) ∈ Finset.Icc N1 N2 := by
    unfold Contain at hC
    rw [Finset.mem_Icc]
    cases pl <;> simp at hC ⊢ <;> omega
  simp only [circle_integral_term, key, Finset.sum_ite_eq', hmem, ite_true]

/-- Parseval for the two sums. -/
theorem parseval_FG (pl : Bool) (X N1 N2 : ℕ) :
    (∫ α, ‖Fsgn pl X α‖ ^ 2 ∂AddCircle.haarAddCircle) = ∑ t ∈ Finset.Icc 1 X, w t ^ 2 ∧
    (∫ α, ‖Gw N1 N2 α‖ ^ 2 ∂AddCircle.haarAddCircle) = ∑ m ∈ Finset.Icc N1 N2, w m ^ 2 := by
  constructor
  · have hinj : Function.Injective (fun t : ℕ => if pl then -(t:ℤ) else (t:ℤ)) := by
      intro a b h
      cases pl <;> simp at h <;> omega
    exact circle_parseval (Finset.Icc 1 X) w _ hinj
  · exact circle_parseval (Finset.Icc N1 N2) w (fun m : ℕ => (m:ℤ)) Nat.cast_injective

/-- L1 norm of the product (Cauchy-Schwarz plus Parseval). -/
theorem l1_product (pl : Bool) (X N1 N2 : ℕ) :
    (∫ α, ‖Fsgn pl X α * Gw N1 N2 α‖ ∂AddCircle.haarAddCircle) ≤
      Real.sqrt (∑ t ∈ Finset.Icc 1 X, w t ^ 2) * Real.sqrt (∑ m ∈ Finset.Icc N1 N2, w m ^ 2) := by
  have hFc : Continuous (Fsgn pl X) := by
    unfold Fsgn
    exact continuous_finsetSum _ (fun t _ => continuous_const.mul (fourier _).continuous)
  have hGc : Continuous (Gw N1 N2) := by
    unfold Gw
    exact continuous_finsetSum _ (fun t _ => continuous_const.mul (fourier _).continuous)
  have hF2 : MeasureTheory.MemLp (fun α => ‖Fsgn pl X α‖) 2 AddCircle.haarAddCircle :=
    hFc.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG2 : MeasureTheory.MemLp (fun α => ‖Gw N1 N2 α‖) 2 AddCircle.haarAddCircle :=
    hGc.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨p1, p2⟩ := parseval_FG pl X N1 N2
  have h := KcSq.integral_mul_sq_le _ _ hF2 hG2
  have e : (fun α => ‖Fsgn pl X α * Gw N1 N2 α‖) = fun α => ‖Fsgn pl X α‖ * ‖Gw N1 N2 α‖ :=
    funext fun α => norm_mul _ _
  have h0 : (0:ℝ) ≤ ∑ t ∈ Finset.Icc 1 X, w t ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  rw [e, ← Real.sqrt_mul h0, ← p1, ← p2]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- Bessel: few large Fourier coefficients. -/
theorem bessel_count (f : AddCircle (1:ℝ) → ℂ) (B : ℝ) (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B)
    (T : Finset ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ((T.filter (fun k : ℕ => lam < ‖∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle‖)).card : ℝ)
      ≤ (∫ α, ‖f α‖ ^ 2 ∂AddCircle.haarAddCircle) / lam ^ 2 := by
  classical
  have hmem : MeasureTheory.MemLp f 2 AddCircle.haarAddCircle :=
    MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hae := hmem.coeFn_toLp
  have hcoef : ∀ k : ℤ, fourierCoeff (hmem.toLp f : AddCircle (1:ℝ) → ℂ) k =
      ∫ α, f α * fourier (-k) α ∂AddCircle.haarAddCircle := by
    intro k
    unfold fourierCoeff
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with α hα
    rw [hα, smul_eq_mul, mul_comm]
  have hnorm : (∫ α, ‖(hmem.toLp f : AddCircle (1:ℝ) → ℂ) α‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ α, ‖f α‖ ^ 2 ∂AddCircle.haarAddCircle := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with α hα
    rw [hα]
  have hs := hasSum_sq_fourierCoeff (hmem.toLp f)
  rw [hnorm] at hs
  set bad := T.filter (fun k : ℕ =>
    lam < ‖∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle‖) with hbad
  have hsum : ∑ k ∈ bad.map Nat.castEmbedding,
      ‖fourierCoeff (hmem.toLp f : AddCircle (1:ℝ) → ℂ) k‖ ^ 2 ≤
        ∫ α, ‖f α‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun i _ => by positivity)
  rw [Finset.sum_map] at hsum
  have hlow : (bad.card : ℝ) * lam ^ 2 ≤ ∑ k ∈ bad,
      ‖fourierCoeff (hmem.toLp f : AddCircle (1:ℝ) → ℂ) (Nat.castEmbedding k)‖ ^ 2 := by
    have := Finset.card_nsmul_le_sum bad (fun k =>
      ‖fourierCoeff (hmem.toLp f : AddCircle (1:ℝ) → ℂ) (Nat.castEmbedding k)‖ ^ 2) (lam ^ 2)
      (fun k hk => by
        have h1 := (Finset.mem_filter.mp hk).2
        simp only [Nat.castEmbedding_apply]
        rw [hcoef]
        exact pow_le_pow_left₀ hlam.le h1.le 2)
    rw [nsmul_eq_mul] at this
    exact this
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Duality with a 2s-th moment (Hoelder for the measure |f| d alpha). -/
theorem dual_moment (f : AddCircle (1:ℝ) → ℂ) (B : ℝ) (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B)
    (s : ℕ) (hs : 1 ≤ s) (T : Finset ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hT : ∀ k ∈ T, lam < ‖∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle‖) :
    (lam * T.card) ^ (2 * s) ≤
      (∫ α, ‖f α‖ ∂AddCircle.haarAddCircle) ^ (2 * s - 1) * B * (solCount s T id : ℝ) := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hfm : MeasureTheory.AEStronglyMeasurable f AddCircle.haarAddCircle := hf.aestronglyMeasurable
  have hfi : MeasureTheory.Integrable f AddCircle.haarAddCircle := circle_integrable_bound f hfm B hB
  choose u hu1 hu2 using KcSq.duality_unit
  have hcT : ∀ k : ℕ, fourierCoeff f (k:ℤ) =
      ∫ α, f α * fourier (-(k:ℤ)) α ∂AddCircle.haarAddCircle := fun k => by
    unfold fourierCoeff
    congr 1
    funext α
    rw [smul_eq_mul, mul_comm]
  have hpair := KcSq.coeff_pairing T (fun k => u (fourierCoeff f (k:ℤ))) f hfi
  have hKc := KcSq.kPoly_continuous T (fun k => u (fourierCoeff f (k:ℤ)))
  have hKb := KcSq.kPoly_norm_le T (fun k => u (fourierCoeff f (k:ℤ))) (fun k _ => hu1 _)
  have hM := circle_moment s T (fun k => u (fourierCoeff f (k:ℤ))) (fun k _ => hu1 _)
  generalize KcSq.kPoly T (fun k => u (fourierCoeff f (k:ℤ))) = K at hpair hKc hKb hM
  have hS0 : 0 ≤ ∑ k ∈ T, ‖fourierCoeff f (k:ℤ)‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hsum : ((∑ k ∈ T, ‖fourierCoeff f (k:ℤ)‖ : ℝ) : ℂ) =
      ∫ α, K α * f α ∂AddCircle.haarAddCircle := by
    rw [← hpair]
    push_cast
    exact Finset.sum_congr rfl (fun k _ => (hu2 _).symm)
  have hle1 : ∑ k ∈ T, ‖fourierCoeff f (k:ℤ)‖ ≤
      ∫ α, ‖f α‖ * ‖K α‖ ∂AddCircle.haarAddCircle := by
    have h1 : ‖((∑ k ∈ T, ‖fourierCoeff f (k:ℤ)‖ : ℝ) : ℂ)‖ = ∑ k ∈ T, ‖fourierCoeff f (k:ℤ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [← h1, hsum]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext α
    rw [norm_mul, mul_comm]
  have hlow : lam * T.card ≤ ∑ k ∈ T, ‖fourierCoeff f (k:ℤ)‖ := by
    have := Finset.card_nsmul_le_sum T (fun k => ‖fourierCoeff f (k:ℤ)‖) lam
      (fun k hk => by rw [hcT]; exact (hT k hk).le)
    rw [nsmul_eq_mul] at this
    linarith
  obtain ⟨q, hq⟩ : ∃ q, 2 * s = q + 1 := ⟨2 * s - 1, by omega⟩
  rw [hq, Nat.add_sub_cancel]
  rw [hq] at hM
  have hghi : MeasureTheory.Integrable (fun α => ‖f α‖ * ‖K α‖) AddCircle.haarAddCircle :=
    circle_integrable_bound _ (hfm.norm.mul hKc.norm.aestronglyMeasurable) (B * T.card)
      (fun α => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hB α) (hKb α) (norm_nonneg _) hB0)
  have hgpi : MeasureTheory.Integrable (fun α => ‖f α‖ * ‖K α‖ ^ (q + 1))
      AddCircle.haarAddCircle :=
    circle_integrable_bound _ (hfm.norm.mul (hKc.norm.pow _).aestronglyMeasurable)
      (B * (T.card : ℝ) ^ (q + 1))
      (fun α => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul (hB α) (pow_le_pow_left₀ (norm_nonneg _) (hKb α) _)
          (pow_nonneg (norm_nonneg _) _) hB0)
  have hKpi : MeasureTheory.Integrable (fun α => ‖K α‖ ^ (q + 1)) AddCircle.haarAddCircle :=
    (hKc.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH := circle_holder (fun α => ‖f α‖) (fun α => ‖K α‖) (T.card : ℝ) q
    (fun α => norm_nonneg _) (fun α => norm_nonneg _) hKb hfi.norm hghi hgpi
  have hJ : (∫ α, ‖f α‖ * ‖K α‖ ^ (q + 1) ∂AddCircle.haarAddCircle) ≤
      B * ∫ α, ‖K α‖ ^ (q + 1) ∂AddCircle.haarAddCircle := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hgpi (hKpi.const_mul B)
      (fun α => mul_le_mul_of_nonneg_right (hB α) (pow_nonneg (norm_nonneg _) _))
  have hA0 : (0:ℝ) ≤ ∫ α, ‖f α‖ ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_nonneg (fun α => norm_nonneg _)
  calc (lam * T.card) ^ (q + 1) ≤ (∫ α, ‖f α‖ * ‖K α‖ ∂AddCircle.haarAddCircle) ^ (q + 1) :=
        pow_le_pow_left₀ (by positivity) (hlow.trans hle1) _
    _ ≤ (∫ α, ‖f α‖ ∂AddCircle.haarAddCircle) ^ q *
          ∫ α, ‖f α‖ * ‖K α‖ ^ (q + 1) ∂AddCircle.haarAddCircle := hH
    _ ≤ (∫ α, ‖f α‖ ∂AddCircle.haarAddCircle) ^ q * (B * (solCount s T id : ℝ)) :=
        mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hM hB0))
          (pow_nonneg hA0 _)
    _ = (∫ α, ‖f α‖ ∂AddCircle.haarAddCircle) ^ q * B * (solCount s T id : ℝ) := by ring

-- @@ minor

theorem minor_kernel_trivial (X : ℕ) (β : ℝ) :
    ‖Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β‖ ≤ (X:ℝ)+1 := by
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel
  refine (norm_sum_le ..).trans_eq ?_
  simp [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase, Complex.norm_exp]

theorem minor_reciprocal_totient :
    ∃ R : ℝ, 0<R ∧ ∀ (q : ℕ), 0<q → 1/(q.totient:ℝ) ≤ R/(q:ℝ)^(5/6:ℝ) := by
  obtain ⟨R,hR,H⟩ := GoldbachDensity.totient_ratio_bound (show (0:ℝ)<1/6 by norm_num)
  refine ⟨R,hR,?_⟩
  intro q hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h6 : 0 < (q:ℝ)^(1/6:ℝ) := Real.rpow_pos_of_pos hp _
  have he : (q:ℝ)^(1/6:ℝ)*(q:ℝ)^(5/6:ℝ) = q := by
    rw [← Real.rpow_add hp, show (1/6:ℝ)+5/6=1 by norm_num, Real.rpow_one]
  have hraw := (div_le_iff₀ hφ).mp (H q hq)
  apply (div_le_div_iff₀ hφ (Real.rpow_pos_of_pos hp _)).mpr
  rw [one_mul]
  apply (le_of_mul_le_mul_left _ h6)
  rw [he]
  linarith only [hraw]

theorem minor_w_le (t : ℕ) : 0 ≤ w t ∧ w t ≤ t := by
  unfold w
  split_ifs with hp
  · have h1 : (1:ℝ) ≤ t := by exact_mod_cast hp.one_lt.le
    exact ⟨Real.log_nonneg h1, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

theorem minor_fourier_norm (n : ℤ) (α : AddCircle (1:ℝ)) : ‖fourier n α‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem minor_small (pl : Bool) (X : ℕ) (hX : X ≤ 3) (α : AddCircle (1:ℝ)) :
    ‖Fsgn pl X α‖ ≤ 9 := by
  unfold Fsgn
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ t ∈ Finset.Icc 1 X,
      ‖((w t : ℝ) : ℂ) * fourier (if pl then -(t:ℤ) else (t:ℤ)) α‖ ≤ 3 := by
    intro t ht
    rw [norm_mul, minor_fourier_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (minor_w_le t).1]
    have ht3 : (t:ℝ) ≤ 3 := by
      have : t ≤ 3 := (Finset.mem_Icc.mp ht).2.trans hX
      exact_mod_cast this
    exact (minor_w_le t).2.trans ht3
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  simp only [Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have : (X:ℝ) ≤ 3 := by exact_mod_cast hX
  nlinarith

theorem minor_fsgn_false (X : ℕ) (α : AddCircle (1:ℝ)) :
    Fsgn false X α = GoldbachSharpMinor.rawSum X α := by
  classical
  have hsub : Finset.Icc 1 X ⊆ Finset.range (X+1) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    simp only [Finset.mem_range]
    omega
  unfold Fsgn
  simp only [Bool.false_eq_true, ite_false]
  rw [Finset.sum_subset hsub, GoldbachSharpMinor.rawSum, GoldbachConvolutionAmplification.primePoly,
    Nat.primesLE_eq_filter_range, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro t _
    by_cases hp : t.Prime <;> simp [w, hp]
  · intro t ht hn
    have h0 : t = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_range] at ht hn
      omega
    subst h0
    simp [w, Nat.not_prime_zero]

theorem minor_fsgn_norm (pl : Bool) (X : ℕ) (α : AddCircle (1:ℝ)) :
    ‖Fsgn pl X α‖ = ‖GoldbachSharpMinor.rawSum X α‖ := by
  rw [← minor_fsgn_false]
  cases pl
  · rfl
  · have hc : Fsgn true X α = (starRingEnd ℂ) (Fsgn false X α) := by
      unfold Fsgn
      simp only [Bool.false_eq_true, ↓reduceIte, map_sum, map_mul, Complex.conj_ofReal, fourier_neg]
    rw [hc, Complex.norm_conj]

/-- Minor arc bound for the small prime sum (GRH via rational_pointwise_of_grh). -/
theorem minor_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ (pl : Bool) (X P : ℕ) (h : ℝ), 1 ≤ P → 1 ≤ h → (X : ℝ) ≤ h →
      ∀ α, α ∉ Maj P ((P : ℝ) / h) →
        ‖Fsgn pl X α‖ ≤ C * (h / Real.sqrt P + h ^ (3/4 : ℝ) * (1 + Real.log h) ^ 2) := by
  obtain ⟨D, hD, HD⟩ := GoldbachSharpMinor.rational_pointwise_of_grh LFunction_ne_zero_of_half_lt_re
  obtain ⟨R, hR, hφ⟩ := minor_reciprocal_totient
  refine ⟨2*R + 1 + (2*D+1) + 9, by positivity, ?_⟩
  intro pl X P h hP hh hXh α hα
  have hh0 : 0 < h := by linarith
  have hPr : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hsP : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hPr
  have hsPsq := Real.sq_sqrt (show (0:ℝ) ≤ P by linarith)
  have hsPle : Real.sqrt P ≤ P := by nlinarith
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg hh
  have h34 : 1 ≤ h ^ (3/4:ℝ) := Real.one_le_rpow hh (by norm_num)
  have hL1 : 1 ≤ (1 + Real.log h)^2 := one_le_pow₀ (by linarith)
  have hA : 0 ≤ h / Real.sqrt P := by positivity
  have hT1 : 1 ≤ h ^ (3/4:ℝ) * (1 + Real.log h)^2 := by nlinarith
  rcases Nat.lt_or_ge X 4 with hX | hX
  · have h9 := minor_small pl X (by omega) α
    have hexp : (2*R + 1 + (2*D+1) + 9) * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2) =
        9 * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2) +
          (2*R + 1 + (2*D+1)) * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2) := by ring
    have hnn : 0 ≤ (2*R + 1 + (2*D+1)) * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2) := by
      positivity
    rw [hexp]
    linarith
  rw [minor_fsgn_norm]
  have hx4 : (4:ℝ)≤X := by exact_mod_cast hX
  have hxp : 0<(X:ℝ) := by linarith
  let M := ⌊Real.sqrt X⌋₊
  have hs : 2≤Real.sqrt X := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hM : 0<M := (Nat.one_le_floor_iff _).mpr (by linarith)
  obtain ⟨⟨q,a⟩,hqa,β,he,hβ⟩ := GoldbachDensityCircle.exists_rational_arc_approximation α M hM
  obtain ⟨hq,hqM,ha,hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hqa
  let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hqs : (q:ℝ) ≤ Real.sqrt X := (Nat.cast_le.mpr hqM).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hβ' : |β| ≤ 1/((q:ℝ)*Real.sqrt X) :=
    hβ.trans (one_div_le_one_div_of_le (by positivity) (by
      have ht := Nat.lt_floor_add_one (Real.sqrt X)
      change (q:ℝ)*Real.sqrt X ≤ ((M:ℝ)+1)*q
      nlinarith only [mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α:=ℝ) q)]))
  have hhalf : |β|≤1/2 := hβ'.trans (one_div_le_one_div_of_le (by norm_num) (by
    nlinarith only [mul_le_mul_of_nonneg_right hqr (Real.sqrt_nonneg (X:ℝ)),hs]))
  have he' : α = ((β+(a:ℝ)/q:ℝ):AddCircle (1:ℝ)) := he
  have hp := HD X hX q a ha hcop hqs β hβ'
  have hss := Real.sq_sqrt hxp.le
  have hden := (le_div_iff₀ (by positivity : 0<(q:ℝ)*Real.sqrt X)).mp hβ'
  have hbudget : (q:ℝ)*(1+(X:ℝ)*|β|) ≤ 2*Real.sqrt X := by
    have heq : (q:ℝ)*(X:ℝ)*|β| = (|β| * ((q:ℝ)*Real.sqrt X))*Real.sqrt X := by
      linear_combination -(q:ℝ)*|β| * hss
    nlinarith only [heq,mul_le_mul_of_nonneg_right hden (Real.sqrt_nonneg (X:ℝ)),hqs]
  let L := 1+Real.log (X:ℝ)
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg (show 1≤(X:ℝ) by linarith)]
  have hpow : (X:ℝ)*Real.sqrt X = (X:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hxp,Real.rpow_one]
  have hMpow : ((X:ℝ)^(3/4:ℝ))^2 = (X:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le]; norm_num
  let S := Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeSum X ((a:ℝ)/q+β)
  let Pm := DigitGoldbachRationalGrid.model q (a:ZMod q) *
    Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β
  have herr : ‖S-Pm‖^2 ≤ 2*D*(X:ℝ)^(3/2:ℝ)*L^4 := by
    apply hp.trans
    rw [← hpow]
    nlinarith only [mul_le_mul_of_nonneg_left hbudget (show 0≤D*(X:ℝ)*L^4 by positivity)]
  have hX34 : (X:ℝ)^(3/4:ℝ) ≤ h^(3/4:ℝ) := Real.rpow_le_rpow hxp.le hXh (by norm_num)
  have hLh : L ≤ 1 + Real.log h := by
    dsimp [L]; linarith [Real.log_le_log hxp hXh]
  have hL2 : L^2 ≤ (1 + Real.log h)^2 := pow_le_pow_left₀ (by linarith) hLh 2
  have hX34p : 0 ≤ (X:ℝ)^(3/4:ℝ) := by positivity
  have herr2 : ‖S-Pm‖ ≤ (2*D+1) * ((X:ℝ)^(3/4:ℝ) * L^2) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (herr.trans ?_)
    have h32 : 0 ≤ (X:ℝ)^(3/2:ℝ) := by positivity
    have hsq : ((2*D+1) * ((X:ℝ)^(3/4:ℝ) * L^2))^2 = (2*D+1)^2 * ((X:ℝ)^(3/2:ℝ) * L^4) := by
      rw [← hMpow]; ring
    rw [hsq]
    have hL4 : 0 ≤ (X:ℝ)^(3/2:ℝ) * L^4 := by positivity
    nlinarith
  have herr3 : ‖S-Pm‖ ≤ (2*D+1) * (h ^ (3/4:ℝ) * (1 + Real.log h)^2) := by
    refine herr2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul hX34 hL2 (by positivity) (by positivity)
  have hq0 := NeZero.pos q
  have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hMd := DigitGoldbachRationalGrid.norm_model_coprime (q := q) hcop
  have hmain : ‖Pm‖ ≤ (2*R+1) * (h / Real.sqrt P) := by
    change ‖DigitGoldbachRationalGrid.model q (a:ZMod q) *
      Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β‖ ≤ _
    rw [norm_mul]
    rcases Nat.lt_or_ge P q with hqP | hqP
    · have hqP' : (P:ℝ) ≤ q := by exact_mod_cast hqP.le
      have hsq : Real.sqrt P ≤ (q:ℝ)^(5/6:ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (P:ℝ)^(1/2:ℝ) ≤ (q:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow (by linarith) hqP' (by norm_num)
          _ ≤ (q:ℝ)^(5/6:ℝ) := Real.rpow_le_rpow_of_exponent_le hqr (by norm_num)
      have hm : ‖DigitGoldbachRationalGrid.model q (a:ZMod q)‖ ≤ R / Real.sqrt P :=
        hMd.trans ((hφ q hq0).trans (div_le_div_of_nonneg_left hR.le (by linarith) hsq))
      have hk : ‖Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β‖ ≤ 2*h := by
        refine (minor_kernel_trivial X β).trans ?_
        have : (1:ℝ) ≤ X := by linarith
        linarith
      calc _ ≤ (R / Real.sqrt P) * (2*h) := mul_le_mul hm hk (norm_nonneg _) (by positivity)
        _ = (2*R) * (h / Real.sqrt P) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA
    · have hbig : (P:ℝ)/h < |β| := by
        by_contra! hb
        apply hα
        apply Set.mem_iUnion.mpr
        refine ⟨⟨q,a⟩,Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hqP⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hcop⟩⟩
        · change ‖α - (((a:ℝ)/q : ℝ) : AddCircle (1:ℝ))‖ ≤ _
          rw [he', AddCircle.coe_add, add_sub_cancel_right]
          exact ((AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by simpa using hhalf)).le.trans hb
      have hPh : 0 < (P:ℝ)/h := by positivity
      have hb : 0 < |β| := hPh.trans hbig
      have hgeom := GoldbachSharpMajorModel.kernel_decay X β hhalf (abs_pos.mp hb)
      have hM1 := hMd.trans ((div_le_one (by linarith : 0 < (q.totient:ℝ))).mpr hφ1)
      have hk : 1/(2*|β|) ≤ h / Real.sqrt P := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have h1 := (div_lt_iff₀ hh0).mp hbig
        nlinarith only [h1, hsPle, hh0, hb]
      calc _ ≤ ‖Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β‖ :=
            mul_le_of_le_one_left (norm_nonneg _) hM1
        _ ≤ h / Real.sqrt P := hgeom.trans hk
        _ ≤ _ := le_mul_of_one_le_left hA (by linarith)
  have htri : ‖S‖ ≤ ‖S-Pm‖+‖Pm‖ := by simpa only [sub_add_cancel] using norm_add_le (S-Pm) Pm
  have hraw : GoldbachSharpMinor.rawSum X α = S := by
    rw [he', GoldbachSharpMinor.rawSum, GoldbachCircleMajor.primePoly_eq, add_comm β]
  rw [hraw]
  have hexp : (2*R + 1 + (2*D+1) + 9) * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2) =
      (2*R+1) * (h / Real.sqrt P) + (2*D+1) * (h ^ (3/4:ℝ) * (1 + Real.log h)^2) +
        ((2*R+1) * (h ^ (3/4:ℝ) * (1 + Real.log h)^2) + (2*D+1) * (h / Real.sqrt P) +
          9 * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2)) := by ring
  have hnn : 0 ≤ (2*R+1) * (h ^ (3/4:ℝ) * (1 + Real.log h)^2) + (2*D+1) * (h / Real.sqrt P) +
      9 * (h / Real.sqrt P + h ^ (3/4:ℝ) * (1 + Real.log h)^2) := by positivity
  rw [hexp]
  linarith

-- @@ hua

section hua_sec
open Polynomial

def hua_H (N : ℕ) : Finset ℤ := Finset.Ioo (-(N:ℤ)) N

def hua_T (B : Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | j+1 => (B ×ˢ hua_T B j).image (fun p => p.1 :: p.2)

def hua_Dom (N : ℕ) : List ℤ → Finset ℤ
  | [] => (Finset.Icc 1 N).image (fun n : ℕ => (n:ℤ))
  | h :: l => (hua_Dom N l).filter (fun x => x + h ∈ hua_Dom N l)

noncomputable def hua_G (d : ℕ) : List ℤ → ℤ[X]
  | [] => X ^ d
  | h :: l => (hua_G d l).comp (X + C h) - hua_G d l

noncomputable def hua_S (d N : ℕ) (l : List ℤ) (α : AddCircle (1:ℝ)) : ℂ :=
  ∑ x ∈ hua_Dom N l, fourier ((hua_G d l).eval x) α

theorem hua_Dom_sub (N : ℕ) : ∀ l : List ℤ, ∀ x ∈ hua_Dom N l, 1 ≤ x ∧ x ≤ N
  | [] => by
    intro x hx
    simp only [hua_Dom, Finset.mem_image, Finset.mem_Icc] at hx
    obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hx
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  | h :: l => by
    intro x hx
    simp only [hua_Dom, Finset.mem_filter] at hx
    exact hua_Dom_sub N l x hx.1

theorem hua_e_mul (a b : ℤ) (α : AddCircle (1:ℝ)) :
    fourier a α * (starRingEnd ℂ) (fourier b α) = fourier (a - b) α := by
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

theorem hua_diff_sq (N : ℕ) (A : Finset ℤ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (g : ℤ[X])
    (α : AddCircle (1:ℝ)) :
    ((‖∑ x ∈ A, fourier (g.eval x) α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ hua_H N, ∑ x ∈ A.filter (fun x => x + h ∈ A),
        fourier ((g.comp (X + C h) - g).eval x) α := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  simp only [hua_e_mul, eval_sub, eval_comp, eval_add, eval_X, eval_C]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := hua_H N)]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => y - x) (fun h => x + h) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have h1 := hA x hx
    have h2 := hA y hy
    simp only [hua_H, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, by simpa using hy⟩
  · intro h hh
    simp only [Finset.mem_filter] at hh
    simpa using hh.2
  · intro y _; simp
  · intro h _; simp
  · intro y _; simp [add_sub_cancel]

theorem hua_S_sq (d N : ℕ) (l : List ℤ) (α : AddCircle (1:ℝ)) :
    ((‖hua_S d N l α‖ ^ 2 : ℝ) : ℂ) = ∑ h ∈ hua_H N, hua_S d N (h :: l) α := by
  unfold hua_S
  rw [hua_diff_sq N _ (hua_Dom_sub N l)]
  rfl

theorem hua_mem_T (B : Finset ℤ) : ∀ (j : ℕ) (l : List ℤ),
    l ∈ hua_T B j ↔ l.length = j ∧ ∀ h ∈ l, h ∈ B
  | 0, l => by
    cases l <;> simp [hua_T]
  | j+1, l => by
    cases l with
    | nil => simp [hua_T]
    | cons a l =>
      show a :: l ∈ (B ×ˢ hua_T B j).image (fun p => p.1 :: p.2) ↔ _
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a', l', ⟨h1, h2⟩, rfl, rfl⟩
        rw [hua_mem_T B j] at h2
        exact ⟨by omega, h1, h2.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, l, ⟨h2, (hua_mem_T B j l).2 ⟨by omega, h3⟩⟩, rfl, rfl⟩

theorem hua_T_sum {M : Type*} [AddCommMonoid M] (B : Finset ℤ) (j : ℕ) (F : List ℤ → M) :
    ∑ l ∈ hua_T B (j+1), F l = ∑ h ∈ B, ∑ l ∈ hua_T B j, F (h :: l) := by
  rw [hua_T, Finset.sum_image, Finset.sum_product]
  intro p _ q _ hpq
  simp only [List.cons.injEq] at hpq
  exact Prod.ext hpq.1 hpq.2

theorem hua_T_card (B : Finset ℤ) : ∀ j, (hua_T B j).card = B.card ^ j
  | 0 => by simp [hua_T]
  | j+1 => by
    rw [hua_T, Finset.card_image_of_injective, Finset.card_product, hua_T_card B j, pow_succ,
      mul_comm]
    intro p q hpq
    simp only [List.cons.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2

theorem hua_S_cont (d N : ℕ) (l : List ℤ) : Continuous (hua_S d N l) := by
  unfold hua_S
  exact continuous_finsetSum _ (fun x _ => (fourier _).continuous)

theorem hua_weyl (d N : ℕ) (α : AddCircle (1:ℝ)) : ∀ k : ℕ,
    ‖hua_S d N [] α‖ ^ (2 ^ (k+1)) ≤ ((hua_H N).card : ℝ) ^ (2 ^ (k+1) - k - 2) *
      ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2
  | 0 => by simp [hua_T]
  | k+1 => by
    have ih := hua_weyl d N α k
    set B : ℝ := ((hua_H N).card : ℝ) with hB
    have hB0 : 0 ≤ B := by positivity
    set V := ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2 with hVdef
    have hVc : ((V : ℝ) : ℂ) = ∑ l ∈ hua_T (hua_H N) (k+1), hua_S d N l α := by
      rw [hua_T_sum, Finset.sum_comm, hVdef]
      push_cast
      refine Finset.sum_congr rfl (fun l _ => ?_)
      exact_mod_cast hua_S_sq d N l α
    have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => by positivity)
    have hV1 : V ≤ ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ := by
      have : ‖((V : ℝ) : ℂ)‖ = V := by
        rw [Complex.norm_real, Real.norm_of_nonneg hV0]
      rw [← this, hVc]
      exact norm_sum_le _ _
    have hV2 : V ^ 2 ≤ B ^ (k+1) * ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ ^ 2 := by
      calc V ^ 2 ≤ (∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖) ^ 2 :=
            pow_le_pow_left₀ hV0 hV1 2
        _ ≤ ((hua_T (hua_H N) (k+1)).card : ℝ) *
              ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = _ := by rw [hua_T_card]; push_cast; rfl
    have hP : k + 2 ≤ 2 ^ (k+1) := Nat.lt_two_pow_self
    have hP2 : 2 ^ (k+1+1) = 2 * 2 ^ (k+1) := by rw [pow_succ]; ring
    have hexp : 2 ^ (k+1+1) - (k+1) - 2 = 2 * (2 ^ (k+1) - k - 2) + (k+1) := by omega
    calc ‖hua_S d N [] α‖ ^ (2 ^ (k+1+1)) = (‖hua_S d N [] α‖ ^ (2 ^ (k+1))) ^ 2 := by
          rw [← pow_mul, hP2, mul_comm]
      _ ≤ (B ^ (2 ^ (k+1) - k - 2) * V) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = (B ^ (2 ^ (k+1) - k - 2)) ^ 2 * V ^ 2 := by ring
      _ ≤ (B ^ (2 ^ (k+1) - k - 2)) ^ 2 *
            (B ^ (k+1) * ∑ l ∈ hua_T (hua_H N) (k+1), ‖hua_S d N l α‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV2 (by positivity)
      _ = _ := by rw [hexp, pow_add B (2 * (2 ^ (k+1) - k - 2)) (k+1), pow_mul' B]; ring


def hua_PF (N s : ℕ) : Finset ((Fin s → ℕ) × (Fin s → ℕ)) :=
  Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 N) ×ˢ
    Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 N)

def hua_Phi (d s : ℕ) (uv : (Fin s → ℕ) × (Fin s → ℕ)) : ℤ :=
  ∑ i, ((uv.1 i : ℕ) : ℤ) ^ d - ∑ i, ((uv.2 i : ℕ) : ℤ) ^ d

def hua_cnt (d N s : ℕ) (m : ℤ) : ℕ :=
  ((hua_PF N s).filter (fun uv => hua_Phi d s uv + m = 0)).card

theorem hua_int_fourier (k : ℤ) :
    ∫ t : AddCircle (1:ℝ), fourier k t ∂AddCircle.haarAddCircle = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) k) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, eq_comm]

theorem hua_integ (g : AddCircle (1:ℝ) → ℂ) (hg : Continuous g) :
    MeasureTheory.Integrable g AddCircle.haarAddCircle :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem hua_integR (g : AddCircle (1:ℝ) → ℝ) (hg : Continuous g) :
    MeasureTheory.Integrable g AddCircle.haarAddCircle :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem hua_fourier_sum {ι : Type*} (t : Finset ι) (k : ι → ℤ) (α : AddCircle (1:ℝ)) :
    ∏ i ∈ t, fourier (k i) α = fourier (∑ i ∈ t, k i) α := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, fourier_add]

theorem hua_pow_sum (N s : ℕ) (w : ℕ → ℤ) (α : AddCircle (1:ℝ)) :
    (∑ n ∈ Finset.Icc 1 N, fourier (w n) α) ^ s =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 N), fourier (∑ i, w (u i)) α := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, fourier (w n) α) ^ s =
      ∏ _i : Fin s, ∑ n ∈ Finset.Icc 1 N, fourier (w n) α := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl (fun u _ => hua_fourier_sum _ _ _)

theorem hua_S_nil (d N : ℕ) (α : AddCircle (1:ℝ)) :
    hua_S d N [] α = ∑ n ∈ Finset.Icc 1 N, fourier (((n : ℕ) : ℤ) ^ d) α := by
  unfold hua_S
  simp only [hua_Dom, hua_G]
  rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  simp

theorem hua_pow_expand (d N s : ℕ) (α : AddCircle (1:ℝ)) :
    ((‖hua_S d N [] α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ uv ∈ hua_PF N s, fourier (hua_Phi d s uv) α := by
  have h1 : ((‖hua_S d N [] α‖ ^ (2 * s) : ℝ) : ℂ) =
      (hua_S d N [] α) ^ s * ((starRingEnd ℂ) (hua_S d N [] α)) ^ s := by
    rw [pow_mul, ← mul_pow, Complex.mul_conj, ← Complex.sq_norm]
    push_cast; ring
  have h2 : (starRingEnd ℂ) (hua_S d N [] α) =
      ∑ n ∈ Finset.Icc 1 N, fourier (-(((n : ℕ) : ℤ) ^ d)) α := by
    rw [hua_S_nil, map_sum]
    exact Finset.sum_congr rfl (fun n _ => (fourier_neg).symm)
  rw [h1, h2, hua_S_nil, hua_pow_sum, hua_pow_sum, Finset.sum_mul_sum, hua_PF,
    Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [← fourier_add, hua_Phi, Finset.sum_neg_distrib, ← sub_eq_add_neg]

theorem hua_P_cont (d N s : ℕ) :
    Continuous (fun α : AddCircle (1:ℝ) => ∑ uv ∈ hua_PF N s, fourier (hua_Phi d s uv) α) :=
  continuous_finsetSum _ (fun _ _ => (fourier _).continuous)

theorem hua_int_cnt (d N s : ℕ) (m : ℤ) :
    ∫ α : AddCircle (1:ℝ), (∑ uv ∈ hua_PF N s, fourier (hua_Phi d s uv) α) * fourier m α
      ∂AddCircle.haarAddCircle = (hua_cnt d N s m : ℂ) := by
  simp only [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum]
  swap
  · intro i _
    exact hua_integ _ (((fourier (T := (1:ℝ)) _).continuous).mul
      (fourier (T := (1:ℝ)) _).continuous)
  simp only [← fourier_add, hua_int_fourier]
  rw [Finset.sum_boole, hua_cnt]

theorem hua_cnt_zero (d N s : ℕ) :
    hua_cnt d N s 0 = solCount s (Finset.Icc 1 N) (fun x => x ^ d) := by
  unfold hua_cnt solCount
  congr 1
  apply Finset.filter_congr
  intro uv _
  rw [hua_Phi, add_zero, sub_eq_zero]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem hua_sol_int (d N t : ℕ) :
    (solCount t (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) =
      ∫ α, ‖hua_S d N [] α‖ ^ (2 * t) ∂AddCircle.haarAddCircle := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hua_pow_expand]
  have := hua_int_cnt d N t 0
  simp only [fourier_zero, mul_one] at this
  rw [this, hua_cnt_zero]
  simp

theorem hua_V_cast (d N k : ℕ) (α : AddCircle (1:ℝ)) :
    ((∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ hua_T (hua_H N) (k+1), hua_S d N l α := by
  rw [hua_T_sum, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl (fun l _ => ?_)
  exact_mod_cast hua_S_sq d N l α

theorem hua_analytic (d N k : ℕ) :
    (solCount (2 ^ (k+1)) (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) ≤
      ((hua_H N).card : ℝ) ^ (2 ^ (k+1) - k - 2) *
        ∑ l ∈ hua_T (hua_H N) (k+1), ∑ x ∈ hua_Dom N l,
          (hua_cnt d N (2 ^ k) ((hua_G d l).eval x) : ℝ) := by
  set B : ℝ := ((hua_H N).card : ℝ)
  set E := 2 ^ (k+1) - k - 2
  have hF : Continuous (fun α => ‖hua_S d N [] α‖) := continuous_norm.comp (hua_S_cont d N [])
  have hV : Continuous (fun α => ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2) :=
    continuous_finsetSum _ (fun l _ => (continuous_norm.comp (hua_S_cont d N l)).pow 2)
  have hpt : ∀ α, ‖hua_S d N [] α‖ ^ (2 * 2 ^ (k+1)) ≤
      B ^ E * (‖hua_S d N [] α‖ ^ (2 * 2 ^ k) *
        ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2) := by
    intro α
    have h2 : 2 * 2 ^ (k+1) = 2 * 2 ^ k + 2 ^ (k+1) := by rw [pow_succ]; ring
    rw [h2, pow_add]
    have := hua_weyl d N α k
    calc ‖hua_S d N [] α‖ ^ (2 * 2 ^ k) * ‖hua_S d N [] α‖ ^ (2 ^ (k+1))
        ≤ ‖hua_S d N [] α‖ ^ (2 * 2 ^ k) *
            (B ^ E * ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hint : ∫ α, ‖hua_S d N [] α‖ ^ (2 * 2 ^ (k+1)) ∂AddCircle.haarAddCircle ≤
      ∫ α, B ^ E * (‖hua_S d N [] α‖ ^ (2 * 2 ^ k) *
        ∑ l ∈ hua_T (hua_H N) k, ‖hua_S d N l α‖ ^ 2) ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_mono (hua_integR _ (hF.pow _))
      (hua_integR _ (continuous_const.mul ((hF.pow _).mul hV))) hpt
  rw [MeasureTheory.integral_const_mul] at hint
  rw [hua_sol_int]
  refine hint.trans (le_of_eq ?_)
  congr 1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, hua_V_cast]
  simp only [hua_pow_expand, Finset.mul_sum]
  push_cast
  rw [MeasureTheory.integral_finsetSum]
  swap
  · intro l _
    exact hua_integ _ ((hua_P_cont d N _).mul (hua_S_cont d N l))
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold hua_S
  simp only [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum]
  swap
  · intro x _
    exact hua_integ _ ((hua_P_cont d N _).mul (fourier (T := (1:ℝ)) _).continuous)
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact hua_int_cnt d N _ _


theorem hua_G_zero (d : ℕ) : ∀ l : List ℤ, (0:ℤ) ∈ l → hua_G d l = 0
  | [] => by simp
  | h :: l => by
    intro hl
    simp only [hua_G]
    rcases List.mem_cons.1 hl with h0 | h0
    · subst h0; simp
    · rw [hua_G_zero d l h0]; simp

theorem hua_diff_poly (Q : ℤ[X]) (h : ℤ) (hh : h ≠ 0) (m : ℕ) (hQ : Q.natDegree = m + 1) :
    ∃ R : ℤ[X], Q.comp (X + C h) - Q = C h * R ∧ R.natDegree = m := by
  have hdvd : C h ∣ Q.comp (X + C h) - Q := by
    have := Polynomial.sub_dvd_eval_sub (X + C h) X (Q.map C)
    have e1 : (Q.map C).eval (X + C h) = Q.comp (X + C h) := by rw [eval_map]; rfl
    have e2 : (Q.map C).eval X = Q := by rw [eval_map, eval₂_C_X]
    rwa [e1, e2, add_sub_cancel_left] at this
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨R, hR, ?_⟩
  have hnat : R.natDegree = (Q.comp (X + C h) - Q).natDegree := by
    rw [hR, natDegree_C_mul hh]
  rw [hnat]
  have hQ0 : Q.coeff (m+1) ≠ 0 := by
    have hne : Q ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hQ; omega
    have := leadingCoeff_ne_zero.2 hne
    rwa [leadingCoeff, hQ] at this
  have hc : ∀ k, (Q.comp (X + C h) - Q).coeff k = (hasseDeriv k Q).eval h - Q.coeff k := by
    intro k
    rw [coeff_sub, ← taylor_apply, taylor_coeff]
  have hhi : ∀ k, m + 1 ≤ k → (Q.comp (X + C h) - Q).coeff k = 0 := by
    intro k hk
    rw [hc]
    have hd : (hasseDeriv k Q).natDegree ≤ 0 := by
      have := natDegree_hasseDeriv_le Q k
      omega
    rw [eq_C_of_natDegree_le_zero hd, eval_C, hasseDeriv_coeff]
    simp
  have hmid : (Q.comp (X + C h) - Q).coeff m = ((m:ℤ) + 1) * Q.coeff (m+1) * h := by
    rw [hc]
    have hd : (hasseDeriv m Q).natDegree < 2 := by
      have := natDegree_hasseDeriv_le Q m
      omega
    rw [eval_eq_sum_range' hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add,
      Nat.choose_self, pow_zero, pow_one]
    have : (1 + m).choose m = m + 1 := by
      rw [add_comm]; exact Nat.choose_succ_self_right m
    rw [this, add_comm 1 m]
    push_cast
    ring
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact hhi k (by exact_mod_cast hk)
  · rw [hmid]
    have : ((m:ℤ) + 1) ≠ 0 := by omega
    exact mul_ne_zero (mul_ne_zero this hQ0) hh

theorem hua_G_factor (d : ℕ) : ∀ l : List ℤ, (∀ h ∈ l, h ≠ 0) → l.length ≤ d →
    ∃ R : ℤ[X], hua_G d l = C l.prod * R ∧ R.natDegree = d - l.length
  | [] => by
    intro _ _
    exact ⟨X ^ d, by simp [hua_G], by simp⟩
  | h :: l => by
    intro hl hlen
    have hl' : ∀ h ∈ l, h ≠ 0 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hh : h ≠ 0 := hl h List.mem_cons_self
    simp only [List.length_cons] at hlen
    obtain ⟨R, hR, hdeg⟩ := hua_G_factor d l hl' (by omega)
    obtain ⟨R', hR', hdeg'⟩ := hua_diff_poly R h hh (d - l.length - 1) (by omega)
    refine ⟨R', ?_, ?_⟩
    · simp only [hua_G]
      rw [hR, mul_comp, C_comp, ← mul_sub, hR', List.prod_cons, C_mul]
      ring
    · simp only [List.length_cons]; omega

theorem hua_root_count (R : ℤ[X]) (hR : 1 ≤ R.natDegree) (c : ℤ) (A : Finset ℤ) :
    (A.filter (fun x => R.eval x = c)).card ≤ R.natDegree := by
  classical
  have hdeg : (R - C c).natDegree = R.natDegree := natDegree_sub_C
  have hne : R - C c ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  calc (A.filter (fun x => R.eval x = c)).card ≤ (R - C c).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hx.2, sub_self]
    _ ≤ Multiset.card (R - C c).roots := Multiset.toFinset_card_le _
    _ ≤ (R - C c).natDegree := card_roots' _
    _ = R.natDegree := hdeg

def hua_Dz (m : ℤ) : Finset ℤ :=
  (m.natAbs.divisors).image (fun n : ℕ => (n:ℤ)) ∪ (m.natAbs.divisors).image (fun n : ℕ => -(n:ℤ))

theorem hua_Dz_card (m : ℤ) : (hua_Dz m).card ≤ 2 * m.natAbs.divisors.card := by
  unfold hua_Dz
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ m.natAbs.divisors.card + m.natAbs.divisors.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by ring

theorem hua_mem_Dz (m h : ℤ) (hm : m ≠ 0) (hd : h ∣ m) : h ∈ hua_Dz m := by
  unfold hua_Dz
  have h1 : h.natAbs ∈ m.natAbs.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨Int.natAbs_dvd_natAbs.2 hd, by simpa using hm⟩
  rcases Int.natAbs_eq h with h2 | h2
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h1, h2.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h1, h2.symm⟩)

theorem hua_Dom_card (N : ℕ) : ∀ l : List ℤ, (hua_Dom N l).card ≤ N
  | [] => by
    simp only [hua_Dom]
    calc _ ≤ (Finset.Icc 1 N).card := Finset.card_image_le
      _ = N := by simp
  | h :: l => by
    simp only [hua_Dom]
    exact (Finset.card_filter_le _ _).trans (hua_Dom_card N l)

theorem hua_fiber_ne (d N j : ℕ) (hj : j < d) (m : ℤ) (hm : m ≠ 0) :
    ∑ l ∈ hua_T (hua_H N) j, ((hua_Dom N l).filter (fun x => (hua_G d l).eval x = m)).card ≤
      d * (hua_Dz m).card ^ j := by
  classical
  have hper : ∀ l ∈ hua_T (hua_H N) j,
      ((hua_Dom N l).filter (fun x => (hua_G d l).eval x = m)).card ≤
        if l ∈ hua_T (hua_Dz m) j then d else 0 := by
    intro l hl
    rw [hua_mem_T] at hl
    by_cases h0 : (0:ℤ) ∈ l
    · have : (hua_Dom N l).filter (fun x => (hua_G d l).eval x = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        rw [hua_G_zero d l h0, eval_zero]
        exact fun h => hm h.symm
      rw [this, Finset.card_empty]; exact Nat.zero_le _
    · have hnz : ∀ h ∈ l, h ≠ 0 := fun h hh e => h0 (e ▸ hh)
      obtain ⟨R, hR, hdeg⟩ := hua_G_factor d l hnz (by omega)
      have hp : l.prod ≠ 0 := List.prod_ne_zero h0
      have hGdeg : (hua_G d l).natDegree = d - j := by
        rw [hR, natDegree_C_mul hp, hdeg, hl.1]
      by_cases hemp : ((hua_Dom N l).filter (fun x => (hua_G d l).eval x = m)) = ∅
      · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hemp
        rw [Finset.mem_filter, hR, eval_mul, eval_C] at hx
        have hdvd : l.prod ∣ m := ⟨_, hx.2.symm⟩
        have hin : l ∈ hua_T (hua_Dz m) j := by
          rw [hua_mem_T]
          exact ⟨hl.1, fun h hh => hua_mem_Dz m h hm ((List.dvd_prod hh).trans hdvd)⟩
        simp only [hin, ↓reduceIte]
        calc _ ≤ (hua_G d l).natDegree := hua_root_count _ (by omega) _ _
          _ ≤ d := by omega
  calc _ ≤ ∑ l ∈ hua_T (hua_H N) j, (if l ∈ hua_T (hua_Dz m) j then d else 0) :=
        Finset.sum_le_sum hper
    _ = ∑ l ∈ hua_T (hua_H N) j ∩ hua_T (hua_Dz m) j, d := Finset.sum_ite_mem _ _ _
    _ = (hua_T (hua_H N) j ∩ hua_T (hua_Dz m) j).card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (hua_T (hua_Dz m) j).card * d :=
        Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
    _ = d * (hua_Dz m).card ^ j := by rw [hua_T_card, mul_comm]

theorem hua_zc (B : Finset ℤ) : ∀ j,
    ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card ≤ j * B.card ^ (j-1)
  | 0 => by simp [hua_T]
  | j+1 => by
    classical
    have ih := hua_zc B j
    rw [Finset.card_filter, hua_T_sum]
    have h1 : ∀ h ∈ B, ∑ l ∈ hua_T B j, (if (0:ℤ) ∈ h :: l then 1 else 0) ≤
        (if h = 0 then (hua_T B j).card else 0) +
          ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card := by
      intro h _
      rw [Finset.card_filter]
      by_cases h0 : h = 0
      · subst h0
        simp only [List.mem_cons, true_or, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      · simp only [h0, ↓reduceIte, zero_add, List.mem_cons]
        apply le_of_eq
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have : ¬ ((0:ℤ) = h) := fun e => h0 e.symm
        simp [this]
    calc _ ≤ ∑ h ∈ B, ((if h = 0 then (hua_T B j).card else 0) +
          ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card) := Finset.sum_le_sum h1
      _ = (if (0:ℤ) ∈ B then (hua_T B j).card else 0) +
          B.card * ((hua_T B j).filter (fun l => (0:ℤ) ∈ l)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, smul_eq_mul]
      _ ≤ B.card ^ j + B.card * (j * B.card ^ (j-1)) := by
          apply Nat.add_le_add
          · split_ifs
            · rw [hua_T_card]
            · exact Nat.zero_le _
          · exact Nat.mul_le_mul_left _ ih
      _ ≤ (j+1) * B.card ^ (j+1-1) := by
          rcases j with _ | j
          · simp
          · simp only [Nat.add_sub_cancel]
            rw [← mul_assoc, mul_comm B.card (j+1), mul_assoc, ← pow_succ']
            ring_nf
            exact le_refl _

theorem hua_fiber_zero (d N j : ℕ) (hj : j < d) :
    ∑ l ∈ hua_T (hua_H N) j, ((hua_Dom N l).filter (fun x => (hua_G d l).eval x = 0)).card ≤
      ((hua_T (hua_H N) j).filter (fun l => (0:ℤ) ∈ l)).card * N +
        d * (hua_T (hua_H N) j).card := by
  classical
  have hper : ∀ l ∈ hua_T (hua_H N) j,
      ((hua_Dom N l).filter (fun x => (hua_G d l).eval x = 0)).card ≤
        (if (0:ℤ) ∈ l then N else 0) + d := by
    intro l hl
    rw [hua_mem_T] at hl
    by_cases h0 : (0:ℤ) ∈ l
    · simp only [h0, ↓reduceIte]
      exact ((Finset.card_filter_le _ _).trans (hua_Dom_card N l)).trans (Nat.le_add_right _ _)
    · simp only [h0, ↓reduceIte, zero_add]
      have hnz : ∀ h ∈ l, h ≠ 0 := fun h hh e => h0 (e ▸ hh)
      obtain ⟨R, hR, hdeg⟩ := hua_G_factor d l hnz (by omega)
      have hp : l.prod ≠ 0 := List.prod_ne_zero h0
      have hGdeg : (hua_G d l).natDegree = d - j := by
        rw [hR, natDegree_C_mul hp, hdeg, hl.1]
      calc _ ≤ (hua_G d l).natDegree := hua_root_count _ (by omega) _ _
        _ ≤ d := by omega
  calc _ ≤ ∑ l ∈ hua_T (hua_H N) j, ((if (0:ℤ) ∈ l then N else 0) + d) := Finset.sum_le_sum hper
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_comm d]


theorem hua_swap (d N s j : ℕ) :
    ∑ l ∈ hua_T (hua_H N) j, ∑ x ∈ hua_Dom N l, hua_cnt d N s ((hua_G d l).eval x) =
      ∑ uv ∈ hua_PF N s, ∑ l ∈ hua_T (hua_H N) j,
        ((hua_Dom N l).filter (fun x => (hua_G d l).eval x = -hua_Phi d s uv)).card := by
  unfold hua_cnt
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun uv _ => Finset.sum_congr rfl (fun x _ => ?_))
  have : (hua_Phi d s uv + (hua_G d l).eval x = 0) ↔ ((hua_G d l).eval x = -hua_Phi d s uv) := by
    constructor <;> intro h <;> omega
  simp only [this]

theorem hua_PF_card (N s : ℕ) : (hua_PF N s).card = N ^ (2 * s) := by
  rw [hua_PF, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel, ← pow_add, two_mul]

theorem hua_Phi_bound (d N s : ℕ) (uv : (Fin s → ℕ) × (Fin s → ℕ)) (huv : uv ∈ hua_PF N s) :
    (hua_Phi d s uv).natAbs ≤ s * N ^ d := by
  rw [hua_PF, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at huv
  have hb : ∀ w : Fin s → ℕ, (∀ i, w i ∈ Finset.Icc 1 N) →
      0 ≤ ∑ i, ((w i : ℕ) : ℤ) ^ d ∧ ∑ i, ((w i : ℕ) : ℤ) ^ d ≤ (s : ℤ) * (N : ℤ) ^ d := by
    intro w hw
    refine ⟨Finset.sum_nonneg (fun i _ => by positivity), ?_⟩
    calc ∑ i, ((w i : ℕ) : ℤ) ^ d ≤ ∑ _i : Fin s, (N : ℤ) ^ d := by
          apply Finset.sum_le_sum
          intro i _
          have := (Finset.mem_Icc.1 (hw i)).2
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) d
      _ = (s : ℤ) * (N : ℤ) ^ d := by simp
  obtain ⟨a0, a1⟩ := hb uv.1 huv.1
  obtain ⟨b0, b1⟩ := hb uv.2 huv.2
  have : ((hua_Phi d s uv).natAbs : ℤ) ≤ ((s * N ^ d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, hua_Phi, abs_sub_le_iff]
    push_cast
    constructor <;> linarith
  exact_mod_cast this

theorem hua_base (d N : ℕ) (hd : 1 ≤ d) :
    solCount 1 (Finset.Icc 1 N) (fun x => x ^ d) ≤ N := by
  unfold solCount
  refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 N)
    (fun xy : (Fin 1 → ℕ) × (Fin 1 → ℕ) => xy.1 0) ?_ ?_).trans (by simp)
  · intro xy hxy
    simp only [Finset.coe_filter, Finset.mem_product, Fintype.mem_piFinset] at hxy
    exact hxy.1.1 0
  · intro xy hxy xy' hxy' he
    simp only [Finset.coe_filter, Finset.mem_product, Fin.sum_univ_one] at hxy hxy'
    have hinj : Function.Injective (fun x : ℕ => x ^ d) := Nat.pow_left_injective (by omega)
    have e1 := hinj hxy.2
    have e2 := hinj hxy'.2
    simp only at he e1 e2
    apply Prod.ext
    · funext i; rw [Subsingleton.elim i 0]; exact he
    · funext i; rw [Subsingleton.elim i 0, ← e1, ← e2]; exact he

theorem hua_sol_zero (t N : ℕ) (ht : 1 ≤ t) (hN : N = 0) (d : ℕ) :
    solCount t (Finset.Icc 1 N) (fun x => x ^ d) = 0 := by
  subst hN
  unfold solCount
  have : Fintype.piFinset (fun _ : Fin t => Finset.Icc 1 0) = ∅ := by
    rw [Fintype.piFinset_eq_empty]
    exact ⟨⟨0, by omega⟩, by simp⟩
  simp only [this, Finset.empty_product, Finset.filter_empty, Finset.card_empty]

theorem hua_step (d k : ℕ) (hk : k + 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (C1 : ℝ) (hC1 : 0 < C1)
    (h1 : ∀ N : ℕ, (solCount (2 ^ k) (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) ≤
      C1 * (N : ℝ) ^ (((2 ^ (k+1) - (k+1) : ℕ) : ℝ) + ε))
    (C2 : ℝ) (hC2 : 0 < C2)
    (h2 : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C2 * (n : ℝ) ^ (ε / ((d : ℝ) * ((k : ℝ) + 1)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (solCount (2 ^ (k+1)) (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) ≤
      C * (N : ℝ) ^ (((2 ^ (k+1+1) - (k+1+1) : ℕ) : ℝ) + ε) := by
  set ε' : ℝ := ε / ((d : ℝ) * ((k : ℝ) + 1)) with hε'
  set E := 2 ^ (k+1) - k - 2 with hE
  set a := 2 ^ (k+1) - (k+1) with ha
  set b := 2 ^ (k+1+1) - (k+1+1) with hb
  set Sp : ℝ := ((2:ℝ) ^ k) ^ (ε' * ((k : ℝ) + 1)) with hSp
  have hP : k + 2 ≤ 2 ^ (k+1) := Nat.lt_two_pow_self
  have hP2 : 2 ^ (k+1+1) = 2 * 2 ^ (k+1) := by rw [pow_succ]; ring
  have hP3 : 2 ^ (k+1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have e1 : E + (k+1) + a = b := by omega
  have e2 : E + 2 * 2 ^ k = b := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hSp0 : 0 < Sp := by positivity
  refine ⟨2 ^ (E + (k+1)) * ((((k:ℝ) + 1) + d) * C1 + d * C2 ^ (k+1) * Sp), by positivity, ?_⟩
  intro N
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hua_sol_zero _ N Nat.one_le_two_pow hN, hN]
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by positivity), mul_zero]
  set n : ℝ := (N : ℝ) with hn
  have hn1 : (1:ℝ) ≤ n := by rw [hn]; exact_mod_cast hN
  have hn0 : (0:ℝ) < n := by linarith
  set B : ℝ := ((hua_H N).card : ℝ) with hBdef
  have hB : B ≤ 2 * n := by
    rw [hBdef, hua_H, Int.card_Ioo]
    have : (((N:ℤ) - -(N:ℤ) - 1).toNat) ≤ 2 * N := by omega
    calc (((N:ℤ) - -(N:ℤ) - 1).toNat : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast this
      _ = 2 * n := by push_cast; rfl
  have hB0 : 0 ≤ B := by positivity
  set T := hua_T (hua_H N) (k+1) with hT
  set Fc : ℤ → ℕ := fun m => ∑ l ∈ T, ((hua_Dom N l).filter
    (fun x => (hua_G d l).eval x = m)).card with hFc
  set Kb : ℝ := d * (2 * C2 * (((2 ^ k * N ^ d : ℕ) : ℝ)) ^ ε') ^ (k+1) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hK : ∀ uv ∈ hua_PF N (2 ^ k), hua_Phi d (2 ^ k) uv ≠ 0 →
      (Fc (-hua_Phi d (2 ^ k) uv) : ℝ) ≤ Kb := by
    intro uv huv hne
    have hm : -hua_Phi d (2 ^ k) uv ≠ 0 := neg_ne_zero.2 hne
    have hf := hua_fiber_ne d N (k+1) (by omega) _ hm
    have hz := hua_Dz_card (-hua_Phi d (2 ^ k) uv)
    have hτ := h2 (-hua_Phi d (2 ^ k) uv).natAbs
    have habs : (-hua_Phi d (2 ^ k) uv).natAbs ≤ 2 ^ k * N ^ d := by
      rw [Int.natAbs_neg]; exact hua_Phi_bound d N _ uv huv
    have hτ2 : ((-hua_Phi d (2 ^ k) uv).natAbs.divisors.card : ℝ) ≤
        C2 * (((2 ^ k * N ^ d : ℕ) : ℝ)) ^ ε' := by
      refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC2.le)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast habs) (by positivity)
    calc (Fc (-hua_Phi d (2 ^ k) uv) : ℝ)
        ≤ ((d * (hua_Dz (-hua_Phi d (2 ^ k) uv)).card ^ (k+1) : ℕ) : ℝ) := by
          exact_mod_cast hf
      _ = d * ((hua_Dz (-hua_Phi d (2 ^ k) uv)).card : ℝ) ^ (k+1) := by push_cast; ring
      _ ≤ Kb := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          calc ((hua_Dz (-hua_Phi d (2 ^ k) uv)).card : ℝ)
              ≤ ((2 * (-hua_Phi d (2 ^ k) uv).natAbs.divisors.card : ℕ) : ℝ) := by
                exact_mod_cast hz
            _ ≤ 2 * C2 * (((2 ^ k * N ^ d : ℕ) : ℝ)) ^ ε' := by
                push_cast at hτ2 ⊢; linarith
  have hcomb : (∑ uv ∈ hua_PF N (2 ^ k), (Fc (-hua_Phi d (2 ^ k) uv) : ℝ)) ≤
      (solCount (2 ^ k) (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) * (Fc 0 : ℝ) +
        n ^ (2 * 2 ^ k) * Kb := by
    have hper : ∀ uv ∈ hua_PF N (2 ^ k), (Fc (-hua_Phi d (2 ^ k) uv) : ℝ) ≤
        (if hua_Phi d (2 ^ k) uv + 0 = 0 then (Fc 0 : ℝ) else 0) + Kb := by
      intro uv huv
      by_cases h0 : hua_Phi d (2 ^ k) uv = 0
      · simp only [h0, neg_zero, add_zero, ↓reduceIte]; linarith
      · simp only [add_zero, h0, ↓reduceIte, zero_add]; exact hK uv huv h0
    calc _ ≤ ∑ uv ∈ hua_PF N (2 ^ k),
          ((if hua_Phi d (2 ^ k) uv + 0 = 0 then (Fc 0 : ℝ) else 0) + Kb) := Finset.sum_le_sum hper
      _ = ((hua_cnt d N (2 ^ k) 0 : ℕ) : ℝ) * (Fc 0 : ℝ) + ((hua_PF N (2 ^ k)).card : ℝ) * Kb := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, hua_cnt]
      _ = _ := by
          rw [hua_cnt_zero, hua_PF_card]; push_cast; rfl
  have hFc0 : (Fc 0 : ℝ) ≤ (((k:ℝ) + 1) + d) * (2 * n) ^ (k+1) := by
    have hf := hua_fiber_zero d N (k+1) (by omega)
    have hz := hua_zc (hua_H N) (k+1)
    have hTc := hua_T_card (hua_H N) (k+1)
    have hf' : (Fc 0 : ℝ) ≤ ((k:ℝ) + 1) * B ^ k * n + d * B ^ (k+1) := by
      have : (Fc 0 : ℝ) ≤ (((T.filter (fun l => (0:ℤ) ∈ l)).card : ℕ) : ℝ) * n +
          d * ((T.card : ℕ) : ℝ) := by
        rw [hn]; exact_mod_cast hf
      refine this.trans ?_
      rw [hTc]
      have hz' : (((T.filter (fun l => (0:ℤ) ∈ l)).card : ℕ) : ℝ) ≤ ((k:ℝ) + 1) * B ^ k := by
        have : (((T.filter (fun l => (0:ℤ) ∈ l)).card : ℕ) : ℝ) ≤
            (((k+1) * (hua_H N).card ^ (k+1-1) : ℕ) : ℝ) := by exact_mod_cast hz
        rw [Nat.add_sub_cancel] at this
        push_cast at this; exact this
      push_cast
      have := mul_le_mul_of_nonneg_right hz' hn0.le
      linarith
    refine hf'.trans ?_
    have hBk : B ^ k ≤ (2 * n) ^ k := pow_le_pow_left₀ hB0 hB k
    have hBk1 : B ^ (k+1) ≤ (2 * n) ^ (k+1) := pow_le_pow_left₀ hB0 hB (k+1)
    have hnn : (2 * n) ^ k * n ≤ (2 * n) ^ (k+1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 2 * n) k]
    have hk0 : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBk hn0.le) hk0
    nlinarith
  have hsum := hua_swap d N (2 ^ k) (k+1)
  have hsumR : (∑ l ∈ T, ∑ x ∈ hua_Dom N l, (hua_cnt d N (2 ^ k) ((hua_G d l).eval x) : ℝ)) =
      ∑ uv ∈ hua_PF N (2 ^ k), (Fc (-hua_Phi d (2 ^ k) uv) : ℝ) := by
    exact_mod_cast hsum
  have hA := hua_analytic d N k
  rw [← hT, hsumR] at hA
  have hsol := h1 N
  have hX : n ^ (((b : ℕ) : ℝ) + ε) = n ^ b * n ^ ε := by
    rw [Real.rpow_add hn0, Real.rpow_natCast]
  have hX' : n ^ (((a : ℕ) : ℝ) + ε) = n ^ a * n ^ ε := by
    rw [Real.rpow_add hn0, Real.rpow_natCast]
  rw [← hn, hX'] at hsol
  rw [hX]
  have hKb : Kb ≤ d * 2 ^ (k+1) * C2 ^ (k+1) * Sp * n ^ ε := by
    have : (((2 ^ k * N ^ d : ℕ) : ℝ) ^ ε') ^ (k+1) = Sp * n ^ ε := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), hSp, ← hn]
      congr 1
      rw [← Real.rpow_natCast_mul hn0.le]
      congr 1
      rw [hε']
      field_simp
    rw [hKb, mul_pow, mul_pow, this]
    apply le_of_eq
    ring
  have hBE : B ^ E ≤ (2 * n) ^ E := pow_le_pow_left₀ hB0 hB E
  set Ssum := ∑ uv ∈ hua_PF N (2 ^ k), (Fc (-hua_Phi d (2 ^ k) uv) : ℝ)
  have hS0 : 0 ≤ Ssum := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hstep : Ssum ≤ C1 * (n ^ a * n ^ ε) * ((((k:ℝ) + 1) + d) * (2 * n) ^ (k+1)) +
      n ^ (2 * 2 ^ k) * (d * 2 ^ (k+1) * C2 ^ (k+1) * Sp * n ^ ε) := by
    refine hcomb.trans ?_
    have hF0 : (0:ℝ) ≤ (Fc 0 : ℝ) := Nat.cast_nonneg _
    have t1 := mul_le_mul hsol hFc0 hF0 (by positivity)
    have t2 := mul_le_mul_of_nonneg_left hKb (by positivity : (0:ℝ) ≤ n ^ (2 * 2 ^ k))
    linarith
  calc _ ≤ B ^ E * Ssum := hA
    _ ≤ (2 * n) ^ E * (C1 * (n ^ a * n ^ ε) * ((((k:ℝ) + 1) + d) * (2 * n) ^ (k+1)) +
          n ^ (2 * 2 ^ k) * (d * 2 ^ (k+1) * C2 ^ (k+1) * Sp * n ^ ε)) :=
        mul_le_mul hBE hstep hS0 (by positivity)
    _ = 2 ^ (E + (k+1)) * (((k:ℝ) + 1) + d) * C1 * n ^ (E + (k+1) + a) * n ^ ε +
          2 ^ (E + (k+1)) * d * C2 ^ (k+1) * Sp * n ^ (E + 2 * 2 ^ k) * n ^ ε := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, mul_pow, mul_pow]; ring
    _ = _ := by rw [e1, e2]; ring

theorem hua_stage (d : ℕ) (hd : 1 ≤ d)
    (hdiv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε) :
    ∀ k : ℕ, k + 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (solCount (2 ^ k) (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) ≤
        C * (N : ℝ) ^ (((2 ^ (k+1) - (k+1) : ℕ) : ℝ) + ε)
  | 0 => by
    intro _ ε hε
    refine ⟨1, one_pos, fun N => ?_⟩
    have hb := hua_base d N hd
    have he : ((2 ^ (0+1) - (0+1) : ℕ) : ℝ) = 1 := by norm_num
    rw [he, one_mul, pow_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have : solCount 1 (Finset.Icc 1 0) (fun x => x ^ d) = 0 := by omega
      rw [this, Nat.cast_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      calc (solCount 1 (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb
        _ = (N : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  | k+1 => by
    intro hk ε hε
    obtain ⟨C1, hC1, h1⟩ := hua_stage d hd hdiv k (by omega) ε hε
    obtain ⟨C2, hC2, h2⟩ := hdiv (ε / ((d : ℝ) * ((k : ℝ) + 1))) (by positivity)
    exact hua_step d k (by omega) ε hε C1 hC1 h1 C2 hC2 h2

end hua_sec

/-- Hua's lemma, all stages j ≤ d: s = 2^(j-1) pairs, exponent 2^j - j + eps. -/
theorem hua_general (d j : ℕ) (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (solCount (2 ^ (j - 1)) (Finset.Icc 1 N) (fun x => x ^ d) : ℝ) ≤
        C * (N : ℝ) ^ (((2 ^ j - j : ℕ) : ℝ) + ε) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact hua_stage d hd DigitGoldbachGridDivisorBound.divisor_bound k hjd ε hε

end KcNPA
