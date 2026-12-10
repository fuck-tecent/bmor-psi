import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RemainingRange

namespace RivatSargos2001

open ArithmeticFunction
open PSScratch.HeathBrown (shortMu one_sub_shortMu_mul_zeta_eq_zero conv_zero_of_support
  conv_right_zero_of_support)
open scoped ArithmeticFunction.zeta

/-- A power of the truncated Möbius convolution vanishes on the corresponding product range. -/
theorem truncated_mobius_power_vanishes (z : ℕ) {r : ℕ} (hr : 0 < r) :
    ∀ d ≤ z^r, (((1 : ArithmeticFunction ℝ) - shortMu z * (zeta : ArithmeticFunction ℝ))^r) d = 0 := by
  induction r, hr using Nat.le_induction with
  | base => simpa only [pow_one] using (fun d (hd : d ≤ z) => one_sub_shortMu_mul_zeta_eq_zero hd)
  | succ r _ ih =>
    rw [pow_succ, pow_succ]
    exact conv_zero_of_support ih (fun _ hd => one_sub_shortMu_mul_zeta_eq_zero hd)

/-- Equation of Section 4 for ℓ = 5, in the convolution algebra of arithmetic functions. -/
theorem heath_brown_five (z n : ℕ) (hn : n ≤ z^5) :
    let Z := shortMu z
    let E : ArithmeticFunction ℝ := zeta
    (vonMangoldt : ArithmeticFunction ℝ) n =
      5 * (log * Z) n - 10 * (log * (Z^2 * E)) n + 10 * (log * (Z^3 * E^2)) n -
      5 * (log * (Z^4 * E^3)) n + (log * (Z^5 * E^4)) n := by
  intro Z E
  let A := (1 : ArithmeticFunction ℝ) - Z*E
  have hz : ((vonMangoldt : ArithmeticFunction ℝ) * A^5) n = 0 :=
    conv_right_zero_of_support (truncated_mobius_power_vanishes z (r := 5) (by decide)) n hn
  have hLE : (vonMangoldt : ArithmeticFunction ℝ) * E = log := vonMangoldt_mul_zeta
  have h : (vonMangoldt : ArithmeticFunction ℝ) =
      (vonMangoldt : ArithmeticFunction ℝ)*A^5 +
      5 • (log*Z) - 10 • (log*(Z^2*E)) + 10 • (log*(Z^3*E^2)) -
      5 • (log*(Z^4*E^3)) + log*(Z^5*E^4) := by
    rw [← hLE]
    dsimp only [A]
    simp only [nsmul_eq_mul]
    ring
  have hval := congrArg (fun F : ArithmeticFunction ℝ => F n) h
  change (vonMangoldt : ArithmeticFunction ℝ) n =
    ((vonMangoldt : ArithmeticFunction ℝ)*A^5) n +
      (5 • (log*Z)) n - (10 • (log*(Z^2*E))) n + (10 • (log*(Z^3*E^2))) n -
      (5 • (log*(Z^4*E^3))) n + (log*(Z^5*E^4)) n at hval
  rw [hz, zero_add] at hval
  have ev (k : ℕ) (F : ArithmeticFunction ℝ) : (k • F) n = k * F n := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, add_apply, ih, Nat.cast_succ]; ring
  simpa only [ev, Nat.cast_ofNat] using hval

end RivatSargos2001

namespace RivatSargos2001

open Finset ArithmeticFunction
open PSScratch.HeathBrown (shortMu)
open PSScratch.HeathBrownDyadic (multilinearConv multilinearConv_eq_conv)
open scoped ArithmeticFunction.zeta

/-- Each rank has one logarithm, r+1 truncated Möbius factors, and r free
    unit coefficients. The equality uses the full finite tuple sum. -/
theorem multilinear_succ_rank (z r n : ℕ) (hn : 1 ≤ n) :
    multilinearConv z (r+1) (r+1) n =
      (ArithmeticFunction.log*(shortMu z^(r+1)*(zeta:ArithmeticFunction ℝ)^r)) n := by
  rw [multilinearConv_eq_conv (by omega) hn, prod_const,card_fin,Fin.prod_univ_succ]
  simp only [Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,
    Finset.prod_const,Finset.card_fin]
  congr 1
  ring

/-- Five explicit ranks of the Heath–Brown expansion on the exact integer support. -/
theorem mangoldt_five_multilinear (z n : ℕ) (hn : 1 ≤ n) (hz : n ≤ z^5) :
    (vonMangoldt : ArithmeticFunction ℝ) n =
      5*multilinearConv z 1 1 n - 10*multilinearConv z 2 2 n + 10*multilinearConv z 3 3 n -
        5*multilinearConv z 4 4 n + multilinearConv z 5 5 n := by
  simpa only [multilinear_succ_rank z 0 n hn, multilinear_succ_rank z 1 n hn,
    multilinear_succ_rank z 2 n hn, multilinear_succ_rank z 3 n hn, multilinear_succ_rank z 4 n hn,
    Nat.reduceAdd,pow_zero,pow_one,mul_one] using heath_brown_five z n hz

/-- A bound for each of the five multilinear ranks passes to the von Mangoldt
    modes on precisely the same interval and with precisely the same phases. -/
theorem mangoldt_of_multilinear (z : ℕ) (K H : Finset ℕ) (phase : ℕ → ℕ → ℂ)
    (hK : ∀ n ∈ K, 1 ≤ n ∧ n ≤ z^5) {T : ℝ}
    (ht : ∀ j ∈ Icc 1 5, ∑ h ∈ H, ‖∑ n ∈ K, (multilinearConv z j j n : ℂ)*phase h n‖ ≤ T) :
    (∑ h ∈ H, ‖∑ n ∈ K, ((vonMangoldt : ArithmeticFunction ℝ) n : ℂ)*phase h n‖) ≤ 31*T := by
  let F (j h : ℕ) := ∑ n ∈ K, (multilinearConv z j j n : ℂ)*phase h n
  have he (h : ℕ) :
      (∑ n ∈ K, ((vonMangoldt : ArithmeticFunction ℝ) n : ℂ)*phase h n) =
        5*F 1 h - 10*F 2 h + 10*F 3 h - 5*F 4 h + F 5 h := by
    simp only [F,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [mangoldt_five_multilinear z n (hK n hn).1 (hK n hn).2]
    push_cast
    ring
  have hrow (h : ℕ) :
      ‖∑ n ∈ K, ((vonMangoldt : ArithmeticFunction ℝ) n : ℂ)*phase h n‖ ≤
        5*‖F 1 h‖+10*‖F 2 h‖+10*‖F 3 h‖+5*‖F 4 h‖+‖F 5 h‖ := by
    rw [he]
    calc
      _ ≤ ((‖5*F 1 h‖+‖10*F 2 h‖)+‖10*F 3 h‖)+‖5*F 4 h‖+‖F 5 h‖ := by
        grw [norm_add_le, norm_sub_le, norm_add_le, norm_sub_le]
      _ = _ := by simp only [norm_mul]; norm_num
  calc
    _ ≤ _ := sum_le_sum (fun h _ => hrow h)
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum]
      linarith only [ht 1 (by decide), ht 2 (by decide), ht 3 (by decide),
        ht 4 (by decide), ht 5 (by decide)]

noncomputable def fifthRootCut (X : ℕ) : ℕ := ⌈(X:ℝ)^(1/5:ℝ)⌉₊

theorem fifthRootCut_pow (X : ℕ) : X ≤ (fifthRootCut X)^5 := by
  have h := Nat.le_ceil ((X:ℝ)^(1/5:ℝ))
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg X) _) h 5
  have he : ((X:ℝ)^(1/5:ℝ))^5 = X := by
    rw [← Real.rpow_natCast _ 5,← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  rw [he] at hp
  exact_mod_cast hp

theorem fifthRootCut_le {X : ℕ} (hX : 1 ≤ X) : (fifthRootCut X:ℝ) ≤ 2*(X:ℝ)^(1/5:ℝ) := by
  have hh := Real.one_le_rpow (show 1 ≤ (X:ℝ) by exact_mod_cast hX) (by norm_num : 0 ≤ (1/5:ℝ))
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg X) (1/5:ℝ))
  unfold fifthRootCut
  linarith only [hh,hc]

/-- A uniform block estimate for the five explicit ranks suffices, with a
    fixed loss of 31 and the original power saving unchanged. -/
theorem mangoldtBlock_of_multilinear {γ κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A)
    {N : ℕ} (h : ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X, ∀ j : ℕ,
      ((2^j:ℕ):ℝ) ≤ ((X:ℝ)+1)^(1-γ+κ) → ∀ i ∈ Icc 1 5,
      (∑ h ∈ Ico ((2:ℕ)^j) (2*2^j), ‖weightedMode (Ioc (X/2) r)
        (multilinearConv (fifthRootCut X) i i) (fun n => (n:ℝ)^γ) h‖) ≤ A*((X:ℝ)+1)^(1-κ)) :
    mangoldtBlockCancellation γ := by
  refine ⟨κ,31*A,hκ,by positivity,N,?_⟩
  intro X hX r hr j hfreq
  have hk (n : ℕ) (hn : n ∈ Ioc (X/2) r) : 1 ≤ n ∧ n ≤ (fifthRootCut X)^5 := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    exact ⟨by omega, h₂.trans ((mem_Ioc.mp hr).2.trans (fifthRootCut_pow X))⟩
  have hb := mangoldt_of_multilinear (fifthRootCut X) (Ioc (X/2) r)
    (Ico ((2:ℕ)^j) (2*2^j)) (fun h n => circlePhase ((h:ℝ)*(n:ℝ)^γ)) hk (h X hX r hr j hfreq)
  simpa only [weightedMode,mul_assoc] using hb


end RivatSargos2001
