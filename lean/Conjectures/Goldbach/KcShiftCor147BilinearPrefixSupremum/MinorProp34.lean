import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.Prop34X
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.SDSumX

/-!
# Generalized-δ Minor-Arc Bound (`Prop34XdStmt`)

Adapts `KcShift148.Minor.prop34X_of_blocks` from `δ = 1 / 20` to arbitrary
`0 < δ ≤ 39 / 100`, splitting the four pieces into clean default-200k-heartbeat lemmas.
-/

noncomputable section

open scoped BigOperators
open Finset Complex Filter

namespace KcShiftCor147

open KcShiftTII KcShiftTII.C2Red KcShift148 KcShift148.Minor

private lemma piece2_bound_d
    {x ζ ι A₀ B₀ C E Cs : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α β : ℕ → ℂ}
    (hL2 : 2 ≤ Real.log x) (hι1 : ι < 1) (hCs : 0 < Cs)
    (hB_exp : ι + 1 + (4 * C + 3 * A₀ + 8) + E ≤ B₀)
    (hFam1 : B₀ * Real.log (Real.log x) ≤ lam 1)
    (hJle : (Jpar x ι : ℝ) ≤ Real.log x ^ ι)
    (h93 : ‖SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β)
    (hsabs : SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β ≤
      Cs * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A₀ + 8)) :
    ‖SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      (450 * (k : ℝ) * Cs) * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (-E) := by
  set L := Real.log x
  set V := VmassX x N k lam
  set J := Jpar x ι
  have hL1 : 1 < L := by linarith only [hL2]
  have hLpos : 0 < L := by linarith only [hL2]
  have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
      calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
        _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
        _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
      mul_le_mul hJle (by linarith) (by positivity) (by positivity)
    have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]; ring
    linarith
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-B₀) := exp_neg_le_rpow_shift hLpos hFam1
  have hLpow : L ^ (ι + 1) * L ^ (-B₀) * L ^ (4 * C + 3 * A₀ + 8) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hSabs0 : 0 ≤ SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β := by
    unfold SabsPrimX
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-B₀)) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc _ ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
            SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β := h93
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-B₀))) *
          (Cs * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 * A₀ + 8)) :=
        mul_le_mul hpref hsabs hSabs0 (by positivity)
    _ = (450 * (k : ℝ) * Cs) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-B₀) * L ^ (4 * C + 3 * A₀ + 8)) := by ring
    _ ≤ (450 * (k : ℝ) * Cs) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)

private lemma piece3_bound_d
    {x ζ ι A₀ E Cbad : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α β : ℕ → ℂ}
    (hLpos : 0 < Real.log x) (hCbad : 0 < Cbad)
    (hDy_card : ((DyadicR x ι lam Y).card : ℝ) ≤ Real.log x)
    (hbad_per : ∀ r ∈ DyadicR x ι lam Y,
      ‖pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
        pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))) :
    ‖∑ r ∈ DyadicR x ι lam Y, ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
      Cbad * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set L := Real.log x
  set V := VmassX x N k lam
  set Dy := DyadicR x ι lam Y
  have hper : ∀ r ∈ Dy,
      ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
        Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
    intro r hr
    have hbd := hbad_per r hr
    have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
    calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
            ‖pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
            (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_left hbd hscal
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
          field_simp [hDpos.ne']
  have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
    have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
    rw [e, ← Real.rpow_add hLpos]; congr 1; ring
  calc _ ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
        Finset.sum_le_sum hper
    _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
        mul_le_mul_of_nonneg_right hDy_card (by positivity)
    _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
    _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]

private lemma piece4_per_scale_d
    {x θ₂ ζ ι ϱ A₀ B₀ C E ζβ Mtr : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y D : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α β : ℕ → ℂ}
    (hL1 : 1 < Real.log x) (hB0_pos : 0 < B₀) (hζ1 : ζ < 1) (hζpos : 0 < ζ)
    (hζβ : ζβ = 0 ∨ ζβ = ζ) (hϱ0 : 0 < ϱ) (hN : N ≠ 0) (hk : 1 ≤ k)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂)
    (hJ1 : 1 ≤ Jpar x ι) (hR1 : 1 ≤ Rpar x ϱ)
    (hDhi : D ≤ (4 * Y) ^ (2 * Jpar x ι)) (hJle : (Jpar x ι : ℝ) ≤ Real.log x ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * Real.log x ^ θ₂)
    (h2R_θι : Real.log x ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ))
    (h2R_ϱ : Real.log x ^ ϱ ≤ 2 * (Rpar x ϱ : ℝ))
    (h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hψ : IsCutoff ψ) (hFam : Family x k lam B₀ θ₂) (hCo : CoeffsX x N C ζ ζβ a b c₂ d₂ α β)
    (hMtr0 : 0 ≤ Mtr)
    (hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * Real.log x ^ (-ζ))
    (hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * Real.log x ^ (-ζβ))
    (hTR_bd : ‖TRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ /
        (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
      Mtr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar C E ζ ζβ)) :
    ‖((VmassX x N k lam ^ 2 / (D : ℝ) : ℝ) : ℂ) *
      pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
    (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))) *
      VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) *
      (kappaJX x N k lam (Jpar x ι) * ((CsetDX x N k lam (Jpar x ι) D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) := by
  set L := Real.log x
  set V := VmassX x N k lam
  set J := Jpar x ι
  set R := Rpar x ϱ
  have hLpos : 0 < L := by linarith
  have hκ0 : 0 ≤ kappaJX x N k lam J := by
    unfold kappaJX; exact div_nonneg (by positivity) (pow_nonneg (VmassX_nonneg x N k lam) _)
  have hα := hCo.1
  have hβ := hCo.2.1
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) β
  have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
    intro u
    simp only [f, fD]
    split_ifs
    · rw [norm_mul, norm_star]
      calc ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
        _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    · rw [norm_zero]; positivity
  have huniq : ∀ g, ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
    fun g u hu hf u' hu' hpos =>
      stateX_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
  have hpair := pairAX_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
    (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
    f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
  have hcop : ∀ g, ∀ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      Nat.Coprime u.1.1 N.natAbs :=
    fun g u hu hf => coprime_first_of_fDX_ne_zero hFam hB0_pos hL1 hCo hu hf
  have hnf := normSq_fDX_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
    (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
    (α := fun m => star (α m)) (β := β) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
  set sD : ℝ := kappaJX x N k lam J * ((CsetDX x N k lam J D Y M₁ b).card : ℝ) /
    ((D : ℝ) * (Y : ℝ)) with hsDdef
  have hsD0 : 0 ≤ sD := by positivity
  have hnorm_le : kappaJX x N k lam J *
        ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
      9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
    have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
      congr 1; push_cast; ring
    have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
    have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          ‖f u‖ ^ 2 ≤
        L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
          ((CsetDX x N k lam J D Y M₁ b).card : ℝ) := by
      refine hnf.trans ?_
      rw [hLC4]
      have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
      have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
    calc kappaJX x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
        ≤ kappaJX x N k lam J *
            (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetDX x N k lam J D Y M₁ b).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hnf2 hκ0
      _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
            (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
          rw [hsDdef]; field_simp [hDYpos.ne']; ring
      _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
          rw [hLcomb]
  have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
    have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hpair' : ‖pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
      (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
          (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
          ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
    refine hpair.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact Real.rpow_le_rpow
      (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      hnorm_le h1θ0
  exact piece4_scale_le (V := V) (κ := kappaJX x N k lam J) (sD := sD) (Mtr := Mtr)
    hL1 hζpos hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 hMtr0
    hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd

private lemma norm_four_split {q0 s1 : ℂ} {Dy : Finset ℕ} {c t a : ℕ → ℂ} {B1 B2 B3 B4 : ℝ}
    (h1 : ‖q0 - s1‖ ≤ B1)
    (h2 : ‖s1 - ∑ r ∈ Dy, c r * t r‖ ≤ B2)
    (h3 : ‖∑ r ∈ Dy, c r * (t r - a r)‖ ≤ B3)
    (h4 : ‖∑ r ∈ Dy, c r * a r‖ ≤ B4) :
    ‖q0‖ ≤ B1 + B2 + B3 + B4 := by
  have hsplit : (∑ r ∈ Dy, c r * (t r - a r)) + (∑ r ∈ Dy, c r * a r) =
      ∑ r ∈ Dy, c r * t r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdec : q0 = (q0 - s1) + (s1 - ∑ r ∈ Dy, c r * t r) +
      (∑ r ∈ Dy, c r * (t r - a r)) + (∑ r ∈ Dy, c r * a r) := by
    linear_combination -hsplit
  rw [hdec]
  have t1 := norm_add_le (q0 - s1) (s1 - ∑ r ∈ Dy, c r * t r)
  have t2 := norm_add_le ((q0 - s1) + (s1 - ∑ r ∈ Dy, c r * t r))
    (∑ r ∈ Dy, c r * (t r - a r))
  have t3 := norm_add_le
    ((q0 - s1) + (s1 - ∑ r ∈ Dy, c r * t r) + (∑ r ∈ Dy, c r * (t r - a r)))
    (∑ r ∈ Dy, c r * a r)
  linarith only [t1, t2, t3, h1, h2, h3, h4]

private lemma card_beta_bound_d
    {x δ ζ ζβ C : ℝ} {N : ℤ} {a b c₂ d₂ M₂ : ℕ} {α β : ℕ → ℂ}
    (hxpos : 0 < x) (hL1 : 1 ≤ Real.log x) (hζpos : 0 < ζ)
    (hζβ : ζβ = 0 ∨ ζβ = ζ) (hM₂lod : x ^ δ ≤ (M₂ : ℝ))
    (hMc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂) (h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x)
    (hCo : CoeffsX x N C ζ ζβ a b c₂ d₂ α β) :
    ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * Real.log x ^ (-ζβ) := by
  set L := Real.log x
  have hβsupp := hCo.2.2.2
  rcases hζβ with h0 | h0
  · rw [h0, neg_zero, Real.rpow_zero, mul_one]
    have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
        ((Finset.Ioc c₂ d₂).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast (show d₂ - c₂ ≤ M₂ by omega)
    linarith
  · rw [h0]
    have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
        (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
      intro n hn
      obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      by_contra hnr
      apply hne
      apply hβsupp n
      rintro ⟨_, _, _, h1 | h2⟩
      · rw [h0] at h1; linarith
      · exact hnr h2
    have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
        ((((Finset.Ioc c₂ d₂).filter
          (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (rough_card_le_three hxpos hL1 hζpos hM₂lod hMc hd h26)

private lemma piece4_sum_bound_d
    {x θ₂ ζ ι ϱ δ A₀ B₀ C E ζβ Cctr Ctr Csd E₀ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α β : ℕ → ℂ}
    (hL1 : 1 < Real.log x) (hB0_pos : 0 < B₀) (hζ1 : ζ < 1) (hζpos : 0 < ζ)
    (hζβ : ζβ = 0 ∨ ζβ = ζ) (hϱ0 : 0 < ϱ) (hN : N ≠ 0) (hk : 1 ≤ k)
    (hY1 : 1 ≤ Y) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂)
    (hJ1 : 1 ≤ Jpar x ι) (hR1 : 1 ≤ Rpar x ϱ)
    (hJle : (Jpar x ι : ℝ) ≤ Real.log x ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * Real.log x ^ θ₂)
    (h2R_θι : Real.log x ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ))
    (h2R_ϱ : Real.log x ^ ϱ ≤ 2 * (Rpar x ϱ : ℝ))
    (h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hψ : IsCutoff ψ) (hFam : Family x k lam B₀ θ₂) (hCo : CoeffsX x N C ζ ζβ a b c₂ d₂ α β)
    (hCctr : 0 < Cctr) (hCtr : 0 < Ctr) (hF_le_E0 : Fpar C E ζ ζβ ≤ E₀)
    (hDy_MR : ∀ r ∈ DyadicR x ι lam Y, MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y (2 ^ r))
    (hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * Real.log x ^ (-ζ))
    (hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * Real.log x ^ (-ζβ))
    (hctr_per : ∀ r ∈ DyadicR x ι lam Y,
      ∀ s t₀ rv : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ rv → rv < 1 →
        ‖MRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) (2 ^ r) Y M₁ M₂
            (KcShiftTII.Wpar (Rpar x ϱ) (2 ^ r) Y) s t₀ rv‖ ≤
          Cctr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀))
    (htr_per : ∀ r ∈ DyadicR x ι lam Y, ∀ Mbound : ℝ, 0 ≤ Mbound →
      (∀ s t₀ rv : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ rv → rv < 1 →
        ‖MRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) (2 ^ r) Y M₁ M₂
            (KcShiftTII.Wpar (Rpar x ϱ) (2 ^ r) Y) s t₀ rv‖ ≤ Mbound) →
      ‖TRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) (2 ^ r) Y M₁ M₂ /
          ((((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        15 * Mbound + Ctr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar C E ζ ζβ))
    (hsd_bd : ∑ r ∈ DyadicR x ι lam Y,
        (kappaJX x N k lam (Jpar x ι) * ((CsetDX x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ Csd) :
    ‖∑ r ∈ DyadicR x ι lam Y, ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      ((9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * ((15 * Cctr + Ctr) + 1) * Real.exp (2 / ϱ))) *
        Csd) * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set L := Real.log x
  set V := VmassX x N k lam
  set J := Jpar x ι
  set R := Rpar x ϱ
  set Dy := DyadicR x ι lam Y
  set F := Fpar C E ζ ζβ
  set Mtr : ℝ := 15 * Cctr + Ctr with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))
  have hper : ∀ r ∈ Dy,
      ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
        (kappaJX x N k lam J * ((CsetDX x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
    intro r hr
    have hMR := hDy_MR r hr
    have hMsup_bd : ∀ s t₀ rv : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ rv → rv < 1 →
        ‖MRX x N k lam η ψ A₀ h J R (2 ^ r) Y M₁ M₂ (KcShiftTII.Wpar R (2 ^ r) Y) s t₀ rv‖ ≤
          Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
      intro s t₀ rv hs1 hs16 ht1 ht2 hrv0 hrv1
      refine (hctr_per r hr s t₀ rv hs1 hs16 ht1 ht2 hrv0 hrv1).trans
        (mul_le_mul_of_nonneg_left ?_ hCctr.le)
      apply Real.rpow_le_rpow_of_exponent_le hL1.le
      have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
      linarith
    have hTR_bd := htr_per r hr (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
    have hTR_bd' : ‖TRX x N k lam η ψ A₀ h J R (2 ^ r) Y M₁ M₂ /
          ((((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
      refine hTR_bd.trans_eq ?_; rw [hMtrdef]; ring
    exact piece4_per_scale_d hL1 hB0_pos hζ1 hζpos hζβ hϱ0 hN hk
      Nat.one_le_two_pow hY1 hM₁1 hM₂1 hJ1 hR1 hMR.2.2.2.2.2.2.2.2.2 hJle hlog4Y h2R_θι h2R_ϱ
      h2θζ hψ hFam hCo (by positivity) hIm_bd hIn_bd hTR_bd'
  calc _ ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
          (kappaJX x N k lam J * ((CsetDX x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
            (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
        Finset.sum_le_sum hper
    _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
          ∑ r ∈ Dy, (kappaJX x N k lam J * ((CsetDX x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
            (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
        mul_le_mul_of_nonneg_left hsd_bd (by positivity)
    _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring

private lemma prop34Xd_at_x
    {θ₂ ζ ι ϱ δ C E ζβ Cexc Cs Csd Cbad Ctr Cctr x : ℝ} {k : ℕ}
    {η ψ : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδ39 : δ ≤ 39 / 100) (hθ0 : 0 < θ₂) (hζ1 : ζ < 1) (hζpos : 0 < ζ)
    (hι : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂) (hϱ0 : 0 < ϱ)
    (hC : 0 < C) (hE : 0 < E) (hζβ : ζβ = 0 ∨ ζβ = ζ) (hk : 1 ≤ k) (hCs : 0 < Cs) (hCbad : 0 < Cbad)
    (hCctr : 0 < Cctr) (hCtr : 0 < Ctr)
    (hA0_pos : 0 < A0par C E ζ ζβ ι ϱ k)
    (hA0_le : tpar C E ζ ζβ ι ϱ k + 1 ≤ A0par C E ζ ζβ ι ϱ k)
    (hB0_pos : 0 < B0parX C E ζ ζβ ι ϱ k)
    (hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0parX C E ζ ζβ ι ϱ k)
    (hB2 : 10 * (c0parX k (A0par C E ζ ζβ ι ϱ k) + tpar C E ζ ζβ ι ϱ k + 2) ≤
      B0parX C E ζ ζβ ι ϱ k)
    (hF_le_E0 : Fpar C E ζ ζβ ≤ (Fpar C E ζ ζβ + tpar C E ζ ζβ ι ϱ k) / 2)
    (hψ : IsCutoff ψ)
    (hx3 : 3 ≤ x) (hL2 : 2 ≤ Real.log x)
    (h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x)
    (h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hkL2 : 2 ≤ (k : ℝ) * Real.log x ^ θ₂)
    (h13k : 13 * (k : ℝ) * Real.log x ^ (θ₂ + ι) ≤ Real.log x)
    (hexc_x : ∀ (N : ℤ), N ≠ 0 → ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
      ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
        ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajYX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
          SminPrimRoughX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
        Cexc * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E))
    (h93_x : ∀ (N : ℤ), N ≠ 0 → ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
      ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
        ‖SminPrimRoughX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
            ∑ r ∈ DyadicR x ι lam Y,
              ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
                pairTDX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
          30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
            Real.exp (-(lam 1)) *
            SabsPrimX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β)
    (hsabs_x : ∀ (N : ℤ), N ≠ 0 → ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
      ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
        SabsPrimX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β ≤
          Cs * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            Real.log x ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8))
    (hsd_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x → ∀ (lam : ℕ → ℝ),
      Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
      ∀ Y M₁ b : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
        ∑ r ∈ DyadicR x ι lam Y,
          (kappaJX x N k lam (Jpar x ι) *
            ((CsetDX x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
            (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ Csd)
    (hbad_x : ∀ (N : ℤ), N ≠ 0 → ∀ (lam : ℕ → ℝ),
      Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
      ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ,
        MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y D →
        M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
        ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
        ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
          ‖(∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam (Jpar x ι) : ℂ) *
              ∑ u ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
                ∑ u' ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
                  star (fD x ζ a b c₂ d₂ α β u) *
                    KTX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Jpar x ι) D Y u u' *
                    fD x ζ a b c₂ d₂ α β u') -
           (∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam (Jpar x ι) : ℂ) *
              ∑ u ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
                ∑ u' ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
                  star (fD x ζ a b c₂ d₂ α β u) *
                    KAX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Jpar x ι) D Y g u u' *
                    fD x ζ a b c₂ d₂ α β u')‖ ≤
            Cbad * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1)))
    (htr_x : ∀ (N : ℤ), N ≠ 0 → ∀ (A₀ : ℝ) (lam : ℕ → ℝ), 0 < A₀ →
      Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
      ∀ M₁ M₂ Y D : ℕ, MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y D →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
      ∀ Mbound : ℝ, 0 ≤ Mbound →
      (∀ s t₀ r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ r → r < 1 →
        ‖MRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
          (KcShiftTII.Wpar (Rpar x ϱ) D Y) s t₀ r‖ ≤ Mbound) →
      ‖TRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ /
          (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        15 * Mbound + Ctr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar C E ζ ζβ))
    (hctr_x : ∀ (N : ℤ), N ≠ 0 → ∀ (A₀ : ℝ) (lam : ℕ → ℝ), 0 < A₀ →
      tpar C E ζ ζβ ι ϱ k + 1 ≤ A₀ →
      Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + tpar C E ζ ζβ ι ϱ k + 2)) θ₂ →
      ∀ M₁ M₂ Y D : ℕ, MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y D →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
      ∀ s t₀ r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ r → r < 1 →
        ‖MRX x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
          (KcShiftTII.Wpar (Rpar x ϱ) D Y) s t₀ r‖ ≤
          Cctr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) *
            ((Fpar C E ζ ζβ + tpar C E ζ ζβ ι ϱ k) / 2))) :
    ∀ (N : ℤ), N ≠ 0 → ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
      ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
        ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
            QmajYX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
          (Cexc + 450 * (k : ℝ) * Cs + Cbad +
            (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * ((15 * Cctr + Ctr) + 1) *
              Real.exp (2 / ϱ))) * Csd) *
          VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  intro N hN lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 hAY
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hNX, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, _⟩ := id hCo
  set A₀ := A0par C E ζ ζβ ι ϱ k
  set B₀ := B0parX C E ζ ζβ ι ϱ k
  set t := tpar C E ζ ζβ ι ϱ k
  set L := Real.log x
  set V := VmassX x N k lam
  set J := Jpar x ι
  set R := Rpar x ϱ
  set Dy := DyadicR x ι lam Y
  have hxpos : 0 < x := by linarith only [hx3]
  have hx1 : 1 ≤ x := by linarith only [hx3]
  have hL1 : 1 < L := by linarith only [hL2]
  have hLpos : 0 < L := by linarith only [hL2]
  have hxd : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hx39 : 1 ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM₂lod : x ^ δ ≤ (M₂ : ℝ) := (Real.rpow_le_rpow_of_exponent_le hx1 hδ39).trans hM₂lo
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxd.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hx39.trans hM₂lo)
  have hNx : (N.natAbs : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    linarith only [hNX, hX1, this]
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_boundsX hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRangesXd δ x N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hNX, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  have hP1 := hexc_x N hN lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  have hB_exp : ι + 1 + (4 * C + 3 * A₀ + 8) + E ≤ B₀ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 2 * (k : ℝ) * ι ≥ 2 * ι := by nlinarith only [hk1r, hι]
    linarith only [hB1, this, hι, hC, hE, hA0_pos]
  have hP2 := piece2_bound_d hL2 (by linarith only [hθ0, hθιϱ, hϱ1]) hCs hB_exp hFam.1 hJle
    (h93_x N hN lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY)
    (hsabs_x N hN lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY)
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 := piece3_bound_d hLpos hCbad hDy_card fun r hr =>
    hbad_x N hN lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr)
      hMa hb hMc hd (fun m => star (α m)) β hαstar hβ h hh
  have hB_ctr : 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) ≤ B₀ := hB2
  have hFam_ctr : Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB_ctr (Real.log_nonneg hL1.le)) hFam.1,
      hFam.2.1, hFam.2.2⟩
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le hζpos hM₁lo hMa hb h26
  have hIn_bd := card_beta_bound_d hxpos hL1.le hζpos hζβ hM₂lod hMc hd h26 hCo
  have hP4 := piece4_sum_bound_d hL1 hB0_pos hζ1 hζpos hζβ hϱ0 hN hk
    hY1 hM₁1 hM₂1 hJ1 hR1 hJle hlog4Y h2R_θι h2R_ϱ h2θζ hψ hFam hCo hCctr hCtr hF_le_E0
    hDy_MR hIm_bd hIn_bd
    (fun r hr s t₀ rv hs1 hs16 ht1 ht2 hrv0 hrv1 =>
      hctr_x N hN A₀ lam hA0_pos hA0_le hFam_ctr M₁ M₂ Y (2 ^ r) (hDy_MR r hr)
        h hh s t₀ rv hs1 hs16 ht1 ht2 hrv0 hrv1)
    (fun r hr Mbound hMb0 hMsup =>
      htr_x N hN A₀ lam hA0_pos hFam M₁ M₂ Y (2 ^ r) (hDy_MR r hr) h hh Mbound hMb0 hMsup)
    (hsd_x N hN hNx lam hFam Y M₁ b hY1 hAY hM₁1 hb)
  have hcomb := norm_four_split hP1 hP2 hP3 hP4
  refine hcomb.trans_eq ?_
  ring

theorem prop34Xd_of_blocks
    (hexc : ExciseXdStmt)
    (h93 : Lem93AbsXdStmt)
    (hsabs : SabsPrimXdStmt)
    (hsd : SDSumXStmt)
    (hbad : MinBadXdStmt)
    (htr : MinTransferXdStmt)
    (hctr : MinContrXdStmt) :
    Prop34XdStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _hζ56, hι, hθιϱ, hϱ1, hC, hE, hζβ, hF0, hk, _hιk⟩ := hP'
  obtain ⟨_, hFt, hA0_gt1, _, _, hιk_t, hB1, hB2, _, hB1000⟩ := paramHypX_facts hP
  have hMP : MinorParamHyp θ₂ ζ ι ϱ := ⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1⟩
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA0def
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := tpar C E ζ ζβ ι ϱ k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hA0_pos : 0 < A₀ := by linarith only [hA0_gt1]
  have hA0_le : t + 1 ≤ A₀ := by rw [hA0def, htdef]; unfold A0par; exact le_rfl
  have hE0_pos : 0 < E₀ := by linarith only [hF0, hFt, hE0def]
  have hE0_lt : E₀ < t := by linarith only [hFt, hE0def]
  have hF_le_E0 : F ≤ E₀ := by linarith only [hFt, hE0def]
  have hB2ge : 2 ≤ B₀ := by linarith only [hB1000]
  have hB0_pos : 0 < B₀ := by linarith only [hB1000]
  have hϱ0 : 0 < ϱ := by linarith only [hθ0, hι, hθιϱ]
  have hζpos : 0 < ζ := by linarith only [hθ0, hθζ]
  have hθι1 : θ₂ + ι < 1 := by linarith only [hθ0, hθιϱ, hϱ1]
  obtain ⟨Cexc, hCexc, x_exc, _hx_exc3, hexc_app⟩ := hexc θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  obtain ⟨x_93, _hx_933, h93_app⟩ := h93 θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  obtain ⟨Cs, hCs, x_sabs, _hx_sabs3, hsabs_app⟩ := hsabs θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  obtain ⟨Csd, hCsd, x_sd, _hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2ge hk
  obtain ⟨Cbad, hCbad, x_bad, _hx_bad3, hbad_app⟩ := hbad θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  obtain ⟨Ctr, hCtr, x_tr, _hx_tr3, htr_app⟩ :=
    htr θ₂ ζ ι ϱ δ B₀ F k hδ0 hδ39 hMP hB2ge hk hF0 η ψ hη hψ
  obtain ⟨Cctr, hCctr, x_ctr, _hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ δ t E₀ k hδ0 hδ39 hMP hE0_pos hE0_lt hιk_t hk η ψ hη hψ
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) := by
    refine ((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (ev_rpow' 3 θ₂ ζ hθζ)).and
      (ev_rpow' (26 / δ) ζ 1 hζ1)).and
      ((tendsto_rpow_atTop hθ0).eventually_ge_atTop 2)).and
      (ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1)
      |>.mono fun L h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set Ctot : ℝ := Cexc + 450 * (k : ℝ) * Cs + Cbad +
    (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * ((15 * Cctr + Ctr) + 1) * Real.exp (2 / ϱ))) * Csd
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc (max x_93 x_sabs)) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀)))
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx => ?_⟩
  have hxx_exc : x_exc ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
      (le_max_left _ _)) hx
  have hxx_sabs : x_sabs ≤ x :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith only [hx3]
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, h3θζ, h26d, h2θ, h13k⟩ := hL₀ _ hLge
  have hLpos : 0 < Real.log x := by linarith only [hL2]
  rw [Real.rpow_one] at h26d h13k
  have h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x := by
    have hm := mul_le_mul_of_nonneg_left h26d hδ0.le
    have hlhs : δ * ((26 / δ) * Real.log x ^ ζ) = 26 * Real.log x ^ ζ := by field_simp [hδ0.ne']
    linarith only [hm, hlhs]
  have h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ := by
    have h0 : 0 < Real.log x ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith only [h3θζ, h0]
  have hkL2 : 2 ≤ (k : ℝ) * Real.log x ^ θ₂ := by nlinarith only [hk1r, h2θ]
  exact prop34Xd_at_x hδ0 hδ39 hθ0 hζ1 hζpos hι hθιϱ hϱ1 hϱ0 hC hE hζβ hk hCs hCbad hCctr hCtr
    hA0_pos hA0_le hB0_pos hB1 hB2 hF_le_E0 hψ hx3 hL2 h26 h2θζ hkL2 h13k
    (hexc_app x hxx_exc) (h93_app x hxx_93) (hsabs_app x hxx_sabs) (hsd_app x hxx_sd)
    (hbad_app x hxx_bad) (htr_app x hxx_tr) (hctr_app x hxx_ctr)

end KcShiftCor147
