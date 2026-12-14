import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.SkolemKroneckerHeightStoppingThreshold : ((∀ q : ℕ, 1 ≤ q → q ≤ 2 * (Nat.totient q) ^ 2) ∧
(∀ (K W : Type) [Field K] [Fintype W] (e : W → ℝ) (ν : W → K → NNReal)
    (m n : ℕ) (P α : Fin m → K) (i j : Fin m),
  i ≠ j → (∀ w, 0 < e w) → (∀ w x z, ν w (x * z) = ν w x * ν w z) →
  (∀ w x, x ≠ 0 → 0 < ν w x) →
  let pf := fun x => (Finset.univ.sum fun w => e w * Real.log (ν w x : ℝ)) = 0
  (∀ t, P t ≠ 0 ∧ α t ≠ 0 ∧ pf (P t) ∧ pf (α t)) →
  let y := fun t => P t * α t ^ n
  let h := fun x => Finset.univ.sum fun w => e w * Real.log (max 1 (ν w x : ℝ))
  let H := Finset.univ.sum fun w => e w *
    Real.log ((Finset.univ.sup fun t => ν w (y t) : NNReal) : ℝ)
  h (y i / y j) ≤ H ∧
    (n : ℝ) * h (α i / α j) - h (P i) - h (P j) ≤ h (y i / y j)) ∧
(∀ (δ L₁ L₀ : ℝ) (n : ℕ), 0 < δ → 0 ≤ L₁ → 0 ≤ L₀ →
  δ * (n : ℝ) ≤ L₁ * Real.log ((n : ℝ) + 2) + L₀ →
  let B := (1 + (L₁ + L₀ + 2 * δ) / δ) ^ 2
  (n : ℝ) ≤ B ∧ n ≤ Nat.ceil B) ∧
(∀ (δ p q M : ℝ) (n : ℕ), 0 < δ → 0 ≤ p → 0 ≤ q → 2 ≤ M →
  δ * (n : ℝ) ≤ p * (1 + Real.log M) + q * Real.log ((n : ℝ) + 2) →
  (n : ℝ) ≤ (2 * p / δ) * (1 + Real.log M) + q ^ 2 / δ ^ 2 + 2)) := by
  have hlog (n : ℕ) : Real.log ((n : ℝ)+2) ≤ Real.sqrt ((n : ℝ)+2) := by
    have hx : 0 < (n : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr := Real.sqrt_pos.mpr hx
    have h := Real.log_le_sub_one_of_pos (div_pos hr (show (0:ℝ) < 2 by norm_num))
    rw [Real.log_div hr.ne' (by norm_num), Real.log_sqrt hx.le] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have est (z : ℕ) : z ≤ z.totient ^ 2 ∨ (2 ∣ z ∧ z ≤ 2 * z.totient ^ 2) := by
      induction z using Nat.recOnPosPrimePosCoprime with
      | zero => exact Or.inl (Nat.zero_le _)
      | one => simp
      | prime_pow p k hp hk =>
        cases k with
        | zero => omega
        | succ k =>
          rw [Nat.totient_prime_pow_succ hp, mul_pow]
          have hpk : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
          have hsq : p^k ≤ (p^k)^2 := by nlinarith
          by_cases he : p = 2
          · subst p
            right
            rw [pow_succ]
            refine ⟨dvd_mul_left _ _, ?_⟩
            simpa [Nat.reduceSub, mul_comm] using Nat.mul_le_mul_left 2 hsq
          · have hp2 : 3 ≤ p := by have := hp.two_le; omega
            have hpin : p ≤ (p-1)^2 := by
              have h1 : p-1+1=p := by omega
              have h2 : 2 ≤ p-1 := by omega
              nlinarith
            left
            rw [pow_succ]
            exact Nat.mul_le_mul hsq hpin
      | coprime a b _ _ hc ha hb =>
        rw [Nat.totient_mul hc, mul_pow]
        rcases ha with ha|⟨ea,ha⟩ <;> rcases hb with hb|⟨eb,hb⟩
        · exact Or.inl (Nat.mul_le_mul ha hb)
        · refine Or.inr ⟨dvd_mul_of_dvd_right eb _, ?_⟩
          exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
        · refine Or.inr ⟨dvd_mul_of_dvd_left ea _, ?_⟩
          exact (Nat.mul_le_mul ha hb).trans_eq (by ring)
        · have hd := Nat.dvd_gcd ea eb
          rw [hc.gcd_eq_one] at hd
          omega
    intro q _
    rcases est q with h|h <;> omega
  · intro K W _ _ e ν m n P α i j _ he hm hp pf hd y h H
    let l := fun w x => Real.log (ν w x : ℝ)
    let u := fun w x => Real.log (max 1 (ν w x : ℝ))
    let M := fun w => ((Finset.univ.sup fun t => ν w (y t) : NNReal) : ℝ)
    have pos (w) (x) (hx : x ≠ 0) : 0 < (ν w x : ℝ) := hp w x hx
    have ym (t) : y t ≠ 0 := mul_ne_zero (hd t).1 (pow_ne_zero n (hd t).2.1)
    have lm (w) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) :
        l w (x * z) = l w x + l w z := by
      unfold l
      rw [hm, NNReal.coe_mul, Real.log_mul (pos w x hx).ne' (pos w z hz).ne']
    have ld (w) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) :
        l w (x / z) = l w x - l w z := by
      have e := lm w (x / z) z (div_ne_zero hx hz) hz
      rw [div_mul_cancel₀ _ hz] at e
      exact eq_sub_of_add_eq e.symm
    have lp (w) (x : K) (hx : x ≠ 0) (k : ℕ) : l w (x^k) = k * l w x := by
      induction k with
      | zero =>
        have h1 := lm w 1 1 one_ne_zero one_ne_zero
        rw [one_mul] at h1
        rw [pow_zero, Nat.cast_zero, zero_mul]
        linarith only [h1]
      | succ k ih =>
        rw [pow_succ, lm w _ _ (pow_ne_zero k hx) hx, ih, Nat.cast_succ]
        ring
    have ly w t : l w (y t) = l w (P t) + n * l w (α t) := by
      unfold y
      rw [lm w _ _ (hd t).1 (pow_ne_zero n (hd t).2.1), lp w _ (hd t).2.1]
    have um w x (hx : x ≠ 0) : u w x = max 0 (l w x) := by
      unfold u l
      rcases le_total 1 (ν w x : ℝ) with h'|h'
      · rw [max_eq_right h', max_eq_right (Real.log_nonneg h')]
      · rw [max_eq_left h', Real.log_one, max_eq_left (Real.log_nonpos (pos w x hx).le h')]
    have zp (t) : ∑ w, e w * l w (P t) = 0 := (hd t).2.2.1
    have za (t) : ∑ w, e w * l w (α t) = 0 := (hd t).2.2.2
    have zy (t) : ∑ w, e w * l w (y t) = 0 := by
      simp_rw [ly, mul_add, mul_left_comm (e _) (n : ℝ)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, zp, za, mul_zero, add_zero]
    constructor
    · have hloc (w) : u w (y i / y j) + l w (y j) ≤ Real.log (M w) := by
        have hmax (t) : l w (y t) ≤ Real.log (M w) := by
          apply Real.log_le_log (pos w _ (ym t))
          exact (show ν w (y t) ≤ Finset.univ.sup (fun t => ν w (y t)) from
            Finset.le_sup (f := fun t => ν w (y t)) (Finset.mem_univ t))
        rw [um _ _ (div_ne_zero (ym i) (ym j)), ld w _ _ (ym i) (ym j)]
        exact (le_sub_iff_add_le.mp (max_le (sub_nonneg.mpr (hmax j)) (sub_le_sub_right (hmax i) _)))
      have A := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
        mul_le_mul_of_nonneg_left (hloc w) (he w).le
      simp only [mul_add, Finset.sum_add_distrib, zy, add_zero] at A
      exact A
    · have hloc (w) :
          (n : ℝ) * u w (α i / α j) + l w (P i) ≤
            u w (y i / y j) + u w (P i) + u w (P j) := by
        rw [um _ _ (div_ne_zero (hd i).2.1 (hd j).2.1), ld w _ _ (hd i).2.1 (hd j).2.1,
          um _ _ (div_ne_zero (ym i) (ym j)), ld w _ _ (ym i) (ym j), ly, ly,
          um _ _ (hd i).1, um _ _ (hd j).1]
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]
        apply le_sub_iff_add_le.mp
        rw [max_le_iff]
        constructor
        · linarith only [le_max_right (0 : ℝ) (l w (P i)), le_max_left (0 : ℝ) (l w (P j)),
            le_max_left (0 : ℝ) (l w (P i) + n * l w (α i) - (l w (P j) + n * l w (α j)))]
        · linarith only [le_max_left (0 : ℝ) (l w (P i)), le_max_right (0 : ℝ) (l w (P j)),
            le_max_right (0 : ℝ) (l w (P i) + n * l w (α i) - (l w (P j) + n * l w (α j)))]
      have A := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
        mul_le_mul_of_nonneg_left (hloc w) (he w).le
      simp only [mul_add, Finset.sum_add_distrib, zp, add_zero] at A
      simp_rw [mul_left_comm (e _) (n : ℝ)] at A
      rw [← Finset.mul_sum] at A
      change (n : ℝ) * h (α i / α j) ≤ h (y i / y j) + h (P i) + h (P j) at A
      linarith only [A]
  · intro δ L₁ L₀ n hd hL h0 h B
    let r := Real.sqrt ((n:ℝ)+2)
    have hr : 1 ≤ r := Real.one_le_sqrt.mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hr2 : r^2 = (n:ℝ)+2 := Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1 : δ * r ≤ L₁ + L₀ + 2*δ := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hr)
      have hh : Real.log ((n:ℝ)+2) ≤ r := hlog n
      nlinarith [congrArg (fun z => δ*z) hr2, mul_le_mul_of_nonneg_left hh hL]
    have h2 : r ≤ 1 + (L₁ + L₀ + 2 * δ) / δ := by
      have h3 := (le_div_iff₀ hd).mpr ((mul_comm r δ).le.trans h1)
      linarith
    have hb : (n : ℝ) ≤ B := by
      dsimp only [B]
      exact (show (n:ℝ) ≤ r^2 by linarith).trans (pow_le_pow_left₀ (by linarith) h2 2)
    exact ⟨hb, Nat.cast_le.mp (hb.trans (Nat.le_ceil _))⟩
  · intro δ p q M n hd _ hq _ h
    let r := Real.sqrt ((n:ℝ)+2)
    have hr2 : r^2 = (n:ℝ)+2 := Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hle : δ * (n : ℝ) ≤ p * (1 + Real.log M) + q * r :=
      h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlog n) hq))
    have hp2 := mul_le_mul_of_nonneg_left hle hd.le
    have he : δ^2*r^2 = δ^2*((n:ℝ)+2) := by rw [hr2]
    field_simp
    nlinarith only [hp2, he, sq_nonneg (δ * r - q)]
