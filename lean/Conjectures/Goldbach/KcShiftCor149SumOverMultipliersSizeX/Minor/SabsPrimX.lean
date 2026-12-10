import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.L14
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-!
# Uniform-in-N absolute primitive minor-arc sum `SabsPrimX`

Proves `KcShift148.Minor.sabsPrimX : KcShift148.Minor.SabsPrimXStmt` with both `C'` and `x₀`
completely independent of the shift `N`.

Key uniformity improvement over fixed-shift `SabsPrim`:
`Hmin` vanishes unless `N ∣ (b' * P - a' * Q)` and `|b' * P - a' * Q| ≤ 5 * |N| * Y`, i.e.,
`b' * P - a' * Q = N * j` with `|j| ≤ 5 * Y`. Since `a', b' ∈ AYX` are coprime to `|N|` and
satisfy `Y ≤ a', b'`, fixing `P` determines `j (mod a')` uniquely, allowing at most `11`
values of `j` (hence at most `11` values of `Q`), and symmetrically at most `11` values of `P`
for fixed `Q`. This replaces the fixed-shift factor `10 * |N| + 1` by the pure constant `11`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148.Minor

open KcShiftTII KcShiftTII.HA

namespace SabsPX

/-- Kernel bound for `Hmin` retaining the divisibility condition `N ∣ t`. -/
theorem hmin_norm_le (x : ℝ) (N : ℤ) (hN : N ≠ 0) (ψ : ℝ → ℝ) (hψ : IsCutoff ψ) (A₀ : ℝ)
    (hA₀ : 0 < A₀) (hL : 1 ≤ Real.log x) (Y : ℕ) (hY : 1 ≤ Y) (t : ℤ) (a b : ℕ) :
    ‖Hmin x N ψ A₀ Y t a b‖ ≤
      (if t = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
        (if N ∣ t ∧ |t| ≤ 5 * |N| * (Y : ℤ) then 16 * Real.log x ^ (3 * A₀) / (Y : ℝ) else 0) := by
  obtain ⟨_, _, hψ0, _, hψ01⟩ := hψ
  set L := Real.log x with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hP1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hV0 : 0 ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) := by positivity
  have hrhs0 : 0 ≤ (if t = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
      (if N ∣ t ∧ |t| ≤ 5 * |N| * (Y : ℤ) then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) := by
    have h1 : 0 ≤ (if t = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h2 : 0 ≤ (if N ∣ t ∧ |t| ≤ 5 * |N| * (Y : ℤ) then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) := by
      split_ifs <;> [exact hV0; exact le_rfl]
    linarith
  unfold Hmin
  by_cases hdiv : N ∣ t
  · simp only [hdiv, ↓reduceIte, true_and]
    obtain ⟨j, rfl⟩ := hdiv
    have hdivj : N * j / N = j := Int.mul_ediv_cancel_left j hN
    rw [hdivj]
    by_cases hw : |N * j| ≤ 5 * |N| * (Y : ℤ)
    · simp only [hw, ↓reduceIte]
      have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
      obtain ⟨hMmeas, hMsub, hMvol⟩ :=
        KcThm26.BadB.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ
      have hQ0 : (0 : ℝ) ≤ (⌊L ^ A₀⌋₊ : ℝ) := Nat.cast_nonneg _
      have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by linarith)
      have hVle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) ≤
          16 * L ^ (3 * A₀) / (Y : ℝ) := by
        have h3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
          rw [show 3 * A₀ = A₀ + A₀ + A₀ by ring, Real.rpow_add (by linarith),
            Real.rpow_add (by linarith)]
        have e : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ))) =
            (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (4 * L ^ A₀) / (Y : ℝ) := by ring
        rw [e, h3]
        apply div_le_div_of_nonneg_right _ hYpos.le
        have h4 : 3 * (⌊L ^ A₀⌋₊ : ℝ) + 1 ≤ 4 * L ^ A₀ := by linarith
        have h5 : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
          mul_le_mul hQ h4 (by positivity) (by linarith)
        have h6 : 0 ≤ L ^ A₀ := by linarith
        nlinarith
      have hMvol' : MeasureTheory.volume _ ≤ ENNReal.ofReal (16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        hMvol.trans (ENNReal.ofReal_le_ofReal hVle)
      have hc := hψ01 (((N * j : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)))
      have key := KcThm26.BadB.L3_split_bound hMmeas hMsub hV0 hMvol' _ hc.1 hc.2
        (j - (b : ℤ) + (a : ℤ))
      refine le_trans key ?_
      have hite : (if j - (b : ℤ) + (a : ℤ) = 0 then (1 : ℝ) else 0) ≤
          (if N * j = N * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) := by
        by_cases h1 : j - (b : ℤ) + (a : ℤ) = 0
        · have : N * j = N * ((b : ℤ) - (a : ℤ)) := by
            rw [show j = (b : ℤ) - (a : ℤ) by linarith]
          simp [h1, this]
        · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    · simp only [hw, ↓reduceIte]
      have hψz : ψ (((N * j : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) = 0 := by
        apply hψ0
        have e : ((N * j : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) = (j : ℝ) / (Y : ℝ) := by
          have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
          push_cast; field_simp
        rw [e, abs_div, abs_of_pos hYpos, le_div_iff₀ hYpos]
        have hw' : 5 * |N| * (Y : ℤ) < |N * j| := lt_of_not_ge hw
        rw [abs_mul] at hw'
        have hNa : 0 < |N| := abs_pos.mpr hN
        have hjY : 5 * (Y : ℤ) < |j| := by
          by_contra hc
          push Not at hc
          have := mul_le_mul_of_nonneg_left hc hNa.le
          linarith
        have : ((5 * (Y : ℤ) : ℤ) : ℝ) < ((|j| : ℤ) : ℝ) := by exact_mod_cast hjY
        push_cast at this
        linarith
      rw [hψz]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero, add_zero]
      split_ifs <;> norm_num
  · simp only [hdiv, false_and, ↓reduceIte, norm_zero, add_zero]; split_ifs <;> norm_num

/-- Uniform-in-N window count: for `N ≠ 0`, `1 ≤ Y ≤ a`, and `Nat.Coprime a |N|`, at most `11`
integers `Q ∈ s` satisfy `N ∣ c - a * Q` and `|c - a * Q| ≤ 5 * |N| * Y`. -/
theorem card_window_div_le (N : ℤ) (hN : N ≠ 0) (a Y : ℕ) (hY : 1 ≤ Y) (ha : Y ≤ a)
    (hcop : Nat.Coprime a N.natAbs) (c : ℤ) (s : Finset ℕ) :
    ((s.filter (fun Q : ℕ =>
      N ∣ c - (a : ℤ) * (Q : ℤ) ∧ |c - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ))).card : ℝ) ≤ 11 := by
  classical
  set F := s.filter (fun Q : ℕ =>
    N ∣ c - (a : ℤ) * (Q : ℤ) ∧ |c - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ)) with hF
  have hcard_nat : F.card ≤ 11 := by
    rcases F.eq_empty_or_nonempty with hE | hne
    · rw [hE, card_empty]; omega
    set jOf : ℕ → ℤ := fun Q => (c - (a : ℤ) * (Q : ℤ)) / N
    set Jset := F.image jOf
    have hJne : Jset.Nonempty := hne.image jOf
    have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (show 0 < a by omega)
    have hY_pos : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast (show 0 < Y by omega)
    have hYa : (Y : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hcopZ : IsCoprime (a : ℤ) N := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]; simpa using hcop
    have hmul_j : ∀ Q ∈ F, N * jOf Q = c - (a : ℤ) * (Q : ℤ) := fun Q hQ =>
      Int.mul_ediv_cancel' (mem_filter.mp hQ).2.1
    have hj_abs : ∀ Q ∈ F, |jOf Q| ≤ 5 * (Y : ℤ) := by
      intro Q hQ
      have hle := (mem_filter.mp hQ).2.2
      rw [← hmul_j Q hQ, abs_mul] at hle
      have hNpos : 0 < |N| := abs_pos.mpr hN
      nlinarith
    have hj_inj : Set.InjOn jOf (F : Set ℕ) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      have h1 := hmul_j Q₁ (mem_coe.mp hQ₁)
      have h2 := hmul_j Q₂ (mem_coe.mp hQ₂)
      rw [heq] at h1
      have h3 : (a : ℤ) * (Q₁ : ℤ) = (a : ℤ) * (Q₂ : ℤ) := by linarith
      have h4 : (Q₁ : ℤ) = (Q₂ : ℤ) := mul_left_cancel₀ ha_pos.ne' h3
      exact_mod_cast h4
    have hFJ : F.card = Jset.card := (Finset.card_image_of_injOn hj_inj).symm
    set j₀ := Jset.min' hJne
    obtain ⟨Q₀, hQ₀F, hj₀_eq⟩ := mem_image.mp (Jset.min'_mem hJne)
    have hj₀_abs : |j₀| ≤ 5 * (Y : ℤ) := by dsimp only [j₀]; rw [← hj₀_eq]; exact hj_abs Q₀ hQ₀F
    have hstep : ∀ j ∈ Jset, (a : ℤ) ∣ j - j₀ ∧ 0 ≤ j - j₀ ∧ j - j₀ ≤ 10 * (Y : ℤ) := by
      intro j hj
      obtain ⟨Q, hQF, rfl⟩ := mem_image.mp hj
      have hj_ge : j₀ ≤ jOf Q := Jset.min'_le _ hj
      have hj_a := hj_abs Q hQF
      have hsub_eq : N * (jOf Q - j₀) = (a : ℤ) * ((Q₀ : ℤ) - (Q : ℤ)) := by
        have h1 := hmul_j Q hQF
        have h0 := hmul_j Q₀ hQ₀F
        rw [hj₀_eq] at h0
        linarith
      have hdvd : (a : ℤ) ∣ jOf Q - j₀ :=
        hcopZ.dvd_of_dvd_mul_left ⟨(Q₀ : ℤ) - (Q : ℤ), hsub_eq⟩
      have hle10 : jOf Q - j₀ ≤ 10 * (Y : ℤ) := by
        have h1 := abs_le.mp hj_a
        have h0 := abs_le.mp hj₀_abs
        linarith
      exact ⟨hdvd, sub_nonneg.mpr hj_ge, hle10⟩
    have hJle : Jset.card ≤ (Finset.range 11).card := by
      refine Finset.card_le_card_of_injOn (fun j => ((j - j₀) / (a : ℤ)).toNat) ?_ ?_
      · intro j hj
        obtain ⟨hdvd, hnn, hle10⟩ := hstep j (mem_coe.mp hj)
        have hq_mul : (a : ℤ) * ((j - j₀) / (a : ℤ)) = j - j₀ := Int.mul_ediv_cancel' hdvd
        have hq_nn : 0 ≤ (j - j₀) / (a : ℤ) := by nlinarith
        have hYq : (Y : ℤ) * ((j - j₀) / (a : ℤ)) ≤ (a : ℤ) * ((j - j₀) / (a : ℤ)) :=
          mul_le_mul_of_nonneg_right hYa hq_nn
        have hq_le10 : (j - j₀) / (a : ℤ) ≤ 10 := by nlinarith
        rw [mem_coe, mem_range]
        dsimp only
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        obtain ⟨hdvd₁, hnn₁, _⟩ := hstep j₁ (mem_coe.mp hj₁)
        obtain ⟨hdvd₂, hnn₂, _⟩ := hstep j₂ (mem_coe.mp hj₂)
        have hq1_mul : (a : ℤ) * ((j₁ - j₀) / (a : ℤ)) = j₁ - j₀ := Int.mul_ediv_cancel' hdvd₁
        have hq2_mul : (a : ℤ) * ((j₂ - j₀) / (a : ℤ)) = j₂ - j₀ := Int.mul_ediv_cancel' hdvd₂
        have hq1_nn : 0 ≤ (j₁ - j₀) / (a : ℤ) := by nlinarith
        have hq2_nn : 0 ≤ (j₂ - j₀) / (a : ℤ) := by nlinarith
        have hq_eq : (j₁ - j₀) / (a : ℤ) = (j₂ - j₀) / (a : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) heq
          rwa [Int.toNat_of_nonneg hq1_nn, Int.toNat_of_nonneg hq2_nn] at this
        have hdiff : j₁ - j₀ = j₂ - j₀ := by rw [← hq1_mul, hq_eq, hq2_mul]
        linarith
    rw [Finset.card_range] at hJle
    omega
  exact_mod_cast hcard_nat

/-- Fibres of the product map: `Σ_(m, n) f(m n) ≤ Σ_(P ≤ X) τ(P) f(P)`. -/
theorem sum_mul_le_tau (I₁ I₂ : Finset ℕ) (X : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X) (f : ℕ → ℝ) (hf : ∀ P, 0 ≤ f P) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, f (m * n) ≤ ∑ P ∈ Ioc 0 X, (P.divisors.card : ℝ) * f P := by
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => f (p.1 * p.2))]
  have hmaps : ∀ p ∈ I₁ ×ˢ I₂, (fun p : ℕ × ℕ => p.1 * p.2) p ∈ Ioc 0 X := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have := hI p.1 h1 p.2 h2
    show p.1 * p.2 ∈ Ioc 0 X
    rw [mem_Ioc]; exact ⟨this.1, this.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun P hP => ?_
  have hP0 : P ≠ 0 := by have := (mem_Ioc.mp hP).1; omega
  have heq : ∑ p ∈ (I₁ ×ˢ I₂).filter (fun p : ℕ × ℕ => p.1 * p.2 = P), f (p.1 * p.2) =
      ((I₁ ×ˢ I₂).filter (fun p : ℕ × ℕ => p.1 * p.2 = P)).card * f P := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (hf P)
  have hcard : ((I₁ ×ˢ I₂).filter (fun p : ℕ × ℕ => p.1 * p.2 = P)).card ≤ P.divisors.card := by
    apply card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      rw [mem_coe, Nat.mem_divisors]
      exact ⟨⟨p.2, hp'.symm⟩, hP0⟩
    · intro p hp p' hp' hpp
      have e1 := (mem_filter.mp hp).2
      have e2 := (mem_filter.mp hp').2
      simp only at hpp
      have hp1 : 0 < p.1 := by
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h, zero_mul] at e1; exact absurd e1.symm hP0
        · exact h
      have : p.2 = p'.2 := by
        apply Nat.eq_of_mul_eq_mul_left hp1
        rw [e1, hpp, e2]
      exact Prod.ext hpp this
  exact_mod_cast hcard

/-- Uniform-in-N window count with divisibility `N ∣ (b * P - a * Q)` and `Y ≤ a, b` coprime to
`|N|`: the constant factor is `11`, independent of `N`. -/
theorem window_div_le (I₁ I₂ : Finset ℕ) (X : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X)
    (N : ℤ) (hN : N ≠ 0) (a b Y : ℕ) (hY : 1 ≤ Y) (ha : Y ≤ a) (hb : Y ≤ b)
    (hcop_a : Nat.Coprime a N.natAbs) (hcop_b : Nat.Coprime b N.natAbs) :
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if N ∣ (b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ) ∧
            |(b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
         then (1 : ℝ) else 0) ≤
      11 * ∑ v ∈ Ioc 0 X, (v.divisors.card : ℝ) ^ 2 := by
  classical
  set g : ℕ → ℕ → ℝ := fun P Q =>
    if N ∣ (b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ) ∧
        |(b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ)
    then (1 : ℝ) else 0 with hg
  have hg0 : ∀ P Q, 0 ≤ g P Q := fun P Q => by simp only [hg]; split_ifs <;> norm_num
  set τ : ℕ → ℝ := fun v => (v.divisors.card : ℝ) with hτ
  have hτ0 : ∀ v, 0 ≤ τ v := fun v => Nat.cast_nonneg _
  have step1 : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, g (m * n) (r * s) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ r ∈ I₁, ∑ s ∈ I₂, g (m * n) (r * s) :=
    sum_congr rfl fun _ _ => sum_comm
  have step2 : ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ r ∈ I₁, ∑ s ∈ I₂, g (m * n) (r * s) ≤
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ Q ∈ Ioc 0 X, τ Q * g (m * n) Q :=
    sum_le_sum fun m _ => sum_le_sum fun n _ =>
      sum_mul_le_tau I₁ I₂ X hI (g (m * n)) (hg0 (m * n))
  have step3 : ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ Q ∈ Ioc 0 X, τ Q * g (m * n) Q =
      ∑ Q ∈ Ioc 0 X, τ Q * ∑ m ∈ I₁, ∑ n ∈ I₂, g (m * n) Q := by
    calc ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ Q ∈ Ioc 0 X, τ Q * g (m * n) Q
        = ∑ m ∈ I₁, ∑ Q ∈ Ioc 0 X, ∑ n ∈ I₂, τ Q * g (m * n) Q :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ Q ∈ Ioc 0 X, ∑ m ∈ I₁, ∑ n ∈ I₂, τ Q * g (m * n) Q := sum_comm
      _ = ∑ Q ∈ Ioc 0 X, τ Q * ∑ m ∈ I₁, ∑ n ∈ I₂, g (m * n) Q := by
          refine sum_congr rfl fun Q _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have step4 : ∑ Q ∈ Ioc 0 X, τ Q * ∑ m ∈ I₁, ∑ n ∈ I₂, g (m * n) Q ≤
      ∑ Q ∈ Ioc 0 X, τ Q * ∑ P ∈ Ioc 0 X, τ P * g P Q :=
    sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left
      (sum_mul_le_tau I₁ I₂ X hI (fun P => g P Q) (fun P => hg0 P Q)) (hτ0 Q)
  have step5 : ∑ Q ∈ Ioc 0 X, τ Q * ∑ P ∈ Ioc 0 X, τ P * g P Q ≤
      ∑ Q ∈ Ioc 0 X, ∑ P ∈ Ioc 0 X, (τ P ^ 2 / 2 + τ Q ^ 2 / 2) * g P Q := by
    refine sum_le_sum fun Q _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun P _ => ?_
    have h := hg0 P Q
    have : τ Q * τ P ≤ τ P ^ 2 / 2 + τ Q ^ 2 / 2 := by nlinarith [sq_nonneg (τ P - τ Q)]
    nlinarith
  have hcntQ : ∀ P, ∑ Q ∈ Ioc 0 X, g P Q ≤ 11 := by
    intro P
    show ∑ Q ∈ Ioc 0 X, (if N ∣ (b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ) ∧
        |(b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ) then (1 : ℝ) else 0) ≤ 11
    rw [sum_boole]
    exact card_window_div_le N hN a Y hY ha hcop_a ((b : ℤ) * (P : ℤ)) _
  have hcntP : ∀ Q, ∑ P ∈ Ioc 0 X, g P Q ≤ 11 := by
    intro Q
    show ∑ P ∈ Ioc 0 X, (if N ∣ (b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ) ∧
        |(b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ) then (1 : ℝ) else 0) ≤ 11
    have hiff : ∀ P : ℕ,
        (N ∣ (b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ) ∧
          |(b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ)) ↔
        (N ∣ (a : ℤ) * (Q : ℤ) - (b : ℤ) * (P : ℤ) ∧
          |(a : ℤ) * (Q : ℤ) - (b : ℤ) * (P : ℤ)| ≤ 5 * |N| * (Y : ℤ)) := by
      intro P
      constructor <;> rintro ⟨hd, ha'⟩
      · exact ⟨by simpa [neg_sub] using dvd_neg.mpr hd, by rwa [abs_sub_comm]⟩
      · exact ⟨by simpa [neg_sub] using dvd_neg.mpr hd, by rwa [abs_sub_comm]⟩
    have heq : ∑ P ∈ Ioc 0 X, (if N ∣ (b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ) ∧
        |(b : ℤ) * (P : ℤ) - (a : ℤ) * (Q : ℤ)| ≤ 5 * |N| * (Y : ℤ) then (1 : ℝ) else 0) =
        ∑ P ∈ Ioc 0 X, (if N ∣ (a : ℤ) * (Q : ℤ) - (b : ℤ) * (P : ℤ) ∧
        |(a : ℤ) * (Q : ℤ) - (b : ℤ) * (P : ℤ)| ≤ 5 * |N| * (Y : ℤ) then (1 : ℝ) else 0) :=
      sum_congr rfl fun P _ => ite_congr (propext (hiff P)) (fun _ => rfl) (fun _ => rfl)
    rw [heq, sum_boole]
    exact card_window_div_le N hN b Y hY hb hcop_b ((a : ℤ) * (Q : ℤ)) _
  set S2 := ∑ v ∈ Ioc 0 X, τ v ^ 2 with hS2
  have step6 : ∑ Q ∈ Ioc 0 X, ∑ P ∈ Ioc 0 X, (τ P ^ 2 / 2 + τ Q ^ 2 / 2) * g P Q =
      (1 / 2) * ∑ P ∈ Ioc 0 X, τ P ^ 2 * ∑ Q ∈ Ioc 0 X, g P Q +
        (1 / 2) * ∑ Q ∈ Ioc 0 X, τ Q ^ 2 * ∑ P ∈ Ioc 0 X, g P Q := by
    simp_rw [add_mul, sum_add_distrib, mul_sum]
    rw [sum_comm (s := Ioc 0 X) (t := Ioc 0 X) (f := fun Q P => τ P ^ 2 / 2 * g P Q)]
    congr 1 <;> refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have step7 : (1 / 2) * ∑ P ∈ Ioc 0 X, τ P ^ 2 * ∑ Q ∈ Ioc 0 X, g P Q +
        (1 / 2) * ∑ Q ∈ Ioc 0 X, τ Q ^ 2 * ∑ P ∈ Ioc 0 X, g P Q ≤
      (1 / 2) * (11 * S2) + (1 / 2) * (11 * S2) := by
    have h1 : ∑ P ∈ Ioc 0 X, τ P ^ 2 * ∑ Q ∈ Ioc 0 X, g P Q ≤ 11 * S2 := by
      rw [hS2, mul_sum]
      exact sum_le_sum fun P _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hcntQ P) (sq_nonneg _)
    have h2 : ∑ Q ∈ Ioc 0 X, τ Q ^ 2 * ∑ P ∈ Ioc 0 X, g P Q ≤ 11 * S2 := by
      rw [hS2, mul_sum]
      exact sum_le_sum fun Q _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hcntP Q) (sq_nonneg _)
    linarith
  have hmain := (step2.trans_eq step3).trans (step4.trans (step5.trans_eq step6))
  rw [step1]
  linarith [step7]

/-- Shifted version of `cofactor_sq_sum_le` using `H = K d + N ≡ N (mod d)`. -/
theorem cofactor_sq_sum_shift_le {N : ℤ} {M₁ M₂ a b c₂ d₂ d : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hMa : M₁ ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * M₁)
    (hMc : M₂ ≤ c₂) (hcd : c₂ ≤ d₂) (hd : d₂ ≤ 2 * M₂)
    (hd1 : 1 ≤ d) (hcopN : Nat.Coprime d N.natAbs) (hdsq : d * d ≤ M₁) :
    let I₁ := Finset.Ioc a b
    let I₂ := Finset.Ioc c₂ d₂
    let K := 4 * M₁ * M₂ + N.natAbs + 10
    let H := ((K : ℤ) * (d : ℤ) + N).toNat
    ∑ q ∈ Finset.Icc 1 (4 * M₁ * M₂ + N.natAbs),
      (((I₁ ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2 ≤
      16 * (M₁ : ℝ) * (M₂ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (d : ℝ) := by
  classical
  intro I₁ I₂ K H
  set Q := 4 * M₁ * M₂ + N.natAbs with hQdef
  have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
    have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
    have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
    nlinarith
  have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
  have hHz_pos : (4 * M₁ * M₂ + 10 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
    have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
      simp only [K]; push_cast; ring
    linarith
  have hHz : (H : ℤ) = (K : ℤ) * (d : ℤ) + N :=
    Int.toNat_of_nonneg (le_trans (by positivity : (0 : ℤ) ≤ 4 * (M₁ : ℤ) * (M₂ : ℤ) + 10) hHz_pos)
  have hH4 : 4 ≤ H := by omega
  have hbd2 : b * d₂ ≤ 4 * M₁ * M₂ := by
    calc b * d₂ ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hb hd
      _ = 4 * M₁ * M₂ := by ring
  have hMN : b * d₂ < H := by omega
  have hcopH : Nat.Coprime d H := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpH
    have hpN_z : (p : ℤ) ∣ N := by
      have h1 : (p : ℤ) ∣ (H : ℤ) := Int.natCast_dvd_natCast.mpr hpH
      have h2 : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
      have h3 : (p : ℤ) ∣ (K : ℤ) * (d : ℤ) := dvd_mul_of_dvd_right h2 _
      have h4 : (p : ℤ) ∣ (H : ℤ) - (K : ℤ) * (d : ℤ) := dvd_sub h1 h3
      rwa [show (H : ℤ) - (K : ℤ) * (d : ℤ) = N by linarith] at h4
    have hpN : p ∣ N.natAbs := Int.natCast_dvd.mp hpN_z
    exact hp.not_dvd_one (hcopN ▸ Nat.dvd_gcd hpd hpN)
  have hcore := KcThm26.MinRed.cofactor_sq_sum_le hH4 hM₁ hM₂ hMa hab hb hMc hcd hd hMN hd1 hcopH
    hdsq
  set f : ℕ → ℝ := fun q =>
    (((I₁ ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2
  set g : ℕ → ℝ := fun q' =>
    (((I₁ ×ˢ I₂).filter (fun p => H - p.1 * p.2 = d * q')).card : ℝ) ^ 2
  have hfg : ∀ q ∈ Icc 1 Q, f q = g (K - q) := by
    intro q hq
    have hqK : q ≤ K := by have := (mem_Icc.mp hq).2; omega
    simp only [f, g]
    congr 3
    apply Finset.filter_congr
    intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    have hp_lt : p.1 * p.2 < H :=
      lt_of_le_of_lt (Nat.mul_le_mul (mem_Ioc.mp hp1).2 (mem_Ioc.mp hp2).2) hMN
    constructor
    · intro heq
      have h1 : (H : ℤ) - ((p.1 * p.2 : ℕ) : ℤ) = (d : ℤ) * ((K : ℤ) - (q : ℤ)) := by
        linarith
      have h2 : ((H - p.1 * p.2 : ℕ) : ℤ) = ((d * (K - q) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hp_lt.le, Nat.cast_mul d, Nat.cast_sub hqK]; push_cast at h1 ⊢; linarith
      exact_mod_cast h2
    · intro heq
      have h1 : ((H - p.1 * p.2 : ℕ) : ℤ) = ((d * (K - q) : ℕ) : ℤ) := by exact_mod_cast heq
      rw [Nat.cast_sub hp_lt.le, Nat.cast_mul d, Nat.cast_sub hqK] at h1
      push_cast at h1 ⊢
      linarith
  have hzero : ∀ q ∈ Icc 1 Q, ¬ K - q ≤ H → f q = 0 := by
    intro q hq hgt
    rw [hfg q hq]
    have hemp : (I₁ ×ˢ I₂).filter (fun p => H - p.1 * p.2 = d * (K - q)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ heq
      have h1 : K - q ≤ d * (K - q) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    simp [g, hemp]
  set Sgood := (Icc 1 Q).filter (fun q => K - q ≤ H) with hSgood
  have hsum_eq : ∑ q ∈ Icc 1 Q, f q = ∑ q ∈ Sgood, f q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 Q) (fun q => K - q ≤ H) f]
    have h0 : ∑ q ∈ (Icc 1 Q).filter (fun q => ¬ K - q ≤ H), f q = 0 :=
      Finset.sum_eq_zero fun q hq => hzero q (mem_filter.mp hq).1 (mem_filter.mp hq).2
    linarith
  have hinj : Set.InjOn (fun q => K - q) (Sgood : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    have h1 : q₁ ≤ K := by have := (mem_Icc.mp (mem_filter.mp hq₁).1).2; omega
    have h2 : q₂ ≤ K := by have := (mem_Icc.mp (mem_filter.mp hq₂).1).2; omega
    omega
  have hsub : Sgood.image (fun q => K - q) ⊆ Icc 1 H := by
    intro q' hq'
    rcases mem_image.mp hq' with ⟨q, hq, rfl⟩
    have h1 := (mem_Icc.mp (mem_filter.mp hq).1).2
    have h2 := (mem_filter.mp hq).2
    exact mem_Icc.mpr ⟨by omega, h2⟩
  calc ∑ q ∈ Icc 1 Q, f q
      = ∑ q ∈ Sgood, f q := hsum_eq
    _ = ∑ q ∈ Sgood, g (K - q) :=
        Finset.sum_congr rfl fun q hq => hfg q (mem_filter.mp hq).1
    _ = ∑ q' ∈ Sgood.image (fun q => K - q), g q' := (Finset.sum_image hinj).symm
    _ ≤ ∑ q' ∈ Icc 1 H, g q' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ 16 * (M₁ : ℝ) * (M₂ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (d : ℝ) := hcore

/-- Diagonal count for coprime `a', b'` reduced by AM-GM to shifted cofactor square sums. -/
theorem diag_pair_le {N : ℤ} {M₁ M₂ a b c₂ d₂ a' b' : ℕ}
    (hMa : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (hMc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hMN_gt : (N.natAbs : ℤ) < (M₁ : ℤ) * (M₂ : ℤ))
    (ha' : 1 ≤ a') (_hb' : 1 ≤ b') (hcop : Nat.Coprime a' b') :
    let I₁ := Finset.Ioc a b
    let I₂ := Finset.Ioc c₂ d₂
    let Q := 4 * M₁ * M₂ + N.natAbs
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0) ≤
      (1 / 2) * ∑ q ∈ Finset.Icc 1 Q,
        (((I₁ ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ))).card : ℝ) ^ 2 +
      (1 / 2) * ∑ q ∈ Finset.Icc 1 Q,
        (((I₁ ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ))).card : ℝ) ^ 2 := by
  classical
  intro I₁ I₂ Q
  set P : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun x =>
    (b' : ℤ) * x.1.1 * x.1.2 - (a' : ℤ) * x.2.1 * x.2.2 = N * ((b' : ℤ) - (a' : ℤ))
  have hlhs : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0) =
      ((((I₁ ×ˢ I₂) ×ˢ (I₁ ×ˢ I₂)).filter P).card : ℝ) := by
    have hswap : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0) =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ r ∈ I₁, ∑ s ∈ I₂,
        (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0) :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hswap, ← sum_boole]
    simp only [Finset.sum_product]
  set Sa : ℕ → Finset (ℕ × ℕ) := fun q =>
    (I₁ ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ))
  set Sb : ℕ → Finset (ℕ × ℕ) := fun q =>
    (I₁ ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ))
  have hsub : ((I₁ ×ˢ I₂) ×ˢ (I₁ ×ˢ I₂)).filter P ⊆ (Icc 1 Q).biUnion (fun q => Sa q ×ˢ Sb q) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hmem, hP⟩
    rcases mem_product.mp hmem with ⟨h1, h2⟩
    rcases mem_product.mp h1 with ⟨hm, hn⟩
    have hm1 : M₁ < x.1.1 := lt_of_le_of_lt hMa (mem_Ioc.mp hm).1
    have hn1 : M₂ < x.1.2 := lt_of_le_of_lt hMc (mem_Ioc.mp hn).1
    have hm2 : x.1.1 ≤ 2 * M₁ := le_trans (mem_Ioc.mp hm).2 hb
    have hn2 : x.1.2 ≤ 2 * M₂ := le_trans (mem_Ioc.mp hn).2 hd
    have hprod_ge : M₁ * M₂ ≤ x.1.1 * x.1.2 := Nat.mul_le_mul hm1.le hn1.le
    have hprod_le : x.1.1 * x.1.2 ≤ 4 * M₁ * M₂ := by
      calc x.1.1 * x.1.2 ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = 4 * M₁ * M₂ := by ring
    have hN_le : N ≤ (N.natAbs : ℤ) := le_trans (le_abs_self N) (by rw [Int.abs_eq_natAbs])
    have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
    have hpos1 : (0 : ℤ) < ((x.1.1 * x.1.2 : ℕ) : ℤ) - N := by
      have : (M₁ : ℤ) * (M₂ : ℤ) ≤ ((x.1.1 * x.1.2 : ℕ) : ℤ) := by exact_mod_cast hprod_ge
      linarith
    have heq_ab : (b' : ℤ) * (((x.1.1 * x.1.2 : ℕ) : ℤ) - N) =
        (a' : ℤ) * (((x.2.1 * x.2.2 : ℕ) : ℤ) - N) := by
      simp only [P] at hP
      push_cast
      linarith
    have hcop_z : IsCoprime (a' : ℤ) (b' : ℤ) := hcop.isCoprime
    have hdvd : (a' : ℤ) ∣ ((x.1.1 * x.1.2 : ℕ) : ℤ) - N :=
      hcop_z.dvd_of_dvd_mul_left ⟨((x.2.1 * x.2.2 : ℕ) : ℤ) - N, heq_ab⟩
    rcases hdvd with ⟨qz, hqz⟩
    have hqz_pos : 0 < qz := by
      have ha'z : (0 : ℤ) < (a' : ℤ) := by exact_mod_cast ha'
      nlinarith
    set q : ℕ := qz.toNat
    have hq_cast : (q : ℤ) = qz := Int.toNat_of_nonneg hqz_pos.le
    have hq1 : 1 ≤ q := by omega
    have hqQ : q ≤ Q := by
      have h1 : (q : ℤ) ≤ (a' : ℤ) * (q : ℤ) := by
        have : (1 : ℤ) ≤ (a' : ℤ) := by exact_mod_cast ha'
        nlinarith
      have h2 : ((x.1.1 * x.1.2 : ℕ) : ℤ) ≤ 4 * (M₁ : ℤ) * (M₂ : ℤ) := by exact_mod_cast hprod_le
      have h3 : (q : ℤ) ≤ (Q : ℤ) := by
        have hNabs : (N.natAbs : ℤ) = |N| := (Int.abs_eq_natAbs N).symm
        have hqz' : ((x.1.1 * x.1.2 : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) := by rw [hq_cast]; exact hqz
        simp only [Q]; push_cast; linarith
      exact_mod_cast h3
    have h2eq : ((x.2.1 * x.2.2 : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ) := by
      have ha'0 : (a' : ℤ) ≠ 0 := by exact_mod_cast (by omega : a' ≠ 0)
      rw [hqz, ← hq_cast] at heq_ab
      apply mul_left_cancel₀ ha'0
      linarith
    refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq1, hqQ⟩, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨h1, by rw [hqz, hq_cast]⟩
    · exact mem_filter.mpr ⟨h2, h2eq⟩
  have hcard_nat : (((I₁ ×ˢ I₂) ×ˢ (I₁ ×ˢ I₂)).filter P).card ≤
      ∑ q ∈ Icc 1 Q, (Sa q).card * (Sb q).card := by
    calc (((I₁ ×ˢ I₂) ×ˢ (I₁ ×ˢ I₂)).filter P).card
        ≤ ((Icc 1 Q).biUnion (fun q => Sa q ×ˢ Sb q)).card := card_le_card hsub
      _ ≤ ∑ q ∈ Icc 1 Q, (Sa q ×ˢ Sb q).card := card_biUnion_le
      _ = ∑ q ∈ Icc 1 Q, (Sa q).card * (Sb q).card :=
          sum_congr rfl fun _ _ => card_product _ _
  have hcard_r : ((((I₁ ×ˢ I₂) ×ˢ (I₁ ×ˢ I₂)).filter P).card : ℝ) ≤
      ∑ q ∈ Icc 1 Q, ((Sa q).card : ℝ) * ((Sb q).card : ℝ) := by
    exact_mod_cast hcard_nat
  rw [hlhs]
  refine hcard_r.trans ?_
  calc ∑ q ∈ Icc 1 Q, ((Sa q).card : ℝ) * ((Sb q).card : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, ((1 / 2) * ((Sa q).card : ℝ) ^ 2 + (1 / 2) * ((Sb q).card : ℝ) ^ 2) := by
        refine sum_le_sum fun q _ => ?_
        nlinarith [sq_nonneg (((Sa q).card : ℝ) - ((Sb q).card : ℝ))]
    _ = (1 / 2) * ∑ q ∈ Icc 1 Q, ((Sa q).card : ℝ) ^ 2 +
          (1 / 2) * ∑ q ∈ Icc 1 Q, ((Sb q).card : ℝ) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]

end SabsPX

set_option maxHeartbeats 4000000 in
/-- Uniform-in-N absolute primitive minor-arc sum bound `SabsPrimXStmt`. -/
theorem sabsPrimX : SabsPrimXStmt := by
  classical
  intro θ₂ ζ ι ϱ C E ζβ k hP η ψ hη hψ
  have hPF := paramHypX_facts hP
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζh, hι, _hsum, _hϱ, hC, hE, _hζβ, hF0, hk, hιk⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀def
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB₀def
  have hA₀_pos : 0 < A₀ := by linarith [hPF.2.2.1]
  have hB₀_pos : 0 < B₀ := by linarith [hPF.2.2.2.2.2.2.2.2.2]
  set C' : ℝ := 1024 + 16384 * 11 with hC'def
  have hC'pos : 0 < C' := by positivity
  set L₁ : ℝ := max 4 ((80 * (k : ℝ)) ^ (1 / (1 - θ₂))) with hL₁def
  set x₀ : ℝ := max 14 (Real.exp L₁) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := by linarith [le_max_left (14 : ℝ) (Real.exp L₁)]
  refine ⟨C', hC'pos, x₀, hx₀3, ?_⟩
  intro x hx N hN lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 _hAYne
  obtain ⟨hFam, hRng, hCoe⟩ := hD
  obtain ⟨hM₁_x, hM₂_x, hX34, hX1, hNx250, hMa, hb, hMc, hd⟩ := hRng
  obtain ⟨hαb, hβb, _, _⟩ := hCoe
  set L := Real.log x with hLdef
  have hx14 : (14 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hxexpL1 : Real.exp L₁ ≤ x := le_trans (le_max_right _ _) hx
  have hL_ge_L1 : L₁ ≤ L := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos L₁) hxexpL1
  have hL4 : (4 : ℝ) ≤ L := le_trans (le_max_left _ _) hL_ge_L1
  have hL_k : (80 * (k : ℝ)) ^ (1 / (1 - θ₂)) ≤ L := le_trans (le_max_right _ _) hL_ge_L1
  have hL1_gt : (1 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hV0 : 0 ≤ VmassX x N k lam := by
    unfold VmassX
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nn : 0 ≤ C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
      L ^ (4 * C + 3 * A₀ + 8) := by positivity
  by_cases hab : a ≤ b
  swap
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrimX, hemp]
    rw [hzero]; exact hrhs_nn
  by_cases hcd : c₂ ≤ d₂
  swap
  · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β = 0 := by
      simp [SabsPrimX, hemp]
    rw [hzero]; exact hrhs_nn
  have hx120 : (1 : ℝ) ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hx39 : (1 : ℝ) ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₁_pos : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := hx120.trans hM₁_x
    exact_mod_cast this
  have hM₂_pos : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := hx39.trans hM₂_x
    exact_mod_cast this
  have hMN_gt : (N.natAbs : ℤ) < (M₁ : ℤ) * (M₂ : ℤ) := by
    have hM12_pos : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have h2 : (N.natAbs : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by linarith
    exact_mod_cast h2
  have h4k_le : 4 * (k : ℝ) * L ^ θ₂ ≤ (1 / 20 : ℝ) * L := by
    have h1θ : 0 < 1 - θ₂ := by linarith
    have hpow : 80 * (k : ℝ) ≤ L ^ (1 - θ₂) := by
      calc 80 * (k : ℝ)
          = ((80 * (k : ℝ)) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_k h1θ.le
    have hLθ_pos : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos θ₂
    have h1 : (80 * (k : ℝ)) * ((1 / 20 : ℝ) * L ^ θ₂) ≤ L ^ (1 - θ₂) * ((1 / 20 : ℝ) * L ^ θ₂) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    have h2 : (80 * (k : ℝ)) * ((1 / 20 : ℝ) * L ^ θ₂) = 4 * (k : ℝ) * L ^ θ₂ := by ring
    have h3 : L ^ (1 - θ₂) * ((1 / 20 : ℝ) * L ^ θ₂) = (1 / 20 : ℝ) * L := by
      rw [show L ^ (1 - θ₂) * ((1 / 20 : ℝ) * L ^ θ₂) = (1 / 20 : ℝ) * (L ^ (1 - θ₂) * L ^ θ₂) by ring,
        ← Real.rpow_add hLpos, show (1 - θ₂) + θ₂ = 1 by ring, Real.rpow_one]
    linarith
  have hsum_lam : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i
        ≤ ∑ _i ∈ Finset.Icc 1 k, lam k :=
          Finset.sum_le_sum fun i hi =>
            lam_mono hFam hB₀_pos hL1_gt i k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
      _ = (k : ℝ) * lam k := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
      _ ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hFam.2.1 (Nat.cast_nonneg k)
  have hAY_sq : ∀ d ∈ AYX x N k lam Y, d * d ≤ M₁ ∧ (d : ℝ) ≤ x := by
    intro d hd_mem
    have hInAX := (Finset.mem_filter.mp hd_mem).2
    have hd_exp : (d : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) :=
      (inAX_bounds hFam hB₀_pos hL1_gt hInAX).2.1
    have hd_exp2 : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      hd_exp.trans (Real.exp_le_exp.mpr (by linarith))
    have hsq : ((d * d : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      push_cast
      calc (d : ℝ) * (d : ℝ)
          ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul hd_exp2 hd_exp2 (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (4 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((1 / 20 : ℝ) * L) := Real.exp_le_exp.mpr h4k_le
        _ = x ^ (1 / 20 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
        _ ≤ (M₁ : ℝ) := hM₁_x
    have hdx : (d : ℝ) ≤ x := by
      calc (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := hd_exp2
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
            have hkθ : 0 ≤ (k : ℝ) * L ^ θ₂ := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le θ₂)
            linarith only [h4k_le, hkθ, hLpos])
        _ = x := Real.exp_log hxpos
    exact ⟨by exact_mod_cast hsq, hdx⟩
  have hAY_copN : ∀ d ∈ AYX x N k lam Y, Nat.Coprime d N.natAbs := fun d hd_mem =>
    (inAX_bounds hFam hB₀_pos hL1_gt (Finset.mem_filter.mp hd_mem).2).2.2.1
  -- Step 1: Split SabsPrimX into diagonal + divisibility-constrained window
  set I₁' := Finset.Ioc a b with hI₁'def
  set I₁ := I₁'.filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) with hI₁def
  set I₂ := Finset.Ioc c₂ d₂ with hI₂def
  set DiagSum : ℝ :=
    ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      if Nat.Coprime a' b' then
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0 with hDdef
  set WinSum : ℝ :=
    ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
      ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
            |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
        then (1 : ℝ) else 0 with hWdef
  have hL4C : L ^ (4 * C) = L ^ C * L ^ C * L ^ C * L ^ C := by
    rw [show 4 * C = C + C + C + C by ring, Real.rpow_add hLpos, Real.rpow_add hLpos,
      Real.rpow_add hLpos]
  have hsplit : SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β ≤
      L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := by
    have hRHS : L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) =
        ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y, L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
          (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                  |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
               then (1 : ℝ) else 0)) := by
      rw [hDdef, hWdef]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [hRHS]
    unfold SabsPrimX
    refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
    have hterm_le : ∀ m r n s : ℕ,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                 |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
              then (1 : ℝ) else 0)) := by
      intro m r n s
      have hW0 : 0 ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
          (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
              |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
           then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have hD0 : 0 ≤ (if Nat.Coprime a' b' then
          (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
        else 0) := by
        split_ifs <;> norm_num
      by_cases hcond : Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true hcond.1)]
        have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
        have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
        have hcoeff : ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            h a' * star (h b') * α m * star (α r) * β n * star (β s)‖ ≤ L ^ (4 * C) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          rw [abs_of_nonneg hηa.1, abs_of_nonneg hηb.1, hL4C]
          have h1 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by
            nlinarith only [hηa.1, hηa.2, hηb.1, hηb.2]
          have h2 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ ≤ 1 := by
            nlinarith only [h1, hηa.1, hηb.1, hh a', norm_nonneg (h a')]
          have h3 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ ≤ 1 := by
            nlinarith only [h2, hηa.1, hηb.1, hh a', norm_nonneg (h a'), hh b', norm_nonneg (h b')]
          have h4 : ‖α m‖ * ‖α r‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hαb m) (hαb r) (norm_nonneg _) (by positivity)
          have h5 : ‖β n‖ * ‖β s‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hβb n) (hβb s) (norm_nonneg _) (by positivity)
          have h6 : (‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖) ≤ (L ^ C * L ^ C) * (L ^ C * L ^ C) :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
          have h7 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
              ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ =
              (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖) *
              ((‖α m‖ * ‖α r‖) * (‖β n‖ * ‖β s‖)) := by ring
          rw [h7]
          calc _ ≤ 1 * ((L ^ C * L ^ C) * (L ^ C * L ^ C)) :=
                mul_le_mul h3 h6 (by positivity) zero_le_one
            _ = L ^ C * L ^ C * L ^ C * L ^ C := by ring
        have hker := SabsPX.hmin_norm_le x N hN ψ hψ A₀ hA₀_pos hL1 Y hY1
          ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        have hteq : (b' : ℤ) * m * n - (a' : ℤ) * r * s =
            (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) := by push_cast; ring
        have hker_eq : (if N ∣ (b' : ℤ) * m * n - (a' : ℤ) * r * s ∧
            |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
            then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) =
            (16 * L ^ (3 * A₀) / (Y : ℝ)) *
              (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                  |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
               then (1 : ℝ) else 0) := by
          rw [hteq]
          split_ifs <;> ring
        rw [hker_eq] at hker
        rw [norm_mul]
        exact mul_le_mul hcoeff hker (norm_nonneg _) (by positivity)
      · simp only [hcond, ↓reduceIte]
        exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg hD0 hW0)
    have hsub1 : I₁ ⊆ I₁' := Finset.filter_subset _ _
    have hinner : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                 |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
              then (1 : ℝ) else 0)) := by
      have hnn : ∀ m r n s : ℕ, 0 ≤ L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                 |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
              then (1 : ℝ) else 0)) := fun m r n s => by
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
      calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            L ^ (4 * C) *
              ((if Nat.Coprime a' b' then
                  (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
                else 0) +
               (16 * L ^ (3 * A₀) / (Y : ℝ)) *
                 (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
                     |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
                  then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
              Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hterm_le m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
              Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun n _ =>
                Finset.sum_nonneg fun s _ => hnn m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun r _ _ =>
                Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => hnn m r n s
    refine hinner.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hcop : Nat.Coprime a' b'
    · simp only [eq_true hcop, ↓reduceIte]
    · simp only [eq_false hcop, ↓reduceIte, Finset.sum_const_zero]
  -- Step 2: Uniform-in-N bound on WinSum
  have hcardAY : ((AYX x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * VmassX x N k lam :=
    card_AYX_le hFam hB₀_pos hL1_gt Y
  have hWinSum : WinSum ≤
      1024 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) ^ 2 * L ^ 4 := by
    set X := 4 * M₁ * M₂ with hXdef
    have hI : ∀ m ∈ I₁', ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X := by
      intro m hm n hn
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
      have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
      refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = X := by ring
    have htau : ∑ v ∈ Finset.Ioc 0 X, (v.divisors.card : ℝ) ^ 2 ≤
        64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by
      have hIeq : Finset.Ioc 0 X = Finset.Icc 1 X := by
        ext v; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIeq]
      have h1 := KcThm26.MinRed.sum_tau_sq_le X
      have hXle4x : (X : ℝ) ≤ 4 * x := by simp only [X]; push_cast; linarith
      have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by
        have : 1 ≤ X := Nat.mul_pos (Nat.mul_pos (by omega) hM₁_pos) hM₂_pos
        exact_mod_cast this
      have hlog4x : Real.log (max (X : ℝ) 1) + 1 ≤ 2 * L := by
        rw [max_eq_left hXge1]
        have hlog4 : Real.log 4 ≤ 2 := by
          have h2 : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        calc Real.log (X : ℝ) + 1 ≤ Real.log (4 * x) + 1 := by
              linarith [Real.log_le_log (by linarith) hXle4x]
          _ = Real.log 4 + L + 1 := by rw [Real.log_mul (by norm_num) hxpos.ne']
          _ ≤ 2 * L := by linarith
      have hpow : (Real.log (max (X : ℝ) 1) + 1) ^ 4 ≤ (2 * L) ^ 4 :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right (X : ℝ) 1); linarith) hlog4x 4
      calc ∑ v ∈ Finset.Icc 1 X, (v.divisors.card : ℝ) ^ 2
          ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := h1
        _ ≤ (X : ℝ) * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = 64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by simp only [X]; push_cast; ring
    have hpair_win : ∀ a' ∈ AYX x N k lam Y, ∀ b' ∈ AYX x N k lam Y,
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          (if N ∣ (b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) ∧
              |(b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ)| ≤ 5 * |N| * (Y : ℤ)
           then (1 : ℝ) else 0) ≤
        11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) := by
      intro a' ha' b' hb'
      have haY : Y ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hbY : Y ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
      have hw := SabsPX.window_div_le I₁' I₂ X hI N hN a' b' Y hY1 haY hbY
        (hAY_copN a' ha') (hAY_copN b' hb')
      exact hw.trans (mul_le_mul_of_nonneg_left htau (by norm_num))
    calc WinSum
        ≤ ∑ _a' ∈ AYX x N k lam Y, ∑ _b' ∈ AYX x N k lam Y,
            11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_win a' ha' b' hb'
      _ = ((AYX x N k lam Y).card : ℝ) ^ 2 * (11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) := by
          simp [sq, mul_assoc]
      _ ≤ (4 * (Y : ℝ) * VmassX x N k lam) ^ 2 * (11 * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2)
            (by positivity)
      _ = 1024 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) ^ 2 * L ^ 4 := by ring
  -- Step 3: Bound DiagSum
  have hDiagSum : DiagSum ≤
      1024 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by
    have hcof : ∀ d ∈ AYX x N k lam Y,
        ∑ q ∈ Finset.Icc 1 (4 * M₁ * M₂ + N.natAbs),
          (((I₁' ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2 ≤
        256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) := by
      intro d hd_mem
      have hdY : Y ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
      have hd1 : 1 ≤ d := le_trans hY1 hdY
      have hdsq := (hAY_sq d hd_mem).1
      have hdx := (hAY_sq d hd_mem).2
      have hcopN := hAY_copN d hd_mem
      have h1 := SabsPX.cofactor_sq_sum_shift_le (N := N) hM₁_pos hM₂_pos hMa hab hb hMc hcd hd
        hd1 hcopN hdsq
      set K := 4 * M₁ * M₂ + N.natAbs + 10
      set H := ((K : ℤ) * (d : ℤ) + N).toNat
      have h0_ge1 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
        have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
        have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
          have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
          nlinarith only [this, show (0 : ℤ) ≤ (K : ℤ) by positivity]
        have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
          simp only [K]; push_cast; ring
        have hM12_nn : (0 : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by positivity
        linarith only [hN_ge, hKd, hKeq, hM12_nn]
      have hH_le : 2 * (H : ℝ) ≤ x ^ 3 := by
        have hNle : N ≤ (N.natAbs : ℤ) := le_trans (le_abs_self N) (by rw [Int.abs_eq_natAbs])
        have hHz : (H : ℤ) ≤ (K : ℤ) * (d : ℤ) + (N.natAbs : ℤ) := by
          rw [Int.toNat_of_nonneg (by linarith only [h0_ge1])]
          linarith only [hNle]
        have hHr : (H : ℝ) ≤ (K : ℝ) * (d : ℝ) + (N.natAbs : ℝ) := by exact_mod_cast hHz
        have hNx : (N.natAbs : ℝ) ≤ x / 250 := by linarith only [hNx250, hX1]
        have hKr : (K : ℝ) ≤ 5 * x := by
          have hKeqR : (K : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) + (N.natAbs : ℝ) + 10 := by
            simp only [K]; push_cast; ring
          linarith only [hKeqR, hX1, hNx, hx14]
        have hH6 : (H : ℝ) ≤ 5 * x * x + x := by
          have hKd_le : (K : ℝ) * (d : ℝ) ≤ (5 * x) * x :=
            mul_le_mul hKr hdx (Nat.cast_nonneg d) (by linarith only [hxpos])
          linarith only [hHr, hKd_le, hNx, hxpos]
        have h2H : 2 * (H : ℝ) ≤ 14 * x ^ 2 := by nlinarith only [hH6, hx14]
        nlinarith only [h2H, hx14, sq_nonneg x]
      have hHpos : (0 : ℝ) < 2 * (H : ℝ) := by
        have : 1 ≤ H := by omega
        exact_mod_cast (show 0 < 2 * H by omega)
      have hlogH : Real.log (2 * (H : ℝ)) + 1 ≤ 4 * L := by
        have hlog1 : Real.log (2 * (H : ℝ)) ≤ Real.log (x ^ 3) := Real.log_le_log hHpos hH_le
        rw [Real.log_pow] at hlog1; push_cast at hlog1; linarith only [hlog1, hL4]
      have hlogH_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (show 1 ≤ 2 * H by omega)
        linarith only [Real.log_nonneg h1]
      have hsq : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ hlogH_nn hlogH 2
      refine h1.trans ?_
      rw [show 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) =
          16 * (M₁ : ℝ) * (M₂ : ℝ) * (4 * L) ^ 2 / (d : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (Nat.cast_nonneg _)
    have hpair_diag : ∀ a' ∈ AYX x N k lam Y, ∀ b' ∈ AYX x N k lam Y,
        (if Nat.Coprime a' b' then
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
        else 0) ≤
        128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
      intro a' ha' b' hb'
      split_ifs with hcop
      · have ha1 : 1 ≤ a' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
        have hb1 : 1 ≤ b' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
        have h1 := SabsPX.diag_pair_le hMa hb hMc hd hMN_gt ha1 hb1 hcop
        have h2 := hcof a' ha'
        have h3 := hcof b' hb'
        have e1 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (a' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ))) := by ring
        have e2 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (b' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (b' : ℝ))) := by ring
        rw [e1] at h2
        rw [e2] at h3
        linarith only [h1, h2, h3]
      · positivity
    have hsum_inv : ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤ VmassX x N k lam :=
      sum_inv_AYX_le_VmassX hFam hB₀_pos hL1_gt Y
    have hsum_pair : ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
        ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) ≤ 8 * (Y : ℝ) * VmassX x N k lam ^ 2 := by
      have heq : ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
          ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) =
          2 * ((AYX x N k lam Y).card : ℝ) * ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [heq]
      have h1 : ((AYX x N k lam Y).card : ℝ) * ∑ a' ∈ AYX x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤
          (4 * (Y : ℝ) * VmassX x N k lam) * VmassX x N k lam :=
        mul_le_mul hcardAY hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith
    calc DiagSum
        ≤ ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
            128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_diag a' ha' b' hb'
      _ = 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 *
            ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
              ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * (8 * (Y : ℝ) * VmassX x N k lam ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = 1024 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by ring
  -- Step 4: Combine diagonal and window bounds
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hWinTerm : (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum ≤
      16384 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by
    calc (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum
        ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            (1024 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hWinSum (by positivity)
      _ = 16384 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4) := by field_simp [hYpos.ne']; ring
  have hL2_le : L ^ (4 * C) * L ^ 2 ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hL4_le : L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4) ≤ L ^ (4 * C + 3 * A₀ + 8) := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  calc SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β
      ≤ L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := hsplit
    _ ≤ L ^ (4 * C) * (1024 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 +
          16384 * 11 * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiagSum hWinTerm) (by positivity)
    _ = 1024 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) * (L ^ (4 * C) * L ^ 2) +
          16384 * 11 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            (L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 4)) := by ring
    _ ≤ 1024 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) +
          16384 * 11 * (VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 8) := add_le_add
          (mul_le_mul_of_nonneg_left hL2_le (by positivity))
          (mul_le_mul_of_nonneg_left hL4_le (by positivity))
    _ = C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 8) := by simp only [hC'def]; ring

end KcShift148.Minor
