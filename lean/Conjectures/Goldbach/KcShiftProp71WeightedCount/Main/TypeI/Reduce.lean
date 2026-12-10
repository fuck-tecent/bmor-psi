import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Struct

/-!
# Type I part: reduction to one multiplier at a time

`T₁(F) - T₂(F) = Σ_n F(n) Φ(n)`, where `Φ(n)` collects the divisors `h = d` or `h = dℓ` of `n`
(the five steps of Proposition I.8.3 all work at a fixed `v = n`).  For the function `F` of the
proof of Proposition 7.1, `Σ_n F(n) Φ(n) = V⁻¹ Σ_a Σ_q G_a(q) Φ(aq + N)`, so that the claim (7.2)
reduces to an estimate for each `a ∈ A` separately.
-/

namespace KcShiftP71.TypeI

open Finset

/-- The weight of `n` in `T₁ - T₂`. -/
noncomputable def Phi (z U V : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (Nat.floor U),
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) -
    ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor V),
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0)

/-- Reindexing `g ↦ h g`. -/
theorem sum_mul_reindex (X h : ℕ) (hh : 1 ≤ h) (ψ F : ℕ → ℝ)
    (hF : ∀ m, F m ≠ 0 → 1 ≤ m ∧ m ≤ X) :
    ∑ g ∈ Icc 1 X, ψ g * F (h * g) =
      ∑ n ∈ Icc 1 X, (if h ∣ n then ψ (n / h) * F n else 0) := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 X) (fun g => h * g ≤ X)]
  have hz : ∑ g ∈ (Icc 1 X).filter (fun g => ¬ h * g ≤ X), ψ g * F (h * g) = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_filter] at hg
    by_cases hF0 : F (h * g) = 0
    · rw [hF0, mul_zero]
    · exact absurd (hF _ hF0).2 hg.2
  rw [hz, add_zero]
  apply Finset.sum_nbij' (fun g => h * g) (fun n => n / h)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    refine ⟨⟨?_, hg.2⟩, Dvd.intro g rfl⟩
    nlinarith [hg.1.1]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnX⟩, c, rfl⟩ := hn
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hn1
      · exact h0
    rw [Nat.mul_div_cancel_left c (by omega)]
    refine ⟨⟨hc, ?_⟩, hnX⟩
    nlinarith
  · intro g _
    exact Nat.mul_div_cancel_left g (by omega)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro g _
    rw [Nat.mul_div_cancel_left g (by omega)]

/-- `T₁(F) - T₂(F) = Σ_n F(n) Φ(n)` for `F` supported on `[1, X]`. -/
theorem T1_sub_T2_eq (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) (hF : ∀ m, F m ≠ 0 → 1 ≤ m ∧ m ≤ X) :
    T1 X z U F - T2 X z U V F = ∑ n ∈ Icc 1 X, F n * Phi z U V n := by
  have h1 : T1 X z U F = ∑ n ∈ Icc 1 X, F n * ∑ d ∈ Icc 1 (Nat.floor U),
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) := by
    unfold T1
    have e : ∀ d ∈ Icc 1 (Nat.floor U), nuz z d *
        ∑ g ∈ Icc 1 X, Rz z g * Real.log (g : ℝ) * F (d * g) =
        ∑ n ∈ Icc 1 X, F n *
          (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [sum_mul_reindex X d hd1 (fun g => Rz z g * Real.log (g : ℝ)) F hF, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
  have h2 : T2 X z U V F = ∑ n ∈ Icc 1 X, F n * ∑ d ∈ Icc 1 (Nat.floor U),
      ∑ ℓ ∈ Icc 1 (Nat.floor V),
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0) := by
    unfold T2
    have e : ∀ d ∈ Icc 1 (Nat.floor U), ∀ ℓ ∈ Icc 1 (Nat.floor V),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) *
          ∑ g ∈ Icc 1 X, Rz z g * F (d * ℓ * g) =
        ∑ n ∈ Icc 1 X, F n *
          (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) *
            ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0) := by
      intro d hd ℓ hℓ
      have hd1 : 1 ≤ d * ℓ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := (Finset.mem_Icc.mp hd).1; omega)
          (by have := (Finset.mem_Icc.mp hℓ).1; omega))
      rw [sum_mul_reindex X (d * ℓ) hd1 (fun g => Rz z g) F hF, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun ℓ hℓ => e d hd ℓ hℓ))]
    rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold Phi
  ring

/-- The weight of the pair `(a, q)`: `W(q)` if `q` is prime and `aq + N ∈ J_a`. -/
noncomputable def Gw (N : ℤ) (W : ℝ → ℝ) (u v : ℕ → ℝ) (a q : ℕ) : ℝ :=
  if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
  then W (q : ℝ) else 0

theorem F71_support {x : ℝ} (hx : 0 < x) {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hWJ : WJ71 x k lam W u v) :
    ∀ n, F71 x N k lam W u v n ≠ 0 → 1 ≤ n ∧ n ≤ Nat.floor x := by
  intro n hn
  unfold F71 at hn
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a := by
    by_contra h
    exact hq (if_neg h)
  obtain ⟨hu, -, hv⟩ := (hWJ.2.2 a ha)
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  refine ⟨?_, Nat.le_floor (by linarith [hc.2.2.2])⟩
  have : (0 : ℝ) < n := by linarith [hc.2.2.1]
  exact_mod_cast this

/-- `Σ_n F(n) Φ(n) = V⁻¹ Σ_a Σ_q G_a(q) Φ(aq + N)`. -/
theorem sum_F71_mul {x : ℝ} (hx : 0 < x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ)
    (u v : ℕ → ℝ) (hWJ : WJ71 x k lam W u v) (Φ : ℕ → ℝ) :
    ∑ n ∈ Icc 1 (Nat.floor x), F71 x N k lam W u v n * Φ n =
      (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
        Gw N W u v a q * Φ (Int.toNat ((a : ℤ) * (q : ℤ) + N)) := by
  unfold F71
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  obtain ⟨hu, -, hv⟩ := (hWJ.2.2 a ha)
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  unfold Gw
  by_cases hG : (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
      (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
  · rw [if_pos hG]
    set m : ℕ := Int.toNat ((a : ℤ) * (q : ℤ) + N) with hm
    have hzpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith [hG.2.1]
    have hzint : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hzpos
      exact_mod_cast this
    have hmZ : (m : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hzint.le
    have hmR : (m : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : ((m : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hmZ]
      push_cast at this
      exact this
    have hmem : m ∈ Icc 1 (Nat.floor x) := by
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.le_floor (by rw [hmR]; linarith [hG.2.2])⟩
      have : (0 : ℝ) < m := by rw [hmR]; exact hzpos
      exact_mod_cast this
    have hiff : ∀ n : ℕ, (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧
        (n : ℝ) ≤ v a) ↔ n = m := by
      intro n
      constructor
      · rintro ⟨-, h, -⟩
        have : (n : ℤ) = (m : ℤ) := by rw [hmZ]; linarith
        exact_mod_cast this
      · rintro rfl
        refine ⟨hG.1, by rw [hmZ]; ring, by rw [hmR]; exact hG.2.1, by rw [hmR]; exact hG.2.2⟩
    have e : ∀ n ∈ Icc 1 (Nat.floor x),
        (1 / Vmass71 k lam) * (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
          u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) * Φ n =
        if m = n then (1 / Vmass71 k lam) * (W (q : ℝ) * Φ m) else 0 := by
      intro n _
      by_cases hn : n = m
      · subst hn
        rw [if_pos ((hiff _).mpr rfl), if_pos rfl]
        ring
      · rw [if_neg (fun h => hn ((hiff n).mp h)), if_neg (fun h => hn h.symm)]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, if_pos hmem]
  · rw [if_neg hG, zero_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    · ring
    · rintro ⟨hq, h, h1, h2⟩
      apply hG
      have hnR : (n : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have : ((n : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [h]; ring
        push_cast at this
        exact this
      exact ⟨hq, by rw [← hnR]; exact h1, by rw [← hnR]; exact h2⟩

/-- The per-multiplier form of (7.2). -/
def PerAStmt : Prop :=
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
  ∀ a ∈ Aset71 k lam,
    |∑ q ∈ rng x N, Gw N W u v a q *
        (Phi (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)| ≤
      C₀ * x * Real.log x ^ (-A) / (a : ℝ)

theorem Vmass71_nonneg (k : ℕ) (lam : ℕ → ℝ) : 0 ≤ Vmass71 k lam := by
  unfold Vmass71
  exact Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun ℓ _ => by positivity))

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- (7.2) follows from its per-multiplier form. -/
theorem typeI_of_perA (h : PerAStmt) : TypeIPartStmt := by
  classical
  intro θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA N hN hNe
  obtain ⟨C₀, hC₀, x₀, hx₀, hP⟩ := h θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA N hN hNe
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx lam hFam W u v hWJ
  have hx0 : 0 < x := by linarith
  set z := Real.exp (Real.log x ^ ζ')
  set U := x ^ (1 / 10 : ℝ)
  rw [T1_sub_T2_eq (Nat.floor x) z U U _ (F71_support hx0 hWJ), sum_F71_mul hx0 N k lam W u v hWJ]
  have hmain : (1 / Vmass71 k lam) * main71 x N k lam W u v =
      (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
    unfold main71 Gw
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  rw [hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have hV := Vmass71_nonneg k lam
  rcases hV.lt_or_eq with hVpos | hV0
  · have hlam1 : 0 < lam 1 := by
      have hll : 0 < Real.log (Real.log x) := by
        apply Real.log_pos
        have : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
        linarith [one_lt_log_three]
      have := hFam.1
      nlinarith
    have hAdm : Adm k lam := ⟨hlam1, hFam.2.2⟩
    have hinv := sum_inv_le_V hAdm (Aset71 k lam) (fun a ha => (Finset.mem_filter.mp ha).2)
    have hL : 0 ≤ C₀ * x * Real.log x ^ (-A) := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / Vmass71 k lam * |∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
          Gw N W u v a q * (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)|
        ≤ 1 / Vmass71 k lam * ∑ a ∈ Aset71 k lam, C₀ * x * Real.log x ^ (-A) / (a : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro a ha
          exact hP x hx lam hFam W u v hWJ a ha
      _ = 1 / Vmass71 k lam * (C₀ * x * Real.log x ^ (-A) *
            ∑ a ∈ Aset71 k lam, (1 : ℝ) / (a : ℝ)) := by
          rw [Finset.mul_sum (a := C₀ * x * Real.log x ^ (-A))]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ ≤ 1 / Vmass71 k lam * (C₀ * x * Real.log x ^ (-A) * Vmass71 k lam) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hinv hL
      _ = C₀ * x * Real.log x ^ (-A) := by
          field_simp
  · rw [← hV0, div_zero, zero_mul, abs_zero]
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity

end KcShiftP71.TypeI
