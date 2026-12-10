import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Core
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Family
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Count
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Markov
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Bad

namespace KcT111

theorem as_P123 {T : Finset ℕ} {k : ℕ} {x D γ C C₁ K Amax : ℝ} {N : ℤ}
    (hx : 0 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ) (hC₁ : 0 < C₁) (hK : 0 < K)
    (hCC : C₁ ≤ C) (hCK : 2 * C₁ * K ≤ C) (hA1 : 1 ≤ Amax)
    (hmem : ∀ a ∈ T, 1 ≤ a ∧ (a : ℝ) ≤ Amax + 1)
    (hcard : Amax ≤ K * (Real.log (Real.log x)) ^ k * (T.card : ℝ))
    (hcore : ∀ u v : ℕ → ℝ, (∀ a ∈ T, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      ∑ a ∈ T, |Rw x N a (u a) (v a) - KcShiftP71.Sa N a * (v a - u a) / (a : ℝ)| ≤
        C₁ * x * (Real.log x) ^ (-D - γ)) :
    (∀ u v : ℕ → ℝ, (∀ a ∈ T, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      ∑ a ∈ T, |Rw x N a (u a) (v a) - KcShiftP71.Sa N a * (v a - u a) / (a : ℝ)| ≤
        C * x * (Real.log x) ^ (-D - γ)) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
      |∑ a ∈ T, Rw x N a u v - (v - u) * ∑ a ∈ T, KcShiftP71.Sa N a / (a : ℝ)| ≤
        C * x * (Real.log x) ^ (-D - γ)) ∧
    (∃ E : Finset ℕ, E ⊆ T ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
      ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) *
        (T.card : ℝ)) ∧
      ∀ a ∈ T, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
        |Rw x N a u v - KcShiftP71.Sa N a * (v - u) / (a : ℝ)| ≤
          (Real.log x) ^ (-D - γ / 2) * KcShiftP71.Sa N a * x / (a : ℝ)) := by
  have hLpos : 0 < Real.log x := by linarith
  have hP0 : 0 ≤ (Real.log x) ^ (-D - γ) := Real.rpow_nonneg hLpos.le _
  have hQ0 : 0 ≤ (Real.log x) ^ (-(γ / 2)) := Real.rpow_nonneg hLpos.le _
  have hLL0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  have hmono : C₁ * x * (Real.log x) ^ (-D - γ) ≤ C * x * (Real.log x) ^ (-D - γ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hx.le) hP0
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact le_trans (hcore u v huv) hmono
  · intro u v hu huv hv
    have h := hcore (fun _ => u) (fun _ => v) (fun a _ => ⟨hu, huv, hv⟩)
    have eq : ∑ a ∈ T, Rw x N a u v - (v - u) * ∑ a ∈ T, KcShiftP71.Sa N a / (a : ℝ) =
        ∑ a ∈ T, (Rw x N a u v - KcShiftP71.Sa N a * (v - u) / (a : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [eq]
    calc _ ≤ ∑ a ∈ T, |Rw x N a u v - KcShiftP71.Sa N a * (v - u) / (a : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ C₁ * x * (Real.log x) ^ (-D - γ) := h
      _ ≤ C * x * (Real.log x) ^ (-D - γ) := hmono
  · obtain ⟨E, hET, hM, hgood⟩ := markov hx.le
      (fun a u v => |Rw x N a u v - KcShiftP71.Sa N a * (v - u) / (a : ℝ)|)
      (fun a => (Real.log x) ^ (-D - γ / 2) * KcShiftP71.Sa N a * x / (a : ℝ))
      (fun a u v => abs_nonneg _) hcore
    have hM' : ∑ a ∈ E, (Real.log x) ^ (-D - γ / 2) * KcShiftP71.Sa N a * x / (a : ℝ) ≤
        C₁ * x * (Real.log x) ^ (-D - γ) := hM
    have eq1 : ∑ a ∈ E, (Real.log x) ^ (-D - γ / 2) * KcShiftP71.Sa N a * x / (a : ℝ) =
        (x * (Real.log x) ^ (-D - γ / 2)) * ∑ a ∈ E, KcShiftP71.Sa N a / (a : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have eq2 : C₁ * x * (Real.log x) ^ (-D - γ) =
        (x * (Real.log x) ^ (-D - γ / 2)) * (C₁ * (Real.log x) ^ (-(γ / 2))) := by
      have e : (Real.log x) ^ (-D - γ) =
          (Real.log x) ^ (-D - γ / 2) * (Real.log x) ^ (-(γ / 2)) := by
        rw [← Real.rpow_add hLpos]
        congr 1
        ring
      rw [e]
      ring
    rw [eq1, eq2] at hM'
    have hSa : ∑ a ∈ E, KcShiftP71.Sa N a / (a : ℝ) ≤ C₁ * (Real.log x) ^ (-(γ / 2)) :=
      le_of_mul_le_mul_left hM' (mul_pos hx (Real.rpow_pos_of_pos hLpos _))
    have hs1 : ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ C₁ * (Real.log x) ^ (-(γ / 2)) := by
      refine le_trans ?_ hSa
      apply Finset.sum_le_sum
      intro a _
      exact div_le_div_of_nonneg_right (Sa_ge_one N a) (Nat.cast_nonneg a)
    have hcardE : (E.card : ℝ) ≤ 2 * Amax * ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨h1, h2⟩ := hmem a (hET ha)
      have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_one, ← mul_div_assoc, mul_one, le_div_iff₀ ha0, one_mul]
      linarith
    refine ⟨E, hET, le_trans hs1 (mul_le_mul_of_nonneg_right hCC hQ0), ?_, hgood⟩
    have hnn : 0 ≤ (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * (T.card : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg hLL0 _) hQ0) (Nat.cast_nonneg _)
    calc (E.card : ℝ) ≤ 2 * Amax * ∑ a ∈ E, (1 : ℝ) / (a : ℝ) := hcardE
      _ ≤ 2 * Amax * (C₁ * (Real.log x) ^ (-(γ / 2))) :=
          mul_le_mul_of_nonneg_left hs1 (by linarith)
      _ = (2 * C₁ * (Real.log x) ^ (-(γ / 2))) * Amax := by ring
      _ ≤ (2 * C₁ * (Real.log x) ^ (-(γ / 2))) *
            (K * (Real.log (Real.log x)) ^ k * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = (2 * C₁ * K) *
            ((Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * (T.card : ℝ)) := by ring
      _ ≤ C * ((Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hCK hnn
      _ = C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * (T.card : ℝ) := by
          ring

theorem as_first (h1 : KcShiftReg.Cor132SharpStmt) (h2 : KcShiftReg.MassRStmt)
    {D γ θ : ℝ} {k : ℕ} (hD : 0 ≤ D) (hγ : 0 < γ) (hθ0 : 0 < θ) (hθh : θ < 1 / 2)
    (hk : 6 + 4 * (D + γ) < (k : ℝ)) :
    ∃ B₅ : ℝ, 2 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧
        (∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
          ¬ KcShiftReg.badShift x ζ A₀ N.natAbs → ∀ T : Finset ℕ,
          (∀ a : ℕ, a ∈ T ↔
            ((a ∈ Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1) ∧
              mult k B x a) ∧ Nat.Coprime a N.natAbs)) →
          (∀ u v : ℕ → ℝ, (∀ a ∈ T, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
            ∑ a ∈ T, |Rw x N a (u a) (v a) - KcShiftP71.Sa N a * (v a - u a) / (a : ℝ)| ≤
              C * x * (Real.log x) ^ (-D - γ)) ∧
          (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
            |∑ a ∈ T, Rw x N a u v - (v - u) * ∑ a ∈ T, KcShiftP71.Sa N a / (a : ℝ)| ≤
              C * x * (Real.log x) ^ (-D - γ)) ∧
          (∃ E : Finset ℕ, E ⊆ T ∧
            (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
            ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) *
              (T.card : ℝ)) ∧
            ∀ a ∈ T, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
              |Rw x N a u v - KcShiftP71.Sa N a * (v - u) / (a : ℝ)| ≤
                (Real.log x) ^ (-D - γ / 2) * KcShiftP71.Sa N a * x / (a : ℝ))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N →
          (N.natAbs : ℝ) ≤ x ^ θ → ¬ KcShiftReg.badShift x ζ A₀ N.natAbs → ∀ T : Finset ℕ,
          (∀ a : ℕ, a ∈ T ↔
            ((a ∈ Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1) ∧
              mult k B x a) ∧ Nat.Coprime a N.natAbs)) →
          |∑ a ∈ T, KcShiftP71.Sa N a / (a : ℝ) - (Real.log 2) ^ k * KcShiftP71.Ser N| ≤
            ε * (Real.log 2) ^ k * KcShiftP71.Ser N) := by
  obtain ⟨B₅, hB₅, ζ, hζ, hζ1, A₀, hA₀, hcore⟩ := core h1 h2 hD hγ hθ0 hθh hk
  have hk1 : 1 ≤ k := by
    have h : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  refine ⟨B₅, by linarith, ζ, hζ, hζ1, A₀, hA₀, ?_⟩
  intro B hB
  have hB2 : 2 ≤ B := by linarith
  obtain ⟨C₁, hC₁, x₁, hx₁, H⟩ := hcore B hB
  obtain ⟨K, x₂, hK, hx₂, HK⟩ := card_lower hk1 hB2 hθ0 (by linarith : θ < 1)
  have hCK : 0 ≤ 2 * C₁ * K := by positivity
  refine ⟨C₁ + 2 * C₁ * K, by linarith, max (max x₁ x₂) (Real.exp 2),
    le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_, ?_⟩
  · intro x hx N hN hNe hNx hbad T hT
    have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxe : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
    have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
    have hTA : T = KcShiftReg.Aset71R N k (lam B x) := by
      ext a
      rw [hT a, mem_Aset_iff hk1 hB2 hxe N hN a]
    obtain ⟨Hc, -⟩ := H x hx1 N hN hNe hNx hbad
    rw [← hTA] at Hc
    have hexp : 0 ≤ ((7 : ℝ) ^ (k : ℕ) - 1) * B / 3 := by
      have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ (k : ℕ) := one_le_pow₀ (by norm_num)
      have h7' : 0 ≤ (7 : ℝ) ^ (k : ℕ) - 1 := by linarith
      have hB0 : 0 ≤ B := by linarith
      positivity
    have hA1 : 1 ≤ (Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3) :=
      Real.one_le_rpow (by linarith) hexp
    refine as_P123 hxpos (by linarith) hγ hC₁ hK (by linarith) (by linarith) hA1 ?_
      (HK x hx2 N hN hNx T hT) Hc
    intro a ha
    obtain ⟨⟨hr, hm⟩, -⟩ := (hT a).mp ha
    have hr' := Finset.mem_range.mp hr
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3) by linarith)
    have hale : (a : ℝ) ≤
        ((Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    refine ⟨?_, by linarith⟩
    obtain ⟨f, hp, -, hfa⟩ := hm
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hp i).pos)
  · intro ε hε
    refine ⟨max (max (max x₁ x₂) (Real.exp 2)) (Real.exp (Real.exp (C₁ / ε + 1))),
      le_max_left _ _, ?_⟩
    intro x hx N hN hNe hNx hbad T hT
    have hx0 : max (max x₁ x₂) (Real.exp 2) ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0
    have hxe : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx0
    have hxE : Real.exp (Real.exp (C₁ / ε + 1)) ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
    have hL : Real.exp (C₁ / ε + 1) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxE
    have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hL
    have hLL : C₁ / ε + 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hLpos).mpr hL
    have hTA : T = KcShiftReg.Aset71R N k (lam B x) := by
      ext a
      rw [hT a, mem_Aset_iff hk1 hB2 hxe N hN a]
    obtain ⟨-, Hc⟩ := H x hx1 N hN hNe hNx hbad
    rw [← hTA] at Hc
    have hS : 0 ≤ (Real.log 2) ^ k * KcShiftP71.Ser N :=
      mul_nonneg (pow_nonneg (Real.log_nonneg (by norm_num)) _) (KcShiftReg.ser_nonneg N)
    have hdiv : 0 < C₁ / ε := div_pos hC₁ hε
    have hLLpos : 0 < Real.log (Real.log x) := by linarith
    have hce : C₁ / ε * ε = C₁ := div_mul_cancel₀ C₁ hε.ne'
    have hq : C₁ / Real.log (Real.log x) ≤ ε := by
      rw [div_le_iff₀ hLLpos]
      nlinarith [mul_le_mul_of_nonneg_left hLL hε.le]
    calc _ ≤ C₁ * (Real.log 2) ^ k * KcShiftP71.Ser N / Real.log (Real.log x) := Hc
      _ = (C₁ / Real.log (Real.log x)) * ((Real.log 2) ^ k * KcShiftP71.Ser N) := by ring
      _ ≤ ε * ((Real.log 2) ^ k * KcShiftP71.Ser N) := mul_le_mul_of_nonneg_right hq hS
      _ = ε * (Real.log 2) ^ k * KcShiftP71.Ser N := by ring

theorem main (h1 : KcShiftReg.Cor132SharpStmt) (h2 : KcShiftReg.MassRStmt) :
    (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; let msetN := fun (k : ℕ) (B x : ℝ) (N : ℤ) => (mset k B x).filter (fun a => Nat.Coprime a N.natAbs); let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ (D γ θ : ℝ), 0 ≤ D → 0 < γ → 0 < θ → θ < 1 / 2 → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
  ∃ B₅ : ℝ, 2 ≤ B₅ ∧ ∃ ζ : ℝ, 99 / 100 ≤ ζ ∧ ζ < 1 ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
    ((∀ B : ℝ, B₅ ≤ B → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧
        ((∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            (∀ u v : ℕ → ℝ, (∀ a ∈ msetN k B x N, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
              ∑ a ∈ msetN k B x N, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
            (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
              |∑ a ∈ msetN k B x N, Rw x N a u v - (v - u) * ∑ a ∈ msetN k B x N, Sa N a / (a : ℝ)| ≤ C * x * (Real.log x) ^ (-D - γ)) ∧
            (∃ E : Finset ℕ, E ⊆ msetN k B x N ∧ (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-(γ / 2)) ∧
              ((E.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ k * (Real.log x) ^ (-(γ / 2)) * ((msetN k B x N).card : ℝ)) ∧
              ∀ a ∈ msetN k B x N, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
                |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| ≤ (Real.log x) ^ (-D - γ / 2) * Sa N a * x / (a : ℝ))) ∧
         (∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            |∑ a ∈ msetN k B x N, Sa N a / (a : ℝ) - (Real.log 2) ^ k * S N| ≤ ε * (Real.log 2) ^ k * S N)) ∧
     (∀ A : ℝ, 0 < A → ∃ x₂ : ℝ, 3 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x →
        (∀ Y : ℝ, 1 ≤ Y → Y ≤ x → ((@Finset.filter ℕ (bad x ζ A₀) (Classical.decPred (bad x ζ A₀)) (Finset.Icc 1 (Nat.floor Y))).card : ℝ) ≤ Y * (Real.log x) ^ (-A)) ∧
        (∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ x → (∏ p ∈ H.primeFactors, (p : ℝ)) ≤ (Real.log x) ^ A → ¬ bad x ζ A₀ H) ∧
        ((@Finset.filter ℕ (fun l : ℕ => Nat.Prime l ∧ bad x ζ A₀ (2 * l)) (Classical.decPred _) (Finset.Icc 1 (Nat.floor (x / 2)))).card : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 50 : ℝ)))))) := by
  intro mult mset S Sa Rw msetN bad D γ θ hD hγ hθ0 hθh k hk
  obtain ⟨B₅, hB₅, ζ, hζ, hζ1, A₀, hA₀, H⟩ := as_first h1 h2 hD hγ hθ0 hθh hk
  obtain ⟨x₃, hx₃, hnb⟩ := no_bad (ζ := ζ) (by linarith)
  have hmem : ∀ (B x : ℝ) (N : ℤ) (a : ℕ), a ∈ msetN k B x N ↔
      ((a ∈ Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1) ∧
        KcT111.mult k B x a) ∧ Nat.Coprime a N.natAbs) :=
    fun B x N a => Iff.trans Finset.mem_filter
      (and_congr (@Finset.mem_filter ℕ _ (Classical.decPred _) _ a) Iff.rfl)
  refine ⟨B₅, hB₅, ζ, hζ, hζ1, A₀, hA₀, ?_⟩
  intro B hB
  obtain ⟨C, hC, x₀, hx₀, Ha, Hb⟩ := H B hB
  refine ⟨C, hC, x₀, hx₀, ⟨?_, ?_⟩, ?_⟩
  · intro x hx N hN hNe hNx hbad
    exact Ha x hx N hN hNe hNx hbad (msetN k B x N) (hmem B x N)
  · intro ε hε
    obtain ⟨x₁, hx₁, Hε⟩ := Hb ε hε
    exact ⟨x₁, hx₁, fun x hx N hN hNe hNx hbad =>
      Hε x hx N hN hNe hNx hbad (msetN k B x N) (hmem B x N)⟩
  · intro A _
    refine ⟨x₃, hx₃, ?_⟩
    intro x hx
    have nb : ∀ H : ℕ, ¬ bad x ζ A₀ H := fun H => hnb x hx A₀ H
    have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · intro Y hY _
      have h0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
        (s := @Finset.filter ℕ (bad x ζ A₀) (Classical.decPred (bad x ζ A₀))
          (Finset.Icc 1 (Nat.floor Y)))
        (fun H hH => nb H ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ H).mp hH).2))
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hL _)
    · intro H _ _ _
      exact nb H
    · have h0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
        (s := @Finset.filter ℕ (fun l : ℕ => Nat.Prime l ∧ bad x ζ A₀ (2 * l))
          (Classical.decPred _) (Finset.Icc 1 (Nat.floor (x / 2))))
        (fun l hl => nb _ ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ l).mp hl).2.2))
      rw [h0, Nat.cast_zero]
      exact (Real.exp_pos _).le

end KcT111
