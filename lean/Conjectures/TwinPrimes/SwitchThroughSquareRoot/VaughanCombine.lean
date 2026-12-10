import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Range1
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeI
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeIIAux
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeII

open Finset BigOperators
open scoped ComplexConjugate

namespace SwitchSqrt

/-- Combined Vaughan Type I + Type II + prime-power main term expression (monotone in B1). -/
noncomputable def vaughanMainTerms (B₁ B₂ D H U : ℕ) : ℝ :=
  let Mhi : ℝ := (B₁ : ℝ) / (U : ℝ)
  (H : ℝ) * (D : ℝ) * ((U : ℝ) ^ 2) * Real.sqrt (B₂ : ℝ) +
  (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) +
  Real.sqrt (Mhi * (D : ℝ) ^ 3 * (H : ℝ)) +
  Mhi * (D : ℝ) * Real.sqrt (H : ℝ) +
  Real.sqrt (Mhi * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) +
  Mhi * Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) +
  Real.sqrt ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) +
  (D : ℝ) * (H : ℝ) * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))

lemma vaughanMainTerms_nonneg (B₁ B₂ D H U : ℕ) : 0 ≤ vaughanMainTerms B₁ B₂ D H U := by
  unfold vaughanMainTerms
  positivity

lemma vaughanMainTerms_mono_B1 {B₁ B₁' B₂ D H U : ℕ} (hle : B₁ ≤ B₁') :
    vaughanMainTerms B₁ B₂ D H U ≤ vaughanMainTerms B₁' B₂ D H U := by
  unfold vaughanMainTerms
  dsimp only
  have hB : (B₁ : ℝ) ≤ (B₁' : ℝ) := by exact_mod_cast hle
  have hM : (B₁ : ℝ) / (U : ℝ) ≤ (B₁' : ℝ) / (U : ℝ) :=
    div_le_div_of_nonneg_right hB (Nat.cast_nonneg U)
  gcongr

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by
        have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
        linarith
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

private lemma sqrt_sum6_le {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    Real.sqrt (a + b + c + d + e + f) ≤
      Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d + Real.sqrt e + Real.sqrt f := by
  have h1 := sqrt_add_le ha hb
  have h2 := sqrt_add_le (add_nonneg ha hb) hc
  have h3 := sqrt_add_le (add_nonneg (add_nonneg ha hb) hc) hd
  have h4 := sqrt_add_le (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd) he
  have h5 := sqrt_add_le (add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd) he) hf
  linarith

private lemma typeII_sq_to_norm
    {B₁ B₂ D H U N₁ : ℕ} {T : ℝ} {S : ℂ}
    (hB₁ : 1 ≤ B₁) (hT_nn : 0 ≤ T) (hN1_le : (N₁ : ℝ) ≤ (B₁ : ℝ) / (U : ℝ))
    (hsq : ‖S‖ ^ 2 ≤ 2000 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
      ((N₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) +
       (N₁ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (H : ℝ) +
       (N₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
       (N₁ : ℝ) ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
       (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
       (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) :
    ‖S‖ ≤ 45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U := by
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hB₁)
  set Mhi : ℝ := (B₁ : ℝ) / (U : ℝ)
  set K : ℝ := 2000 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10)
  set t1 : ℝ := Mhi * (D : ℝ) ^ 3 * (H : ℝ)
  set t2 : ℝ := Mhi ^ 2 * (D : ℝ) ^ 2 * (H : ℝ)
  set t3 : ℝ := Mhi * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))
  set t4 : ℝ := Mhi ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))
  set t5 : ℝ := (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))
  set t6 : ℝ := (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)
  have ht1_nn : 0 ≤ t1 := by positivity
  have ht2_nn : 0 ≤ t2 := by positivity
  have ht3_nn : 0 ≤ t3 := by positivity
  have ht4_nn : 0 ≤ t4 := by positivity
  have ht5_nn : 0 ≤ t5 := by positivity
  have ht6_nn : 0 ≤ t6 := by positivity
  have hK_nn : 0 ≤ K := by positivity
  have hmono : ‖S‖ ^ 2 ≤ K * (t1 + t2 + t3 + t4 + t5 + t6) := by
    refine hsq.trans (mul_le_mul_of_nonneg_left ?_ hK_nn)
    dsimp only [t1, t2, t3, t4, t5, t6]
    gcongr
  have hrt : ‖S‖ ≤ Real.sqrt K * Real.sqrt (t1 + t2 + t3 + t4 + t5 + t6) := by
    have h1 : ‖S‖ = Real.sqrt (‖S‖ ^ 2) := (Real.sqrt_sq (norm_nonneg S)).symm
    rw [h1, ← Real.sqrt_mul hK_nn]
    exact Real.sqrt_le_sqrt hmono
  have hK_rt : Real.sqrt K ≤ 45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hL1 : (1 : ℝ) ≤ 4 * Real.log (B₁ : ℝ) + 10 := by linarith
    have hLsq : 4 * Real.log (B₁ : ℝ) + 10 ≤ (4 * Real.log (B₁ : ℝ) + 10) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by linarith) hL1
    calc K = 2000 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) := rfl
      _ ≤ 2025 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) ^ 2 :=
          mul_le_mul (by nlinarith [pow_nonneg hT_nn 4]) hLsq (by positivity) (by positivity)
      _ = (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10)) ^ 2 := by ring
  have hsum_rt : Real.sqrt (t1 + t2 + t3 + t4 + t5 + t6) ≤ vaughanMainTerms B₁ B₂ D H U := by
    have h6 : Real.sqrt (t1 + t2 + t3 + t4 + t5 + t6) ≤
        Real.sqrt t1 + Real.sqrt t2 + Real.sqrt t3 + Real.sqrt t4 + Real.sqrt t5 + Real.sqrt t6 :=
      sqrt_sum6_le ht1_nn ht2_nn ht3_nn ht4_nn ht5_nn ht6_nn
    have ht2_eq : Real.sqrt t2 = Mhi * (D : ℝ) * Real.sqrt (H : ℝ) := by
      have : t2 = (Mhi * (D : ℝ)) ^ 2 * (H : ℝ) := by dsimp only [t2]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have ht4_eq : Real.sqrt t4 = Mhi * Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) := by
      have : t4 = Mhi ^ 2 * ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) := by dsimp only [t4]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have ht6_eq : Real.sqrt t6 = (D : ℝ) * (H : ℝ) * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
      have : t6 = ((D : ℝ) * (H : ℝ)) ^ 2 * ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by dsimp only [t6]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsub : Real.sqrt t1 + Real.sqrt t2 + Real.sqrt t3 + Real.sqrt t4 + Real.sqrt t5 + Real.sqrt t6 ≤
        vaughanMainTerms B₁ B₂ D H U := by
      rw [ht2_eq, ht4_eq, ht6_eq]
      unfold vaughanMainTerms
      have h1 : 0 ≤ (H : ℝ) * (D : ℝ) * ((U : ℝ) ^ 2) * Real.sqrt (B₂ : ℝ) := by positivity
      have h2 : 0 ≤ (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) := by positivity
      dsimp only [t1, t3, t5, Mhi]
      linarith
    exact h6.trans hsub
  exact hrt.trans (mul_le_mul hK_rt hsum_rt (Real.sqrt_nonneg _) (by positivity))

/-- Take square root of trilinear_typeII_dyadic_bound, allowing either M2 <= M1 or M1 < M2
via swapping m1 <-> m2, and uniformly bounding max(M1, M2) <= B1 / U. -/
private lemma trilinear_typeII_dyadic_norm_any
    (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H U M₁ M₂ : ℕ) (θ₁ T : ℝ)
    (γ : ℤ → ℂ) (c α β : ℕ → ℂ)
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hB1_lt : B₁ < 2 * A₂)
    (hdisj : Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂))
    (hlen₁ : B₁ - A₁ ≤ k.natAbs * D) (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hU : 2 ≤ U)
    (hU_le_M1 : U ≤ M₁) (hU_le_M2 : U ≤ M₂)
    (hA1_ge : 2 ≤ A₁) (hD_le_A1 : D ≤ A₁) (hH_le_B1 : H ≤ B₁)
    (hT1 : 1 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1) (hc : ∀ q₂ : ℕ, ‖c q₂‖ ≤ 1)
    (hα : ∀ m₁ ∈ Finset.Ioc M₁ (2 * M₁), ‖α m₁‖ ≤ 1)
    (hβ : ∀ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ‖β m₂‖ ≤ 1) :
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      γ h *
      ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁),
        α m₁ *
        ∑ m₂ ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀),
          β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)‖ ≤
      45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U := by
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
  have hT_nn : 0 ≤ T := by linarith
  -- If B1 < M1 * M2, the filter m1 * m2 in (A1, B1] is empty so the sum is 0.
  by_cases hprod : M₁ * M₂ ≤ B₁
  swap
  · have hz : (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        γ h * ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁), α m₁ *
          ∑ m₂ ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀),
            β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
            ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
              c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)) = 0 := by
      apply Finset.sum_eq_zero; intro h _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro m₁ hm₁
      rw [mul_eq_zero]; right
      have hempty : (Finset.Ioc M₂ (2 * M₂)).filter
          (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m₂ hm₂ ⟨hmem, _⟩
        have h1 : M₁ < m₁ := (Finset.mem_Ioc.mp hm₁).1
        have h2 : M₂ < m₂ := (Finset.mem_Ioc.mp hm₂).1
        have h3 : m₁ * m₂ ≤ B₁ := (Finset.mem_Ioc.mp hmem).2
        have h4 : M₁ * M₂ < m₁ * m₂ := Nat.mul_lt_mul'' h1 h2
        omega
      rw [hempty, Finset.sum_empty]
    rw [hz, norm_zero]
    have := vaughanMainTerms_nonneg B₁ B₂ D H U
    positivity
  -- Split into M2 <= M1 (direct) vs M1 < M2 (swap m1 <-> m2).
  have hM1_le_Mhi : (M₁ : ℝ) ≤ (B₁ : ℝ) / (U : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : M₁ * U ≤ M₁ * M₂ := Nat.mul_le_mul_left M₁ hU_le_M2
    exact_mod_cast h1.trans hprod
  have hM2_le_Mhi : (M₂ : ℝ) ≤ (B₁ : ℝ) / (U : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : M₂ * U ≤ M₁ * M₂ := by rw [mul_comm M₁ M₂]; exact Nat.mul_le_mul_left M₂ hU_le_M1
    exact_mod_cast h1.trans hprod
  by_cases hord : M₂ ≤ M₁
  · exact typeII_sq_to_norm (by omega) hT_nn hM1_le_Mhi
      (trilinear_typeII_dyadic_bound k b₀ A₁ B₁ A₂ B₂ D H M₁ M₂ θ₁ T γ c α β
        hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH (by omega) (by omega)
        hord hprod hA1_ge hD_le_A1 hH_le_B1 hT1 hT hγ hc hα hβ)
  · have hord' : M₁ ≤ M₂ := by omega
    have hprod' : M₂ * M₁ ≤ B₁ := by rw [mul_comm]; exact hprod
    have hswap_sum :
        (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          γ h * ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁), α m₁ *
            ∑ m₂ ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀),
              β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
              ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
                c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)) =
        (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          γ h * ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), β m₂ *
            ∑ m₁ ∈ (Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => m₂ * m₁ ∈ Finset.Ioc A₁ B₁ ∧ (m₂ * m₁) % k.natAbs = b₀),
              α m₁ * eC (θ₁ * ((m₂ * m₁ : ℕ) : ℝ)) *
              ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
                c q₂ * kloosPhase (2 * h * k) q₂ (m₂ * m₁)) := by
      apply Finset.sum_congr rfl; intro h _
      congr 1
      calc ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁), α m₁ *
              ∑ m₂ ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀),
                β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
                ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
                  c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)
          = ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁), ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂),
              if m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀ then
                α m₁ * (β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
                  ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
                    c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂))
              else 0 := by
            apply Finset.sum_congr rfl; intro m₁ _
            rw [Finset.mul_sum, Finset.sum_filter]
        _ = ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁),
              if m₂ * m₁ ∈ Finset.Ioc A₁ B₁ ∧ (m₂ * m₁) % k.natAbs = b₀ then
                β m₂ * (α m₁ * eC (θ₁ * ((m₂ * m₁ : ℕ) : ℝ)) *
                  ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
                    c q₂ * kloosPhase (2 * h * k) q₂ (m₂ * m₁))
              else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m₂ _
            apply Finset.sum_congr rfl; intro m₁ _
            rw [mul_comm m₁ m₂]
            split_ifs <;> ring
        _ = _ := by
            apply Finset.sum_congr rfl; intro m₂ _
            rw [Finset.mul_sum, Finset.sum_filter]
    rw [hswap_sum]
    exact typeII_sq_to_norm (by omega) hT_nn hM2_le_Mhi
      (trilinear_typeII_dyadic_bound k b₀ A₁ B₁ A₂ B₂ D H M₂ M₁ θ₁ T γ c β α
        hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH (by omega) (by omega)
        hord' hprod' hA1_ge hD_le_A1 hH_le_B1 hT1 hT hγ hc hβ hα)

/-- Dyadic partition of Ioc U B into pairwise disjoint intervals Ioc (2^i * U) (2 * (2^i * U)). -/
private lemma Ioc_eq_biUnion_dyadic (U B : ℕ) (hU : 1 ≤ U) (_hB : U < B) :
    Finset.Ioc U B =
      (Finset.range (Nat.log 2 B + 1)).biUnion
        (fun i => (Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U))).filter (fun n => n ≤ B)) := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨hUn, hnB⟩
    set q := (n - 1) / U
    have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    set i := Nat.log 2 q
    have hi_le : 2 ^ i ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hi_lt : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hi_rng : i < Nat.log 2 B + 1 := by
      have hq_le_B : q ≤ B := (Nat.div_le_self (n - 1) U).trans (by omega)
      exact Nat.lt_succ_of_le (Nat.log_mono_right hq_le_B)
    refine ⟨i, hi_rng, ⟨?_, ?_⟩, hnB⟩
    · have h1 : 2 ^ i * U ≤ q * U := Nat.mul_le_mul_right U hi_le
      have h2 : q * U ≤ n - 1 := Nat.div_mul_le_self (n - 1) U
      omega
    · have h1 : q + 1 ≤ 2 ^ (i + 1) := hi_lt
      have h2 : n - 1 < (q + 1) * U := by
        have hdm : U * q + (n - 1) % U = n - 1 := Nat.div_add_mod (n - 1) U
        have hlt := Nat.mod_lt (n - 1) (by omega : 0 < U)
        rw [add_mul, one_mul, mul_comm q U]; omega
      have h3 : (q + 1) * U ≤ 2 ^ (i + 1) * U := Nat.mul_le_mul_right U h1
      have h4 : 2 ^ (i + 1) * U = 2 * (2 ^ i * U) := by rw [pow_succ]; ring
      omega
  · rintro ⟨i, _, ⟨hlo, _⟩, hnB⟩
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
    have h2 : U ≤ 2 ^ i * U := Nat.le_mul_of_pos_left U h1
    omega

private lemma dyadic_pairwise_disjoint (U B : ℕ) :
    ((Finset.range (Nat.log 2 B + 1) : Set ℕ)).PairwiseDisjoint
      (fun i => (Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U))).filter (fun n => n ≤ B)) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro n hni hnj
  have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hni).1
  have hj := Finset.mem_Ioc.mp (Finset.mem_filter.mp hnj).1
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
      have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ, mul_comm] at this; exact this
    have hmul : 2 * (2 ^ i * U) ≤ 2 ^ j * U := by
      have := Nat.mul_le_mul_right U hpow; linarith
    omega
  · have hpow : 2 * 2 ^ j ≤ 2 ^ i := by
      have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      rw [pow_succ, mul_comm] at this; exact this
    have hmul : 2 * (2 ^ j * U) ≤ 2 ^ i * U := by
      have := Nat.mul_le_mul_right U hpow; linarith
    omega

/-- Divisor-sum swap for Vaughan decomposition on an AP interval. -/
private lemma vaughan_div_swap
    {A₁ B₁ kabs b₀ : ℕ} (hA₁ : 1 ≤ A₁)
    (D₁ D₂ : Finset ℕ) (f g Φ : ℕ → ℂ) (hD1 : ∀ a ∈ D₁, 1 ≤ a) :
    (∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
      (∑ d ∈ q₁.divisors, if d ∈ D₁ ∧ q₁ / d ∈ D₂ then f d * g (q₁ / d) else 0) * Φ q₁) =
    ∑ a ∈ D₁, f a * ∑ b ∈ D₂.filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
      g b * Φ (a * b) := by
  let Q1 := (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀)
  have h1 : (∑ q₁ ∈ Q1, (∑ d ∈ q₁.divisors, if d ∈ D₁ ∧ q₁ / d ∈ D₂ then f d * g (q₁ / d) else 0) * Φ q₁) =
      ∑ q₁ ∈ Q1, ∑ a ∈ D₁, ∑ b ∈ D₂, if a * b = q₁ then f a * g b * Φ q₁ else 0 := by
    apply Finset.sum_congr rfl; intro q₁ hq₁
    have hq1_pos : 0 < q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega
    rw [Finset.sum_mul]
    have hRHS : ∑ a ∈ D₁, ∑ b ∈ D₂, (if a * b = q₁ then f a * g b * Φ q₁ else 0) =
        ∑ a ∈ D₁, if a ∣ q₁ ∧ q₁ / a ∈ D₂ then f a * g (q₁ / a) * Φ q₁ else 0 := by
      apply Finset.sum_congr rfl; intro a ha
      have ha_pos : 0 < a := hD1 a ha
      by_cases hcond : a ∣ q₁ ∧ q₁ / a ∈ D₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        rw [Finset.sum_eq_single (q₁ / a)]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.mul_div_cancel' hcond.1))]
        · intro b _ hne
          have hneq : a * b ≠ q₁ := by
            intro heq; apply hne
            have : b = q₁ / a := by rw [← heq, Nat.mul_div_cancel_left b ha_pos]
            exact this
          rw [ite_eq_right_of_eq_false _ _ (eq_false hneq)]
        · intro hnot; exact absurd hcond.2 hnot
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        apply Finset.sum_eq_zero; intro b hb
        have hneq : a * b ≠ q₁ := by
          intro heq; apply hcond
          refine ⟨⟨b, heq.symm⟩, ?_⟩
          rw [← heq, Nat.mul_div_cancel_left b ha_pos]; exact hb
        rw [ite_eq_right_of_eq_false _ _ (eq_false hneq)]
    rw [hRHS]
    have hpush : ∑ d ∈ q₁.divisors, (if d ∈ D₁ ∧ q₁ / d ∈ D₂ then f d * g (q₁ / d) else 0) * Φ q₁ =
        ∑ d ∈ q₁.divisors, if d ∈ D₁ ∧ q₁ / d ∈ D₂ then f d * g (q₁ / d) * Φ q₁ else 0 := by
      apply Finset.sum_congr rfl; intro d _; split_ifs <;> simp
    rw [hpush, ← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd1, hd2⟩; exact ⟨hd1, hdvd, hd2⟩
    · rintro ⟨hd1, hdvd, hd2⟩; exact ⟨⟨hdvd, hq1_pos.ne'⟩, hd1, hd2⟩
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro b _
  by_cases hmem : a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    have hQ1 : a * b ∈ Q1 := Finset.mem_filter.mpr hmem
    rw [Finset.sum_eq_single (a * b)]
    · simp [mul_assoc]
    · intro q₁ _ hne; rw [ite_eq_right_of_eq_false _ _ (eq_false hne.symm)]
    · intro hnot; exact absurd hQ1 hnot
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
    apply Finset.sum_eq_zero; intro q₁ hq₁
    have hne : a * b ≠ q₁ := fun heq => hmem (heq ▸ Finset.mem_filter.mp hq₁)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- Dyadic Type II bound for the Vaughan S_II sum. -/
private lemma vaughan_SII_bound
    {k : ℤ} {b₀ A₁ B₁ A₂ B₂ D H U : ℕ} {θ₁ T : ℝ} {γ : ℤ → ℂ} {c : ℕ → ℂ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hB1_lt : B₁ < 2 * A₂)
    (hdisj : Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂))
    (hlen₁ : B₁ - A₁ ≤ k.natAbs * D) (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hU : 2 ≤ U) (hU2_1 : U * U < A₁)
    (hA1_ge : 4 ≤ A₁) (hD_le_A1 : D ≤ A₁) (hH_le_A1 : H ≤ A₁)
    (hlogB1_ge1 : (1 : ℝ) ≤ Real.log (B₁ : ℝ))
    (hT1 : 1 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1) (hc : ∀ q₂ : ℕ, ‖c q₂‖ ≤ 1) :
    let kabs := k.natAbs
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let Q2set := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % kabs = b₀)
    let Φ (h : ℤ) (q₁ : ℕ) : ℂ :=
      eC (θ₁ * (q₁ : ℝ)) * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁
    ‖∑ h ∈ Hset, γ h *
      ∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
        ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
          (vaughanB2 U b : ℂ) * Φ h (a * b)‖ ≤
      ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 * (Real.log (B₁ : ℝ) * T) *
        (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U) := by
  intro kabs Hset Q2set Φ
  have hU_lt_B1 : U < B₁ := by have : U ≤ U * U := Nat.le_mul_self U; omega
  let K_dy := Nat.log 2 B₁ + 1
  let dy (i : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U))).filter (fun n => n ≤ B₁)
  have hcov := Ioc_eq_biUnion_dyadic U B₁ (by omega) hU_lt_B1
  have hpd := dyadic_pairwise_disjoint U B₁
  let block (i j : ℕ) : ℂ :=
    ∑ h ∈ Hset, γ h *
      ∑ a ∈ Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U)),
        (if a ≤ B₁ then (ArithmeticFunction.vonMangoldt a : ℂ) else 0) *
        ∑ b ∈ (Finset.Ioc (2 ^ j * U) (2 * (2 ^ j * U))).filter
            (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
          (if b ≤ B₁ then (vaughanB2 U b : ℂ) else 0) * Φ h (a * b)
  have hSII_eq : (∑ h ∈ Hset, γ h *
        ∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
          ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
            (vaughanB2 U b : ℂ) * Φ h (a * b)) =
      ∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy, block i j := by
    let term (h : ℤ) (i j : ℕ) : ℂ :=
      ∑ a ∈ Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U)),
        (if a ≤ B₁ then (ArithmeticFunction.vonMangoldt a : ℂ) else 0) *
        ∑ b ∈ (Finset.Ioc (2 ^ j * U) (2 * (2 ^ j * U))).filter
            (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
          (if b ≤ B₁ then (vaughanB2 U b : ℂ) else 0) * Φ h (a * b)
    have h1 : ∀ h ∈ Hset,
        (∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
          ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
            (vaughanB2 U b : ℂ) * Φ h (a * b)) =
        ∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy, term h i j := by
      intro h _
      rw [hcov, Finset.sum_biUnion hpd]
      apply Finset.sum_congr rfl; intro i _
      have hstep_a : ∀ a ∈ dy i,
          (ArithmeticFunction.vonMangoldt a : ℂ) *
            ∑ b ∈ ((Finset.range K_dy).biUnion dy).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
              (vaughanB2 U b : ℂ) * Φ h (a * b) =
          ∑ j ∈ Finset.range K_dy, (ArithmeticFunction.vonMangoldt a : ℂ) *
            ∑ b ∈ (Finset.Ioc (2 ^ j * U) (2 * (2 ^ j * U))).filter
                (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
              (if b ≤ B₁ then (vaughanB2 U b : ℂ) else 0) * Φ h (a * b) := by
        intro a _
        rw [Finset.filter_biUnion, Finset.sum_biUnion (fun j₁ hj₁ j₂ hj₂ hne =>
          (hpd hj₁ hj₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        congr 1
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases h1 : b ≤ B₁ <;> by_cases h2 : a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀ <;>
          simp [h1, h2]
      rw [Finset.sum_congr rfl hstep_a, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [dy, term]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      split_ifs <;> simp
    have h2 : (∑ h ∈ Hset, γ h *
          ∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
            ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
              (vaughanB2 U b : ℂ) * Φ h (a * b)) =
        ∑ h ∈ Hset, ∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy, γ h * term h i j := by
      apply Finset.sum_congr rfl; intro h hh
      rw [h1 h hh, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      exact Finset.mul_sum _ _ _
    rw [h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  rw [hSII_eq]
  have hblock_bd : ∀ i ∈ Finset.range K_dy, ∀ j ∈ Finset.range K_dy,
      ‖block i j‖ ≤ (Real.log (B₁ : ℝ) * T) *
        (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U) := by
    intro i _ j _
    have hlog_pos : 0 < Real.log (B₁ : ℝ) := by linarith
    have hT_pos : 0 < T := by linarith
    let α (a : ℕ) : ℂ :=
      if a ≤ B₁ then ((ArithmeticFunction.vonMangoldt a / Real.log (B₁ : ℝ) : ℝ) : ℂ) else 0
    let β (b : ℕ) : ℂ :=
      if b ≤ B₁ then ((vaughanB2 U b / T : ℝ) : ℂ) else 0
    have hblock_scale : block i j = ((Real.log (B₁ : ℝ) * T : ℝ) : ℂ) *
        (∑ h ∈ Hset, γ h *
          ∑ a ∈ Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U)), α a *
            ∑ b ∈ (Finset.Ioc (2 ^ j * U) (2 * (2 ^ j * U))).filter
                (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
              β b * eC (θ₁ * ((a * b : ℕ) : ℝ)) *
                ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (a * b)) := by
      dsimp only [block]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      rw [mul_left_comm ((Real.log (B₁ : ℝ) * T : ℝ) : ℂ) (γ h)]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Complex.ofReal_mul, mul_mul_mul_comm]
      congr 1
      · dsimp only [α]
        by_cases ha : a ≤ B₁
        · simp only [ha, ↓reduceIte]
          have hl : (Real.log (B₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
          rw [Complex.ofReal_div]; field_simp [hl]
        · simp [ha]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        dsimp only [β, Φ]
        by_cases hb : b ≤ B₁
        · simp only [hb, ↓reduceIte]
          have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
          rw [Complex.ofReal_div]; field_simp [ht]
        · simp [hb]
    rw [hblock_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hlog_pos hT_pos)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hU_le1 : U ≤ 2 ^ i * U := Nat.le_mul_of_pos_left U (Nat.one_le_pow i 2 (by norm_num))
    have hU_le2 : U ≤ 2 ^ j * U := Nat.le_mul_of_pos_left U (Nat.one_le_pow j 2 (by norm_num))
    have hα_bd : ∀ a ∈ Finset.Ioc (2 ^ i * U) (2 * (2 ^ i * U)), ‖α a‖ ≤ 1 := by
      intro a _
      dsimp only [α]
      split_ifs with ha
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlog_pos,
          div_le_one hlog_pos]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (by
          by_cases ha0 : a = 0
          · subst ha0; simp; linarith
          · exact Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast ha))
      · simp
    have hβ_bd : ∀ b ∈ Finset.Ioc (2 ^ j * U) (2 * (2 ^ j * U)), ‖β b‖ ≤ 1 := by
      intro b hb
      dsimp only [β]
      split_ifs with hb_le
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
        have hb_pos : 1 ≤ b := by have := (Finset.mem_Ioc.mp hb).1; omega
        have hb_le4 : b ≤ 4 * B₁ ^ 2 := by
          have : B₁ ≤ 4 * B₁ ^ 2 := by nlinarith
          omega
        exact (abs_vaughanB2_le U b).trans (hT b hb_pos hb_le4)
      · simp
    dsimp only [Hset, Q2set, kabs]
    exact trilinear_typeII_dyadic_norm_any k b₀ A₁ B₁ A₂ B₂ D H U (2 ^ i * U) (2 ^ j * U) θ₁ T
      γ c α β hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH hU hU_le1 hU_le2
      (by omega) hD_le_A1 (by omega) hT1 hT hγ hc hα_bd hβ_bd
  calc ‖∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy, block i j‖
      ≤ ∑ i ∈ Finset.range K_dy, ∑ j ∈ Finset.range K_dy, ‖block i j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i ∈ Finset.range K_dy, ∑ _j ∈ Finset.range K_dy,
          ((Real.log (B₁ : ℝ) * T) *
            (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hblock_bd i hi j hj
    _ = ((K_dy : ℝ) ^ 2) * (Real.log (B₁ : ℝ) * T) *
          (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Vaughan decomposition of the Lambda sum into -S_I1 + S_I2 + S_II. -/
private lemma vaughan_split_identity
    {A₁ B₁ kabs b₀ U : ℕ} (hA₁ : 1 ≤ A₁) (hU : 2 ≤ U) (hU2_1 : U * U < A₁)
    (Hset : Finset ℤ) (γ : ℤ → ℂ) (Φ : ℤ → ℕ → ℂ) :
    (∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
      (ArithmeticFunction.vonMangoldt q₁ : ℂ) * Φ h q₁) =
    -(∑ h ∈ Hset, γ h *
        ∑ m₁ ∈ Finset.Icc 1 (U * U), (vaughanA1 U U m₁ : ℂ) *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            ((1 : ℝ) : ℂ) * Φ h (m₁ * m₂)) +
    (∑ h ∈ Hset, γ h *
        ∑ m₁ ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius m₁ : ℝ) : ℂ) *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            (Real.log (m₂ : ℝ) : ℂ) * Φ h (m₁ * m₂)) +
    (∑ h ∈ Hset, γ h *
        ∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
          ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
            (vaughanB2 U b : ℂ) * Φ h (a * b)) := by
  have hper_h : ∀ h ∈ Hset,
      (∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
        (ArithmeticFunction.vonMangoldt q₁ : ℂ) * Φ h q₁) =
      -(∑ m₁ ∈ Finset.Icc 1 (U * U), (vaughanA1 U U m₁ : ℂ) *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            ((1 : ℝ) : ℂ) * Φ h (m₁ * m₂)) +
      (∑ m₁ ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius m₁ : ℝ) : ℂ) *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            (Real.log (m₂ : ℝ) : ℂ) * Φ h (m₁ * m₂)) +
      (∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
          ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
            (vaughanB2 U b : ℂ) * Φ h (a * b)) := by
    intro h _
    have hq1_id : ∀ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
        (ArithmeticFunction.vonMangoldt q₁ : ℂ) * Φ h q₁ =
        -((∑ d ∈ q₁.divisors, if d ∈ Finset.Icc 1 (U * U) ∧ q₁ / d ∈ Finset.Icc 1 B₁ then
            (vaughanA1 U U d : ℂ) * ((1 : ℝ) : ℂ) else 0) * Φ h q₁) +
        (∑ d ∈ q₁.divisors, if d ∈ Finset.Icc 1 U ∧ q₁ / d ∈ Finset.Icc 1 B₁ then
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) * (Real.log ((q₁ / d : ℕ) : ℝ) : ℂ) else 0) * Φ h q₁ +
        (∑ d ∈ q₁.divisors, if d ∈ Finset.Ioc U B₁ ∧ q₁ / d ∈ Finset.Ioc U B₁ then
            (ArithmeticFunction.vonMangoldt d : ℂ) * (vaughanB2 U (q₁ / d) : ℂ) else 0) * Φ h q₁ := by
      intro q₁ hq₁
      have hlo : A₁ < q₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
      have hhi : q₁ ≤ B₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).2
      have hUq : U < q₁ := by have : U ≤ U * U := Nat.le_mul_self U; omega
      have hv := vaughan_identity (U := U) (V := U) (by omega) (by omega) hUq
      have hvC : (ArithmeticFunction.vonMangoldt q₁ : ℂ) =
          -(∑ d ∈ q₁.divisors, if d ≤ U * U then (vaughanA1 U U d : ℂ) else 0) +
          (∑ d ∈ q₁.divisors, if d ≤ U then ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
            (Real.log ((q₁ / d : ℕ) : ℝ) : ℂ) else 0) +
          (∑ d ∈ q₁.divisors, if U < d ∧ U < q₁ / d then
            (ArithmeticFunction.vonMangoldt d : ℂ) * (vaughanB2 U (q₁ / d) : ℂ) else 0) := by
        have hcast := congrArg Complex.ofReal hv
        push_cast at hcast
        refine hcast.trans ?_
        congr 1; congr 1
        · congr 1; apply Finset.sum_congr rfl; intro d _; split_ifs <;> simp
        · apply Finset.sum_congr rfl; intro d _; split_ifs <;> simp
        · apply Finset.sum_congr rfl; intro d _; split_ifs <;> simp
      rw [hvC, add_mul, add_mul, neg_mul]
      congr 1; congr 1
      · congr 2; apply Finset.sum_congr rfl; intro d hd
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        have hq_pos : 1 ≤ q₁ / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hd_pos
        have hq_le : q₁ / d ≤ B₁ := (Nat.div_le_self q₁ d).trans hhi
        simp [Finset.mem_Icc, hd_pos, hq_pos, hq_le]
      · congr 1; apply Finset.sum_congr rfl; intro d hd
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        have hq_pos : 1 ≤ q₁ / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hd_pos
        have hq_le : q₁ / d ≤ B₁ := (Nat.div_le_self q₁ d).trans hhi
        simp [Finset.mem_Icc, hd_pos, hq_pos, hq_le]
      · congr 1; apply Finset.sum_congr rfl; intro d hd
        have hd_le : d ≤ B₁ := (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1).trans hhi
        have hq_le : q₁ / d ≤ B₁ := (Nat.div_le_self q₁ d).trans hhi
        simp [Finset.mem_Ioc, hd_le, hq_le]
    rw [Finset.sum_congr rfl hq1_id, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [vaughan_div_swap hA₁ (Finset.Icc 1 (U * U)) (Finset.Icc 1 B₁)
          (fun d => (vaughanA1 U U d : ℂ)) (fun _ => ((1 : ℝ) : ℂ)) (Φ h)
          (fun a ha => (Finset.mem_Icc.mp ha).1),
        vaughan_div_swap hA₁ (Finset.Icc 1 U) (Finset.Icc 1 B₁)
          (fun d => ((ArithmeticFunction.moebius d : ℝ) : ℂ)) (fun b => (Real.log (b : ℝ) : ℂ)) (Φ h)
          (fun a ha => (Finset.mem_Icc.mp ha).1),
        vaughan_div_swap hA₁ (Finset.Ioc U B₁) (Finset.Ioc U B₁)
          (fun a => (ArithmeticFunction.vonMangoldt a : ℂ)) (fun b => (vaughanB2 U b : ℂ)) (Φ h)
          (fun a ha => by have := (Finset.mem_Ioc.mp ha).1; omega)]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro h hh
  rw [hper_h h hh]; ring

/-- Algebraic assembly of the three Vaughan pieces (-S_I1 + S_I2 + S_II) into the uniform bound. -/
private lemma vaughan_combine_final
    (B₁ B₂ D H U : ℕ) (C₀ : ℝ) (S_I1 S_I2 S_II : ℂ)
    (hB1_ge4 : 4 ≤ B₁) (hB2_ge1 : 1 ≤ B₂)
    (hC0_ge1 : 1 ≤ C₀) (hlogB1_ge1 : 1 ≤ Real.log (B₁ : ℝ))
    (hSI1 : ‖S_I1‖ ≤ 4000 * Real.log (B₁ : ℝ) * (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) *
      Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3))
    (hSI2 : ‖S_I2‖ ≤ 4000 * Real.log (B₁ : ℝ) * (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) *
      Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3))
    (hSII : ‖S_II‖ ≤ ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 *
      (Real.log (B₁ : ℝ) * (C₀ * (B₁ : ℝ) ^ (1 / 5000 : ℝ))) *
      (45 * (C₀ * (B₁ : ℝ) ^ (1 / 5000 : ℝ)) ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) *
        vaughanMainTerms B₁ B₂ D H U)) :
    ‖-S_I1 + S_I2 + S_II‖ ≤
      (100000 * C₀ ^ 3) * (B₁ : ℝ) ^ (1 / 1000 : ℝ) *
        (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 * vaughanMainTerms B₁ B₂ D H U := by
  let T : ℝ := C₀ * (B₁ : ℝ) ^ (1 / 5000 : ℝ)
  set L := Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4
  have hB1_ge1 : (1 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (show 1 ≤ B₁ by omega)
  have hlogB2_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hB2_ge1)
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hB1_pow : (1 : ℝ) ≤ (B₁ : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hB1_ge1 (by norm_num)
  have hT3_le : T ^ 3 ≤ C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) := by
    have heq : T ^ 3 = C₀ ^ 3 * (B₁ : ℝ) ^ (3 / 5000 : ℝ) := by
      dsimp only [T]
      rw [mul_pow, ← Real.rpow_natCast ((B₁ : ℝ) ^ (1 / 5000 : ℝ)) 3,
        ← Real.rpow_mul (Nat.cast_nonneg B₁)]
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hB1_ge1 (by norm_num)) (by positivity)
  have hKdy_le : ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hlog2 := log2_le_two_log B₁ (by omega)
    push_cast; dsimp only [L]; linarith
  have hSI_each : 4000 * Real.log (B₁ : ℝ) * (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) *
        Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) ≤
      4000 * C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by
    have hterm_le : (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) * Real.sqrt (B₂ : ℝ) ≤
        vaughanMainTerms B₁ B₂ D H U := by
      unfold vaughanMainTerms
      have hU2 : ((U * U : ℕ) : ℝ) = (U : ℝ) ^ 2 := by push_cast; ring
      rw [hU2]
      have hrest : 0 ≤ (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) +
          Real.sqrt ((B₁ : ℝ) / (U : ℝ) * (D : ℝ) ^ 3 * (H : ℝ)) +
          (B₁ : ℝ) / (U : ℝ) * (D : ℝ) * Real.sqrt (H : ℝ) +
          Real.sqrt ((B₁ : ℝ) / (U : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) +
          (B₁ : ℝ) / (U : ℝ) * Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) +
          Real.sqrt ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) +
          (D : ℝ) * (H : ℝ) * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by positivity
      linarith
    have hlog_prod : Real.log (B₁ : ℝ) * (Real.log (B₂ : ℝ) + 3) ≤ L ^ 4 := by
      have h1 : Real.log (B₁ : ℝ) ≤ L := by dsimp only [L]; linarith
      have h2 : Real.log (B₂ : ℝ) + 3 ≤ L := by dsimp only [L]; linarith
      have h3 : Real.log (B₁ : ℝ) * (Real.log (B₂ : ℝ) + 3) ≤ L ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) hL_pos.le
      have h4 : L ^ 2 ≤ L ^ 4 := by
        have hL1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
        calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
          _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hL1 (sq_nonneg L)
          _ = L ^ 4 := by ring
      linarith
    have hC3 : (1 : ℝ) ≤ C₀ ^ 3 := one_le_pow₀ hC0_ge1
    have hC3B1 : (1 : ℝ) ≤ C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hC3 hB1_pow
    calc 4000 * Real.log (B₁ : ℝ) * (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) *
            Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3)
        = 4000 * (Real.log (B₁ : ℝ) * (Real.log (B₂ : ℝ) + 3)) *
            ((H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) * Real.sqrt (B₂ : ℝ)) := by ring
      _ ≤ 4000 * (C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4) * vaughanMainTerms B₁ B₂ D H U := by
          apply mul_le_mul _ hterm_le (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc Real.log (B₁ : ℝ) * (Real.log (B₂ : ℝ) + 3) ≤ L ^ 4 := hlog_prod
            _ ≤ (C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ)) * L ^ 4 :=
                le_mul_of_one_le_left (by positivity) hC3B1
            _ = C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 := by ring
      _ = 4000 * C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by ring
  have hSII_final : ‖S_II‖ ≤ 720 * C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 *
      vaughanMainTerms B₁ B₂ D H U := by
    have hL4 : ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 * Real.log (B₁ : ℝ) * (4 * Real.log (B₁ : ℝ) + 10) ≤
        16 * L ^ 4 := by
      have h1 : ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hKdy_le 2
      have h2 : Real.log (B₁ : ℝ) ≤ L := by dsimp only [L]; linarith
      have h3 : 4 * Real.log (B₁ : ℝ) + 10 ≤ 4 * L := by dsimp only [L]; linarith
      calc ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 * Real.log (B₁ : ℝ) * (4 * Real.log (B₁ : ℝ) + 10)
          ≤ (2 * L) ^ 2 * L * (4 * L) :=
            mul_le_mul (mul_le_mul h1 h2 (by linarith) (by positivity)) h3 (by linarith) (by positivity)
        _ = 16 * L ^ 4 := by ring
    calc ‖S_II‖ ≤ ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 * (Real.log (B₁ : ℝ) * T) *
            (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U) := hSII
      _ = 45 * T ^ 3 * (((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 * Real.log (B₁ : ℝ) * (4 * Real.log (B₁ : ℝ) + 10)) *
            vaughanMainTerms B₁ B₂ D H U := by ring
      _ ≤ 45 * (C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ)) * (16 * L ^ 4) * vaughanMainTerms B₁ B₂ D H U := by
          apply mul_le_mul_of_nonneg_right _ (vaughanMainTerms_nonneg _ _ _ _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT3_le (by norm_num)) hL4 (by positivity) (by positivity)
      _ = 720 * C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by ring
  have htri : ‖-S_I1 + S_I2 + S_II‖ ≤ ‖S_I1‖ + ‖S_I2‖ + ‖S_II‖ := by
    calc ‖-S_I1 + S_I2 + S_II‖ ≤ ‖-S_I1 + S_I2‖ + ‖S_II‖ := norm_add_le _ _
      _ ≤ (‖-S_I1‖ + ‖S_I2‖) + ‖S_II‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖S_I1‖ + ‖S_I2‖ + ‖S_II‖ := by rw [norm_neg]
  have hnn : 0 ≤ C₀ ^ 3 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by
    have := vaughanMainTerms_nonneg B₁ B₂ D H U; positivity
  linarith [htri, hSI1, hSI2, hSI_each, hSII_final]

/-- Vaughan trilinear Kloosterman sum bound for the von Mangoldt function Lambda(q1). -/
theorem vaughan_trilinear_vonMangoldt_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H U : ℕ) (θ₁ : ℝ) (γ : ℤ → ℂ) (c : ℕ → ℂ),
      1 ≤ k.natAbs → b₀ < k.natAbs → Nat.Coprime b₀ k.natAbs →
      A₁ < B₁ → A₂ < B₂ → B₁ < 2 * A₂ →
      Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂) →
      B₁ - A₁ ≤ k.natAbs * D → B₂ - A₂ ≤ k.natAbs * D →
      1 ≤ D → 1 ≤ H → 2 ≤ U → U * U < A₁ → U * U < A₂ →
      k.natAbs < A₂ → 2 * H * k.natAbs < A₂ →
      4 ≤ A₁ → 4 ≤ A₂ → D ≤ A₁ → D ≤ A₂ → H ≤ A₁ →
      (H : ℝ) * (k.natAbs : ℝ) ^ 2 * (D : ℝ) ≤ (A₁ : ℝ) ^ 2 * (A₂ : ℝ) →
      (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ q₂ : ℕ, ‖c q₂‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        γ h *
        ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % k.natAbs = b₀),
          (ArithmeticFunction.vonMangoldt q₁ : ℂ) * eC (θ₁ * (q₁ : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ q₁‖ ≤
        C * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms B₁ B₂ D H U := by
  obtain ⟨Cτ, hCτ_pos, hCτ⟩ := tau_le_const_rpow (1 / 10000 : ℝ) (by norm_num)
  let C₀ : ℝ := max 1 (4 * Cτ)
  have hC0_ge1 : 1 ≤ C₀ := le_max_left _ _
  refine ⟨100000 * C₀ ^ 3, by positivity, ?_⟩
  intro k b₀ A₁ B₁ A₂ B₂ D H U θ₁ γ c
    hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH hU hU2_1 hU2_2
    hk_lt h2Hk_lt hA1_ge hA2_ge hD_le_A1 hD_le_A2 hH_le_A1 hvar_small hγ hc
  let kabs : ℕ := k.natAbs
  let Hset : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let Q2set : Finset ℕ := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % kabs = b₀)
  let Φ (h : ℤ) (q₁ : ℕ) : ℂ :=
    eC (θ₁ * (q₁ : ℝ)) * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁
  have hB1_ge5 : 5 ≤ B₁ := by omega
  have hB2_ge5 : 5 ≤ B₂ := by omega
  have hlogB1_ge1 : (1 : ℝ) ≤ Real.log (B₁ : ℝ) := by
    have h3 : Real.exp 1 ≤ (B₁ : ℝ) := by
      have := Real.exp_one_lt_d9
      have h5 : (5 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_ge5
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogB2_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
  -- Apply vaughan_identity (U, U) to every q1 in (A1, B1] (since U < U*U < A1 < q1).
  let S_I1 : ℂ :=
    ∑ h ∈ Hset, γ h *
      ∑ m₁ ∈ Finset.Icc 1 (U * U), (vaughanA1 U U m₁ : ℂ) *
        ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
          ((1 : ℝ) : ℂ) * Φ h (m₁ * m₂)
  let S_I2 : ℂ :=
    ∑ h ∈ Hset, γ h *
      ∑ m₁ ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius m₁ : ℝ) : ℂ) *
        ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
          (Real.log (m₂ : ℝ) : ℂ) * Φ h (m₁ * m₂)
  let S_II : ℂ :=
    ∑ h ∈ Hset, γ h *
      ∑ a ∈ Finset.Ioc U B₁, (ArithmeticFunction.vonMangoldt a : ℂ) *
        ∑ b ∈ (Finset.Ioc U B₁).filter (fun b => a * b ∈ Finset.Ioc A₁ B₁ ∧ (a * b) % kabs = b₀),
          (vaughanB2 U b : ℂ) * Φ h (a * b)
  -- Split the target sum into -S_I1 + S_I2 + S_II.
  have hsplit_vaughan :
      (∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
        (ArithmeticFunction.vonMangoldt q₁ : ℂ) * Φ h q₁) = -S_I1 + S_I2 + S_II :=
    vaughan_split_identity (by omega) hU hU2_1 Hset γ Φ
  have htarget_eq :
      (∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
        (ArithmeticFunction.vonMangoldt q₁ : ℂ) * eC (θ₁ * (q₁ : ℝ)) *
          ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁) =
      ∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
        (ArithmeticFunction.vonMangoldt q₁ : ℂ) * Φ h q₁ := by
    apply Finset.sum_congr rfl; intro h _; congr 1
    apply Finset.sum_congr rfl; intro q₁ _; dsimp only [Φ]; ring
  change ‖∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
      (ArithmeticFunction.vonMangoldt q₁ : ℂ) * eC (θ₁ * (q₁ : ℝ)) *
        ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁‖ ≤ _
  rw [htarget_eq, hsplit_vaughan]
  -- Bound S_I1 and S_I2 via trilinear_typeI_bound.
  have hSI1 : ‖S_I1‖ ≤ 4000 * Real.log (B₁ : ℝ) * (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) *
      Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
    have hU2_pos : 1 ≤ U * U := Nat.mul_pos (by omega) (by omega)
    have h1 := trilinear_typeI_bound k b₀ A₁ B₁ A₂ B₂ D H (U * U) θ₁ (Real.log (B₁ : ℝ)) 1
      γ c (fun m₁ => (vaughanA1 U U m₁ : ℂ)) (fun _ => (1 : ℝ))
      hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH hU2_pos hU2_2 hk_lt h2Hk_lt
      (by omega) (by omega) hD_le_A2 hvar_small (by linarith) (by norm_num) hγ hc
      (fun m₁ hm₁ => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hm1_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
        have hm1_le : m₁ ≤ B₁ := (Finset.mem_Icc.mp hm₁).2.trans (by omega)
        exact (abs_vaughanA1_le U U m₁ hm1_pos).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hm1_le)))
      (fun _ => by norm_num) (fun _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    have hrew : S_I1 = ∑ h ∈ Hset, γ h *
        ∑ m₁ ∈ Finset.Icc 1 (U * U), (vaughanA1 U U m₁ : ℂ) *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            ((1 : ℝ) : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
              ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂) := by
      dsimp only [S_I1]; apply Finset.sum_congr rfl; intro h _; congr 1
      apply Finset.sum_congr rfl; intro m₁ _; congr 1
      apply Finset.sum_congr rfl; intro m₂ _; dsimp only [Φ]; ring
    rw [hrew]; dsimp only [Hset, Q2set, kabs]
    exact h1.trans_eq (by ring)
  have hSI2 : ‖S_I2‖ ≤ 4000 * Real.log (B₁ : ℝ) * (H : ℝ) * (D : ℝ) * ((U * U : ℕ) : ℝ) *
      Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
    have hU_lt2 : U < A₂ := by have : U ≤ U * U := Nat.le_mul_self U; omega
    have h1 := trilinear_typeI_bound k b₀ A₁ B₁ A₂ B₂ D H U θ₁ 1 (Real.log (B₁ : ℝ))
      γ c (fun m₁ => ((ArithmeticFunction.moebius m₁ : ℝ) : ℂ)) (fun m₂ => Real.log (m₂ : ℝ))
      hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH (by omega) hU_lt2 hk_lt h2Hk_lt
      (by omega) (by omega) hD_le_A2 hvar_small (by norm_num) (by linarith) hγ hc
      (fun m₁ _ => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m₁))
      (fun n => by
        by_cases hn : n = 0
        · subst hn; simp
        · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      (fun n hn => Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        (by exact_mod_cast (Finset.mem_Icc.mp hn).2))
      (fun n₁ n₂ h1 h12 _ => Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h12))
    have hrew : S_I2 = ∑ h ∈ Hset, γ h *
        ∑ m₁ ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius m₁ : ℝ) : ℂ) *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            (Real.log (m₂ : ℝ) : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
              ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂) := by
      dsimp only [S_I2]; apply Finset.sum_congr rfl; intro h _; congr 1
      apply Finset.sum_congr rfl; intro m₁ _; congr 1
      apply Finset.sum_congr rfl; intro m₂ _; dsimp only [Φ]; ring
    have hU_le_U2 : (U : ℝ) ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self U
    have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := by linarith
    rw [hrew]; dsimp only [Hset, Q2set, kabs]
    refine h1.trans ?_
    rw [mul_one]; gcongr
  -- Bound S_II via dyadic decomposition and trilinear_typeII_dyadic_norm_any.
  let T : ℝ := C₀ * (B₁ : ℝ) ^ (1 / 5000 : ℝ)
  have hB1_ge1 : (1 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (show 1 ≤ B₁ by omega)
  have hT1 : 1 ≤ T := by
    have hpow : (1 : ℝ) ≤ (B₁ : ℝ) ^ (1 / 5000 : ℝ) := Real.one_le_rpow hB1_ge1 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hC0_ge1 hpow
  have hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T := by
    intro n hn1 hnle
    have h1 := hCτ n hn1
    have h2 : (n : ℝ) ^ (1 / 10000 : ℝ) ≤ 4 * (B₁ : ℝ) ^ (1 / 5000 : ℝ) := by
      have hnR : (n : ℝ) ≤ 4 * (B₁ : ℝ) ^ 2 := by exact_mod_cast hnle
      calc (n : ℝ) ^ (1 / 10000 : ℝ)
          ≤ (4 * (B₁ : ℝ) ^ 2) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hnR (by norm_num)
        _ = (4 : ℝ) ^ (1 / 10000 : ℝ) * ((B₁ : ℝ) ^ (2 : ℝ)) ^ (1 / 10000 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_two]
        _ = (4 : ℝ) ^ (1 / 10000 : ℝ) * (B₁ : ℝ) ^ (1 / 5000 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg B₁)]; norm_num
        _ ≤ 4 * (B₁ : ℝ) ^ (1 / 5000 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : (4 : ℝ) ^ (1 / 10000 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            simpa using this
    calc ((Nat.divisors n).card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 10000 : ℝ) := h1
      _ ≤ Cτ * (4 * (B₁ : ℝ) ^ (1 / 5000 : ℝ)) := mul_le_mul_of_nonneg_left h2 hCτ_pos.le
      _ = (4 * Cτ) * (B₁ : ℝ) ^ (1 / 5000 : ℝ) := by ring
      _ ≤ C₀ * (B₁ : ℝ) ^ (1 / 5000 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hSII : ‖S_II‖ ≤ ((Nat.log 2 B₁ + 1 : ℕ) : ℝ) ^ 2 * (Real.log (B₁ : ℝ) * T) *
      (45 * T ^ 2 * (4 * Real.log (B₁ : ℝ) + 10) * vaughanMainTerms B₁ B₂ D H U) :=
    vaughan_SII_bound hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH hU hU2_1
      hA1_ge hD_le_A1 hH_le_A1 hlogB1_ge1 hT1 hT hγ hc
  exact vaughan_combine_final B₁ B₂ D H U C₀ S_I1 S_I2 S_II (by omega) (by omega)
    hC0_ge1 hlogB1_ge1 hSI1 hSI2 hSII

/-- Vaughan trilinear Kloosterman sum bound for primes q1 in (A1, B1], deduced from
vaughan_trilinear_vonMangoldt_bound via prime_power_not_prime_sum_le and Abel summation. -/
theorem vaughan_trilinear_prime_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H U : ℕ) (θ₁ : ℝ) (γ : ℤ → ℂ) (c : ℕ → ℂ),
      1 ≤ k.natAbs → b₀ < k.natAbs → Nat.Coprime b₀ k.natAbs →
      A₁ < B₁ → A₂ < B₂ → B₁ < 2 * A₂ →
      Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂) →
      B₁ - A₁ ≤ k.natAbs * D → B₂ - A₂ ≤ k.natAbs * D →
      1 ≤ D → 1 ≤ H → 2 ≤ U → U * U < A₁ → U * U < A₂ →
      k.natAbs < A₂ → 2 * H * k.natAbs < A₂ →
      4 ≤ A₁ → 4 ≤ A₂ → D ≤ A₁ → D ≤ A₂ → H ≤ A₁ →
      (H : ℝ) * (k.natAbs : ℝ) ^ 2 * (D : ℝ) ≤ (A₁ : ℝ) ^ 2 * (A₂ : ℝ) →
      (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ q₂ : ℕ, ‖c q₂‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        γ h *
        ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % k.natAbs = b₀),
          eC (θ₁ * (q₁ : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ q₁‖ ≤
        C * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms B₁ B₂ D H U := by
  obtain ⟨Cv, hCv_pos, hCv⟩ := vaughan_trilinear_vonMangoldt_bound
  refine ⟨2 * Cv + 32, by positivity, ?_⟩
  intro k b₀ A₁ B₁ A₂ B₂ D H U θ₁ γ c
    hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂ hD hH hU hU2_1 hU2_2
    hk_lt h2Hk_lt hA1_ge hA2_ge hD_le_A1 hD_le_A2 hH_le_A1 hvar_small hγ hc
  let kabs : ℕ := k.natAbs
  let Hset : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let Q2set : Finset ℕ := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % kabs = b₀)
  let G (q₁ : ℕ) : ℂ :=
    eC (θ₁ * (q₁ : ℝ)) * ∑ h ∈ Hset, γ h * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁
  -- Rewrite the prime sum as sum_{q1} 1_{prime}(q1) G(q1), compare with (Lambda(q1)/log q1) G(q1).
  have hprime_rew :
      (∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀),
        eC (θ₁ * (q₁ : ℝ)) * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁) =
      ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀), G q₁ := by
    have hmul_in : ∀ h ∈ Hset,
        γ h * ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀),
          eC (θ₁ * (q₁ : ℝ)) * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁ =
        ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀),
          γ h * (eC (θ₁ * (q₁ : ℝ)) * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁) := fun h _ =>
      Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hmul_in, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₁ _
    dsimp only [G]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _; ring
  rw [hprime_rew]
  let S_lam : ℂ :=
    ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁ % kabs = b₀),
      ((ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ) : ℝ) : ℂ) * G q₁
  let S_pp : ℂ :=
    ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => ¬ q₁.Prime ∧ q₁ % kabs = b₀),
      ((ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ) : ℝ) : ℂ) * G q₁
  have hdiff : ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀), G q₁ =
      S_lam - S_pp := by
    have hsplit : S_lam =
        (∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀),
          ((ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ) : ℝ) : ℂ) * G q₁) + S_pp := by
      dsimp only [S_lam, S_pp]
      rw [← Finset.sum_union]
      · congr 1; ext q₁; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro q₁ h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hpr_eq : (∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀),
          ((ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ) : ℝ) : ℂ) * G q₁) =
        ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀), G q₁ := by
      apply Finset.sum_congr rfl; intro q₁ hq₁
      have hpr : q₁.Prime := (Finset.mem_filter.mp hq₁).2.1
      have hlog_pos : 0 < Real.log (q₁ : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, div_self hlog_pos.ne']
      simp
    rw [hsplit, hpr_eq]; ring
  rw [hdiff]
  -- Bound ||S_pp|| via prime_power_not_prime_sum_le and ||G q1|| <= 4 * H * D.
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
      intro h hh; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc' : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc'
  have hQ2_card : (Q2set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have hsub : Q2set ⊆ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀) := fun q₂ hq₂ =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₂).1, (Finset.mem_filter.mp hq₂).2.2⟩
    have h1 : ((Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀)).card ≤ apLen A₂ B₂ kabs b₀ := by
      rw [filter_Ioc_mod_eq_image_range A₂ B₂ kabs b₀ hk hb₀]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h2 : apLen A₂ B₂ kabs b₀ ≤ 2 * D := by
      have ha := apLen_le A₂ B₂ kabs b₀ hk
      have hb : (B₂ - A₂) / kabs ≤ D := by
        calc (B₂ - A₂) / kabs ≤ (kabs * D) / kabs := Nat.div_le_div_right hlen₂
          _ = D := Nat.mul_div_cancel_left D (by omega)
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans (h1.trans h2)
  have hG_bd : ∀ q₁ : ℕ, ‖G q₁‖ ≤ 4 * (H : ℝ) * (D : ℝ) := by
    intro q₁
    dsimp only [G]
    rw [norm_mul, norm_eC, one_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ Hset, ‖γ h * ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁‖
        ≤ ∑ _h ∈ Hset, (2 * (D : ℝ)) := by
          apply Finset.sum_le_sum; intro h _
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hγ h)).trans ?_
          refine (norm_sum_le _ _).trans ?_
          calc ∑ q₂ ∈ Q2set, ‖c q₂ * kloosPhase (2 * h * k) q₂ q₁‖
              ≤ ∑ _q₂ ∈ Q2set, (1 : ℝ) := by
                apply Finset.sum_le_sum; intro q₂ _
                rw [norm_mul]
                exact (mul_le_of_le_one_left (norm_nonneg _) (hc q₂)).trans (norm_kloosPhase_le _ _ _)
            _ = (Q2set.card : ℝ) := by simp
            _ ≤ 2 * (D : ℝ) := hQ2_card
      _ = (Hset.card : ℝ) * (2 * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (H : ℝ)) * (2 * (D : ℝ)) := mul_le_mul_of_nonneg_right hH_card (by positivity)
      _ = 4 * (H : ℝ) * (D : ℝ) := by ring
  have hSpp_bd : ‖S_pp‖ ≤ 16 * (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) * Real.log (B₁ : ℝ) := by
    dsimp only [S_pp]
    have hsub : (Finset.Ioc A₁ B₁).filter (fun q₁ => ¬ q₁.Prime ∧ q₁ % kabs = b₀) ⊆
        (Finset.Ioc 0 B₁).filter (fun q₁ => ¬ q₁.Prime) := by
      intro q₁ hq₁
      obtain ⟨hIoc, hnp, _⟩ := Finset.mem_filter.mp hq₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hIoc).1; omega,
        (Finset.mem_Ioc.mp hIoc).2⟩, hnp⟩
    calc ‖∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => ¬ q₁.Prime ∧ q₁ % kabs = b₀),
            ((ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ) : ℝ) : ℂ) * G q₁‖
        ≤ ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => ¬ q₁.Prime ∧ q₁ % kabs = b₀),
            (ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ)) * (4 * (H : ℝ) * (D : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
          have hq1_gt : 4 < q₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega
          have hlog_pos : 0 < Real.log (q₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q₁ by omega))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)]
          exact mul_le_mul_of_nonneg_left (hG_bd q₁) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
      _ ≤ ∑ q₁ ∈ (Finset.Ioc 0 B₁).filter (fun q₁ => ¬ q₁.Prime),
            (ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ)) * (4 * (H : ℝ) * (D : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q₁ _ _ => by
            have hlog_nn : 0 ≤ Real.log (q₁ : ℝ) := by
              by_cases h0 : q₁ = 0; · subst h0; simp
              · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ q₁ by omega))
            exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_nn) (by positivity))
      _ = (∑ q₁ ∈ (Finset.Ioc 0 B₁).filter (fun q₁ => ¬ q₁.Prime),
            ArithmeticFunction.vonMangoldt q₁ / Real.log (q₁ : ℝ)) * (4 * (H : ℝ) * (D : ℝ)) := by
          rw [Finset.sum_mul]
      _ ≤ (4 * Real.sqrt (B₁ : ℝ) * Real.log (B₁ : ℝ)) * (4 * (H : ℝ) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (prime_power_not_prime_sum_le B₁ (by omega)) (by positivity)
      _ = 16 * (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) * Real.log (B₁ : ℝ) := by ring
  -- Bound ||S_lam|| via abel_Ioc_norm_le and vaughan_trilinear_vonMangoldt_bound on every subinterval (A1, j].
  let M_v : ℝ := Cv * (B₁ : ℝ) ^ (1 / 1000 : ℝ) *
    (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 * vaughanMainTerms B₁ B₂ D H U
  have hSlam_bd : ‖S_lam‖ ≤ 2 * M_v := by
    let f (q₁ : ℕ) : ℂ :=
      if A₁ < q₁ ∧ q₁ % kabs = b₀ then (ArithmeticFunction.vonMangoldt q₁ : ℂ) * G q₁ else 0
    let w (q₁ : ℕ) : ℝ := 1 / Real.log (q₁ : ℝ)
    have hSlam_eq : S_lam = ∑ q₁ ∈ Finset.Ioc A₁ B₁, (w q₁ : ℂ) * f q₁ := by
      dsimp only [S_lam, f, w]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro q₁ hq₁
      have hlo : A₁ < q₁ := (Finset.mem_Ioc.mp hq₁).1
      by_cases hmod : q₁ % kabs = b₀
      · simp only [hlo, hmod, and_self, ↓reduceIte]
        push_cast; ring
      · simp only [hlo, hmod, true_and, ↓reduceIte, mul_zero]
    rw [hSlam_eq]
    have hpref : ∀ j : ℕ, A₁ ≤ j → j ≤ B₁ → ‖∑ q₁ ∈ Finset.Ioc 0 j, f q₁‖ ≤ M_v := by
      intro j hjA hjB
      by_cases heq : j = A₁
      · rw [heq]
        have hz : ∑ q₁ ∈ Finset.Ioc 0 A₁, f q₁ = 0 := by
          apply Finset.sum_eq_zero; intro q₁ hq₁
          have hle := (Finset.mem_Ioc.mp hq₁).2
          dsimp only [f]; simp [show ¬ A₁ < q₁ by omega]
        rw [hz, norm_zero]
        have hlogB1 : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
        have hlogB2 : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
        have := vaughanMainTerms_nonneg B₁ B₂ D H U
        positivity
      · have hAj : A₁ < j := by omega
        have hrew_j : ∑ q₁ ∈ Finset.Ioc 0 j, f q₁ =
            ∑ h ∈ Hset, γ h * ∑ q₁ ∈ (Finset.Ioc A₁ j).filter (fun q₁ => q₁ % kabs = b₀),
              (ArithmeticFunction.vonMangoldt q₁ : ℂ) * eC (θ₁ * (q₁ : ℝ)) *
              ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁ := by
          have h1 : ∑ q₁ ∈ Finset.Ioc 0 j, f q₁ =
              ∑ q₁ ∈ (Finset.Ioc A₁ j).filter (fun q₁ => q₁ % kabs = b₀),
                (ArithmeticFunction.vonMangoldt q₁ : ℂ) * G q₁ := by
            dsimp only [f]
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext q₁; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
          rw [h1]
          have h2 : ∀ q₁, (ArithmeticFunction.vonMangoldt q₁ : ℂ) * G q₁ =
              ∑ h ∈ Hset, γ h * ((ArithmeticFunction.vonMangoldt q₁ : ℂ) * eC (θ₁ * (q₁ : ℝ)) *
                ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ q₁) := by
            intro q₁; dsimp only [G]; rw [← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro h _; ring
          simp_rw [h2]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          rw [← Finset.mul_sum]
        rw [hrew_j]
        have hdisj_j : Disjoint (Finset.Ioc A₁ j) (Finset.Ioc A₂ B₂) :=
          hdisj.mono_left (Finset.Ioc_subset_Ioc_right hjB)
        have hvj := hCv k b₀ A₁ j A₂ B₂ D H U θ₁ γ c
          hk hb₀ hcop_b₀ hAj hAB₂ (by omega) hdisj_j (by omega) hlen₂
          hD hH hU hU2_1 hU2_2 hk_lt h2Hk_lt hA1_ge hA2_ge hD_le_A1 hD_le_A2 hH_le_A1
          hvar_small hγ hc
        refine hvj.trans ?_
        have hjB_R : (j : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hjB
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hlog_j : Real.log (j : ℝ) ≤ Real.log (B₁ : ℝ) := Real.log_le_log hj_pos hjB_R
        have hlog_j_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
        have hlog_B2_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
        have hpow_j : (j : ℝ) ^ (1 / 1000 : ℝ) ≤ (B₁ : ℝ) ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg j) hjB_R (by norm_num)
        have hL4_j : (Real.log (j : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 ≤
            (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 4
        have hv_j : vaughanMainTerms j B₂ D H U ≤ vaughanMainTerms B₁ B₂ D H U :=
          vaughanMainTerms_mono_B1 hjB
        have hv_j_nn : 0 ≤ vaughanMainTerms j B₂ D H U := vaughanMainTerms_nonneg j B₂ D H U
        dsimp only [M_v]
        gcongr
    have hab := abel_Ioc_norm_le hAB₁ f w
      (fun i hi _ => by
        dsimp only [w]
        have : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
        positivity)
      (fun i hi _ => by
        dsimp only [w]
        have h1 : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
        have h2 : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast Nat.le_succ i)
        exact one_div_le_one_div_of_le h1 h2)
      hpref
    have hw_le1 : w (A₁ + 1) ≤ 1 := by
      dsimp only [w]
      have hge : (1 : ℝ) ≤ Real.log ((A₁ + 1 : ℕ) : ℝ) := by
        have h3 : Real.exp 1 ≤ ((A₁ + 1 : ℕ) : ℝ) := by
          have := Real.exp_one_lt_d9; have h5 : (5 : ℝ) ≤ ((A₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ A₁ + 1 by omega)
          linarith
        have := Real.log_le_log (Real.exp_pos 1) h3
        rwa [Real.log_exp] at this
      exact (one_div_le_one_div_of_le (by norm_num) hge).trans (by norm_num)
    have hMv_nn : 0 ≤ M_v := by
      have hlogB1 : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
      have hlogB2 : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
      have := vaughanMainTerms_nonneg B₁ B₂ D H U; positivity
    exact hab.trans (by
      calc 2 * w (A₁ + 1) * M_v ≤ 2 * 1 * M_v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le1 (by norm_num)) hMv_nn
        _ = 2 * M_v := by ring)
  -- Final triangle inequality ||S_lam - S_pp|| <= ||S_lam|| + ||S_pp||.
  have hB1_pow : (1 : ℝ) ≤ (B₁ : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ B₁ by omega)) (by norm_num)
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
  have hlogB2_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
  set L := Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; linarith
  have hSpp_absorb : 16 * (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) * Real.log (B₁ : ℝ) ≤
      32 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by
    have hlog_le : Real.log (B₁ : ℝ) ≤ L ^ 4 := by
      have h1 : Real.log (B₁ : ℝ) ≤ L := by dsimp only [L]; linarith
      have hLsq : L ≤ L ^ 2 := by nlinarith
      have hL4 : L ^ 2 ≤ L ^ 4 := by nlinarith
      linarith
    have hterm : (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) ≤ vaughanMainTerms B₁ B₂ D H U := by
      unfold vaughanMainTerms
      have hrest : 0 ≤ (H : ℝ) * (D : ℝ) * ((U : ℝ) ^ 2) * Real.sqrt (B₂ : ℝ) +
          Real.sqrt ((B₁ : ℝ) / (U : ℝ) * (D : ℝ) ^ 3 * (H : ℝ)) +
          (B₁ : ℝ) / (U : ℝ) * (D : ℝ) * Real.sqrt (H : ℝ) +
          Real.sqrt ((B₁ : ℝ) / (U : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) +
          (B₁ : ℝ) / (U : ℝ) * Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) +
          Real.sqrt ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) +
          (D : ℝ) * (H : ℝ) * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by positivity
      linarith
    calc 16 * (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) * Real.log (B₁ : ℝ)
        = 16 * Real.log (B₁ : ℝ) * ((H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ)) := by ring
      _ ≤ 32 * ((B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4) * vaughanMainTerms B₁ B₂ D H U := by
          apply mul_le_mul _ hterm (by positivity) (by positivity)
          calc 16 * Real.log (B₁ : ℝ) ≤ 32 * L ^ 4 := by linarith
            _ ≤ 32 * ((B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hB1_pow) (by norm_num)
      _ = 32 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by ring
  calc ‖S_lam - S_pp‖ ≤ ‖S_lam‖ + ‖S_pp‖ := norm_sub_le _ _
    _ ≤ 2 * M_v + 16 * (H : ℝ) * (D : ℝ) * Real.sqrt (B₁ : ℝ) * Real.log (B₁ : ℝ) := by
        exact add_le_add hSlam_bd hSpp_bd
    _ ≤ 2 * M_v + 32 * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by
        exact add_le_add le_rfl hSpp_absorb
    _ = (2 * Cv + 32) * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * L ^ 4 * vaughanMainTerms B₁ B₂ D H U := by
        dsimp only [M_v, L]; ring

end SwitchSqrt
