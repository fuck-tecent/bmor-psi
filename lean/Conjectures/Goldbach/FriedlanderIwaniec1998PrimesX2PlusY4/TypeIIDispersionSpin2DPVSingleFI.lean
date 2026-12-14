import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSpin2DPVVaughanFI

/-!
# Prime-Factored Gaussian Spin Bound in Congruence Classes and Sectors (FI 1998)

Completes Stack B for `L-goldbach-friedlander-iwaniec-1998-primes-x2-plus-y4`:
1. Hyperbola bilinear `gSpin` bound and single-base prime spin bound via Gaussian Vaughan identity.
2. Regime 1 (`d₀ ≥ H`) via bilinear `gSpin` bound and Regime 2 (`1 ≤ d₀ < H`) via single-base prime spin bound.
3. Main theorem `primeFactored_gBoxPrimary_spin_congr_sector_bound` and its log-power corollary
   `primeFactored_gBoxPrimary_spin_congr_sector_log_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Real (pi sqrt exp)
open GaussianChen (gnorm gSquarefree gDivisors gMu gTau gLambda gPrimaryBall primary)

/-- Congruence-and-sector-filtered `gSpin` term. -/
noncomputable def gSpinCS (Q : ℕ) (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) (z : GaussianInt) : ℂ :=
  if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
     θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
  then (gSpin z : ℂ) else 0

lemma norm_gSpinCS_le (Q : ℕ) (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) (z : GaussianInt) :
    ‖gSpinCS Q a₀ b₀ θ₁ θ₂ z‖ ≤ 1 := by
  unfold gSpinCS; split_ifs
  · unfold gSpin
    rcases jacobiSym.trichotomy z.im z.re.natAbs with h | h | h <;> rw [h] <;> norm_num
  · norm_num

private lemma gSpinCS_eq_zero_of_not_isPrimitive (Q : ℕ) (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ)
    {z : GaussianInt} (hz : IsPrimary z) (hnp : ¬ IsPrimitive z) :
    gSpinCS Q a₀ b₀ θ₁ θ₂ z = 0 := by
  unfold gSpinCS
  rw [gSpin_eq_zero_of_not_isPrimitive hz hnp]; simp

private lemma ite_iff_ite_zero {α : Type*} (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (h : (P ∧ Q) ↔ R) (x zero : α) :
    (if P then (if Q then x else zero) else zero) = if R then x else zero := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hP hn), ite_eq_left_iff.mpr (fun hn => absurd hQ hn),
        ite_eq_left_iff.mpr (fun hn => absurd (h.mp ⟨hP, hQ⟩) hn)]
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hP hn), ite_eq_right_iff.mpr (fun hq => absurd hq hQ),
        ite_eq_right_iff.mpr (fun hr => absurd (h.mpr hr).2 hQ)]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hP),
        ite_eq_right_iff.mpr (fun hr => absurd (h.mpr hr).1 hP)]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hP),
        ite_eq_right_iff.mpr (fun hr => absurd (h.mpr hr).1 hP)]

private lemma ite_mul_ite_zero {α : Type*} [MulZeroClass α] (P Q R : Prop)
    [Decidable P] [Decidable Q] [Decidable R] (h : (P ∧ Q) ↔ R) (c x : α) :
    (if P then c * (if Q then x else 0) else 0) = if R then c * x else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hP hn), ite_eq_left_iff.mpr (fun hn => absurd hQ hn),
        ite_eq_left_iff.mpr (fun hn => absurd (h.mp ⟨hP, hQ⟩) hn)]
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hP hn), ite_eq_right_iff.mpr (fun hq => absurd hq hQ),
        mul_zero, ite_eq_right_iff.mpr (fun hr => absurd (h.mpr hr).2 hQ)]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hP),
        ite_eq_right_iff.mpr (fun hr => absurd (h.mpr hr).1 hP)]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hP),
        ite_eq_right_iff.mpr (fun hr => absurd (h.mpr hr).1 hP)]

private lemma nat_log2_succ_le {D : ℕ} (hD : 1 ≤ D) :
    ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (D : ℝ) + 2) := by
  have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hpow : (2 : ℝ) ^ (Nat.log 2 D) ≤ (D : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : D ≠ 0)
  have hlog_pow : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log (D : ℝ) := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 : Real.log (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    rw [one_div, Real.log_inv] at h2; linarith
  have hnn : 0 ≤ (Nat.log 2 D : ℝ) := Nat.cast_nonneg _
  push_cast; nlinarith

private lemma ceil_div_le_iff {A m k : ℕ} (hm : 1 ≤ m) :
    (A + m - 1) / m ≤ k ↔ A ≤ m * k := by
  by_cases hA : A = 0
  · subst hA
    have h0 : (m - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]
  · have hdiv := Nat.div_add_mod (A + m - 1) m
    have hmod := Nat.mod_lt (A + m - 1) (by omega : 0 < m)
    set q := (A + m - 1) / m
    set r := (A + m - 1) % m
    constructor
    · intro hqk
      have hqm : m * q ≤ m * k := Nat.mul_le_mul_left m hqk
      omega
    · intro hAmk
      by_contra hlt
      have hq_ge : k + 1 ≤ q := by omega
      have hkm : m * k + m ≤ m * q := by
        simpa [Nat.mul_add, mul_one] using Nat.mul_le_mul_left m hq_ge
      omega

/-- Coupled hyperbola bilinear `gSpin` bound via dyadic partition in `Nat.log 2 u.norm.toNat`. -/
lemma hyperbola_bilinear_gSpin_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D₁ M₀ N₀ Q K : ℕ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ}
        {U V : Finset GaussianInt} {L_fn R_fn : GaussianInt → ℕ}
        {a b : GaussianInt → ℂ},
        1 ≤ D₁ → 2 ≤ M₀ → 2 ≤ N₀ → 1 ≤ Q → 1 ≤ K →
        (∀ u ∈ U, IsPrimary u ∧ IsPrimitive u ∧ (M₀ : ℤ) ≤ u.norm ∧ u.norm ≤ (D₁ : ℤ)) →
        (∀ v ∈ V, IsPrimary v ∧ IsPrimitive v ∧ (N₀ : ℤ) ≤ v.norm ∧ v.norm ≤ (D₁ : ℤ)) →
        (∀ u ∈ U, u.norm * (R_fn u : ℤ) ≤ (D₁ : ℤ)) →
        (∀ u ∈ U, ‖a u‖ ≤ 1) → (∀ v ∈ V, ‖b v‖ ≤ 1) →
        ‖∑ u ∈ U, ∑ v ∈ V,
          if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ)
          then a u * b v * gSpinCS Q a₀ b₀ θ₁ θ₂ (u * v) else 0‖ ≤
          C * (Real.log (D₁ : ℝ) + 2) *
            ((D₁ : ℝ) / (K : ℝ) + (D₁ : ℝ) / sqrt (N₀ : ℝ) +
              (Q : ℝ) ^ 4 * (K : ℝ) ^ 2 * (D₁ : ℝ) *
                ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (D₁ : ℝ) + 2) ^ 2) := by
  obtain ⟨C₀, hC₀, hbil⟩ := bilinear_gSpin_congr_sector_bound
  refine ⟨32 * C₀, by positivity,
    fun {D₁ M₀ N₀ Q K a₀ b₀ θ₁ θ₂ U V L_fn R_fn a b}
      hD₁ hM₀ hN₀ hQ hK hU hV hR_le ha hb => ?_⟩
  set J := Finset.range (Nat.log 2 D₁ + 1)
  have hmaps : ∀ u ∈ U, Nat.log 2 u.norm.toNat ∈ J := fun u hu => by
    rcases hU u hu with ⟨_, _, _, huD⟩
    have hle : u.norm.toNat ≤ D₁ := by
      have hZ : (u.norm.toNat : ℤ) ≤ (D₁ : ℤ) := by
        rw [Int.toNat_of_nonneg (gnorm_nonneg u)]; exact huD
      exact_mod_cast hZ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle))
  let F_u (u : GaussianInt) : ℂ :=
    ∑ v ∈ V, if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ)
      then a u * b v * gSpinCS Q a₀ b₀ θ₁ θ₂ (u * v) else 0
  change ‖∑ u ∈ U, F_u u‖ ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set B_blk : ℝ := 16 * C₀ *
    ((D₁ : ℝ) / (K : ℝ) + (D₁ : ℝ) / sqrt (N₀ : ℝ) +
      (Q : ℝ) ^ 4 * (K : ℝ) ^ 2 * (D₁ : ℝ) *
        ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (D₁ : ℝ) + 2) ^ 2)
  have hB_nn : 0 ≤ B_blk := by
    have hlog_nn : 0 ≤ Real.log (D₁ : ℝ) + 2 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
    positivity
  have hblk : ∀ j ∈ J, ‖∑ u ∈ U.filter (fun u => Nat.log 2 u.norm.toNat = j), F_u u‖ ≤ B_blk := by
    intro j _
    set U_j := U.filter (fun u => Nat.log 2 u.norm.toNat = j)
    by_cases hne : U_j.Nonempty
    · set M_j : ℕ := 2 * 2 ^ j
      set N_j : ℕ := D₁ / 2 ^ j
      have hu_bounds : ∀ u ∈ U_j, 2 ^ j ≤ u.norm.toNat ∧ u.norm.toNat < M_j ∧ R_fn u ≤ N_j := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huU, hlog_eq⟩
        rcases hU u huU with ⟨_, _, huM₀, _⟩
        have hu_pos : u.norm.toNat ≠ 0 := by
          have : (2 : ℤ) ≤ (u.norm.toNat : ℤ) := by
            rw [Int.toNat_of_nonneg (gnorm_nonneg u)]
            exact (by exact_mod_cast hM₀ : (2 : ℤ) ≤ (M₀ : ℤ)).trans huM₀
          omega
        have hlo : 2 ^ j ≤ u.norm.toNat := hlog_eq ▸ Nat.pow_log_le_self 2 hu_pos
        have hhi : u.norm.toNat < M_j := by
          have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) u.norm.toNat
          rw [hlog_eq, pow_succ'] at h1; exact h1
        have hR : R_fn u ≤ N_j := by
          have hmulZ := hR_le u huU
          rw [← Int.toNat_of_nonneg (gnorm_nonneg u)] at hmulZ
          have hmulN : u.norm.toNat * R_fn u ≤ D₁ := by exact_mod_cast hmulZ
          exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) j)).mpr
            ((Nat.mul_le_mul_left (R_fn u) hlo).trans (by rw [mul_comm]; exact hmulN))
        exact ⟨hlo, hhi, hR⟩
      by_cases hNj : N₀ ≤ N_j
      · obtain ⟨u₀, hu₀⟩ := hne
        have hD₁_ge2 : 2 ≤ D₁ := by
          rcases hU u₀ (Finset.mem_filter.mp hu₀).1 with ⟨_, _, h1, h2⟩
          have : (2 : ℤ) ≤ (D₁ : ℤ) := ((by exact_mod_cast hM₀ : (2 : ℤ) ≤ (M₀ : ℤ)).trans h1).trans h2
          exact_mod_cast this
        have hMj_ge : M₀ ≤ M_j := by
          have h1 := (hu_bounds u₀ hu₀).2.1
          have h2 : (M₀ : ℤ) ≤ (u₀.norm.toNat : ℤ) := by
            rw [Int.toNat_of_nonneg (gnorm_nonneg u₀)]
            exact (hU u₀ (Finset.mem_filter.mp hu₀).1).2.2.1
          have h2' : M₀ ≤ u₀.norm.toNat := by exact_mod_cast h2
          exact h2'.trans h1.le
        have hMj2 : 2 ≤ M_j := hM₀.trans hMj_ge
        have hNj2 : 2 ≤ N_j := hN₀.trans hNj
        set V_j := V.filter (fun v => v.norm ≤ (N_j : ℤ))
        have hrew : (∑ u ∈ U_j, F_u u) =
            ∑ u ∈ U_j, ∑ v ∈ V_j,
              if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                 (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                 θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
              then a u * b v * (gSpin (u * v) : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          dsimp only [F_u, gSpinCS]
          have hRu : (R_fn u : ℤ) ≤ (N_j : ℤ) := by exact_mod_cast (hu_bounds u hu).2.2
          have hv_sub : (∑ v ∈ V_j, if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ)
                then a u * b v * (if (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                  θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
                  then (gSpin (u * v) : ℂ) else 0) else 0) =
              ∑ v ∈ V, if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ)
                then a u * b v * (if (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                  θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
                  then (gSpin (u * v) : ℂ) else 0) else 0 := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
            refine ite_eq_right_iff.mpr fun hc => absurd ?_ hnot
            exact Finset.mem_filter.mpr ⟨hv, hc.2.trans hRu⟩
          rw [← hv_sub]
          refine Finset.sum_congr rfl fun v _ => ?_
          exact ite_mul_ite_zero _ _ _
            ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩ _ _
        rw [hrew]
        have hUj_spec : ∀ u ∈ U_j, IsPrimary u ∧ IsPrimitive u ∧ u.norm ≤ (M_j : ℤ) := fun u hu => by
          rcases hU u (Finset.mem_filter.mp hu).1 with ⟨h1, h2, _⟩
          have hlt := (hu_bounds u hu).2.1
          have hZ : u.norm ≤ (M_j : ℤ) := by
            rw [← Int.toNat_of_nonneg (gnorm_nonneg u)]; exact_mod_cast hlt.le
          exact ⟨h1, h2, hZ⟩
        have hVj_spec : ∀ v ∈ V_j, IsPrimary v ∧ IsPrimitive v ∧ v.norm ≤ (N_j : ℤ) := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvV, hle⟩
          exact ⟨(hV v hvV).1, (hV v hvV).2.1, hle⟩
        refine (hbil hMj2 hNj2 hQ hK hK hUj_spec hVj_spec
          (fun u hu => ha u (Finset.mem_filter.mp hu).1)
          (fun v hv => hb v (Finset.mem_filter.mp hv).1)).trans ?_
        have hMN_nat : M_j * N_j ≤ 2 * D₁ := by
          dsimp only [M_j, N_j]
          have := Nat.mul_div_le D₁ (2 ^ j)
          linarith
        have hMN_R : (M_j : ℝ) * (N_j : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hMN_nat
        have hMN_pos : (0 : ℝ) < (M_j : ℝ) * (N_j : ℝ) := by positivity
        have h2D_sq : 2 * (D₁ : ℝ) ≤ (D₁ : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge2
          nlinarith
        have hlogD_nn : 0 ≤ Real.log (D₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hD₁)
        have hlogMN : Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2 ≤ 2 * (Real.log (D₁ : ℝ) + 2) := by
          have h1 := Real.log_le_log hMN_pos (hMN_R.trans h2D_sq)
          rw [Real.log_pow] at h1; push_cast at h1; linarith
        have hlogMN_nn : 0 ≤ Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2 := by
          have : (1 : ℝ) ≤ (M_j : ℝ) * (N_j : ℝ) := by
            exact_mod_cast (by nlinarith : 1 ≤ M_j * N_j)
          linarith [Real.log_nonneg this]
        have ht1 : (M_j : ℝ) * (N_j : ℝ) * ((1 : ℝ) / (K : ℝ) + (1 : ℝ) / (K : ℝ)) ≤
            4 * ((D₁ : ℝ) / (K : ℝ)) := by
          have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
          have : (1 : ℝ) / (K : ℝ) + (1 : ℝ) / (K : ℝ) = 2 / (K : ℝ) := by ring
          rw [this]
          calc (M_j : ℝ) * (N_j : ℝ) * (2 / (K : ℝ))
              ≤ (2 * (D₁ : ℝ)) * (2 / (K : ℝ)) := mul_le_mul_of_nonneg_right hMN_R (by positivity)
            _ = 4 * ((D₁ : ℝ) / (K : ℝ)) := by ring
        have ht2 : (M_j : ℝ) * sqrt (N_j : ℝ) ≤ 2 * ((D₁ : ℝ) / sqrt (N₀ : ℝ)) := by
          have hNj_pos : (0 : ℝ) < (N_j : ℝ) := by exact_mod_cast (by omega : 0 < N_j)
          have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
          have hsq_Nj : sqrt (N_j : ℝ) * sqrt (N_j : ℝ) = (N_j : ℝ) := Real.mul_self_sqrt hNj_pos.le
          have hsq_le : sqrt (N₀ : ℝ) ≤ sqrt (N_j : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hNj)
          rw [← mul_div_assoc, le_div_iff₀' (Real.sqrt_pos.mpr hN0_pos)]
          calc sqrt (N₀ : ℝ) * ((M_j : ℝ) * sqrt (N_j : ℝ))
              ≤ sqrt (N_j : ℝ) * ((M_j : ℝ) * sqrt (N_j : ℝ)) :=
                mul_le_mul_of_nonneg_right hsq_le (by positivity)
            _ = (M_j : ℝ) * (sqrt (N_j : ℝ) * sqrt (N_j : ℝ)) := by ring
            _ = (M_j : ℝ) * (N_j : ℝ) := by rw [hsq_Nj]
            _ ≤ 2 * (D₁ : ℝ) := hMN_R
        have ht3 : (Q : ℝ) ^ 4 * (K : ℝ) * (K : ℝ) * (M_j : ℝ) * (N_j : ℝ) *
            ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 ≤
            8 * ((Q : ℝ) ^ 4 * (K : ℝ) ^ 2 * (D₁ : ℝ) *
              ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (D₁ : ℝ) + 2) ^ 2) := by
          have hmin_pos : (0 : ℝ) < ((min M₀ N₀ : ℕ) : ℝ) := by
            have : 2 ≤ min M₀ N₀ := le_min hM₀ hN₀
            exact_mod_cast (by omega : 0 < min M₀ N₀)
          have hmin_le : min M₀ N₀ ≤ min M_j N_j := min_le_min hMj_ge hNj
          have hrpow : ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤
              ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) :=
            Real.rpow_le_rpow_of_nonpos hmin_pos (by exact_mod_cast hmin_le) (by norm_num)
          have hlog_sq : (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 ≤
              4 * (Real.log (D₁ : ℝ) + 2) ^ 2 := by
            have := pow_le_pow_left₀ hlogMN_nn hlogMN 2
            linarith
          have hQK_nn : 0 ≤ (Q : ℝ) ^ 4 * (K : ℝ) ^ 2 := by positivity
          have ha1 : (M_j : ℝ) * (N_j : ℝ) * ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤
              (2 * (D₁ : ℝ)) * ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) :=
            mul_le_mul hMN_R hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
          have ha2 := mul_le_mul ha1 hlog_sq (sq_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hmin_pos.le _))
          have ha3 := mul_le_mul_of_nonneg_left ha2 hQK_nn
          linarith
        dsimp only [B_blk]
        refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) hC₀.le).trans ?_
        have hk1 : 0 ≤ (D₁ : ℝ) / (K : ℝ) := by positivity
        have hk2 : 0 ≤ (D₁ : ℝ) / sqrt (N₀ : ℝ) := by positivity
        have hk3 : 0 ≤ (Q : ℝ) ^ 4 * (K : ℝ) ^ 2 * (D₁ : ℝ) *
            ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (D₁ : ℝ) + 2) ^ 2 := by
          have : 0 ≤ Real.log (D₁ : ℝ) + 2 := by linarith
          positivity
        nlinarith
      · have hzero : ∀ u ∈ U_j, F_u u = 0 := fun u hu => by
          dsimp only [F_u]
          refine Finset.sum_eq_zero fun v hv => ite_eq_right_iff.mpr fun hc => ?_
          have hRu : (R_fn u : ℤ) ≤ (N_j : ℤ) := by exact_mod_cast (hu_bounds u hu).2.2
          have hvN : (N₀ : ℤ) ≤ v.norm := (hV v hv).2.2.1
          have hlt : (N_j : ℤ) < (N₀ : ℤ) := by exact_mod_cast (lt_of_not_ge hNj)
          linarith [hc.2]
        rw [Finset.sum_eq_zero hzero, norm_zero]; exact hB_nn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; exact hB_nn
  calc ‖∑ j ∈ J, ∑ u ∈ U.filter (fun u => Nat.log 2 u.norm.toNat = j), F_u u‖
      ≤ ∑ j ∈ J, ‖∑ u ∈ U.filter (fun u => Nat.log 2 u.norm.toNat = j), F_u u‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, B_blk := Finset.sum_le_sum hblk
    _ = (J.card : ℝ) * B_blk := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (D₁ : ℝ) + 2)) * B_blk := by
        rw [Finset.card_range]
        exact mul_le_mul_of_nonneg_right (nat_log2_succ_le hD₁) hB_nn
    _ = 32 * C₀ * (Real.log (D₁ : ℝ) + 2) *
          ((D₁ : ℝ) / (K : ℝ) + (D₁ : ℝ) / sqrt (N₀ : ℝ) +
            (Q : ℝ) ^ 4 * (K : ℝ) ^ 2 * (D₁ : ℝ) *
              ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (D₁ : ℝ) + 2) ^ 2) := by
        dsimp only [B_blk]; ring

/-- Single-base (`z₀`) Type I adapter: for fixed FI-primary `z₀` (`d₀ = z₀.norm.toNat ≥ 1`) and `u`,
the sum of `gSpinCS (z₀ * (u * v))` over FI-primary `v` with `A ≤ (u * v).norm ≤ B` (`d₀ * B ≤ D₁`)
is bounded by `80 * (D₁^(3/4) (log D₁ + 2)^2 + Q * (z₀ * u).norm * D₁^(1/4))`. -/
private lemma single_z0_u_typeI_bound {z₀ u : GaussianInt} (hz₀ : IsPrimary z₀) (hu : IsPrimary u)
    {D₁ A B Q : ℕ} (hD₁ : 1 ≤ D₁) (hQ : 1 ≤ Q) (hB : z₀.norm.toNat * B ≤ D₁)
    (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) :
    ‖∑ v ∈ (gDisk B).filter IsPrimary,
      if (A : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B : ℤ)
      then gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * (u * v)) else 0‖ ≤
      80 * ((D₁ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (D₁ : ℝ) + 2) ^ 2 +
            (Q : ℝ) * ((z₀ * u).norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
  set u' := z₀ * u
  have hu'_pr : IsPrimary u' := isPrimary_mul hz₀ hu
  have hd0_pos : 1 ≤ z₀.norm.toNat := by
    have hodd := odd_norm_of_isPrimary hz₀
    have hnn := gnorm_nonneg z₀
    have hne : z₀.norm ≠ 0 := fun h0 => by rw [h0] at hodd; simp at hodd
    omega
  have hd0_Z : (z₀.norm.toNat : ℤ) = z₀.norm := Int.toNat_of_nonneg (gnorm_nonneg z₀)
  by_cases hu'_prim : IsPrimitive u'
  · set L_z : ℕ := z₀.norm.toNat * A
    set R_z : ℕ := z₀.norm.toNat * B
    have heq : (∑ v ∈ (gDisk B).filter IsPrimary,
        if (A : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B : ℤ)
        then gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * (u * v)) else 0) =
        ∑ z ∈ (gDisk D₁).filter IsPrimary,
          if u' ∣ z ∧ (L_z : ℤ) ≤ z.norm ∧ z.norm ≤ (R_z : ℤ) ∧
             (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
          then (gSpin z : ℂ) else 0 := by
      have hu'_ne : u' ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hu'_pr)
      refine Finset.sum_bij_ne_zero (fun v _ _ => u' * v) ?_ ?_ ?_ ?_
      · intro v hv hne
        have hvp : IsPrimary v := (Finset.mem_filter.mp hv).2
        have hcond : (A : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B : ℤ) := by
          by_contra hno; exact hne (ite_eq_right_iff.mpr fun h => absurd h hno)
        have hzn : (u' * v).norm ≤ (D₁ : ℤ) := by
          calc (u' * v).norm = z₀.norm * (u * v).norm := by dsimp only [u']; rw [mul_assoc, Zsqrtd.norm_mul]
            _ ≤ (z₀.norm.toNat : ℤ) * (B : ℤ) := by
                rw [hd0_Z]; exact mul_le_mul_of_nonneg_left hcond.2 (gnorm_nonneg z₀)
            _ ≤ (D₁ : ℤ) := by exact_mod_cast hB
        exact Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le hzn, isPrimary_mul hu'_pr hvp⟩
      · intro v₁ _ _ v₂ _ _ heq_mul
        exact mul_left_cancel₀ hu'_ne heq_mul
      · intro z hz hne
        have hzp : IsPrimary z := (Finset.mem_filter.mp hz).2
        have hzc : u' ∣ z ∧ (L_z : ℤ) ≤ z.norm ∧ z.norm ≤ (R_z : ℤ) ∧
            (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
            θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂ := by
          by_contra hno; exact hne (ite_eq_right_iff.mpr fun h => absurd h hno)
        rcases hzc.1 with ⟨v, rfl⟩
        have hvp : IsPrimary v := isPrimary_of_mul_right hu'_pr hzp
        have hnorm_eq : (u' * v).norm = (z₀.norm.toNat : ℤ) * (u * v).norm := by
          dsimp only [u']; rw [mul_assoc, Zsqrtd.norm_mul, hd0_Z]
        have hd0_posZ : (0 : ℤ) < (z₀.norm.toNat : ℤ) := by exact_mod_cast hd0_pos
        have hAB : (A : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B : ℤ) := by
          have h1 := hzc.2.1; have h2 := hzc.2.2.1
          rw [hnorm_eq] at h1 h2
          dsimp only [L_z, R_z] at h1 h2; push_cast at h1 h2
          exact ⟨le_of_mul_le_mul_left h1 hd0_posZ, le_of_mul_le_mul_left h2 hd0_posZ⟩
        have hu_pos : (1 : ℤ) ≤ u.norm := by
          have hodd := odd_norm_of_isPrimary hu; have hnn := gnorm_nonneg u
          have : u.norm ≠ 0 := fun h0 => by rw [h0] at hodd; simp at hodd
          omega
        have hvn : v.norm ≤ (B : ℤ) := by
          have : 1 * v.norm ≤ u.norm * v.norm := mul_le_mul_of_nonneg_right hu_pos (gnorm_nonneg v)
          rw [one_mul, ← Zsqrtd.norm_mul] at this
          exact this.trans hAB.2
        refine ⟨v, Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le hvn, hvp⟩, ?_, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hAB h)]
        have hmul_assoc : z₀ * (u * v) = u' * v := (mul_assoc z₀ u v).symm
        rw [hmul_assoc]; unfold gSpinCS
        rw [ite_eq_left_iff.mpr (fun h => absurd hzc.2.2.2 h)]
        intro h0
        exact hne (by rw [ite_eq_left_iff.mpr (fun h => absurd hzc h)]; exact h0)
      · intro v _ _
        have hnorm_eq : (u' * v).norm = (z₀.norm.toNat : ℤ) * (u * v).norm := by
          dsimp only [u']; rw [mul_assoc, Zsqrtd.norm_mul, hd0_Z]
        have hd0_posZ : (0 : ℤ) < (z₀.norm.toNat : ℤ) := by exact_mod_cast hd0_pos
        have hiff : ((A : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B : ℤ)) ↔
            ((L_z : ℤ) ≤ (u' * v).norm ∧ (u' * v).norm ≤ (R_z : ℤ)) := by
          rw [hnorm_eq]; dsimp only [L_z, R_z]; push_cast
          exact ⟨fun ⟨h1, h2⟩ => ⟨mul_le_mul_of_nonneg_left h1 hd0_posZ.le, mul_le_mul_of_nonneg_left h2 hd0_posZ.le⟩,
            fun ⟨h1, h2⟩ => ⟨le_of_mul_le_mul_left h1 hd0_posZ, le_of_mul_le_mul_left h2 hd0_posZ⟩⟩
        have hmul_assoc : z₀ * (u * v) = u' * v := (mul_assoc z₀ u v).symm
        rw [hmul_assoc]; unfold gSpinCS
        exact ite_iff_ite_zero _ _ _
          ⟨fun ⟨h1, h2⟩ => ⟨dvd_mul_right u' v, (hiff.mp h1).1, (hiff.mp h1).2, h2⟩,
           fun ⟨_, h1, h2, h3⟩ => ⟨hiff.mpr ⟨h1, h2⟩, h3⟩⟩ _ _
    rw [heq]
    exact typeI_single_u_gSpin_bound hu'_pr hu'_prim hD₁ hQ hB a₀ b₀ θ₁ θ₂
  · have hzero : ∀ v ∈ (gDisk B).filter IsPrimary,
        (if (A : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B : ℤ)
         then gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * (u * v)) else 0) = 0 := fun v hv => by
      have hvp : IsPrimary v := (Finset.mem_filter.mp hv).2
      have hmul_eq : z₀ * (u * v) = u' * v := (mul_assoc z₀ u v).symm
      rw [hmul_eq]
      have hnp_prod : ¬ IsPrimitive (u' * v) := by
        rw [mul_comm]; exact not_isPrimitive_mul_right hu'_pr hu'_prim
      rw [gSpinCS_eq_zero_of_not_isPrimitive Q a₀ b₀ θ₁ θ₂ (isPrimary_mul hu'_pr hvp) hnp_prod, ite_self]
    rw [Finset.sum_eq_zero hzero, norm_zero]
    have hlog : 0 ≤ Real.log (D₁ : ℝ) + 2 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
    have hu'_nn : (0 : ℝ) ≤ ((z₀ * u).norm : ℝ) := by exact_mod_cast gnorm_nonneg (z₀ * u)
    positivity

private lemma pos_norm_of_isPrimary {w : GaussianInt} (hw : IsPrimary w) :
    1 ≤ w.norm ∧ 1 ≤ w.norm.toNat := by
  have hodd := odd_norm_of_isPrimary hw
  have hnn := gnorm_nonneg w
  have hne : w.norm ≠ 0 := fun h0 => by rw [h0] at hodd; simp at hodd
  exact ⟨by omega, by omega⟩

/-- Unified Fubini swap on \`W_t\` from \`(w, u ∈ fiDivisors w)\` to \`(u, v)\` with \`w = u * v\`. -/
private lemma sum_W_fiDivisors_eq_mul {L' t R' M_u : ℕ} (ht : t ≤ R')
    (P_u P_v : GaussianInt → Prop) [DecidablePred P_u] [DecidablePred P_v]
    (hPu_le : ∀ u, IsPrimary u → P_u u → u.norm ≤ (M_u : ℤ))
    (Φ : GaussianInt → GaussianInt → GaussianInt → ℂ) :
    (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
      ∑ u ∈ (fiDivisors w).filter (fun u => P_u u ∧ P_v (w / u)), Φ u (w / u) w) =
    ∑ u ∈ (gDisk M_u).filter (fun u => IsPrimary u ∧ P_u u),
      ∑ v ∈ (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ)),
        if P_v v ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
        then Φ u v (u * v) else 0 := by
  set W_t := (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ))
  set U_s := (gDisk M_u).filter (fun u => IsPrimary u ∧ P_u u)
  set V_t := (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ))
  have hlhs : (∑ w ∈ W_t, ∑ u ∈ (fiDivisors w).filter (fun u => P_u u ∧ P_v (w / u)), Φ u (w / u) w) =
      ∑ x ∈ W_t.sigma (fun w => (fiDivisors w).filter (fun u => P_u u ∧ P_v (w / u))),
        Φ x.2 (x.1 / x.2) x.1 :=
    (Finset.sum_sigma W_t (fun w => (fiDivisors w).filter (fun u => P_u u ∧ P_v (w / u)))
      (fun x => Φ x.2 (x.1 / x.2) x.1)).symm
  have hrhs : (∑ u ∈ U_s, ∑ v ∈ V_t,
        if P_v v ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ) then Φ u v (u * v) else 0) =
      ∑ p ∈ U_s ×ˢ V_t,
        if P_v p.2 ∧ (L' : ℤ) ≤ (p.1 * p.2).norm ∧ (p.1 * p.2).norm ≤ (t : ℤ)
        then Φ p.1 p.2 (p.1 * p.2) else 0 :=
    (Finset.sum_product' U_s V_t _).symm
  rw [hlhs, hrhs]
  refine (Finset.sum_bij_ne_zero (fun p _ _ => (⟨p.1 * p.2, p.1⟩ : Sigma fun _ => GaussianInt))
    ?_ ?_ ?_ ?_).symm
  · intro p hp hne
    rcases Finset.mem_product.mp hp with ⟨huU, hvV⟩
    rcases Finset.mem_filter.mp huU with ⟨_, hup, hPu⟩
    rcases Finset.mem_filter.mp hvV with ⟨_, hvp, _⟩
    have hc : P_v p.2 ∧ (L' : ℤ) ≤ (p.1 * p.2).norm ∧ (p.1 * p.2).norm ≤ (t : ℤ) := by
      by_contra hno; exact hne (ite_eq_right_iff.mpr fun h => absurd h hno)
    have hwp : IsPrimary (p.1 * p.2) := isPrimary_mul hup hvp
    have hwW : p.1 * p.2 ∈ W_t := Finset.mem_filter.mpr
      ⟨mem_gDisk_of_norm_le (hc.2.2.trans (by exact_mod_cast ht)), hwp, hc.2.1, hc.2.2⟩
    have huD : p.1 ∈ fiDivisors (p.1 * p.2) := (mem_fiDivisors_iff hwp).mpr ⟨hup, dvd_mul_right _ _⟩
    have hu_ne : p.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hup)
    have hdiv : (p.1 * p.2) / p.1 = p.2 :=
      mul_left_cancel₀ hu_ne (cofactor_mem_fiDivisors hwp huD).1
    exact Finset.mem_sigma.mpr ⟨hwW, Finset.mem_filter.mpr ⟨huD, hPu, hdiv.symm ▸ hc.1⟩⟩
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    have hu_eq : p₁.1 = p₂.1 := (Sigma.mk.inj_iff.mp heq).2 |> eq_of_heq
    have hw_eq : p₁.1 * p₁.2 = p₂.1 * p₂.2 := (Sigma.mk.inj_iff.mp heq).1
    have hup : IsPrimary p₁.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.1
    have hu_ne : p₁.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hup)
    exact Prod.ext hu_eq (mul_left_cancel₀ hu_ne (by rw [hw_eq, hu_eq]))
  · intro x hx hne
    rcases Finset.mem_sigma.mp hx with ⟨hwW, huF⟩
    rcases Finset.mem_filter.mp hwW with ⟨_, hwp, hwL, hwt⟩
    rcases Finset.mem_filter.mp huF with ⟨huD, hPu, hPv⟩
    have hup : IsPrimary x.2 := ((mem_fiDivisors_iff hwp).mp huD).1
    have hcof := cofactor_mem_fiDivisors hwp huD
    set v := x.1 / x.2
    have hvp : IsPrimary v := ((mem_fiDivisors_iff hwp).mp hcof.2.1).1
    have huU : x.2 ∈ U_s := Finset.mem_filter.mpr
      ⟨mem_gDisk_of_norm_le (hPu_le x.2 hup hPu), hup, hPu⟩
    have hvn : v.norm ≤ (t : ℤ) := by
      have h1 : 1 * v.norm ≤ x.2.norm * v.norm :=
        mul_le_mul_of_nonneg_right (pos_norm_of_isPrimary hup).1 (gnorm_nonneg v)
      rw [one_mul, ← Zsqrtd.norm_mul, hcof.1] at h1
      exact h1.trans hwt
    have hvV : v ∈ V_t := Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le hvn, hvp, hvn⟩
    have hcond : P_v v ∧ (L' : ℤ) ≤ (x.2 * v).norm ∧ (x.2 * v).norm ≤ (t : ℤ) := by
      rw [hcof.1]; exact ⟨hPv, hwL, hwt⟩
    refine ⟨(x.2, v), Finset.mem_product.mpr ⟨huU, hvV⟩, ?_, Sigma.ext hcof.1 (HEq.refl _)⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hcof.1]; exact hne
  · intro p hp hne
    rcases Finset.mem_product.mp hp with ⟨huU, hvV⟩
    have hup : IsPrimary p.1 := (Finset.mem_filter.mp huU).2.1
    have hvp : IsPrimary p.2 := (Finset.mem_filter.mp hvV).2.1
    have hc : P_v p.2 ∧ (L' : ℤ) ≤ (p.1 * p.2).norm ∧ (p.1 * p.2).norm ≤ (t : ℤ) := by
      by_contra hno; exact hne (ite_eq_right_iff.mpr fun h => absurd h hno)
    have hwp : IsPrimary (p.1 * p.2) := isPrimary_mul hup hvp
    have huD : p.1 ∈ fiDivisors (p.1 * p.2) := (mem_fiDivisors_iff hwp).mpr ⟨hup, dvd_mul_right _ _⟩
    have hu_ne : p.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hup)
    have hdiv : (p.1 * p.2) / p.1 = p.2 :=
      mul_left_cancel₀ hu_ne (cofactor_mem_fiDivisors hwp huD).1
    rw [ite_eq_left_iff.mpr (fun h => absurd hc h), hdiv]

private lemma vaughan_S_I2_spin_bound
    {D₁ Q U_V L' R' t : ℕ} {z₀ : GaussianInt} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ}
    (hz₀ : IsPrimary z₀) (hD₁ : 1 ≤ D₁) (hQ : 1 ≤ Q) (hUV : 2 ≤ U_V) (hUV_D : U_V * U_V ≤ D₁)
    (htR : t ≤ R') (hR_D : z₀.norm.toNat * R' ≤ D₁) :
    ‖∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
      ∑ u ∈ (fiDivisors w).filter (fun u => u.norm ≤ (U_V : ℤ) * (U_V : ℤ) ∧ True),
        (fiVaughanA U_V U_V u : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)‖ ≤
      720 * (Real.log (D₁ : ℝ) + 2) ^ 3 *
        ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
         (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
  let F (w : GaussianInt) : ℂ := gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)
  have hUV2_pos : 1 ≤ U_V * U_V := Nat.mul_pos (Nat.one_le_of_lt hUV) (Nat.one_le_of_lt hUV)
  have hL_log : (2 : ℝ) ≤ Real.log (D₁ : ℝ) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  have hcast_UV : ∀ u : GaussianInt, (u.norm ≤ (U_V : ℤ) * (U_V : ℤ)) →
      u.norm ≤ ((U_V * U_V : ℕ) : ℤ) := fun _ h => by push_cast; exact h
  rw [sum_W_fiDivisors_eq_mul (M_u := U_V * U_V) htR
    (fun u => u.norm ≤ (U_V : ℤ) * (U_V : ℤ)) (fun _ => True) (fun u _ h => hcast_UV u h)
    (fun u _ w => (fiVaughanA U_V U_V u : ℂ) * F w)]
  set U₂ := (gDisk (U_V * U_V)).filter (fun u => IsPrimary u ∧ u.norm ≤ (U_V : ℤ) * (U_V : ℤ))
  have hU2_card : (U₂.card : ℝ) ≤ 9 * (U_V : ℝ) ^ 2 := by
    have h1 : U₂.card ≤ (gDisk (U_V * U_V)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (gDisk (U_V * U_V)).card ≤ 9 * (U_V * U_V) := card_gDisk_le _ hUV2_pos
    have h3 : (U₂.card : ℝ) ≤ ((9 * (U_V * U_V) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at h3; linarith [show (U_V : ℝ) * (U_V : ℝ) = (U_V : ℝ) ^ 2 by ring]
  set B_u2 : ℝ := L_D * (80 * ((D₁ : ℝ) ^ ((3 : ℝ) / 4) * L_D ^ 2 +
    (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)))
  have hB_u2_nn : 0 ≤ B_u2 := by
    have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
    positivity
  have hterm_u2 : ∀ u ∈ U₂,
      ‖∑ v ∈ (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ)),
        if True ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
        then (fiVaughanA U_V U_V u : ℂ) * F (u * v) else 0‖ ≤ B_u2 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hup, hu_le⟩
    have hpull : (∑ v ∈ (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ)),
        if True ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
        then (fiVaughanA U_V U_V u : ℂ) * F (u * v) else 0) =
        (fiVaughanA U_V U_V u : ℂ) *
          ∑ v ∈ (gDisk t).filter IsPrimary,
            if (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ) then F (u * v) else 0 := by
      rw [Finset.mul_sum]
      have hsub_v : (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ)) ⊆
          (gDisk t).filter IsPrimary := fun v hv =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.1⟩
      refine (Finset.sum_subset hsub_v fun v hv hnot => ?_).trans
        (Finset.sum_congr rfl fun v _ => ?_)
      · refine ite_eq_right_iff.mpr fun hc => absurd ?_ hnot
        have hvn : v.norm ≤ (t : ℤ) := by
          have h1 : 1 * v.norm ≤ u.norm * v.norm :=
            mul_le_mul_of_nonneg_right (pos_norm_of_isPrimary hup).1 (gnorm_nonneg v)
          rw [one_mul, ← Zsqrtd.norm_mul] at h1; exact h1.trans hc.2.2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2, hvn⟩
      · simp only [true_and]; split_ifs <;> simp
    rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hA_le : |fiVaughanA U_V U_V u| ≤ L_D := by
      have h1 := abs_fiVaughanA_le (U_V := U_V) (V_V := U_V) hup
      have hu_pos : (0 : ℝ) < (u.norm : ℝ) := by exact_mod_cast (pos_norm_of_isPrimary hup).1
      have hu_leD : (u.norm : ℝ) ≤ (D₁ : ℝ) := by
        exact_mod_cast (hcast_UV u hu_le).trans (by exact_mod_cast hUV_D)
      dsimp only [L_D]; linarith [Real.log_le_log hu_pos hu_leD]
    have h1u := single_z0_u_typeI_bound hz₀ hup hD₁ hQ
      ((Nat.mul_le_mul_left z₀.norm.toNat htR).trans hR_D) a₀ b₀ θ₁ θ₂ (A := L')
    have hun_le : ((z₀ * u).norm : ℝ) ≤ (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 := by
      rw [Zsqrtd.norm_mul, Int.cast_mul]
      have : (u.norm : ℝ) ≤ (U_V : ℝ) ^ 2 := by
        have hZ : (u.norm : ℝ) ≤ (U_V : ℝ) * (U_V : ℝ) := by exact_mod_cast hu_le
        linarith [show (U_V : ℝ) * (U_V : ℝ) = (U_V : ℝ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left this (by exact_mod_cast gnorm_nonneg z₀)
    have h1u' : ‖∑ v ∈ (gDisk t).filter IsPrimary,
        if (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ) then F (u * v) else 0‖ ≤
        80 * ((D₁ : ℝ) ^ ((3 : ℝ) / 4) * L_D ^ 2 +
          (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
      refine h1u.trans ?_
      have hQD : 0 ≤ (Q : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hm := mul_le_mul_of_nonneg_left hun_le hQD
      dsimp only [L_D]; linarith [show (Q : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) * ((z₀ * u).norm : ℝ) =
        (Q : ℝ) * ((z₀ * u).norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) by ring,
        show (Q : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) * ((z₀.norm : ℝ) * (U_V : ℝ) ^ 2) =
        (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) by ring]
    exact mul_le_mul hA_le h1u' (norm_nonneg _) (by linarith)
  have hLD2 : (1 : ℝ) ≤ L_D ^ 2 := by nlinarith
  have hterm2_nn : 0 ≤ 720 * L_D * ((Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
    have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
    positivity
  have hterm2_le := mul_le_mul_of_nonneg_left hLD2 hterm2_nn
  calc ‖∑ u ∈ U₂, _‖ ≤ ∑ u ∈ U₂, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ U₂, B_u2 := Finset.sum_le_sum hterm_u2
    _ = (U₂.card : ℝ) * B_u2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (U_V : ℝ) ^ 2) * B_u2 := mul_le_mul_of_nonneg_right hU2_card hB_u2_nn
    _ ≤ 720 * L_D ^ 3 *
        ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
         (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
        dsimp only [B_u2]; linarith

private lemma vaughan_S_I1_spin_bound
    {D₁ Q U_V L' R' t : ℕ} {z₀ : GaussianInt} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ}
    (hz₀ : IsPrimary z₀) (hD₁ : 1 ≤ D₁) (hQ : 1 ≤ Q) (hUV : 2 ≤ U_V)
    (ht1 : 1 ≤ t) (htR : t ≤ R') (hR_D : z₀.norm.toNat * R' ≤ D₁) :
    ‖∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
      ∑ u ∈ (fiDivisors w).filter (fun u => u.norm ≤ (U_V : ℤ) ∧ True),
        ((fiMu u : ℝ) : ℂ) * (Real.log ((w / u).norm : ℝ) : ℂ) *
          gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)‖ ≤
      1440 * (Real.log (D₁ : ℝ) + 2) ^ 3 *
        ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
         (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
  let F (w : GaussianInt) : ℂ := gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)
  have hd0_pos : 1 ≤ z₀.norm.toNat := (pos_norm_of_isPrimary hz₀).2
  have hR'_le_D : R' ≤ D₁ := (Nat.le_mul_of_pos_left R' hd0_pos).trans hR_D
  have hUV_pos : 1 ≤ U_V := Nat.one_le_of_lt hUV
  have hUV1 : (1 : ℝ) ≤ (U_V : ℝ) := by exact_mod_cast hUV_pos
  have hL_log : (2 : ℝ) ≤ Real.log (D₁ : ℝ) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  rw [sum_W_fiDivisors_eq_mul (M_u := U_V) htR
    (fun u => u.norm ≤ (U_V : ℤ)) (fun _ => True) (fun _ _ h => h)
    (fun u v w => ((fiMu u : ℝ) : ℂ) * (Real.log (v.norm : ℝ) : ℂ) * F w)]
  set U₁ := (gDisk U_V).filter (fun u => IsPrimary u ∧ u.norm ≤ (U_V : ℤ))
  set V_t := (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ))
  have hU1_card : (U₁.card : ℝ) ≤ 9 * (U_V : ℝ) ^ 2 := by
    have h1 : U₁.card ≤ 9 * U_V :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_gDisk_le _ hUV_pos)
    have h2 : (U₁.card : ℝ) ≤ 9 * (U_V : ℝ) := by exact_mod_cast h1
    nlinarith
  set B_u1 : ℝ := 2 * L_D * (80 * ((D₁ : ℝ) ^ ((3 : ℝ) / 4) * L_D ^ 2 +
    (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)))
  have hB_u1_nn : 0 ≤ B_u1 := by
    have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
    positivity
  have hterm_u1 : ∀ u ∈ U₁,
      ‖∑ v ∈ V_t, if True ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
        then ((fiMu u : ℝ) : ℂ) * (Real.log (v.norm : ℝ) : ℂ) * F (u * v) else 0‖ ≤ B_u1 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hup, hu_le⟩
    let a_v (n : ℕ) : ℂ :=
      ∑ v ∈ V_t.filter (fun v => v.norm.toNat = n),
        if (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ) then F (u * v) else 0
    have hfib_v : (∑ v ∈ V_t, if True ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
          then ((fiMu u : ℝ) : ℂ) * (Real.log (v.norm : ℝ) : ℂ) * F (u * v) else 0) =
        ((fiMu u : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 t, a_v n * (Real.log (n : ℝ) : ℂ) := by
      have hmaps_v : ∀ v ∈ V_t, v.norm.toNat ∈ Finset.Icc 1 t := fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨_, hvp, hvt⟩
        have hv_le : v.norm.toNat ≤ t := by
          have : (v.norm.toNat : ℤ) ≤ (t : ℤ) := by
            rw [Int.toNat_of_nonneg (gnorm_nonneg v)]; exact hvt
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨(pos_norm_of_isPrimary hvp).2, hv_le⟩
      rw [Finset.mul_sum]
      have hlhs : (∑ v ∈ V_t, if True ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
          then ((fiMu u : ℝ) : ℂ) * (Real.log (v.norm : ℝ) : ℂ) * F (u * v) else 0) =
          ∑ n ∈ Finset.Icc 1 t, ∑ v ∈ V_t.filter (fun v => v.norm.toNat = n),
            if True ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
            then ((fiMu u : ℝ) : ℂ) * (Real.log (v.norm : ℝ) : ℂ) * F (u * v) else 0 :=
        (Finset.sum_fiberwise_of_maps_to hmaps_v _).symm
      rw [hlhs]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a_v]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvn : (v.norm : ℝ) = (n : ℝ) := by
        have h1 : (v.norm.toNat : ℤ) = v.norm := Int.toNat_of_nonneg (gnorm_nonneg v)
        rw [← (Finset.mem_filter.mp hv).2]; exact_mod_cast h1.symm
      rw [hvn]; simp only [true_and]; split_ifs <;> ring
    rw [hfib_v, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmu_le : |(fiMu u : ℝ)| ≤ 1 := abs_fiMu_le u
    set B_inner : ℝ := 80 * ((D₁ : ℝ) ^ ((3 : ℝ) / 4) * L_D ^ 2 +
      (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4))
    have hB_in_nn : 0 ≤ B_inner := by
      have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
      positivity
    have hpart_v : ∀ s ∈ Finset.Icc 1 t, ‖∑ m ∈ Finset.Icc 1 s, a_v m‖ ≤ B_inner := by
      intro s hsI
      rcases Finset.mem_Icc.mp hsI with ⟨_, _⟩
      set B_s : ℕ := min t (u.norm.toNat * s)
      have hcol : (∑ m ∈ Finset.Icc 1 s, a_v m) =
          ∑ v ∈ (gDisk B_s).filter IsPrimary,
            if (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B_s : ℤ) then F (u * v) else 0 := by
        have hmaps_s : ∀ v ∈ V_t.filter (fun v => v.norm.toNat ≤ s),
            v.norm.toNat ∈ Finset.Icc 1 s := fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvV, hvs⟩
          exact Finset.mem_Icc.mpr ⟨(pos_norm_of_isPrimary (Finset.mem_filter.mp hvV).2.1).2, hvs⟩
        have h1 : (∑ m ∈ Finset.Icc 1 s, a_v m) =
            ∑ v ∈ V_t.filter (fun v => v.norm.toNat ≤ s),
              if (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ) then F (u * v) else 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps_s]
          refine Finset.sum_congr rfl fun m hmI => ?_
          have hms : m ≤ s := (Finset.mem_Icc.mp hmI).2
          dsimp only [a_v]
          congr 1; ext v; simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hms⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        have hiff_s : ∀ v : GaussianInt, IsPrimary v →
            (((v ∈ V_t ∧ v.norm.toNat ≤ s) ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)) ↔
             (v ∈ (gDisk B_s).filter IsPrimary ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (B_s : ℤ))) := by
          intro v hvp
          have hun_Z : (u.norm.toNat : ℤ) = u.norm := Int.toNat_of_nonneg (gnorm_nonneg u)
          have hvn_Z : (v.norm.toNat : ℤ) = v.norm := Int.toNat_of_nonneg (gnorm_nonneg v)
          have hu1 : (1 : ℤ) ≤ u.norm := (pos_norm_of_isPrimary hup).1
          have hmul_Z : (u * v).norm = (u.norm.toNat : ℤ) * (v.norm.toNat : ℤ) := by
            rw [Zsqrtd.norm_mul, hun_Z, hvn_Z]
          constructor
          · rintro ⟨⟨_, hvs⟩, hLuv, huvt⟩
            have huv_us : (u * v).norm ≤ ((u.norm.toNat * s : ℕ) : ℤ) := by
              rw [hmul_Z]; push_cast
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hvs) (Nat.cast_nonneg _)
            have huv_Bs : (u * v).norm ≤ (B_s : ℤ) := by
              dsimp only [B_s]; rw [Nat.cast_min]; exact le_min huvt huv_us
            have hv_Bs : v.norm ≤ (B_s : ℤ) := by
              have hle1 : 1 * v.norm ≤ u.norm * v.norm := mul_le_mul_of_nonneg_right hu1 (gnorm_nonneg v)
              rw [one_mul, ← Zsqrtd.norm_mul] at hle1; exact hle1.trans huv_Bs
            exact ⟨Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le hv_Bs, hvp⟩, hLuv, huv_Bs⟩
          · rintro ⟨_, hLuv, huv_Bs⟩
            have huvt : (u * v).norm ≤ (t : ℤ) :=
              huv_Bs.trans (by exact_mod_cast Nat.min_le_left t (u.norm.toNat * s))
            have huv_us : (u * v).norm ≤ ((u.norm.toNat * s : ℕ) : ℤ) :=
              huv_Bs.trans (by exact_mod_cast Nat.min_le_right t (u.norm.toNat * s))
            have hvt : v.norm ≤ (t : ℤ) := by
              have hle1 : 1 * v.norm ≤ u.norm * v.norm := mul_le_mul_of_nonneg_right hu1 (gnorm_nonneg v)
              rw [one_mul, ← Zsqrtd.norm_mul] at hle1; exact hle1.trans huvt
            have hvs : v.norm.toNat ≤ s := by
              rw [hmul_Z] at huv_us
              have hnat : u.norm.toNat * v.norm.toNat ≤ u.norm.toNat * s := by exact_mod_cast huv_us
              exact Nat.le_of_mul_le_mul_left hnat (pos_norm_of_isPrimary hup).2
            exact ⟨⟨Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le hvt, hvp, hvt⟩, hvs⟩, hLuv, huvt⟩
        rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
        congr 1; ext v
        constructor
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv1, hc⟩
          rcases Finset.mem_filter.mp hv1 with ⟨hvV, hvs⟩
          have hvp : IsPrimary v := (Finset.mem_filter.mp hvV).2.1
          have hr := (hiff_s v hvp).mp ⟨⟨hvV, hvs⟩, hc⟩
          exact Finset.mem_filter.mpr ⟨hr.1, hr.2⟩
        · intro hv
          rcases Finset.mem_filter.mp hv with ⟨hv1, hc⟩
          have hvp : IsPrimary v := (Finset.mem_filter.mp hv1).2
          have hl := (hiff_s v hvp).mpr ⟨hv1, hc⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hl.1, hl.2⟩
      rw [hcol]
      have hBs_le : z₀.norm.toNat * B_s ≤ D₁ :=
        (Nat.mul_le_mul_left z₀.norm.toNat ((Nat.min_le_left t _).trans htR)).trans hR_D
      have h1u := single_z0_u_typeI_bound hz₀ hup hD₁ hQ hBs_le a₀ b₀ θ₁ θ₂ (A := L')
      have hun_le : ((z₀ * u).norm : ℝ) ≤ (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have huR : (u.norm : ℝ) ≤ (U_V : ℝ) := by exact_mod_cast hu_le
        exact mul_le_mul_of_nonneg_left (by nlinarith : (u.norm : ℝ) ≤ (U_V : ℝ) ^ 2)
          (by exact_mod_cast gnorm_nonneg z₀)
      refine h1u.trans ?_
      have hQD : 0 ≤ (Q : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hm := mul_le_mul_of_nonneg_left hun_le hQD
      dsimp only [B_inner, L_D]
      linarith [show (Q : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) * ((z₀ * u).norm : ℝ) =
        (Q : ℝ) * ((z₀ * u).norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) by ring,
        show (Q : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) * ((z₀.norm : ℝ) * (U_V : ℝ) ^ 2) =
        (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) by ring]
    have hab := abel_sum_nondecreasing_bound a_v (fun n => Real.log (n : ℝ)) ht1
      (by simp) (fun n hn => Real.log_le_log
        (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        (by exact_mod_cast Nat.le_succ n)) hB_in_nn hpart_v
    have hlogt : Real.log (t : ℝ) ≤ L_D := by
      dsimp only [L_D]
      linarith [Real.log_le_log (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht1)
        (show (t : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast htR.trans hR'_le_D)]
    have hab' : ‖∑ n ∈ Finset.Icc 1 t, a_v n * (Real.log (n : ℝ) : ℂ)‖ ≤ 2 * B_inner * L_D :=
      hab.trans (mul_le_mul_of_nonneg_left hlogt (mul_nonneg zero_le_two hB_in_nn))
    calc |(fiMu u : ℝ)| * ‖∑ n ∈ Finset.Icc 1 t, a_v n * (Real.log (n : ℝ) : ℂ)‖
        ≤ 1 * (2 * B_inner * L_D) := mul_le_mul hmu_le hab' (norm_nonneg _) zero_le_one
      _ = B_u1 := by dsimp only [B_u1, B_inner]; ring
  have hLD2 : (1 : ℝ) ≤ L_D ^ 2 := by nlinarith
  have hterm2_nn : 0 ≤ 1440 * L_D * ((Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
    have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
    positivity
  have hterm2_le := mul_le_mul_of_nonneg_left hLD2 hterm2_nn
  calc ‖∑ u ∈ U₁, _‖ ≤ ∑ u ∈ U₁, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ U₁, B_u1 := Finset.sum_le_sum hterm_u1
    _ = (U₁.card : ℝ) * B_u1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (U_V : ℝ) ^ 2) * B_u1 := mul_le_mul_of_nonneg_right hU1_card hB_u1_nn
    _ ≤ 1440 * L_D ^ 3 *
        ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
         (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
        dsimp only [B_u1]; linarith

private lemma vaughan_S_II_spin_bound :
    ∃ C_II : ℝ, 0 < C_II ∧
      ∀ {D₁ Q U_V K₂ L' R' t : ℕ} {z₀ : GaussianInt} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ},
        IsPrimary z₀ → 1 ≤ D₁ → 1 ≤ Q → 2 ≤ U_V → 1 ≤ K₂ →
        t ≤ R' → z₀.norm.toNat * R' ≤ D₁ →
        ‖∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
          ∑ u ∈ (fiDivisors w).filter (fun u => (U_V : ℤ) < u.norm ∧ (U_V : ℤ) < (w / u).norm),
            (fiVaughanC U_V u : ℂ) * ((fiMu (w / u) : ℝ) : ℂ) *
              gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)‖ ≤
          C_II * (Real.log (D₁ : ℝ) + 2) ^ 4 *
            ((D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
             (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) := by
  obtain ⟨C_hyp, hC_hyp, hhyp⟩ := hyperbola_bilinear_gSpin_bound
  refine ⟨2 * C_hyp, by positivity,
    fun {D₁ Q U_V K₂ L' R' t z₀ a₀ b₀ θ₁ θ₂} hz₀ hD₁ hQ hUV hK₂ htR hR_D => ?_⟩
  let F (w : GaussianInt) : ℂ := gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)
  have hF_np : ∀ w, IsPrimary w → ¬ IsPrimitive w → F w = 0 := fun w hw hnp =>
    gSpinCS_eq_zero_of_not_isPrimitive Q a₀ b₀ θ₁ θ₂ (isPrimary_mul hz₀ hw)
      (not_isPrimitive_mul_right hw hnp)
  set d₀ := z₀.norm.toNat
  have hd0_pos : 1 ≤ d₀ := (pos_norm_of_isPrimary hz₀).2
  have hd0_Z : (d₀ : ℤ) = z₀.norm := Int.toNat_of_nonneg (gnorm_nonneg z₀)
  have hR'_le_D : R' ≤ D₁ := (Nat.le_mul_of_pos_left R' hd0_pos).trans hR_D
  have hM0_2 : 2 ≤ U_V + 1 := Nat.le_add_right_of_le hUV
  have hUV_posR : (0 : ℝ) < (U_V : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hUV)
  have hL_log : (2 : ℝ) ≤ Real.log (D₁ : ℝ) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  have hLD_pos : 0 < L_D := by linarith
  have hu_le_t : ∀ u, IsPrimary u → ((U_V : ℤ) < u.norm ∧ u.norm ≤ (t : ℤ)) → u.norm ≤ (t : ℤ) :=
    fun _ _ h => h.2
  set W_t := (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ))
  have hSII_prep : (∑ w ∈ W_t, ∑ u ∈ (fiDivisors w).filter
      (fun u => (U_V : ℤ) < u.norm ∧ (U_V : ℤ) < (w / u).norm),
      (fiVaughanC U_V u : ℂ) * ((fiMu (w / u) : ℝ) : ℂ) * F w) =
    ∑ w ∈ W_t, ∑ u ∈ (fiDivisors w).filter
      (fun u => ((U_V : ℤ) < u.norm ∧ u.norm ≤ (t : ℤ)) ∧ (U_V : ℤ) < (w / u).norm),
      (fiVaughanC U_V u : ℂ) * ((fiMu (w / u) : ℝ) : ℂ) * F w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases Finset.mem_filter.mp hw with ⟨_, hwp, _, hwt⟩
    congr 1; ext u; simp only [Finset.mem_filter]
    refine ⟨fun ⟨huD, h1, h2⟩ => ⟨huD, ⟨h1, ?_⟩, h2⟩, fun ⟨huD, ⟨h1, _⟩, h2⟩ => ⟨huD, h1, h2⟩⟩
    have hle_gn := GaussianChen.gnorm_le_of_dvd
      (ne_zero_of_odd_norm (odd_norm_of_isPrimary hwp)) ((mem_fiDivisors_iff hwp).mp huD).2
    have hleZ : u.norm ≤ w.norm := by
      rw [← GaussianChen.gnorm_coe_int u, ← GaussianChen.gnorm_coe_int w]
      exact_mod_cast hle_gn
    exact hleZ.trans hwt
  rw [hSII_prep, sum_W_fiDivisors_eq_mul (M_u := t) htR
    (fun u => (U_V : ℤ) < u.norm ∧ u.norm ≤ (t : ℤ)) (fun v => (U_V : ℤ) < v.norm) hu_le_t
    (fun u v w => (fiVaughanC U_V u : ℂ) * ((fiMu v : ℝ) : ℂ) * F w)]
  set U_all := (gDisk t).filter (fun u => IsPrimary u ∧ (U_V : ℤ) < u.norm ∧ u.norm ≤ (t : ℤ))
  set V_all := (gDisk t).filter (fun v => IsPrimary v ∧ v.norm ≤ (t : ℤ))
  set U_p := U_all.filter (fun u => IsPrimitive (z₀ * u))
  set V_p := V_all.filter (fun v => IsPrimitive v ∧ (U_V : ℤ) < v.norm)
  set U' := U_p.image (fun u => z₀ * u)
  have hz₀_ne : z₀ ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hz₀)
  have hdiv_z0 : ∀ u, IsPrimary u → (z₀ * u) / z₀ = u := fun u hup => by
    have hpr_mul := isPrimary_mul hz₀ hup
    have hz0_div : z₀ ∈ fiDivisors (z₀ * u) :=
      (mem_fiDivisors_iff hpr_mul).mpr ⟨hz₀, dvd_mul_right z₀ u⟩
    exact mul_left_cancel₀ hz₀_ne (cofactor_mem_fiDivisors hpr_mul hz0_div).1
  let a_fn (u' : GaussianInt) : ℂ := ((fiVaughanC U_V (u' / z₀) / L_D : ℝ) : ℂ)
  let b_fn (v : GaussianInt) : ℂ := ((fiMu v : ℝ) : ℂ)
  let L_fn (u' : GaussianInt) : ℕ := (d₀ * L' + u'.norm.toNat - 1) / u'.norm.toNat
  let R_fn (u' : GaussianInt) : ℕ := (d₀ * t) / u'.norm.toNat
  have hrew_II :
      (∑ u ∈ U_all, ∑ v ∈ V_all,
        if (U_V : ℤ) < v.norm ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
        then (fiVaughanC U_V u : ℂ) * ((fiMu v : ℝ) : ℂ) * F (u * v) else 0) =
      (L_D : ℂ) * ∑ u' ∈ U', ∑ v ∈ V_p,
        if (L_fn u' : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u' : ℤ)
        then a_fn u' * b_fn v * gSpinCS Q a₀ b₀ θ₁ θ₂ (u' * v) else 0 := by
    have h1 : (∑ u ∈ U_all, ∑ v ∈ V_all,
        if (U_V : ℤ) < v.norm ∧ (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
        then (fiVaughanC U_V u : ℂ) * ((fiMu v : ℝ) : ℂ) * F (u * v) else 0) =
        ∑ u ∈ U_p, ∑ v ∈ V_p,
          if (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
          then (fiVaughanC U_V u : ℂ) * ((fiMu v : ℝ) : ℂ) * F (u * v) else 0 := by
      symm
      refine (Finset.sum_congr rfl fun u hu => ?_).trans
        (Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_)
      · have hup : IsPrimary u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
        refine (Finset.sum_congr rfl fun v hv => ?_).trans
          (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_)
        · have hvU : (U_V : ℤ) < v.norm := (Finset.mem_filter.mp hv).2.2
          by_cases hc : (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
          · rw [ite_eq_left_iff.mpr (fun h => absurd hc h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨hvU, hc⟩ h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc),
                ite_eq_right_iff.mpr (fun h => absurd h.2 hc)]
        · have hvp : IsPrimary v := (Finset.mem_filter.mp hv).2.1
          by_cases hvU : (U_V : ℤ) < v.norm
          · have hnp_v : ¬ IsPrimitive v := fun hp => hnot (Finset.mem_filter.mpr ⟨hv, hp, hvU⟩)
            have hF0 : F (u * v) = 0 :=
              hF_np (u * v) (isPrimary_mul hup hvp) (not_isPrimitive_mul_right hvp hnp_v)
            rw [hF0, mul_zero, ite_self]
          · exact ite_eq_right_iff.mpr fun hc => absurd hc.1 hvU
      · have hup : IsPrimary u := (Finset.mem_filter.mp hu).2.1
        have hnp_u : ¬ IsPrimitive (z₀ * u) := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvp : IsPrimary v := (Finset.mem_filter.mp hv).2.1
        have hF0 : F (u * v) = 0 := by
          dsimp only [F]; rw [← mul_assoc]
          have hnp_uv : ¬ IsPrimitive ((z₀ * u) * v) := by
            rw [mul_comm]; exact not_isPrimitive_mul_right (isPrimary_mul hz₀ hup) hnp_u
          exact gSpinCS_eq_zero_of_not_isPrimitive Q a₀ b₀ θ₁ θ₂
            (isPrimary_mul (isPrimary_mul hz₀ hup) hvp) hnp_uv
        rw [hF0, mul_zero, ite_self]
    rw [h1, Finset.mul_sum]
    have hinj : Set.InjOn (fun u => z₀ * u) U_p := fun u₁ _ u₂ _ heq =>
      mul_left_cancel₀ hz₀_ne heq
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hup : IsPrimary u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hiff_uv : ((L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)) ↔
        ((L_fn (z₀ * u) : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn (z₀ * u) : ℤ)) := by
      set m : ℕ := (z₀ * u).norm.toNat
      have hm_pos : 1 ≤ m := (pos_norm_of_isPrimary (isPrimary_mul hz₀ hup)).2
      have hm_eq : m = d₀ * u.norm.toNat := by
        have hZ : (m : ℤ) = ((d₀ * u.norm.toNat : ℕ) : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg (gnorm_nonneg (z₀ * u)), Zsqrtd.norm_mul, hd0_Z,
              Int.toNat_of_nonneg (gnorm_nonneg u)]
        exact_mod_cast hZ
      have hu_Z : (u.norm.toNat : ℤ) = u.norm := Int.toNat_of_nonneg (gnorm_nonneg u)
      have hv_Z : (v.norm.toNat : ℤ) = v.norm := Int.toNat_of_nonneg (gnorm_nonneg v)
      have hmul_uv : (u * v).norm = (u.norm.toNat : ℤ) * (v.norm.toNat : ℤ) := by
        rw [Zsqrtd.norm_mul, hu_Z, hv_Z]
      have hlo_iff : (L' : ℤ) ≤ (u * v).norm ↔ (L_fn (z₀ * u) : ℤ) ≤ v.norm := by
        have h1 : (L' : ℤ) ≤ (u.norm.toNat : ℤ) * (v.norm.toNat : ℤ) ↔
            L' ≤ u.norm.toNat * v.norm.toNat := by exact_mod_cast Iff.rfl
        have h2 : L' ≤ u.norm.toNat * v.norm.toNat ↔ d₀ * L' ≤ m * v.norm.toNat := by
          rw [hm_eq, mul_assoc]
          exact ⟨Nat.mul_le_mul_left d₀, fun h => Nat.le_of_mul_le_mul_left h hd0_pos⟩
        have h3 : (L_fn (z₀ * u) : ℤ) ≤ v.norm ↔ L_fn (z₀ * u) ≤ v.norm.toNat := by
          rw [← hv_Z]; exact_mod_cast Iff.rfl
        rw [hmul_uv, h1, h2, h3]; exact (ceil_div_le_iff hm_pos).symm
      have hhi_iff : (u * v).norm ≤ (t : ℤ) ↔ v.norm ≤ (R_fn (z₀ * u) : ℤ) := by
        have h1 : (u.norm.toNat : ℤ) * (v.norm.toNat : ℤ) ≤ (t : ℤ) ↔
            u.norm.toNat * v.norm.toNat ≤ t := by exact_mod_cast Iff.rfl
        have h2 : u.norm.toNat * v.norm.toNat ≤ t ↔ v.norm.toNat * m ≤ d₀ * t := by
          rw [hm_eq, show v.norm.toNat * (d₀ * u.norm.toNat) = d₀ * (u.norm.toNat * v.norm.toNat) by ring]
          exact ⟨Nat.mul_le_mul_left d₀, fun h => Nat.le_of_mul_le_mul_left h hd0_pos⟩
        have h3 : v.norm ≤ (R_fn (z₀ * u) : ℤ) ↔ v.norm.toNat ≤ R_fn (z₀ * u) := by
          rw [← hv_Z]; exact_mod_cast Iff.rfl
        rw [hmul_uv, h1, h2, h3]; exact (Nat.le_div_iff_mul_le hm_pos).symm
      exact and_congr hlo_iff hhi_iff
    by_cases hc : (L' : ℤ) ≤ (u * v).norm ∧ (u * v).norm ≤ (t : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h),
          ite_eq_left_iff.mpr (fun h => absurd (hiff_uv.mp hc) h)]
      dsimp only [a_fn, b_fn, F]
      rw [hdiv_z0 u hup, mul_assoc z₀ u v]
      have hLD_ne : (L_D : ℂ) ≠ 0 := by exact_mod_cast hLD_pos.ne'
      push_cast; field_simp [hLD_ne]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc),
          ite_eq_right_iff.mpr (fun h => absurd (hiff_uv.mpr h) hc), mul_zero]
  rw [hrew_II, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLD_pos]
  have hU'_spec : ∀ u' ∈ U', IsPrimary u' ∧ IsPrimitive u' ∧
      ((U_V + 1 : ℕ) : ℤ) ≤ u'.norm ∧ u'.norm ≤ (D₁ : ℤ) := fun u' hu' => by
    rcases Finset.mem_image.mp hu' with ⟨u, huP, rfl⟩
    rcases Finset.mem_filter.mp huP with ⟨huA, hpr_zu⟩
    rcases Finset.mem_filter.mp huA with ⟨_, hup, huU, hut⟩
    refine ⟨isPrimary_mul hz₀ hup, hpr_zu, ?_, ?_⟩
    · rw [Zsqrtd.norm_mul]
      have huU1 : ((U_V + 1 : ℕ) : ℤ) ≤ u.norm := by
        push_cast; exact Int.add_one_le_of_lt huU
      have h1 : (1 : ℤ) * ((U_V + 1 : ℕ) : ℤ) ≤ z₀.norm * u.norm :=
        mul_le_mul (pos_norm_of_isPrimary hz₀).1 huU1 (by positivity) (gnorm_nonneg z₀)
      simpa using h1
    · rw [Zsqrtd.norm_mul, ← hd0_Z]
      exact (mul_le_mul_of_nonneg_left hut (Nat.cast_nonneg d₀)).trans
        (by exact_mod_cast (Nat.mul_le_mul_left d₀ htR).trans hR_D)
  have hVp_spec : ∀ v ∈ V_p, IsPrimary v ∧ IsPrimitive v ∧
      ((U_V + 1 : ℕ) : ℤ) ≤ v.norm ∧ v.norm ≤ (D₁ : ℤ) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvA, hv_prim, hvU⟩
    rcases Finset.mem_filter.mp hvA with ⟨_, hvp, hvt⟩
    have hvU1 : ((U_V + 1 : ℕ) : ℤ) ≤ v.norm := by
      push_cast; exact Int.add_one_le_of_lt hvU
    exact ⟨hvp, hv_prim, hvU1, hvt.trans (by exact_mod_cast htR.trans hR'_le_D)⟩
  have hR_fn_le : ∀ u' ∈ U', u'.norm * (R_fn u' : ℤ) ≤ (D₁ : ℤ) := fun u' _ => by
    dsimp only [R_fn]
    rw [← Int.toNat_of_nonneg (gnorm_nonneg u')]
    have h1 : u'.norm.toNat * ((d₀ * t) / u'.norm.toNat) ≤ d₀ * t := Nat.mul_div_le (d₀ * t) _
    exact_mod_cast h1.trans ((Nat.mul_le_mul_left d₀ htR).trans hR_D)
  have ha_bd : ∀ u' ∈ U', ‖a_fn u'‖ ≤ 1 := fun u' hu' => by
    rcases Finset.mem_image.mp hu' with ⟨u, huP, rfl⟩
    have hup : IsPrimary u := (Finset.mem_filter.mp (Finset.mem_filter.mp huP).1).2.1
    have hut : u.norm ≤ (t : ℤ) := (Finset.mem_filter.mp (Finset.mem_filter.mp huP).1).2.2.2
    dsimp only [a_fn]
    rw [hdiv_z0 u hup, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (fiVaughanC_nonneg U_V u) hLD_pos.le), div_le_one hLD_pos]
    have hC_le := fiVaughanC_le (V_V := U_V) hup
    have hu_posR : (0 : ℝ) < (u.norm : ℝ) := by exact_mod_cast (pos_norm_of_isPrimary hup).1
    have hu_leDR : (u.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hut.trans (by exact_mod_cast htR.trans hR'_le_D)
    dsimp only [L_D]; linarith [Real.log_le_log hu_posR hu_leDR]
  have hb_bd : ∀ v ∈ V_p, ‖b_fn v‖ ≤ 1 := fun v _ => by
    dsimp only [b_fn]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_fiMu_le v
  refine (mul_le_mul_of_nonneg_left
    (hhyp hD₁ hM0_2 hM0_2 hQ hK₂ hU'_spec hVp_spec hR_fn_le ha_bd hb_bd) hLD_pos.le).trans ?_
  have hsq_UV : (D₁ : ℝ) / sqrt ((U_V + 1 : ℕ) : ℝ) ≤ (D₁ : ℝ) / sqrt (U_V : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg D₁) (Real.sqrt_pos.mpr hUV_posR)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ U_V))
  have hrpow_UV : ((min (U_V + 1) (U_V + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤
      (U_V : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [min_self]
    exact Real.rpow_le_rpow_of_nonpos hUV_posR (by exact_mod_cast Nat.le_succ U_V) (by norm_num)
  have hbr : (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt ((U_V + 1 : ℕ) : ℝ) +
      (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) *
        ((min (U_V + 1) (U_V + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * L_D ^ 2 ≤
      L_D ^ 2 * ((D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
        (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) := by
    have hLD2_ge1 : (1 : ℝ) ≤ L_D ^ 2 := by nlinarith
    have hd1_nn : 0 ≤ (D₁ : ℝ) / (K₂ : ℝ) := by positivity
    have hd2_nn : 0 ≤ (D₁ : ℝ) / sqrt (U_V : ℝ) := by positivity
    have hQKD_nn : 0 ≤ (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) := by positivity
    have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_UV hQKD_nn) (sq_nonneg L_D)
    nlinarith
  have hstep2 := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ L_D * (C_hyp * L_D))
  have hrhs_nn : 0 ≤ L_D ^ 4 * ((D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
      (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) := by positivity
  nlinarith [hC_hyp]

/-- **Single-Base Prime Spin Bound** via Gaussian Vaughan Identity (Type I PV + Type II hyperbola):
for fixed primary primitive \`z₀\` and prime norm window \`[L', R']\` with \`2 ≤ U_V < L' ≤ R'\`,
\`U_V * U_V ≤ D₁\`, and \`z₀.norm.toNat * R' ≤ D₁\`. -/
lemma single_base_prime_spin_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D₁ Q U_V K₂ L' R' : ℕ} {z₀ : GaussianInt} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ},
        IsPrimary z₀ → IsPrimitive z₀ →
        1 ≤ D₁ → 1 ≤ Q → 2 ≤ U_V → 1 ≤ K₂ →
        U_V < L' → L' ≤ R' → U_V * U_V ≤ D₁ → z₀.norm.toNat * R' ≤ D₁ →
        ‖∑ p ∈ (Finset.Icc L' R').filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)‖ ≤
          C * (Real.log (D₁ : ℝ) + 2) ^ 4 *
            (sqrt (D₁ : ℝ) +
             (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
             (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
             (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
             (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) := by
  obtain ⟨C_II, hC_II, hII⟩ := vaughan_S_II_spin_bound
  refine ⟨4000 + 4 * C_II, by positivity,
    fun {D₁ Q U_V K₂ L' R' z₀ a₀ b₀ θ₁ θ₂}
      hz₀ _hz₀_prim hD₁ hQ hUV hK₂ hUL hLR hUV_D hR_D => ?_⟩
  let F (w : GaussianInt) : ℂ := gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)
  have hF_bd : ∀ w, ‖F w‖ ≤ 1 := fun w => norm_gSpinCS_le Q a₀ b₀ θ₁ θ₂ (z₀ * w)
  have hF_np : ∀ w, IsPrimary w → ¬ IsPrimitive w → F w = 0 := fun w hw hnp =>
    gSpinCS_eq_zero_of_not_isPrimitive Q a₀ b₀ θ₁ θ₂ (isPrimary_mul hz₀ hw)
      (not_isPrimitive_mul_right hw hnp)
  have hd0_pos : 1 ≤ z₀.norm.toNat := (pos_norm_of_isPrimary hz₀).2
  have hR'_le_D : R' ≤ D₁ := (Nat.le_mul_of_pos_left R' hd0_pos).trans hR_D
  have hL'1 : 1 ≤ L' := by omega
  have hL'2 : 2 ≤ L' := by omega
  have hR'_ge1 : 1 ≤ R' := by omega
  have hL_log : (2 : ℝ) ≤ Real.log (D₁ : ℝ) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  set B_core : ℝ := (2000 + 2 * C_II) * L_D ^ 4 *
    (sqrt (D₁ : ℝ) +
     (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
     (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
     (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
     (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8)))
  have hB_nn : 0 ≤ B_core := by
    have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
    positivity
  let a_p (p : ℕ) : ℂ :=
    if L' ≤ p ∧ p.Prime ∧ Odd p then (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π else 0
  have hprefix : ∀ t ∈ Finset.Icc 1 R', ‖∑ p ∈ Finset.Icc 1 t, a_p p‖ ≤ B_core := by
    intro t htI
    rcases Finset.mem_Icc.mp htI with ⟨ht1, htR⟩
    by_cases hLt : L' ≤ t
    · have hrew_ap : (∑ p ∈ Finset.Icc 1 t, a_p p) =
          ∑ p ∈ (Finset.Icc L' t).filter (fun p => p.Prime ∧ Odd p),
            (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π := by
        dsimp only [a_p]; rw [Finset.sum_filter]
        symm
        refine (Finset.sum_congr rfl fun p hp => ?_).trans
          (Finset.sum_subset (fun p hp => Finset.mem_Icc.mpr
            ⟨hL'1.trans (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2⟩)
            (fun p hp hnot => ?_))
        · have hLp : L' ≤ p := (Finset.mem_Icc.mp hp).1
          by_cases hpo : p.Prime ∧ Odd p
          · rw [ite_eq_left_iff.mpr (fun h => absurd hpo h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨hLp, hpo⟩ h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hpo),
                ite_eq_right_iff.mpr (fun h => absurd h.2 hpo)]
        · have hnL : ¬ L' ≤ p := fun hL => hnot (Finset.mem_Icc.mpr ⟨hL, (Finset.mem_Icc.mp hp).2⟩)
          exact ite_eq_right_iff.mpr fun h => absurd h.1 hnL
      rw [hrew_ap]
      have hdiff_pp := prime_split_sub_fiLambda_bound hR'_ge1 htR hL'2 F hF_bd hF_np
      have hpp_le : 18 * sqrt (R' : ℝ) * (Real.log (R' : ℝ) + 2) ^ 2 ≤ 18 * L_D ^ 4 * sqrt (D₁ : ℝ) := by
        have hsq : sqrt (R' : ℝ) ≤ sqrt (D₁ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hR'_le_D)
        have hlog : Real.log (R' : ℝ) + 2 ≤ L_D := by
          dsimp only [L_D]
          linarith [Real.log_le_log (show (0 : ℝ) < (R' : ℝ) by exact_mod_cast hR'_ge1)
            (show (R' : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hR'_le_D)]
        have hlog_nn : 0 ≤ Real.log (R' : ℝ) + 2 := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (R' : ℝ) by exact_mod_cast hR'_ge1)]
        have hpow2 : (Real.log (R' : ℝ) + 2) ^ 2 ≤ L_D ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
        have hpow4 : L_D ^ 2 ≤ L_D ^ 4 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L_D) (by norm_num)
        have h1 := mul_le_mul hsq (hpow2.trans hpow4) (sq_nonneg _) (Real.sqrt_nonneg _)
        linarith
      have hv_split :
          (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
            (fiLambda w : ℂ) * F w) =
          (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
            ∑ u ∈ (fiDivisors w).filter (fun u => u.norm ≤ (U_V : ℤ) ∧ True),
              ((fiMu u : ℝ) : ℂ) * (Real.log ((w / u).norm : ℝ) : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)) -
          (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
            ∑ u ∈ (fiDivisors w).filter (fun u => u.norm ≤ (U_V : ℤ) * (U_V : ℤ) ∧ True),
              (fiVaughanA U_V U_V u : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)) +
          (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
            ∑ u ∈ (fiDivisors w).filter (fun u => (U_V : ℤ) < u.norm ∧ (U_V : ℤ) < (w / u).norm),
              (fiVaughanC U_V u : ℂ) * ((fiMu (w / u) : ℝ) : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * w)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨_, hwp, hwL, _⟩
        have hwU : (U_V : ℤ) < w.norm := lt_of_lt_of_le (by exact_mod_cast hUL) hwL
        dsimp only [F]
        rw [fi_vaughan_identity (U_V := U_V) (V_V := U_V) hwp hwU]
        simp only [and_true]; push_cast
        rw [add_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      have hI1_bd := vaughan_S_I1_spin_bound (L' := L') (a₀ := a₀) (b₀ := b₀) (θ₁ := θ₁) (θ₂ := θ₂)
        hz₀ hD₁ hQ hUV ht1 htR hR_D
      have hI2_bd := vaughan_S_I2_spin_bound (L' := L') (a₀ := a₀) (b₀ := b₀) (θ₁ := θ₁) (θ₂ := θ₂)
        hz₀ hD₁ hQ hUV hUV_D htR hR_D
      have hII_bd := hII (L' := L') (a₀ := a₀) (b₀ := b₀) (θ₁ := θ₁) (θ₂ := θ₂)
        hz₀ hD₁ hQ hUV hK₂ htR hR_D
      have hlam_bd :
          ‖∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
            (fiLambda w : ℂ) * F w‖ ≤
          1440 * L_D ^ 3 * ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
            (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) +
          720 * L_D ^ 3 * ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
            (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) +
          C_II * L_D ^ 4 * ((D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
            (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) := by
        rw [hv_split]
        exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hI1_bd hI2_bd)) hII_bd)
      have htot_t : ‖∑ p ∈ (Finset.Icc L' t).filter (fun p => p.Prime ∧ Odd p),
          (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π‖ ≤
          18 * L_D ^ 4 * sqrt (D₁ : ℝ) +
          (1440 * L_D ^ 3 * ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
            (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) +
          720 * L_D ^ 3 * ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
            (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) +
          C_II * L_D ^ 4 * ((D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
            (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8)))) := by
        have h1 := norm_add_le
          ((∑ p ∈ (Finset.Icc L' t).filter (fun p => p.Prime ∧ Odd p),
              (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π) -
            ∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
              (fiLambda w : ℂ) * F w)
          (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
            (fiLambda w : ℂ) * F w)
        rw [sub_add_cancel] at h1
        exact h1.trans (add_le_add (hdiff_pp.trans hpp_le) hlam_bd)
      refine htot_t.trans ?_
      have hUV_sum_nn : 0 ≤ (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
          (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by
        have : (0 : ℝ) ≤ (z₀.norm : ℝ) := by exact_mod_cast gnorm_nonneg z₀
        positivity
      have h2L3_le_L4 : 2 * L_D ^ 3 ≤ L_D ^ 4 := by
        have : 2 * L_D ^ 3 ≤ L_D * L_D ^ 3 := mul_le_mul_of_nonneg_right hL_log (by positivity)
        linarith [show L_D * L_D ^ 3 = L_D ^ 4 by ring]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2L3_le_L4 (by norm_num : (0 : ℝ) ≤ 1080)) hUV_sum_nn
      dsimp only [B_core]
      have hk1 : 0 ≤ L_D ^ 4 * sqrt (D₁ : ℝ) := by positivity
      have hk2 : 0 ≤ L_D ^ 4 * ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
          (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by positivity
      have hk3 : 0 ≤ L_D ^ 4 * ((D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
          (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) := by positivity
      nlinarith [hC_II]
    · have hzero : ∀ p ∈ Finset.Icc 1 t, a_p p = 0 := fun p hp =>
        ite_eq_right_iff.mpr fun hc => absurd (hc.1.trans (Finset.mem_Icc.mp hp).2) hLt
      rw [Finset.sum_eq_zero hzero, norm_zero]; exact hB_nn
  let f_inv (n : ℕ) : ℝ := 1 / Real.log ((max L' n : ℕ) : ℝ)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 : Real.log (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    rw [one_div, Real.log_inv] at h2; linarith
  have hlog_max_ge : ∀ n : ℕ, (1 : ℝ) / 2 ≤ Real.log ((max L' n : ℕ) : ℝ) := fun n => by
    have h2_le : (2 : ℝ) ≤ ((max L' n : ℕ) : ℝ) := by
      exact_mod_cast hL'2.trans (Nat.le_max_left L' n)
    exact hlog2_ge.trans (Real.log_le_log (by norm_num) h2_le)
  have hunweight :
      (∑ p ∈ (Finset.Icc L' R').filter (fun p => p.Prime ∧ Odd p),
        ∑ π ∈ primPrimary p, F π) =
      ∑ p ∈ Finset.Icc 1 R', a_p p * (f_inv p : ℂ) := by
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun p hp => ?_).trans
      (Finset.sum_subset (fun p hp => Finset.mem_Icc.mpr
        ⟨hL'1.trans (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2⟩)
        (fun p hp hnot => ?_))
    · have hLp : L' ≤ p := (Finset.mem_Icc.mp hp).1
      dsimp only [a_p, f_inv]
      rw [Nat.max_eq_right hLp]
      by_cases hpo : p.Prime ∧ Odd p
      · rw [ite_eq_left_iff.mpr (fun h => absurd hpo h),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hLp, hpo⟩ h)]
        have hlogp_pos : (0 : ℝ) < Real.log (p : ℝ) := by
          have := hlog_max_ge p; rw [Nat.max_eq_right hLp] at this; linarith
        have hlogp_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogp_pos.ne'
        rw [one_div, Complex.ofReal_inv, mul_comm ((Real.log (p : ℝ) : ℂ) * _),
            ← mul_assoc, inv_mul_cancel₀ hlogp_ne, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hpo),
            ite_eq_right_iff.mpr (fun h => absurd h.2 hpo), zero_mul]
    · have hnL : ¬ L' ≤ p := fun hL => hnot (Finset.mem_Icc.mpr ⟨hL, (Finset.mem_Icc.mp hp).2⟩)
      dsimp only [a_p]
      rw [ite_eq_right_iff.mpr fun h => absurd h.1 hnL, zero_mul]
  rw [hunweight]
  have hf_R : 0 ≤ f_inv R' := by
    dsimp only [f_inv]; have := hlog_max_ge R'; positivity
  have hf_anti : ∀ n ∈ Finset.Icc 1 (R' - 1), f_inv (n + 1) ≤ f_inv n := fun n _ => by
    dsimp only [f_inv]
    have hpos : 0 < Real.log ((max L' n : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) (hlog_max_ge n)
    have hle_max : max L' n ≤ max L' (n + 1) := max_le_max_left L' (Nat.le_succ n)
    have hmax_pos : (0 : ℝ) < ((max L' n : ℕ) : ℝ) :=
      lt_of_lt_of_le zero_lt_two (by exact_mod_cast hL'2.trans (Nat.le_max_left L' n))
    have hlog_le : Real.log ((max L' n : ℕ) : ℝ) ≤ Real.log ((max L' (n + 1) : ℕ) : ℝ) :=
      Real.log_le_log hmax_pos (by exact_mod_cast hle_max)
    exact div_le_div_of_nonneg_left zero_le_one hpos hlog_le
  have hf1_le2 : f_inv 1 ≤ 2 := by
    dsimp only [f_inv]
    have hpos : 0 < Real.log ((max L' 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) (hlog_max_ge 1)
    rw [div_le_iff₀ hpos]
    linarith [hlog_max_ge 1]
  have hab_end := abel_sum_nonincreasing_bound a_p f_inv hR'_ge1 hf_R hf_anti hB_nn hprefix
  refine (hab_end.trans (mul_le_mul_of_nonneg_left hf1_le2 hB_nn)).trans_eq ?_
  dsimp only [B_core, L_D]; ring


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
