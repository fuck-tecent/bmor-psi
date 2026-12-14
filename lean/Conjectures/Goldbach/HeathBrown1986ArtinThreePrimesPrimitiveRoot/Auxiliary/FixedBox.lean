import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part055
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedPay

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedBox.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Dyadic estimates for the two frequencies of the fixed shift

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 015,
019, 050, 054 and 055 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90). The ambient length is 2^k
and the shift entering the spectral transform is one.
-/

noncomputable section
open Filter Finset Goldbach.Dyadic2k.HighModulus
open BilateralLocal R15
namespace HBFixedSieve.Price

def SpectralRows (k : ℕ) : Prop :=
  let H := (2:ℕ)^k
    ∀ {ρ σ z e C N i : ℕ} [NeZero e] {α t : ℤ} {T : Finset ℕ} {b : ℕ → ℂ} {V : ℝ},
      let P := ρ*(z*σ)
      Odd ρ → Odd (z*σ) → ρ.Coprime (z*σ) → |t*α| = 1 →
      0 < C → C ≤ H^3 → 0 < N → e < P → P ≤ H → i ≤ k →
      (e:ℝ) ≤ 4 * (H:ℝ)^(4/1000000:ℝ) →
      freqBox T V →
      (2:ℝ)^i ≤ (H:ℝ)^(20/1000000:ℝ) * (P:ℝ) →
      V ≤ (H:ℝ)^(20/1000000:ℝ) * (P:ℝ) →
      (H:ℝ)*(2:ℝ)^i*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(20/1000000:ℝ) →
      ‖r16Box 1 ρ σ e N C z α t i T b‖ ≤
        (H:ℝ)^(1/2000:ℝ) * Real.sqrt (2^i) *
          (max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*2^i)))^(1/4:ℝ) *
          Real.sqrt (coeffSq T b)

def ScaledRows (H M N Q D R : ℕ) : Prop :=
  ∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R),
  ∀ ρ σ : ℕ, R^2 ≤ ρ → 0 < σ →
  ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ≤ r6DispY N e C (r6BoxU H) σ →
  V ≤ ((4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R (r6BoxU H)*
    r5WSize (r5DispShort H N) R*σ:ℕ):ℝ) →
  (U ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ) ∧
    V ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ)) ∧
  (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ)

theorem scaled_rows (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    R4Scale H (r4X H N) Q D R → ScaledRows H M N Q D R := by
  filter_upwards [r16_box_all P] with k h H M N Q D R A₀ A hp hs
  intro e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  have hb := h M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  exact ⟨hb.1,hb.2.1⟩

theorem steps_bound {Y : ℝ} {j k m : ℕ} (hj : j ∈ r16Steps Y)
    (hm : ⌊Y⌋₊ ≤ m) (hk : m ≤ 2^k) :
    j ≤ k ∧ (2:ℝ)^j ≤ 2*(m:ℝ) := by
  unfold r16Steps at hj
  split at hj
  next hy =>
    have hl : j ≤ Nat.clog 2 ⌊Y⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
    refine ⟨hl.trans (Nat.clog_le_of_le_pow (hm.trans hk)), ?_⟩
    cases j with
    | zero =>
      have ht : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
      have hp : (1:ℝ) ≤ m := by exact_mod_cast ht.trans hm
      rw [pow_zero]
      linarith
    | succ j =>
      have h : 2^j < ⌊Y⌋₊ := Nat.pow_lt_of_lt_clog hl
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le.trans hm) (by norm_num)
  next => simp at hj

variable {H ρ σ z e C N : ℕ} [hh : R6Large H]

theorem small_e (he : e ∈ r4Aux H N) :
    (e:ℝ) ≤ 4 * (H:ℝ)^(4/1000000:ℝ) := by
  have hu : 1 ≤ r6BoxU H := Real.one_le_rpow hh.large.le (by norm_num)
  have h₁ : (e:ℝ) ≤ 2*r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
  have hp : (H:ℝ)^(4/1000000:ℝ) = r6BoxU H ^ 4 := by rw [r6_box_pow]; norm_num
  rw [hp]
  linarith only [h₁,r6_box_E H N hu]

theorem scale_upgrade {U V : ℝ} (hz : 0 < z)
    (hu : U/2 ≤ (H:ℝ)^(12/1000000:ℝ)*((ρ*σ:ℕ):ℝ))
    (hv : V ≤ (H:ℝ)^(12/1000000:ℝ)*((ρ*σ:ℕ):ℝ))
    (hprod : (H:ℝ)*(U/2)*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ)) :
    U ≤ (H:ℝ)^(20/1000000:ℝ)*((ρ*(z*σ):ℕ):ℝ) ∧
    V ≤ (H:ℝ)^(20/1000000:ℝ)*((ρ*(z*σ):ℕ):ℝ) ∧
    (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(20/1000000:ℝ) := by
  have hc : ((ρ*σ:ℕ):ℝ) ≤ ((ρ*(z*σ):ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left ρ (Nat.le_mul_of_pos_left _ hz))
  have hw {d : ℝ} (hd : d ≤ 13/1000000) :
      2 * (H:ℝ)^d ≤ (H:ℝ)^(20/1000000:ℝ) :=
    (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      (r6_exact H d)).raise (by unfold r6ι; linarith)).le
  refine ⟨?_,?_,?_⟩
  · have ht := mul_le_mul (hw (by norm_num : (12/1000000:ℝ) ≤ 13/1000000)) hc
      (by positivity) (by positivity)
    linarith only [ht,hu]
  · exact hv.trans (mul_le_mul (r6_mono (by norm_num)) hc (by positivity) (by positivity))
  · have ht := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)
    exact (show (H:ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) =
      2*((H:ℝ)*(U/2)*V/((σ:ℝ)^2*(C:ℝ)^2*ρ)) by ring).trans_le (ht.trans (hw le_rfl))

omit hh in
theorem row_level {P : ℕ} (hp : 0 < P) (hl : (P:ℝ)^2 ≤ (H:ℝ)/4) :
    P ≤ H := by
  have h₁ : (1:ℝ) ≤ P := by exact_mod_cast hp
  exact Nat.cast_le (α := ℝ) |>.mp (by nlinarith [Nat.cast_nonneg (α := ℝ) H])

theorem sign_prod {α t : ℤ} (hα : α = 1 ∨ α = -1) (ht : t = 1 ∨ t = -1) :
    |t*α| = 1 := by
  rcases hα with rfl|rfl <;> rcases ht with rfl|rfl <;> decide

set_option maxHeartbeats 700000 in
theorem row_bound {M Q D R k i : ℕ} {x : R6Axis}
    [NeZero e] {α t : ℤ} {T : Finset ℕ} {b : ℕ → ℂ} {V : ℝ}
    (hk : H = 2^k) (hH : 3 ≤ H) (hE : 2 ≤ r4E H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R)
    (h : R6DispRanges H M N Q D R (r6BoxU H))
    (hx : R6Fit H M N Q D R (r5DispShort H N) x)
    (hsc : ScaledRows H M N Q D R) (hspec : SpectralRows k)
    (he : e ∈ r4Aux H N) (hc : C ∈ r5Centers (N*r5WSize (r5DispShort H N) R))
    (hρ : R^2 ≤ ρ) (hσ : σ ∈ Icc (r5WSize (!(r5DispShort H N)) R)
      (4*(r5WSize (!(r5DispShort H N)) R)^2))
    (hoρ : Odd ρ) (hoσ : Odd σ) (hz : z = 1 ∨ z = e)
    (hcop : ρ.Coprime (z*σ)) (hlev : ((ρ*(z*σ):ℕ):ℝ)^2 ≤ (H:ℝ)/4)
    (hα : α = 1 ∨ α = -1) (ht : t = 1 ∨ t = -1)
    (hi : i ∈ r16Steps (r6DispY N e C (r6BoxU H) σ))
    (hf : freqBox T V)
    (hv : V ≤ ((4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R (r6BoxU H)*
      r5WSize (r5DispShort H N) R*σ:ℕ):ℝ)) :
    ‖r16Box 1 ρ σ e N C z α t i T b‖ ≤
      budget H N R e C *
        Real.sqrt (r6DispM N e C (r5WSize (!(r5DispShort H N)) R) (r6BoxU H)) *
        Real.sqrt (coeffSq T b) := by
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hoz : Odd z := by
    rcases hz with rfl|rfl
    · exact odd_one
    · exact r6_aux_odd hE he
  have hP := hoρ.mul (hoz.mul hoσ)
  have heP : e < ρ*(z*σ) := (e_lt_r hx he).trans_le
    (((Nat.le_self_pow (by decide : 2 ≠ 0) R).trans hρ).trans
      (Nat.le_mul_of_pos_right _ (hoz.mul hoσ).pos))
  have hRH : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  obtain ⟨hc₀,hc₁,hc₂⟩ := r5_centers_range h.nlarge hc
  have hcH : C ≤ H^3 := hc₂.trans ((Nat.mul_le_mul hH
    (Nat.mul_le_mul hNH ((r6_T_size _ hR).1.trans hRH))).trans_eq (by ring))
  have hc₃ : N*r5WSize (r5DispShort H N) R ≤ 4*C := by omega
  have hmin := freq_max hx hc₃ (r6_fit_M' hx he hc₂)
  have hfloor := Nat.floor_mono (r6_Y_mono N e C hδ (mem_Icc.mp hσ).2)
  have hm : r6DispM N e C (r5WSize (!(r5DispShort H N)) R) (r6BoxU H) ≤ 2^k :=
    (h.second _ he _ hc).trans_eq hk
  obtain ⟨hi',hiM⟩ := steps_bound hi hfloor hm
  have hu : (2:ℝ)^i/2 ≤ r6DispY N e C (r6BoxU H) σ := by linarith only [r16_step_le hi]
  have hv₀ : 0 ≤ V := (by norm_num : (0:ℝ) ≤ 1/2).trans hf.1
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hsc e he C hc ρ σ hρ hoσ.pos _ _ (by positivity) hv₀ hu hv
  obtain ⟨hu',hv',hprod⟩ := scale_upgrade hoz.pos h₁ h₂ h₃
  have hsp : ‖r16Box 1 ρ σ e N C z α t i T b‖ ≤
      (H:ℝ)^(1/2000:ℝ) * Real.sqrt (2^i) *
        (max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*2^i)))^(1/4:ℝ) *
        Real.sqrt (coeffSq T b) := by
    unfold SpectralRows at hspec
    rw [← hk] at hspec
    exact hspec hoρ (hoz.mul hoσ) hcop (sign_prod hα ht)
      hc₀ hcH hN heP (row_level hP.pos hlev) hi' (small_e he) hf hu' hv' hprod
  exact hsp.trans (mul_le_mul_of_nonneg_right
    (spectral_cost hR hρ hoz.pos (by positivity) hiM hmin) (Real.sqrt_nonneg _))

end HBFixedSieve.Price
