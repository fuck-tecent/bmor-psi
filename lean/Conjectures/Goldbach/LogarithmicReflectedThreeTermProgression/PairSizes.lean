import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairMeans
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! A common scale for the Fourier estimates, correlation errors and endpoints.
The powers of the common scale follow the estimates of FixedCluster.Scales. -/

noncomputable section
namespace ShortAP.Pairs
open Finset Filter
open FixedCluster (scale scale_pow scale_pow_full scale_tendsto)

def tol : ℝ := c0 / 4096

set_option maxRecDepth 4096 in
theorem tol_positive : 0 < tol := by unfold tol c0; positivity

theorem tol_small : tol ≤ 1 / 4096 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold c0
  exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))

def level (X : ℕ) := ⌊(X:ℝ)^(1/100000 : ℝ)⌋₊

structure Sizes (X A : ℕ) : Prop where
  big : 100 ≤ scale X
  hx : 2 ≤ X
  hL : 2 ≤ L X
  hD : (2000000:ℝ) ≤ D X
  hH : 100 * H X ≤ X
  hlog : (L X : ℝ)^(A+2) ≤ scale X
  hcost : 32 ≤ tol * scale X
  hwin : 64000 ≤ c0^2 * scale X
  hq : ∀ q : ℕ, L X ^ 59 ≤ q ^ 10 → 20 ≤ q

set_option maxRecDepth 4096 in
theorem sizes_eventually (A : ℕ) : ∀ᶠ X in atTop, Sizes X A := by
  have hp := tol_positive
  have hc := pos
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop 100), eventually_ge_atTop 2,
    L_tendsto.eventually (eventually_ge_atTop 2), D_tendsto.eventually (eventually_ge_atTop 2000000),
    eventually_H_le, eventually_pow_le 1 ((A+2)*1000),
    scale_tendsto.eventually (eventually_ge_atTop (32 / tol)),
    scale_tendsto.eventually (eventually_ge_atTop (64000 / c0^2)),
    eventually_q_ge 20] with X hs hx hl hd hh he h₁ h₂ hq
  refine ⟨hs, hx, hl, by exact_mod_cast hd, hh, ?_, (div_le_iff₀' hp).mp h₁,
    (div_le_iff₀' (pow_pos hc 2)).mp h₂, hq⟩
  apply le_of_pow_le_pow_left₀ (by decide : (1000 : ℕ) ≠ 0) (by linarith only [hs])
  rw [← pow_mul, scale_pow_full]
  rw [one_mul] at he
  exact_mod_cast he

namespace Sizes

variable {X A q a b N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ} (r : Sizes X A)
include r

theorem hs : 1 ≤ scale X := by linarith only [r.big]

theorem hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by have := r.hx; omega)

theorem hl1 : 1 ≤ (L X:ℝ) := by exact_mod_cast (show 1 ≤ L X by have := r.hL; omega)

theorem hLscale : (L X : ℝ) ≤ scale X :=
  (le_self_pow₀ r.hl1 (by omega : A+2 ≠ 0)).trans r.hlog

theorem hWscale : (W X : ℝ) ≤ scale X :=
  (Nat.cast_le.mpr (W_le_L (le_trans (by decide) r.hL))).trans r.hLscale

theorem hWr : W X ≤ PrimeMid.radius X :=
  Nat.le_floor (r.hWscale.trans (Real.rpow_le_rpow_of_exponent_le r.hx1 (by norm_num)))

theorem hmR : 1 ≤ PrimeMid.radius X := (W_pos X).trans_le r.hWr

theorem hmY : 1 ≤ level X := Nat.le_floor
  (by simpa using Real.one_le_rpow r.hx1 (by norm_num : (0:ℝ) ≤ 1/100000))

theorem hY : (level X : ℝ) ≤ scale X :=
  (Nat.floor_le (show 0 ≤ (X:ℝ)^(1/100000:ℝ) by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le r.hx1 (by norm_num))

theorem hR : (PrimeMid.radius X : ℝ) ≤ scale X ^ 84 := by
  rw [scale_pow]
  exact (Nat.floor_le (show 0 ≤ (X:ℝ)^(1/12:ℝ) by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le r.hx1 (by norm_num))

theorem hM : ((level X * PrimeMid.radius X * PrimeMid.radius X : ℕ) : ℝ) ≤ scale X ^ 200 := by
  push_cast
  refine (mul_le_mul (mul_le_mul r.hY r.hR (by positivity) (zero_le_one.trans r.hs))
    r.hR (by positivity) (by have := r.hs; positivity)).trans ?_
  rw [← pow_succ', ← pow_add]
  exact pow_le_pow_right₀ r.hs (by decide)

theorem hE (s : Sample X A q a b N₀ E) : (scale X)^998 ≤ (E.card : ℝ) := by
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le r.hs)
  calc
    _ = scale X ^ 999 := (pow_succ _ _).symm
    _ ≤ scale X ^ 1000 := pow_le_pow_right₀ r.hs (by decide)
    _ = X := scale_pow_full _
    _ ≤ _ := s.many.trans (mul_le_mul_of_nonneg_left r.hlog (by positivity))

theorem hI (s : Sample X A q a b N₀ E) : (scale X)^998 ≤ ((I X b).card : ℝ) := by
  have hS := r.hs
  have hw := r.hWscale
  have hc : (X:ℝ) ≤ 30 * W X * (I X b).card := by exact_mod_cast s.I_lower r.hH
  apply le_of_mul_le_mul_left _ (show 0 < 30 * scale X by positivity)
  calc
    _ ≤ (scale X * scale X) * scale X ^ 998 := by gcongr; linarith only [r.big]
    _ = scale X ^ 1000 := by rw [← sq, ← pow_add]
    _ = X := scale_pow_full _
    _ ≤ _ := hc.trans (by gcongr)

set_option maxRecDepth 4096 in
theorem hbound (s : Sample X A q a b N₀ E) {M : ℕ} (hm : (M:ℝ) ≤ scale X^200) :
    32 * (M:ℝ)^4 ≤ (I X b).card * tol := by
  have hs := r.hs
  have ht := tol_positive
  calc
    _ ≤ (tol * scale X) * (scale X ^ 200)^4 := by gcongr; exact r.hcost
    _ = tol * scale X ^ 801 := by rw [mul_assoc, ← pow_mul, ← pow_succ']
    _ ≤ tol * (I X b).card := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hs (by decide : (801:ℕ) ≤ 998)).trans (r.hI s)) ht.le
    _ = _ := mul_comm _ _

theorem hMX {M : ℕ} (hm : (M:ℝ) ≤ scale X^200) : M ≤ X := by
  have he : (M:ℝ) ≤ X := hm.trans
    ((pow_le_pow_right₀ r.hs (by decide : (200:ℕ) ≤ 1000)).trans_eq (scale_pow_full _))
  exact_mod_cast he

end Sizes

theorem admissible {X b n : ℕ} (hn : n ∈ I X b) :
    (X:ℤ) ≤ 5 * (n:ℤ) ∧ (n:ℤ) ≤ 2 * (X:ℤ) := by
  obtain ⟨h₁,h₂,-⟩ := FixedCluster.mem_starts.mp hn
  omega

theorem ordered {X A q a b N₀ N n : ℕ} {E : Finset ℕ} (s : Sample X A q a b N₀ E)
    (hN : N ∈ E) (hn : n ∈ I X b) : n < N := by
  obtain ⟨h₁,h₂,-⟩ := FixedCluster.mem_starts.mp hn
  have := (mem_Icc.mp (s.sub hN)).1
  omega

theorem unit_pair {X A q a b N₀ N n : ℕ} {E : Finset ℕ} (s : Sample X A q a b N₀ E)
    (hN : N ∈ E) (hn : n ∈ I X b) :
    n.Coprime (W X) ∧ (N-n).Coprime (W X) := by
  have he : N % W X = a % W X := by rw [← s.res N hN, Nat.mod_mod]
  simpa only [W, mul_zero, add_zero] using
    FixedCluster.wheelShifts_coprime s.wheel (by decide : 0 < 1) he
      (FixedCluster.mem_starts.mp hn).2.2 (by simpa using (ordered s hN hn).le)

end ShortAP.Pairs
