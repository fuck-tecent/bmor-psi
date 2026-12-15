import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C001ErdosGRH
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C021Gram
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C024Ladder

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Ladder.Theta
/-! # A prime count uniform in shrinking relative widths -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder

/-- The sole prime number theorem input for short multiplicative bands. -/
def Theta : Prop :=
  ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / (Real.log x)^2

theorem pow_lower {ξ : ℝ} (h : 0 ≤ ξ) : 1+ξ/2 ≤ (2:ℝ)^ξ := by
  have hlog : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hlog h,Real.add_one_le_exp (Real.log 2 * ξ)]

/-- Strict containment suffices, so integer endpoints may be excluded.
The test set P may also contain arbitrary additional integers. -/
theorem Theta.count (h : Theta) :
    ∀ᶠ X : ℝ in atTop, ∀ (ξ : ℝ) (P : Finset ℕ),
      100 / (Real.log X)^2 ≤ ξ → ξ ≤ 1 →
      (∀ p : ℕ, Nat.Prime p → X < p → (p:ℝ) < X * (2:ℝ)^ξ → p ∈ P) →
      X * ξ ≤ 32 * (P.card:ℝ) * Real.log X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℝ)] with X hx hx'
  intro ξ P hl hu hm
  have hX : 0 < X := by linarith
  have hlog := Real.log_pos (by linarith : 1 < X)
  have hξ : 0 < ξ := (by positivity : 0 < 100/(Real.log X)^2).trans_le hl
  let Y := X + X*ξ/4
  have hxy : X ≤ Y := by unfold Y; linarith [mul_pos hX hξ]
  have hy : Y ≤ 2*X := by unfold Y; nlinarith
  have ht : Y < X * (2:ℝ)^ξ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_lower hξ.le) hX.le)
    unfold Y
    nlinarith
  have hlo : X*ξ/8 ≤ Chebyshev.theta Y - Chebyshev.theta X := by
    have h₁ := (abs_le.mp (hN X hx)).2
    have h₂ := (abs_le.mp (hN Y (hx.trans hxy))).1
    have he : X/(Real.log X)^2 ≤ X*ξ/100 := by
      have hv := mul_le_mul_of_nonneg_left hl hX.le
      rw [← mul_div_assoc] at hv
      rw [← mul_one_div]
      linarith [show X * (1 / Real.log X ^ 2) = (X * 100 / Real.log X ^ 2) / 100 by ring]
    have hf : Y/(Real.log Y)^2 ≤ 2 * (X*ξ/100) := by
      calc
        _ ≤ 2*X/(Real.log X)^2 := div_le_div₀ (by positivity) hy
          (by positivity) (pow_le_pow_left₀ hlog.le (Real.log_le_log hX hxy) _)
        _ ≤ _ := by rw [mul_div_assoc]; linarith
    unfold Y at *
    linarith [mul_pos hX hξ]
  let S := (Ioc 0 ⌊X⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊Y⌋₊).filter Nat.Prime
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₃,h₄.trans (Nat.floor_mono hxy)⟩,h₂⟩
  have hmem (p : ℕ) (hp : p ∈ T \ S) : p ∈ P ∧ Real.log p ≤ 2*Real.log X := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_Ioc.mp h₃
    have h₇ : ⌊X⌋₊ < p := lt_of_not_ge (fun hh =>
      h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅,hh⟩,h₄⟩))
    have h₈ := (Nat.le_floor_iff (hX.le.trans hxy)).mp h₆
    refine ⟨hm p h₄ ((Nat.floor_lt hX.le).mp h₇) (h₈.trans_lt ht),?_⟩
    have h₉ := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (h₈.trans (hy.trans (show 2*X ≤ X^2 by nlinarith)))
    rw [Real.log_pow] at h₉
    simpa using h₉
  have hc : (T\S).card ≤ P.card := card_le_card (fun p hp => (hmem p hp).1)
  have hhi : Chebyshev.theta Y - Chebyshev.theta X ≤ (P.card:ℝ) * (2*Real.log X) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ∑ _ ∈ T\S, 2*Real.log X := sum_le_sum fun p hp => (hmem p hp).2
      _ = ((T\S).card:ℝ) * (2*Real.log X) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  linarith [mul_pos hX hξ]

end Chowla.Ladder
end
end

-- Chowla.Ladder.Short
/-! # Size and reciprocal mass of a narrow band -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Band

/-- Half-open band at an integer lower endpoint and real log-width. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (Ico x (2*x)).filter (fun p => Nat.Prime p ∧ (p:ℝ) < x*(2:ℝ)^ξ)

/-- Dyadic strip at the small-prime levels. -/
def row (ξ : ℝ) (k : ℕ) := strip (2^k) ξ

variable {ξ X : ℝ} {P : Finset ℕ} {x k j : ℕ}

theorem mem_strip (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ strip x ξ ↔ Nat.Prime p ∧ (x:ℝ) ≤ p ∧ (p:ℝ) < x*(2:ℝ)^ξ := by
  rw [strip,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hl,_⟩,hp,hu⟩
    exact ⟨hp,by exact_mod_cast hl,hu⟩
  · rintro ⟨hp,hl,hu⟩
    have hpow : (2:ℝ)^ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ
    have h₁ := hu.trans_le (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg x))
    rw [mul_comm] at h₁
    exact ⟨⟨by exact_mod_cast hl,by exact_mod_cast h₁⟩,hp,hu⟩

theorem mem_row (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ row ξ k ↔ Nat.Prime p ∧ (2:ℝ)^k ≤ p ∧ (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ := by
  rw [row,mem_strip hξ]
  push_cast
  rfl

theorem strip_prime (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) : Nat.Prime p :=
  (mem_filter.mp h).2.1

theorem strip_dyadic (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) :
    x ≤ p ∧ p < 2*x := mem_Ico.mp (mem_filter.mp h).1

theorem row_range (hξ : ξ ≤ 1) (hn : (row ξ k).Nonempty) :
    Narrow (row ξ k) k ξ :=
  ⟨strip_prime _ _,hn,fun _ h => ((mem_row hξ).mp h).2⟩

theorem row_full (hξ : ξ ≤ 1) (k : ℕ) : Full (row ξ k) k ξ :=
  fun _ hp hl hu => (mem_row hξ).mpr ⟨hp,hl,hu⟩

theorem row_disjoint (ξ : ℝ) (hne : k ≠ j) : Disjoint (row ξ k) (row ξ j) := by
  refine disjoint_left.mpr fun p hk hj => ?_
  obtain ⟨hk,hk'⟩ := strip_dyadic _ _ p hk
  obtain ⟨hj,hj'⟩ := strip_dyadic _ _ p hj
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from h)
    rw [pow_succ'] at ht
    omega
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k from h)
    rw [pow_succ'] at ht
    omega

theorem strip_card (x : ℕ) (ξ : ℝ) : (strip x ξ).card ≤ x := by
  have hc := card_le_card (show strip x ξ ⊆ Ico x (2*x) from filter_subset ..)
  rw [Nat.card_Ico] at hc
  omega

theorem strip_upper (hx : 0 < x) (ξ : ℝ) : mass (strip x ξ) ≤ 1 := by
  calc
    _ ≤ ∑ _ ∈ strip x ξ, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (strip_dyadic _ _ _ h).1)
    _ = ((strip x ξ).card:ℝ) / x := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast strip_card x ξ)

/-- A cardinality bound implies a lower mass estimate. -/
theorem mass_lower (hx : 1 < X)
    (hr : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ 2*X)
    (hc : X*ξ ≤ 32*(P.card:ℝ)*Real.log X) :
    ξ / (64*Real.log X) ≤ mass P := by
  have hx' : 0 < X := by linarith
  have hl := Real.log_pos hx
  calc
    _ ≤ (P.card:ℝ)/(2*X) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ = ∑ _ ∈ P, 1/(2*X) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by exact_mod_cast (hr p h).1.pos) (hr p h).2

/-- Pointwise statement supplied on every sufficiently large dyadic
endpoint, uniformly in the width. -/
def CountAt (X : ℝ) : Prop :=
  ∀ (ξ : ℝ) (P : Finset ℕ), 100 / (Real.log X)^2 ≤ ξ → ξ ≤ 1 →
    (∀ p : ℕ, Nat.Prime p → X < p → (p:ℝ) < X * (2:ℝ)^ξ → p ∈ P) →
    X * ξ ≤ 32 * (P.card:ℝ) * Real.log X

theorem strip_lower (hx : 1 < (x:ℝ)) (hc : CountAt x)
    (hξ : ξ ≤ 1) (hl : 100 / (Real.log (x:ℝ))^2 ≤ ξ) :
    ξ / (64*Real.log (x:ℝ)) ≤ mass (strip x ξ) := by
  refine mass_lower hx ?_ (hc ξ _ hl hξ fun p hp h₁ h₂ =>
    (mem_strip hξ).mpr ⟨hp,h₁.le,h₂⟩)
  exact fun p hm => ⟨strip_prime _ _ _ hm,by exact_mod_cast (strip_dyadic _ _ _ hm).2.le⟩

theorem nonempty_of_mass_pos (hm : 0 < mass P) : P.Nonempty := by
  by_contra he
  simp [mass,not_nonempty_iff_eq_empty.mp he] at hm

end Chowla.Ladder
end
end

-- Chowla.Ladder.Scale
/-! # The polynomial scale for simultaneous removal -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def scale (H : ℕ) := (H:ℝ)^(1/10:ℝ)
def left (H : ℕ) := (H:ℝ)^(29/400:ℝ)
def right (H : ℕ) := (H:ℝ)^(19/240:ℝ)
def indices (H : ℕ) := Finset.Ioc ⌊left H⌋₊ ⌊right H⌋₊

variable {a b c d : ℝ} {H k ℓ : ℕ}

theorem smaller_power (d : ℝ) (h : a < b) :
    ∀ᶠ H : ℕ in atTop, d * (H:ℝ)^a ≤ (H:ℝ)^b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop d] with H hh hH
  change d ≤ (H:ℝ)^(b-a) at hH
  simpa only [← Real.rpow_add (show (0:ℝ) < H by positivity),sub_add_cancel] using
    mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (H:ℝ)^a)

theorem log_smaller (d : ℝ) (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ H : ℕ in atTop, d * Real.log H ≤ (H:ℝ)^a := by
  have ho := (isLittleO_log_rpow_atTop ha).def (inv_pos.mpr hd)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho] with H hH h
  have h₀ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  rw [Real.norm_of_nonneg (Real.log_nonneg h₀), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ hd] at h
  linarith

theorem mem_indices (hk : k ∈ indices H) : Index H k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hk
  exact ⟨((Nat.floor_lt (by unfold left; positivity : 0 ≤ left H)).mp hl).le,
    (Nat.le_floor_iff (by unfold right; positivity : 0 ≤ right H)).mp hu⟩

theorem widths {H : ℕ} (h : 0 < H) : left H ≤ right H ∧ right H ≤ scale H ∧ scale H ≤ H := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast h
  unfold left right scale
  exact ⟨Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    by simpa using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1/10:ℝ) ≤ 1)⟩

/-- Bare scale inequalities used in the proof of the four selections. -/
structure Room (H : ℕ) : Prop where
  pos : 0 < H
  log : 300 ≤ Real.log H
  loglog : 1 ≤ R H
  third : 1 ≤ triple H
  gap : 16 * (3+Real.log H+3*(H:ℝ)^(1/15:ℝ)) ≤ left H
  exponent : 64 * right H * Real.log H ≤ scale H
  budget : 1000000000000 * (R H)^3 ≤ Real.log H
  fit : 3*(scale H)^9 ≤ (H:ℝ)

theorem room_eventually : ∀ᶠ H : ℕ in atTop, Room H := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hR : Tendsto (fun H : ℕ => R H) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hfit := smaller_power 3 (by norm_num : (1/10:ℝ)*(9:ℕ) < 1)
  have hex := log_smaller 64 (by norm_num) (by norm_num : (0:ℝ) < 1/10 - 19/240)
  have hgap := smaller_power 100 (by norm_num : (1/15:ℝ) < 29/400)
  have hb := (Real.tendsto_exp_div_pow_atTop 3).comp hR
  filter_upwards [eventually_gt_atTop 0,hlog.eventually_ge_atTop 300,
    hR.eventually_ge_atTop 1,triple_tendsto.eventually_ge_atTop 1,
    log_smaller 100 (by norm_num) (by norm_num : (0:ℝ) < 29/400), hgap, hex,
    hb.eventually_ge_atTop 1000000000000, hfit] with H h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change 300 ≤ Real.log (H:ℝ) at h₁
  change 1 ≤ R H at h₂
  refine ⟨h₀,h₁,h₂,h₃,?_,?_,?_,?_⟩
  · unfold left
    linarith
  · have he := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ (H:ℝ)^(19/240:ℝ))
    rw [← Real.rpow_add (by positivity),sub_add_cancel] at he
    unfold right scale
    linarith
  · change 1000000000000 ≤ Real.exp (R H) / (R H)^3 at h₇
    rw [le_div_iff₀ (by positivity)] at h₇
    have ht : Real.exp (R H) = Real.log H := Real.exp_log (by linarith)
    linarith
  · simpa only [Real.rpow_mul_natCast (Nat.cast_nonneg H),Real.rpow_one,scale] using h₈

theorem Room.log_le (r : Room H) : Real.log H ≤ scale H := by
  have hh := r.pos
  have hr : 1 ≤ right H :=
    Real.one_le_rpow (by exact_mod_cast hh) (by norm_num)
  nlinarith only [r.exponent,hr,r.log]

theorem Room.loglog_le (r : Room H) : R H ≤ Real.log H :=
  Real.log_le_self (by linarith [r.log])

theorem Room.loglog_cube (r : Room H) : (R H)^2 ≤ (R H)^3 :=
  pow_le_pow_right₀ r.loglog (by decide)

theorem Room.scale_one (r : Room H) : 1 ≤ scale H :=
  (show 1 ≤ Real.log H by linarith [r.log]).trans r.log_le

theorem Room.threshold_control (r : Room H) (hc : c ≤ 1) :
    1 / R H ≤ width (threshold c H) ∧ 1 / R H ≤ goal (threshold c H) := by
  have ht : 0 < triple H := by linarith [r.third]
  have hr : 0 < R H := by linarith [r.loglog]
  have he : Real.exp (triple H) = R H := Real.exp_log hr
  have ht' : triple H ≤ R H := Real.log_le_self hr.le
  constructor
  · rw [width,threshold,Real.rpow_neg ht.le,inv_pow,← Real.rpow_mul_natCast ht.le,
      one_div]
    have hsmall : (triple H) ^ (c/100 * (4:ℕ)) ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third
        (show c/100 * (4:ℕ) ≤ 1 by push_cast; linarith)
    exact inv_anti₀ (by positivity) (hsmall.trans ht')
  · rw [goal,threshold_z c ht,← he,one_div,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third hc
    linarith

theorem Room.index_room (r : Room H) (hi : Index H k) (g : Gap H ℓ) :
    16*(3 + Real.log H + (ℓ:ℝ)) ≤ (k:ℝ) := by
  linarith [r.gap,g.bounds.2,show left H ≤ (k:ℝ) from hi.1]

theorem Room.growth (r : Room H) (hi : Index H k) (g : Gap H ℓ)
    {j : ℕ} (hj : k-ℓ ≤ j) :
    (2^ℓ*H:ℕ) ≤ 2^j ∧ 100 * Real.log H ≤ Real.log ((2:ℝ)^j)^2 := by
  have hi' := r.index_room hi g
  have h₁ : (k:ℝ) ≤ j + (ℓ:ℝ) := by exact_mod_cast (by omega : k ≤ j + ℓ)
  have hlog : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have target : 8*(3+Real.log H)+7*(ℓ:ℝ) ≤ Real.log ((2:ℝ)^j) := by
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)]
  constructor
  · have hh := r.pos
    have h₂ := (Real.log_le_log_iff (by positivity : 0 < (2:ℝ)^ℓ*H)
      (by positivity : 0 < (2:ℝ)^j)).mp (by
        rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
        have hb : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hb,r.log,
          Nat.cast_nonneg (α := ℝ) ℓ])
    exact_mod_cast h₂
  · have ht : 8*Real.log H ≤ Real.log ((2:ℝ)^j) := by
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    nlinarith [r.log]

end Chowla.Ladder
end
end

-- Chowla.Ladder.Slices
/-! # Disjoint short prime bands inside one dyadic interval

The lower endpoints are even. Reserving gaps between consecutive
bands gives an integer construction with uniform cardinalities and a
fixed positive fraction of the reciprocal mass.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def slices (ξ : ℝ) := ⌈1/ξ⌉₊
def pitch (k : ℕ) (ξ : ℝ) := 2 * ⌈ξ * (2:ℝ)^k / 16⌉₊
def edge (k : ℕ) (ξ : ℝ) (j : ℕ) := 2^k + j * pitch k ξ
def group (ξ : ℝ) (k : ℕ) := (range (slices ξ)).image (edge k ξ)
def narrow (ξ : ℝ) (x : ℕ) := strip x (ξ/32)

variable {ξ : ℝ} {j k x y : ℕ}

theorem pow_upper (hξ : 0 ≤ ξ) (hu : ξ ≤ 1/2) : (2:ℝ)^ξ ≤ 1+2*ξ := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := Real.one_sub_inv_le_log_of_pos (show 0 < 1+2*ξ by positivity)
  have h₁ : ξ ≤ 1-(1+2*ξ)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp]
  exact (mul_le_of_le_one_left hξ hlog).trans (h₁.trans hb)

theorem slices_pos (hξ : 0 < ξ) : 0 < slices ξ := Nat.ceil_pos.mpr (by positivity)

theorem slices_le (hξ : 0 < ξ) (hu : ξ ≤ 1) : (slices ξ:ℝ) ≤ 2/ξ := by
  unfold slices
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/ξ)).le.trans ?_
  field_simp
  linarith

theorem slices_ge (hξ : 0 < ξ) : 1 ≤ (slices ξ:ℝ)*ξ :=
  (div_le_iff₀ hξ).mp (Nat.le_ceil _)

theorem pitch_ge (k : ℕ) (ξ : ℝ) : ξ * (2:ℝ)^k / 8 ≤ pitch k ξ := by
  unfold pitch
  push_cast
  linarith [Nat.le_ceil (ξ*(2:ℝ)^k/16)]

structure Grid (k : ℕ) (ξ : ℝ) : Prop where
  pos : 0 < ξ
  le : ξ ≤ 1
  large : 16 ≤ ξ * (2:ℝ)^k

namespace Grid

variable (g : Grid k ξ)
include g

theorem pitch_pos : 0 < pitch k ξ := by
  have hp : 0 < (pitch k ξ:ℝ) := by linarith [pitch_ge k ξ,g.large]
  exact_mod_cast hp

theorem pitch_le : (pitch k ξ:ℝ) ≤ ξ * (2:ℝ)^k / 4 := by
  have hx := g.pos
  unfold pitch
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ξ*(2:ℝ)^k/16),g.large]

theorem total : slices ξ * pitch k ξ ≤ 2^k := by
  have hx := g.pos
  have hh : (slices ξ:ℝ)*(pitch k ξ:ℝ) ≤ (2:ℝ)^k := by
    calc
      _ ≤ 2/ξ * (ξ*(2:ℝ)^k/4) :=
        mul_le_mul (slices_le g.pos g.le) g.pitch_le (by positivity) (by positivity)
      _ ≤ _ := by field_simp; linarith [show 0 < (2:ℝ)^k by positivity]
  exact_mod_cast hh

theorem edge_inside (hj : j < slices ξ) :
    2^k ≤ edge k ξ j ∧ edge k ξ j + pitch k ξ ≤ 2^(k+1) := by
  have hb := (Nat.mul_le_mul_right _ (show j+1 ≤ slices ξ from hj)).trans g.total
  rw [Nat.add_mul,one_mul] at hb
  unfold edge
  rw [pow_succ]
  omega

theorem inside (hx : x ∈ group ξ k) : 2^k ≤ x ∧ x < 2^(k+1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hb := g.edge_inside (mem_range.mp hj)
  exact ⟨hb.1,lt_of_lt_of_le (Nat.lt_add_of_pos_right g.pitch_pos) hb.2⟩

omit g in
theorem even (hk : 0 < k) (hx : x ∈ group ξ k) : Even x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk.ne').add
    ((even_two_mul _).mul_left j)

theorem ends (hx : x ∈ group ξ k) :
    (x:ℝ)*(2:ℝ)^(ξ/32) ≤ x+(pitch k ξ:ℝ) := by
  have hx' : (x:ℝ) ≤ 2*(2:ℝ)^k := by
    have hu := (g.inside hx).2.le
    rw [pow_succ'] at hu
    exact_mod_cast hu
  calc
    _ ≤ x*(1+2*(ξ/32)) := mul_le_mul_of_nonneg_left
      (pow_upper (by linarith [g.pos]) (by linarith [g.le])) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hx' g.pos.le,pitch_ge k ξ]

theorem prime_inside (hx : x ∈ group ξ k) {p : ℕ} (hp : p ∈ narrow ξ x) :
    2^k ≤ p ∧ p < 2^(k+1) := by
  obtain ⟨_,hl,hu⟩ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hp
  have hh : p < x+pitch k ξ := by exact_mod_cast hu.trans_le (g.ends hx)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have he := g.edge_inside (mem_range.mp hj)
  exact ⟨he.1.trans (by exact_mod_cast hl),hh.trans_le he.2⟩

theorem disjoint (hx : x ∈ group ξ k) (hy : y ∈ group ξ k) (hne : x ≠ y) :
    Disjoint (narrow ξ x) (narrow ξ y) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hp
  have h₂ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hq
  have h₃ : p < x+pitch k ξ := by exact_mod_cast h₁.2.2.trans_le (g.ends hx)
  have h₄ : p < y+pitch k ξ := by exact_mod_cast h₂.2.2.trans_le (g.ends hy)
  have h₅ := (strip_dyadic _ _ _ hp).1
  have h₆ := (strip_dyadic _ _ _ hq).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hneq : i ≠ j := fun he => hne (by rw [he])
  unfold edge at *
  rcases lt_or_gt_of_ne hneq with h|h
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show i+1 ≤ j from h)
    rw [Nat.add_mul,one_mul] at hb
    omega
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show j+1 ≤ i from h)
    rw [Nat.add_mul,one_mul] at hb
    omega

theorem card : (group ξ k).card = slices ξ := by
  have h : Function.Injective (edge k ξ) := by
    intro i j he
    exact Nat.mul_right_cancel g.pitch_pos (Nat.add_left_cancel he)
  rw [group,card_image_of_injective _ h,card_range]

end Grid
end Chowla.Ladder
end
end

-- Chowla.Ladder.Windows
/-! # Dictionaries and CRT periods at the common polynomial scale -/

noncomputable section
noncomputable section

open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band Erase

variable {W : Waves} {H ℓ k j : ℕ} {Z d ξ : ℝ}

/-- The fixed wave family has polynomial-size nets at mesh 1/m. -/
def Nets (W : Waves) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∃ D : Finset Word,
    Gram.Net W m D (1/(m:ℝ)) ∧ Real.log (4*(D.card:ℝ)^2) ≤ d * Real.log m

theorem Nets.windows (hn : Nets W) :
    ∀ᶠ H : ℕ in atTop, ∀ ℓ : ℕ, Gap H ℓ → ∀ Z : ℝ, 64*(H:ℝ) ≤ Z →
      Gram.Windows W Z ((2:ℝ)^ℓ*Z) H (2^ℓ*H) (scale H) := by
  obtain ⟨d,hd,hnet⟩ := hn
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hnet
  filter_upwards [room_eventually,eventually_ge_atTop m₀,
    smaller_power d (by norm_num : (29/400:ℝ) < 1/10)] with H r hH hsmall
  intro ℓ g Z hz
  have hp := r.pos
  have hle : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
  have ht : Real.log (↑(3*(2^ℓ*H)):ℝ) ≤ left H := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [r.gap,r.log,g.bounds.2,Real.log_le_self (by norm_num : (0:ℝ) ≤ 3),
      mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hlog,Nat.cast_nonneg (α := ℝ) ℓ]
  have hD (m : ℕ) (hl : H ≤ m) (hu : m ≤ 3*(2^ℓ*H)) :
      Gram.SmallNet W m (scale H) := by
    obtain ⟨D,hn',hcard⟩ := hm₀ m (hH.trans hl)
    have hpos := hp.trans_le hl
    refine ⟨D,1/(m:ℝ),hn',one_div_le_one_div_of_le
      (zero_lt_one.trans_le r.scale_one) ((widths hp).2.2.trans (Nat.cast_le.mpr hl)),
      hcard.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)).trans ht) hd.le).trans hsmall
  refine ⟨r.scale_one,le_min r.fit (r.fit.trans (Nat.cast_le.mpr hle)),hz,?_,
    hD _ (by omega) (by omega), hD _ (by omega) le_rfl⟩
  push_cast
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem log_modulus {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : ∀ p ∈ P, p ≤ j) : Real.log (modulus P) ≤ 2*j := by
  have hs : P ⊆ Nat.primesLE j :=
    fun p h => Nat.mem_primesLE.mpr ⟨hl p h,hp p h⟩
  calc
    _ = ∑ p ∈ P, Real.log p := by
      rw [modulus,Nat.cast_prod,Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
    _ ≤ ∑ p ∈ Nat.primesLE j, Real.log p := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun p h _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le))
    _ = Chebyshev.theta j := (Chebyshev.theta_eq_sum_primesLE_log j).symm
    _ ≤ Real.log 4 * (j:ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem period_small (hz : 1 < Z) (hR : 100 ≤ Real.log Z)
    (hB : (2:ℝ)^k ≤ Real.sqrt (Real.log Z)) (hj : j ≤ k) :
    (modulus (row ξ j):ℝ)^2 ≤ Z/32 := by
  have hv := log_modulus (strip_prime (2^j) ξ) (j := 2*2^j)
    (fun p hp => (strip_dyadic _ _ p hp).2.le)
  push_cast at hv
  change Real.log (modulus (row ξ j)) ≤ _ at hv
  have ht := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans hB
  have h₁ : 10 ≤ Real.sqrt (Real.log Z) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₂ : Real.log 32 ≤ 5 := by
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ := Real.sq_sqrt (Real.log_pos hz).le
  have hm : 0 < modulus (row ξ j) := modulus_pos (strip_prime _ _)
  have hp : 0 < Z := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_div hp.ne' (by norm_num)]
  push_cast
  nlinarith

theorem uniform_scale :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 →
      100 ≤ Real.log Z ∧ fence H ≤ R Z / 2 := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (fence_exp (by norm_num : (0:ℝ) < 1/2))
  let B := max A 100
  have hb : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) (le_max_right ..)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2*B^12)] with H hH
  intro Z hz hr _ ht
  change 2*B^12 ≤ (H:ℝ) at hH
  have hl : B ≤ R Z := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hr.le (by decide : 12 ≠ 0)
    linarith
  have hf := hA _ ((le_max_left ..).trans hl) _ ht
  have h₀ : 100 ≤ R Z := (le_max_right ..).trans hl
  exact ⟨h₀.trans (Real.log_le_self (Real.log_pos hz).le),by linarith⟩

end Chowla.Ladder
end
end

-- Chowla.Ladder.Budget
/-! # The common available reciprocal mass at two adjacent bands -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Ladder

def allowance (δ : ℝ) (k : ℕ) := width δ / (64*k)

variable {H : ℕ} {c : ℝ}

theorem allowance_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ allowance δ k :=
  div_nonneg (width_nonneg _) (by positivity)

theorem index_sum (r : Room H) :
    Real.log H / 300 ≤ ∑ k ∈ indices H, 1 / (k:ℝ) := by
  have ht (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, 1/(k:ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
    simp only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  let A := ⌊left H⌋₊
  let B := ⌊right H⌋₊
  have h₀ := r.pos
  have h₁ : 1 ≤ left H := Real.one_le_rpow (by exact_mod_cast h₀) (by norm_num)
  have ha : 1 ≤ A := Nat.le_floor (by simpa using h₁)
  have hab : A ≤ B := Nat.floor_mono (widths h₀).1
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = indices H := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [mem_sdiff,mem_Ioc]
    omega
  have he : ∑ k ∈ indices H, 1 / (k:ℝ) + ∑ k ∈ Ioc 0 A, 1/(k:ℝ) =
      ∑ k ∈ Ioc 0 B, 1/(k:ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht,← ht] at he
  have hl := harmonic_le_one_add_log A
  have hu := log_add_one_le_harmonic B
  have hla : Real.log A ≤ (29/400)*Real.log H := by
    have hlA : (A:ℝ) ≤ left H := Nat.floor_le (le_trans zero_le_one h₁)
    have hb := Real.log_le_log (by positivity : 0 < (A:ℝ)) hlA
    unfold left at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  have hub : (19/240)*Real.log H ≤ Real.log (↑(B+1):ℝ) := by
    have hle : right H ≤ (↑(B+1):ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hb := Real.log_le_log (by unfold right; positivity : 0 < right H) hle
    unfold right at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  linarith [r.log]

theorem allowance_sum (r : Room H) (hc : c ≤ 1) :
    1000000*(R H)^2 ≤ ∑ k ∈ indices H, allowance (threshold c H) k := by
  have hr : 0 < R H := by linarith [r.loglog]
  have hl : 0 < Real.log H := by linarith [r.log]
  have he : ∑ k ∈ indices H, allowance (threshold c H) k =
      width (threshold c H) / 64 * (∑ k ∈ indices H, 1 / (k:ℝ)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold allowance
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul
    (div_le_div_of_nonneg_right (r.threshold_control hc).1 (by norm_num : (0:ℝ) ≤ 64))
    (index_sum r) (by positivity) (div_nonneg (width_nonneg _) (by norm_num)))
  field_simp
  linarith [r.budget,pow_pos hr 3]

theorem selection_price (r : Room H) (hc : c ≤ 1) :
    4 * (100 * (768 + 49152/scale H * ∑ i ∈ indices H, allowance (threshold c H) i)) <
      (∑ i ∈ indices H, allowance (threshold c H) i) * goal (threshold c H)^2 := by
  let S := ∑ i ∈ indices H, allowance (threshold c H) i
  have hr : 0 < R H := by linarith [r.loglog]
  have hs : 1000000*(R H)^2 ≤ S := allowance_sum r hc
  have hs' : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hscale : 1000000000000*(R H)^2 ≤ scale H := by
    linarith [r.loglog_cube,r.budget,r.log_le]
  have hscale' : 0 < scale H := zero_lt_one.trans_le r.scale_one
  have h₁ : 4*(100*(49152 / scale H * S)) ≤ S/(2*R H^2) := by
    field_simp
    linarith [sq_nonneg (R H)]
  have h₂ : 4*(100*768) < S/(2*R H^2) := by
    field_simp
    linarith [pow_pos hr 2]
  have h₃ : S/(2*R H^2) + S/(2*R H^2) ≤ S * goal (threshold c H)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (r.threshold_control hc).2 2) hs'.le)
    exact le_of_eq (by field_simp; ring)
  change 4*(100*(768 + 49152/scale H * S)) < S * goal (threshold c H)^2
  linarith

end Chowla.Ladder
end
end

-- Chowla.Ladder.Removal
/-! # Supplying simultaneous mark removal from prime counts and wave nets -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Band

variable {Z c δ : ℝ} {H j k ℓ : ℕ} {W : Waves}

/-- All the controls needed to select a single index at the two lengths. -/
structure Available (H ℓ : ℕ) (Z δ : ℝ) : Prop where
  size : H ≤ 2^ℓ*H
  small : Small δ
  center : 1 < Z
  large : ∀ k ∈ indices H, ℓ < k
  prime : ∀ k ∈ indices H, ∀ j : ℕ, k-ℓ ≤ j → j ≤ k →
    2^ℓ*H ≤ 2^j ∧
    allowance δ k ≤ mass (row (width δ) j) ∧
    (mass (row (width δ) j))⁻¹ ≤ scale H ∧
    (Erase.modulus (row (width δ) j):ℝ)^2 ≤ Z/32

theorem mass_control (r : Room H) (hc : c ≤ 1) (hu : Usable c H)
    (hi : Index H k) (g : Gap H ℓ) (hj : k-ℓ ≤ j) (hj' : j ≤ k)
    (ht : CountAt ((2:ℝ)^j)) :
    allowance (threshold c H) k ≤ mass (row (width (threshold c H)) j) ∧
    (mass (row (width (threshold c H)) j))⁻¹ ≤ scale H := by
  let δ := threshold c H
  have hd := hu.ready.small
  have hl := (hu.index k ℓ hi g).1
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  have hp : 1 < (↑(2^j:ℕ):ℝ) := by
    push_cast
    exact one_lt_pow₀ (by norm_num) hjp.ne'
  have hlog := Real.log_pos hp
  have h₁ : 100 * Real.log H ≤ Real.log (↑(2^j:ℕ):ℝ)^2 := by
    push_cast
    exact (r.growth hi g hj).2
  have hr : 0 < R H := by linarith [r.loglog]
  have h₂ : 100 / Real.log (↑(2^j:ℕ):ℝ)^2 ≤ width δ := by
    apply le_trans _ (r.threshold_control hc).1
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith [r.loglog_le]
  have hn : CountAt (↑(2^j:ℕ):ℝ) := by push_cast; exact ht
  have h₃ := strip_lower hp hn hd.width_one h₂
  have h₄ : Real.log (↑(2^j:ℕ):ℝ) ≤ (k:ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (show Real.log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
        (Nat.cast_le.mpr hj')
  have hs : allowance δ k ≤ mass (row (width δ) j) :=
    (div_le_div_of_nonneg_left (width_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 64))).trans h₃
  refine ⟨hs,?_⟩
  have hw : 1/R H ≤ width δ := (r.threshold_control hc).1
  have h₅ : (scale H)⁻¹ ≤ allowance δ k := by
    have hp' := zero_lt_one.trans_le r.scale_one
    rw [allowance,← one_div]
    apply le_trans _ (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 64*(k:ℝ)))
    rw [← div_mul_eq_div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hv : (k:ℝ) ≤ right H := hi.2
    calc
      _ = 64 * (k:ℝ) * R H := by ring
      _ ≤ 64 * right H * Real.log H := mul_le_mul
        (mul_le_mul_of_nonneg_left hv (by norm_num)) r.loglog_le hr.le
        (by unfold right; positivity)
      _ ≤ _ := r.exponent
  have hl' := h₅.trans hs
  have hs' := inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le r.scale_one)) hl'
  simpa only [inv_inv] using hs'

theorem available_eventually (hθ : Theta) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ → Available H ℓ Z (threshold c H) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hθ.count
  filter_upwards [usable_eventually hc hc',room_eventually,uniform_scale,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A] with H hu r hs hH
  intro Z hz hr hh ht ℓ g
  obtain ⟨hl,hf⟩ := hs Z hz hr hh ht
  have hle : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨hle,hu.ready.small,hz,fun k h => (hu.index k ℓ (mem_indices h) g).1,?_⟩
  intro k hk j hj hj'
  have hi := mem_indices hk
  have h₁ := (r.growth hi g hj).1
  have h₂ := band_below_sqrt hi le_rfl hz hf
  have h₃ : A ≤ (2:ℝ)^j := hH.trans (by exact_mod_cast hle.trans h₁)
  have hm := mass_control r hc'.le hu hi g hj hj' (hA _ h₃)
  exact ⟨h₁,hm.1,hm.2,period_small hz hl h₂ hj'⟩

namespace Available
variable (D : Available H ℓ Z δ)
include D

theorem bands (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Bands (indices H) (fun k => row (width δ) (k-t)) (allowance δ) where
  prime _ _ := strip_prime _ _
  nonempty := by
    intro k hk
    have h₁ := D.large k hk
    have hp : 0 < allowance δ k := by
      have hδ := D.small.pos
      have hkp : 0 < k := by omega
      unfold allowance width
      positivity
    exact nonempty_of_mass_pos (hp.trans_le
      (D.prime k hk (k-t) (by omega) (by omega)).2.1)
  small _ _ := strip_upper (by positivity) _
  disjoint := by
    intro i hi j hj h
    have h₁ := D.large i hi
    have h₂ := D.large j hj
    exact row_disjoint _ (by omega)
  weight k hk := (D.prime k hk (k-t) (by omega) (by omega)).2.1

theorem large_at (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Large (indices H) (fun k => row (width δ) (k-t))
      Z ((2:ℝ)^ℓ*Z) H (2^ℓ*H) (scale H) where
  reciprocal k hk := (D.prime k hk (k-t) (by omega) (by omega)).2.2.1
  period := by
    intro k hk
    have hlo : Z ≤ (2:ℝ)^ℓ*Z :=
      le_mul_of_one_le_left (zero_le_one.trans D.center.le) (one_le_pow₀ (by norm_num))
    rw [min_eq_left hlo]
    exact (D.prime k hk (k-t) (by omega) (by omega)).2.2.2
  lower := by
    intro k hk p hp
    rw [max_eq_right D.size]
    exact (D.prime k hk (k-t) (by omega) (by omega)).1.trans
      (strip_dyadic _ _ _ hp).1

end Available

/-- The simultaneous selection in §A.3 requires just theta and nets. -/
theorem selector_eventually (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ → Selector W Z H ℓ (threshold c H) := by
  filter_upwards [available_eventually hθ hc hc',hn.windows,room_eventually] with H h₁ h₂ r
  intro Z hz hr hh ht ℓ g f hf
  have D := h₁ Z hz hr hh ht ℓ g
  have hleft := D.bands 0 (Nat.zero_le _)
  have hright := D.bands ℓ le_rfl
  obtain ⟨k,hk,hp,hq,hp',_⟩ := Gram.four (fun k _ => allowance_nonneg _ k)
    (goal_pos (threshold c H)).le (f := f) hf hleft hright (h₂ ℓ g Z hh)
    (D.large_at 0 (Nat.zero_le _)) (D.large_at ℓ le_rfl) (selection_price r hc'.le)
  exact ⟨k,_,_,_,mem_indices hk,row_range D.small.width_one (hleft.nonempty k hk),
    row_full D.small.width_one k,row_range D.small.width_one (hright.nonempty k hk),
    le_rfl,hp,hq,hp'⟩

/-- The remaining analytic input at the small lengths. -/
def EarlyRaising (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
    (H:ℝ) ≤ 2*(R Z)^12 → RaiseAt W Z H (threshold c H)

theorem early_supply (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1)
    (hr : EarlyRaising W c) : ∃ M, Early W c M := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((selector_eventually hθ hn hc hc').and hr)
  refine ⟨M,?_⟩
  intro H hh Z hz hR h₁ h₂ ℓ g
  exact ⟨(hM H hh).1 Z hz hR h₁ h₂ ℓ g,(hM H hh).2 Z hz hR h₁ h₂⟩

end Chowla.Ladder
end
end

-- Chowla.Ladder.ThetaGRH
/-! # Supplying the prime number theorem input from the zeta estimate -/

noncomputable section
noncomputable section
open Filter ErdosGRH

namespace Chowla.Ladder

theorem theta_of_zeta (hζ : ZetaNonvanishingRightOfHalf) : Theta := by
  obtain ⟨C,hC⟩ := chebyshev_psi_of_zeta hζ
  have ho := isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ) < 1/2)
  have hp : 0 < 2 + |C| := by positivity
  have hs := ho.def (show 0 < (2 + |C|)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hs]
    with x hx hl h
  have hx' : 0 < x := by linarith
  have hl' : 0 < Real.log x := by linarith
  change ‖Real.log x ^ (6:ℝ)‖ ≤ _ * ‖x ^ ((1:ℝ) / 2)‖ at h
  rw [← Real.sqrt_eq_rpow, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have h₁ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  have h₂ : Real.log x ≤ Real.log x ^ 4 := le_self_pow₀ hl (by decide)
  have h₃ : |Chebyshev.theta x - x| ≤ (2+|C|)*Real.sqrt x*Real.log x^4 := by
    calc
      _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
      _ ≤ 2*Real.sqrt x*Real.log x^4 + |C| * Real.sqrt x*Real.log x^4 := by
        rw [abs_sub_comm (Chebyshev.theta x)]
        exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2+|C|)*Real.sqrt x*Real.log x^4 * Real.log x^2 :=
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
    _ = (2+|C|)*Real.sqrt x*Real.log x^6 := by ring
    _ ≤ (2+|C|)*Real.sqrt x*((2+|C|)⁻¹ * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = x := by
      field_simp
      exact Real.sq_sqrt hx'.le

theorem theta_of_grh (h : DirichletLNonvanishingRightOfHalf) : Theta :=
  theta_of_zeta (zetaNonvanishing_of_GRH h)

end Chowla.Ladder
end
end

-- Chowla.Ladder.Last
/-! # Connecting the varying lengths to the ordered-prime walk -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The two exterior partitions. The first is indexed by its endpoint
P. Both unions and partitions are independent of the earlier lengths. -/
structure Marks where
  A : Finset ℕ
  B : Finset ℕ
  s : Finset ℕ
  t : Finset ℕ
  P : ℕ → Finset ℕ
  Q : ℕ → Finset ℕ

/-- Quantitative conditions on the fixed marks. -/
structure Sound (d : Marks) (X a b δ : ℝ) : Prop where
  partition₁ : Partition d.A d.s d.P
  partition₂ : Partition d.B d.t d.Q
  prime₁ : ∀ p ∈ d.A, Nat.Prime p
  prime₂ : ∀ p ∈ d.B, Nat.Prime p
  separate : Disjoint d.A d.B
  mass₁ : 2 ≤ mass d.A
  mass₂ : 2 ≤ mass d.B
  enough₁ : 1000 ≤ mass d.A*(b/6)^2
  enough₂ : 1000 ≤ mass d.B*(b/6)^2
  card₁ : (d.A.card:ℝ) ≤ 2*X
  card₂ : (d.B.card:ℝ) ≤ 2*X
  large₁ : ∀ p ∈ d.A, a*R X ≤ Real.log p
  large₂ : ∀ p ∈ d.B, a*R X ≤ Real.log p
  endpoint_pos : ∀ i ∈ d.s, 0 < i
  endpoint_large : ∀ i ∈ d.s, a*R X ≤ Real.log i
  band : ∀ i ∈ d.s, ∀ p ∈ d.P i, (i:ℝ) ≤ p ∧ (p:ℝ) ≤ (i:ℝ) * (2:ℝ)^(δ^10)

/-- Two remaining analytic estimates, on a single narrow band and a
single broad band. The sliding estimate uses the original waves. -/
structure LastEstimates (d : Marks) (W : Waves) (J H : ℕ) (Z δ C η : ℝ) : Prop where
  raise : ∀ i ∈ d.s, ∀ j : ℕ, j+1 < J →
    Raised W (d.P i) (Z*(i:ℝ)^j) (Z*(i:ℝ)^(j+1)) (H*i^j) (H*i^(j+1)) (δ^10) (z δ)
  sliding : ∀ i ∈ d.s, ∀ l ∈ d.t, Sliding.Estimate W
    (fun n => (F (d.P i) (mark (d.Q l)) J n : ℂ)) (Z*(i:ℝ)^(J-1))
      (3*(H*i^(J-1))) (C*(Real.log (i:ℝ))^(-η))

/-- Base inequalities depending on a fixed lower band exponent a and
the fixed logarithmic saving η. -/
structure Big (X a η : ℝ) : Prop extends Base X (height X) where
  fence : Ladder.fence (height X) ≤ a*R X
  posA : 0 < a
  power : 2*Real.sqrt (Real.log (R X)) ≤ η * Real.log (a*R X)

variable {X a b c C η δ Z : ℝ} {J H H₀ M : ℕ} {W : Waves} {d : Marks}

theorem big_eventually (ha : 0 < a) (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, Big X a η := by
  have h₁ := R_tendsto.eventually (fence_exp ha)
  have h₂ := Real.tendsto_log_atTop.comp R_tendsto
  filter_upwards [base_eventually,h₁,h₂.eventually_ge_atTop ((4/η)^2),
    h₂.eventually_ge_atTop (-2*Real.log a)] with X h h₃ h₄ h₅
  refine ⟨h,(h₃ _ h.upper).le,ha,?_⟩
  change (4/η)^2 ≤ Real.log (R X) at h₄
  change -2*Real.log a ≤ Real.log (R X) at h₅
  have h₆ : 0 ≤ Real.log (R X) := (sq_nonneg _).trans h₄
  have h₇ : 4/η ≤ Real.sqrt (Real.log (R X)) :=
    (Real.le_sqrt (by positivity) h₆).mpr h₄
  have h₈ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h₇)
    (Real.sqrt_nonneg (Real.log (R X)))
  rw [Real.log_mul ha.ne' h.pos.ne']
  linarith [mul_le_mul_of_nonneg_left h₅ he.le,
    congrArg (η * ·) (Real.sq_sqrt h₆)]

theorem Sound.exterior (s : Sound d X a b δ) (h : Big X a η) :
    Exterior d.A d.B (height X) :=
  ⟨s.prime₁,s.prime₂,s.separate,s.mass₁,s.mass₂,
    fun p hp => h.fence.trans (s.large₁ p hp),
    fun p hp => h.fence.trans (s.large₂ p hp)⟩

/-- The walk's auxiliary large parameter may be log R, since
the final length H is at most log X. -/
theorem final_log_z {X c : ℝ} {H : ℕ} (hc : c ≤ 1) (hh : H ≤ height X)
    (hbase : Base X (height X)) (h₁ : 1 ≤ triple H)
    (h₂ : 0 < Real.log (Real.log (H:ℝ))) (h₃ : 0 < Real.log (H:ℝ)) (hH : 0 < H) :
    z (threshold c H) ≤ Real.log (R X) := by
  rw [threshold_z c (by linarith)]
  have ht : (triple H)^c ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hc
  have hh' : (H:ℝ) ≤ height X := by exact_mod_cast hh
  exact ht.trans (Real.log_le_log h₂ ((Real.log_le_self h₃.le).trans
    (Real.log_le_log (by positivity) (hh'.trans hbase.log_size))))

theorem last (h : Big X a η) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (ht : Tail c b C J M) (hl : M ≤ H) (hu : H ≤ height X)
    (hZ : 32*(H:ℝ) ≤ Z)
    (s : Sound d X a b (threshold c H))
    (est : LastEstimates d W J H Z (threshold c H) C η) :
    best W (fixed d.A d.B) Z H 2 < threshold c H := by
  obtain ⟨h₁,h₂,h₃⟩ := ht.logs H hl
  have hH := (ht.usable H hl).pos
  have hz := final_log_z ht.exponent hu h.toBase h₁ h₂ h₃ hH
  have hpos := (ht.usable H hl).ready.small.pos
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  refine lt_of_le_of_lt (best_le ?_) (show threshold c H / 2 < threshold c H by linarith)
  intro w hw hk
  refine (s.partition₁.initial_aligned s.partition₂ (B := id) hH hy s.prime₁ s.prime₂
    s.separate s.mass₂ s.endpoint_pos s.band
    (fun i hi => raising_of_raised (est.raise i hi)) ?_ hJ
    (ht.constants H hl) rfl hz (ht.cost H hl) hw hk).le
  intro i hi l hl
  have hb : 0 < (i:ℝ) := by exact_mod_cast s.endpoint_pos i hi
  have hl₀ := mul_pos h.posA h.pos
  have hl₁ : 0 < Real.log i := hl₀.trans_le (s.endpoint_large i hi)
  have hp := h.power.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hl₀ (s.endpoint_large i hi)) he.le)
  let t := η * Real.log (Real.log i) / Real.log i
  have het : t * Real.log i = η * Real.log (Real.log i) := div_mul_cancel₀ _ hl₁.ne'
  have heq : (Real.log (i:ℝ)) ^ (-η) = (i:ℝ) ^ (-t) := by
    rw [Real.rpow_def_of_pos hl₁,Real.rpow_def_of_pos hb]
    congr 1
    linarith
  have hs := est.sliding i hi l hl
  rw [heq] at hs
  intro r k v hr hr' hk hk' hv hal
  exact terminal_of_power hH (s.endpoint_pos i hi) hZ hC hz (hp.trans_eq het.symm) hs
    hr hr' hk hk' hv hal

theorem first (h : Big X a η) (hb : 0 < b)
    (ht : Tail c b C J M) (d₀ : Early W c M)
    (hr : Route H₀ H) (hl : M ≤ H₀) (hu : H ≤ height X)
    (s : Sound d X a b (threshold c H))
    (hstart : b/6 ≤ best W plain (2*X) H₀ 1) :
    threshold c H ≤ best W (fixed d.A d.B) (Y X H₀ H) H 2 := by
  have hh := (ht.usable H₀ hl).pos
  have hx : 0 < X := lt_trans zero_lt_one h.gt
  have hs := insert_marks s.prime₁ s.prime₂ s.mass₁ s.mass₂ (by positivity)
    s.card₁ s.card₂ (by positivity : 0 < b/6) s.enough₁ s.enough₂ hh hstart
  exact reach_last hr hu h.toBase ⟨ht.usable,d₀⟩ hl (s.exterior h)
    (by linarith [ht.small H₀ hl])

/-- The analytic assumptions needed at the final length are local to
that length. The number of changes below it does not enter them. -/
def Late (W : Waves) (X a b c C η : ℝ) (J : ℕ) : Prop :=
  ∀ H : ℕ, H ≤ height X → height X < 2*H →
  ∀ Z : ℝ, 2*X ≤ Z → Z ≤ 2*X*height X →
  ∃ d : Marks, Sound d X a b (threshold c H) ∧
    LastEstimates d W J H Z (threshold c H) C η

/-- The finite implication at any original length h in [2^M,X]. -/
theorem sliding_bound {x h : ℕ} {A : ℕ → Word}
    (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2^M ≤ h) (hh' : h ≤ x) (D : SlidingTests W x h A) :
    ∑ u ∈ Finset.Ico x (2*x), ‖corr plain (A u) (Finset.Ico u (u+h))‖ < b * x * h := by
  by_contra! hstart
  obtain ⟨H₀,H,h₁,h₂,hr,hu,h₃⟩ := route_to_target ht.pos hh ht.powers _ hl
  have hH := (ht.usable H₀ h₁).pos
  have hpos : 0 < (x:ℝ) := zero_lt_one.trans hx.gt
  have hpos' : 0 < x := by exact_mod_cast hpos
  have hinit := initial_of_norm D hphase hpos' hh' hH h₂ hstart
  have hl₁ := Y_lower hpos hH hr.mono
  have hu₁ := Y_upper hpos hH hu
  obtain ⟨d,s,est⟩ := late H hu h₃ _ hl₁ hu₁
  have hy : 32*(H:ℝ) ≤ Y x H₀ H := by
    have hy' := (hx.toBase.comparisons hH hr.mono hu).2.2.1
    linarith [Nat.cast_nonneg (α := ℝ) H]
  exact (last hx he hC hJ ht (h₁.trans hr.mono) hu hy s est).not_ge
    (first hx hb ht d₀ hr h₁ hu s hinit)

end Chowla.Ladder
end
end

-- Chowla.Ladder.Ranges
/-! # Reciprocal masses for two fixed ranges of exponents -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def bins (u v : ℝ) : Finset ℕ := Ioc ⌊u⌋₊ ⌊v⌋₊

variable {u v r a b c d ξ : ℝ} {k j x p : ℕ}

theorem mem_bins (hu : 0 ≤ u) (hv : 0 ≤ v) :
    k ∈ bins u v ↔ u < k ∧ (k:ℝ) ≤ v := by
  rw [bins,mem_Ioc,Nat.floor_lt hu,Nat.le_floor_iff hv]

theorem mass_bins (hu : 1 ≤ u) (hv : u ≤ v) :
    Real.log v - Real.log u - 1 ≤ ∑ k ∈ bins u v, 1 / (k:ℝ) := by
  have ht (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, 1/(k:ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
    simp only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  let A := ⌊u⌋₊
  let B := ⌊v⌋₊
  have ha : 1 ≤ A := Nat.le_floor (by simpa using hu)
  have hab : A ≤ B := Nat.floor_mono hv
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = bins u v := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [Finset.mem_sdiff,Finset.mem_Ioc]
    omega
  have he : (∑ k ∈ bins u v, 1 / (k:ℝ)) + ∑ k ∈ Ioc 0 A, 1/(k:ℝ) =
      ∑ k ∈ Ioc 0 B, 1/(k:ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht,← ht] at he
  have hla : (A:ℝ) ≤ u := Nat.floor_le (le_trans zero_le_one hu)
  have hub : v ≤ (↑(B+1):ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  linarith [harmonic_le_one_add_log A,log_add_one_le_harmonic B,
    Real.log_le_log (by positivity : 0 < (A:ℝ)) hla,
    Real.log_le_log (by linarith : 0 < v) hub]

theorem bins_nonempty (hu : 1 ≤ u) (hv : u ≤ v) (h : 1 < Real.log v - Real.log u) :
    (bins u v).Nonempty := by
  by_contra! he
  have hb := mass_bins hu hv
  rw [he,sum_empty] at hb
  linarith

theorem dyadic_separate (h : k < j) : 2^(k+1) ≤ (2:ℕ)^j :=
  Nat.pow_le_pow_right (by decide) h

theorem separated (hk : 2^k ≤ p ∧ p < 2^(k+1))
    (hj : 2^j ≤ p ∧ p < 2^(j+1)) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact False.elim (hk.2.not_ge ((dyadic_separate h).trans hj.1))
  · exact h
  · exact False.elim (hj.2.not_ge ((dyadic_separate h).trans hk.1))

theorem log_bounds (hk : 2^k ≤ x ∧ x < 2^(k+1)) :
    (k:ℝ)/2 ≤ Real.log x ∧ Real.log x ≤ k+1 := by
  have h₁ : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k ≤ x by exact_mod_cast hk.1)
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hk.1
  have hu := Real.log_le_log (by positivity : (0:ℝ) < x)
    (show (x:ℝ) ≤ 2^(k+1) by exact_mod_cast hk.2.le)
  rw [Real.log_pow] at hl hu
  push_cast at hu
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)],
    hu.trans (mul_le_of_le_one_right (by positivity) h₂)⟩

/-- Simultaneous prime estimates for a whole block of dyadic indices. -/
structure Supply (s : Finset ℕ) (ξ : ℝ) : Prop where
  large : ∀ k ∈ s, 2 ≤ k
  grid : ∀ k ∈ s, Grid k ξ
  count : ∀ k ∈ s, ∀ x : ℕ, 2^k ≤ x → CountAt x
  fit : ∀ k ∈ s, 12800 ≤ ξ*(k:ℝ)^2

variable {s : Finset ℕ}

namespace Supply
variable (D : Supply s ξ)
include D

theorem strip_mass (hk : k ∈ s) (hx : 2^k ≤ x ∧ x < 2^(k+1))
    {η : ℝ} (hl : ξ/32 ≤ η) (hu : η ≤ 1) :
    η / (128*k) ≤ mass (strip x η) := by
  have g := D.grid k hk
  have hk' : 2 ≤ k := D.large k hk
  have ha : 1 < (x:ℝ) := by
    have hh : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    exact_mod_cast hh.trans_le hx.1
  have hb := Real.log_pos ha
  have hc : 0 < η := lt_of_lt_of_le (by linarith [g.pos]) hl
  have h₁ : 100 / (Real.log x)^2 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) (log_bounds hx).1 2
    linarith [D.fit k hk,mul_le_mul_of_nonneg_left hs g.pos.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log x))]
  have h₂ : 64*Real.log x ≤ 128 * (k:ℝ) := by
    have ht : 2 ≤ (k:ℝ) := by exact_mod_cast hk'
    linarith [(log_bounds hx).2]
  exact (div_le_div_of_nonneg_left hc.le (by positivity) h₂).trans
    (strip_lower ha (D.count k hk x hx.1) hu h₁)

theorem broad_mass (hk : k ∈ s) :
    1/(128*k) ≤ mass (row 1 k) := by
  have hh : 2^k < (2:ℕ)^(k+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  exact D.strip_mass hk ⟨le_rfl,hh⟩ (by linarith [(D.grid k hk).le]) le_rfl

theorem narrow_mass (hk : k ∈ s) (hx : x ∈ group ξ k) :
    ξ/(4096*k) ≤ mass (narrow ξ x) := by
  have h := D.strip_mass hk ((D.grid k hk).inside hx) le_rfl
    (by linarith [(D.grid k hk).le] : ξ/32 ≤ 1)
  exact le_trans (le_of_eq (by ring)) h

theorem groups : Set.PairwiseDisjoint (↑s) (group ξ) := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun x hx hy => ?_
  exact hij (separated ((D.grid i hi).inside hx) ((D.grid j hj).inside hy))

theorem chips : Set.PairwiseDisjoint (↑(s.biUnion (group ξ))) (narrow ξ) := by
  intro x hx y hy hxy
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  by_cases he : k = j
  · subst j
    exact (D.grid k hk).disjoint hx hy hxy
  · refine disjoint_left.mpr fun p hp hq => ?_
    exact he (separated ((D.grid k hk).prime_inside hx hp) ((D.grid j hj).prime_inside hy hq))

theorem broad_partition (hs : s.Nonempty) :
    Partition (s.biUnion (row 1)) s (row 1) :=
  ⟨hs,fun _ _ _ _ h => row_disjoint 1 h,rfl,fun k hk => by
    have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
    exact lt_of_lt_of_le (by positivity) (D.broad_mass hk)⟩

theorem narrow_partition (hs : s.Nonempty) :
    Partition ((s.biUnion (group ξ)).biUnion (narrow ξ)) (s.biUnion (group ξ)) (narrow ξ) := by
  refine ⟨?_,D.chips,rfl,?_⟩
  · obtain ⟨k,hk⟩ := hs
    have h₁ := slices_pos (D.grid k hk).pos
    exact ⟨edge k ξ 0,mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_range.mpr h₁)⟩⟩
  · intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
    have hξ := (D.grid k hk).pos
    exact lt_of_lt_of_le (by positivity) (D.narrow_mass hk hx)

theorem broad_total (hs : s.Nonempty) :
    (∑ k ∈ s, 1/(k:ℝ)) / 4096 ≤ mass (s.biUnion (row 1)) := by
  rw [(D.broad_partition hs).mass_eq,Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  rw [← div_mul_eq_div_div,mul_comm (k:ℝ)]
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 4096) (Nat.cast_nonneg k)))
      (D.broad_mass hk)

theorem narrow_total (hs : s.Nonempty) :
    (∑ k ∈ s, 1/(k:ℝ)) / 4096 ≤ mass ((s.biUnion (group ξ)).biUnion (narrow ξ)) := by
  rw [(D.narrow_partition hs).mass_eq,sum_biUnion D.groups,Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
  have g := D.grid k hk
  calc
    _ ≤ (slices ξ:ℝ) * (ξ/(4096*k)) := by
      rw [← div_mul_eq_div_div,← mul_div_assoc,mul_comm (k:ℝ)]
      exact div_le_div_of_nonneg_right (slices_ge g.pos) (by positivity)
    _ = ∑ _ ∈ group ξ k, ξ/(4096*k) := by rw [sum_const,nsmul_eq_mul,g.card]
    _ ≤ _ := sum_le_sum fun _ hx => D.narrow_mass hk hx

end Supply
end Chowla.Ladder
end
end

-- Chowla.Ladder.Powers
/-! # Fixed exponents and uniform grid room at the last length -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def required (b : ℝ) := 2 + 1000 / (b/6)^2

/-- Constants a,A,B are fixed before X. The k-th dyadic interval is
selected by k in (2aR,R/4] or k in (2AR,BR]. -/
structure Powers (b a A B : ℝ) : Prop where
  pos : 0 < a
  small : 2*a ≤ 1/4
  large : 1 ≤ A
  wide : 2*A ≤ B
  first : 4096 * required b + 1 ≤ Real.log (1/4) - Real.log (2*a)
  second : 4096 * required b + 1 ≤ Real.log B - Real.log (2*A)

variable {a A B b c X ξ : ℝ} {H k : ℕ}

theorem required_two (b : ℝ) : 2 ≤ required b :=
  le_add_of_nonneg_right (by positivity)

theorem required_error (hb : 0 < b) : 1000 ≤ required b * (b/6)^2 := by
  unfold required
  field_simp
  nlinarith

theorem choose_powers (b : ℝ) (hA : 1 ≤ A) : ∃ a B : ℝ, Powers b a A B := by
  let M := 4096*required b + 1
  have hm : 0 ≤ M := by unfold M; linarith [required_two b]
  have he := Real.one_le_exp_iff.mpr hm
  have hp := Real.exp_pos M
  have hpos : 0 < A := by linarith
  refine ⟨1/4/Real.exp M/2, 2*A*Real.exp M, by positivity,?_,hA,
    le_mul_of_one_le_right (by positivity) he,?_,?_⟩
  · field_simp
    linarith
  · rw [show 2 * (1/4/Real.exp M/2) = 1/4/Real.exp M by ring,
      Real.log_div (by norm_num) hp.ne',Real.log_exp]
    change M ≤ _
    linarith
  · rw [Real.log_mul (by positivity) hp.ne',Real.log_exp]
    change M ≤ _
    linarith

theorem bins_mass {u v r : ℝ} (hu : 1 ≤ u*r) (hr : 0 < r) (hu' : 0 < u)
    (hv : u ≤ v) (hg : 4096*required b+1 ≤ Real.log v - Real.log u) :
    (bins (u*r) (v*r)).Nonempty ∧
    required b ≤ (∑ k ∈ bins (u*r) (v*r), 1/(k:ℝ)) / 4096 := by
  have h₁ := mul_le_mul_of_nonneg_right hv hr.le
  have h₀ := hu'.trans_le hv
  have he : 4096*required b+1 ≤ Real.log (v*r) - Real.log (u*r) := by
    rw [Real.log_mul h₀.ne' hr.ne',Real.log_mul hu'.ne' hr.ne']
    linarith
  exact ⟨bins_nonempty hu h₁ (by linarith [required_two b]),
    by linarith [mass_bins hu h₁]⟩

theorem power_room (hθ : Theta) (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ 2*a*r ∧
      ∀ ξ : ℝ, 1/r ≤ ξ → ξ ≤ 1 →
      ∀ s : Finset ℕ, (∀ k ∈ s, 2*a*r < k) → Supply s ξ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hθ.count
  have ht := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop ha
  have he := (Real.tendsto_exp_div_pow_atTop 1).comp ht
  have hh := Real.tendsto_exp_atTop.comp ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually_ge_atTop 1,
    hh.eventually_ge_atTop N,he.eventually_ge_atTop (16/a),
    eventually_ge_atTop (12800/a^2)] with r hr h₁ h₂ h₃ h₄
  change 1 ≤ a*r at h₁
  change N ≤ Real.exp (a*r) at h₂
  change 16/a ≤ Real.exp (a*r)/(a*r)^1 at h₃
  have h₅ : 16*r ≤ Real.exp (a*r) := by
    rw [pow_one,le_div_iff₀ (by positivity)] at h₃
    exact le_trans (le_of_eq (by field_simp)) h₃
  refine ⟨by linarith,?_⟩
  intro ξ hξ hu s hs
  have hx : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hv (k : ℕ) (hk : k ∈ s) : Real.exp (a*r) ≤ (2:ℝ)^k := by
    have hb := (log_bounds (show 2^k ≤ (2:ℕ)^k ∧ 2^k < (2:ℕ)^(k+1) from
      ⟨le_rfl,pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)⟩)).1
    push_cast at hb
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp]
    linarith [hs k hk]
  constructor
  · intro k hk
    have hp : 2 < (k:ℝ) := by linarith [hs k hk]
    exact_mod_cast hp.le
  · intro k hk
    refine ⟨hx,hu,?_⟩
    calc
      _ = 1/r * (16*r) := by field_simp
      _ ≤ _ := mul_le_mul hξ (h₅.trans (hv k hk)) (by positivity) hx.le
  · intro k hk x hx
    exact hN _ (h₂.trans ((hv k hk).trans (by exact_mod_cast hx)))
  · intro k hk
    have hh : a*r ≤ k := by linarith [hs k hk]
    calc
      _ ≤ r*a^2 := (div_le_iff₀ (by positivity)).mp h₄
      _ = 1/r * (a*r)^2 := by field_simp
      _ ≤ _ := mul_le_mul hξ (pow_le_pow_left₀ (by positivity) hh _)
        (sq_nonneg _) hx.le

/-- The original shrinkage δ^10 remains at least 1/R. -/
theorem base_shrink {X c : ℝ} {H : ℕ} (hc : c ≤ 1)
    (h : Base X (height X)) (hh : H ≤ height X) (ht : 1 ≤ triple H)
    (h₁ : 0 < Real.log (Real.log (H:ℝ))) (h₂ : 0 < Real.log (H:ℝ)) (h₃ : 0 < H) :
    1 / R X ≤ threshold c H ^ 10 := by
  have hv : triple H ≤ R X := by
    have hb := final_z (c := 1) le_rfl hh h ht h₁ h₂ h₃
    rw [threshold_z 1 (by linarith),Real.rpow_one] at hb
    exact hb
  have hp : 0 < triple H := by linarith
  rw [threshold,Real.rpow_neg hp.le,inv_pow,← Real.rpow_mul_natCast hp.le,one_div]
  have ht' : (triple H) ^ (c/100 * (10:ℕ)) ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht
      (show c/100 * (10:ℕ) ≤ 1 by push_cast; linarith)
  exact inv_anti₀ (by positivity) (ht'.trans hv)

end Chowla.Ladder
end
end

-- Chowla.Ladder.Limit
/-! # The maximal local correlation for arbitrarily slowly growing lengths -/

noncomputable section
noncomputable section
open Filter
open scoped Topology

namespace Chowla.Ladder
open Levels Levels.Harmonic

/-- The maximum is taken after the starting point is chosen. -/
def peak (W : Waves) (u h : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a ∈ W.atoms, On u h a ∧ ‖corr plain a (Finset.Ico u (u+h))‖ = v}

def mean (W : Waves) (x h : ℕ) : ℝ :=
  (∑ u ∈ Finset.Ico x (2*x), peak W u h) / (x*h:ℝ)

theorem peak_nonneg (W : Waves) (u h : ℕ) : 0 ≤ peak W u h := by
  apply Real.sSup_nonneg
  rintro _ ⟨a,_,_,rfl⟩
  exact norm_nonneg _

theorem mean_nonneg (W : Waves) (x h : ℕ) : 0 ≤ mean W x h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _) (by positivity)

variable {W : Waves} {x h N M J : ℕ} {v c b a C η : ℝ}

/-- Finite sums of suprema are bounded by the same bound as all
independent choices. No maximizer or compactness assumption enters. -/
theorem sum_peak_le (s : Finset ℕ)
    (hb : ∀ A : ℕ → Word, (∀ u ∈ s, A u ∈ W.atoms ∧ On u h (A u)) →
      ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ ≤ v) :
    ∑ u ∈ s, peak W u h ≤ v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simpa using hb 0 (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← le_sub_iff_add_le]
    unfold peak
    refine csSup_le ?_ ?_
    · exact ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩
    rintro _ ⟨a,ha,ha',rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro A hA
    have hb' := hb (Function.update A i a) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with he|hu
      · subst u
        simpa using And.intro ha ha'
      · have hne : u ≠ i := fun e => hi (e ▸ hu)
        simpa only [Function.update_of_ne hne] using hA u hu)
    rw [Finset.sum_insert hi,Function.update_self] at hb'
    have he : ∑ u ∈ s, ‖corr plain (Function.update A i a u) (Finset.Ico u (u+h))‖ =
        ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ hu))]
    rw [he] at hb'
    linarith

/-- No lower bound on h as a function of x is required. -/
theorem mean_le (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2^M ≤ h) (hh' : h ≤ x) :
    mean W x h ≤ b := by
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hx' := hpos.trans_le hh'
  unfold mean
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  apply sum_peak_le
  intro A hA
  exact (sliding_bound hb he hC hJ hphase ht d₀ hx hl late hh hh'
    ⟨fun u hu => (hA u hu).1,fun u hu => (hA u hu).2⟩).le

/-- A uniform quantitative form of the ladder conclusion. The input and
base thresholds are determined by the desired accuracy b. -/
theorem uniform (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (early : Early W c N)
    (hb : 0 < b) (ha : 0 < a) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (late : ∀ᶠ x : ℕ in atTop, Late W x a b c C η J) :
    ∃ D : ℕ, ∀ x h : ℕ, D ≤ h → h ≤ x → mean W x h ≤ b := by
  obtain ⟨m,hm,ht⟩ := tail_exists (C := C) hc hc' hb J N
  have hd : Early W c m := fun H hh => early H (hm.trans hh)
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (big_eventually ha he)
  have h₂ := (height_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop m
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 (late.and (h₁.and h₂))
  refine ⟨max x₀ (2^m),?_⟩
  intro x h hh hh'
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hh
  obtain ⟨hl,hx,hh₀⟩ := hx₀ x (h₃.trans hh')
  exact mean_le hb he hC hJ hphase ht hd hx hh₀ hl h₄ hh'

/-- The analytic estimates at the upper levels may choose the fixed
prime powers, decay exponent, and number of levels after b. -/
def TerminalSupply (W : Waves) (c : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (a η C : ℝ) (J : ℕ), 0 < a ∧ 0 < η ∧ 0 ≤ C ∧ 2 ≤ J ∧
    ∀ᶠ x : ℕ in atTop, Late W x a b c C η J

/-- Vanishing along any family with original lengths tending to infinity,
including families with arbitrarily slow growth. -/
theorem vanishing (hc : 0 < c) (hc' : c < 1) (hphase : Phased W)
    (early : Early W c N) (late : TerminalSupply W c)
    {ι : Type*} {l : Filter ι} {X H : ι → ℕ}
    (hh : Tendsto H l atTop) (hr : ∀ᶠ i in l, H i ≤ X i) :
    Tendsto (fun i => mean W (X i) (H i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,η,C,J,ha,he,hC,hJ,ht⟩ := late (ε/2) (by positivity)
  obtain ⟨D,hd⟩ := uniform hc hc' hphase early (by positivity) ha he hC hJ ht
  filter_upwards [hh.eventually_ge_atTop D,hr] with i h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mean_nonneg _ _ _)]
  exact (hd _ _ h₁ h₂).trans_lt (by linarith)

end Chowla.Ladder
end
end

-- Chowla.Ladder.Supply
/-! # The full pair of fixed prime ranges -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def earlyBins (a r : ℝ) := bins (2*a*r) ((1/4)*r)
def lateBins (A B r : ℝ) := bins (2*A*r) (B*r)
def make (a A B r ξ : ℝ) : Marks where
  s := (earlyBins a r).biUnion (group ξ)
  P := narrow ξ
  A := ((earlyBins a r).biUnion (group ξ)).biUnion (narrow ξ)
  t := lateBins A B r
  Q := row 1
  B := (lateBins A B r).biUnion (row 1)

structure FixedBands (X b a A B ξ : ℝ) : Prop where
  exponents : Powers b a A B
  lower : 1 ≤ 2*a*R X
  positive : 12 ≤ R X
  small : ξ ≤ 1
  wide : 1/R X ≤ ξ
  upper : B*R X + 1 ≤ Real.log X
  first : Supply (earlyBins a (R X)) ξ
  second : Supply (lateBins A B (R X)) ξ

variable {a b A B X ξ δ : ℝ} {p i k : ℕ}

theorem fixed_eventually (hθ : Theta) (h : Powers b a A B) :
    ∀ᶠ X : ℝ in atTop, ∀ ξ : ℝ, 1/R X ≤ ξ → ξ ≤ 1 → FixedBands X b a A B ξ := by
  have hA : 0 < A := by linarith [h.large]
  have h₁ := R_tendsto.eventually (power_room hθ h.pos)
  have h₂ := R_tendsto.eventually (power_room hθ hA)
  have h₃ := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h₁,h₂,h₃.eventually_ge_atTop (B+1),R_tendsto.eventually_ge_atTop 12,
    eventually_gt_atTop (1:ℝ)] with X h₁ h₂ h₃ h₄ h₅
  intro ξ hl hu
  have hr : 0 < R X := by linarith
  have ha := h.pos
  have hB : 0 < B := by linarith [h.wide]
  refine ⟨h,h₁.1,h₄,hu,hl,?_,h₁.2 ξ hl hu _ ?_,h₂.2 ξ hl hu _ ?_⟩
  · change B+1 ≤ Real.exp (R X) / R X ^ 1 at h₃
    rw [pow_one, le_div_iff₀ hr,show Real.exp (R X) = Real.log X from
      Real.exp_log (Real.log_pos h₅)] at h₃
    linarith
  · exact fun k hk => ((mem_bins (by positivity) (by positivity)).mp hk).1
  · exact fun k hk => ((mem_bins (by positivity) (by positivity)).mp hk).1

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem pos : 0 < R X := by linarith [d.positive]

theorem A_pos : 0 < A := by linarith [d.exponents.large]

theorem B_pos : 0 < B := by linarith [d.exponents.wide,d.A_pos]

theorem middle : R X / 3 < A * R X := by
  have h := le_mul_of_one_le_left d.pos.le d.exponents.large
  linarith [d.pos]

theorem early_bounds (hk : k ∈ earlyBins a (R X)) :
    2*a*R X < k ∧ (k:ℝ) ≤ (1/4)*R X :=
  (mem_bins (by linarith [d.lower]) (by have := d.pos; positivity)).mp hk

theorem late_bounds (hk : k ∈ lateBins A B (R X)) :
    2*A*R X < k ∧ (k:ℝ) ≤ B * R X := by
  have ha := d.A_pos
  have hb := d.B_pos
  have hr := d.pos
  exact (mem_bins (by positivity) (by positivity)).mp hk

theorem in_first (hk : k ∈ earlyBins a (R X)) (hp : 2^k ≤ p ∧ p < 2^(k+1)) :
    a * R X ≤ Real.log p ∧ Real.log p ≤ R X / 3 := by
  obtain ⟨h₁,h₂⟩ := d.early_bounds hk
  obtain ⟨h₃,h₄⟩ := log_bounds hp
  constructor <;> linarith [d.positive]

theorem in_second (hk : k ∈ lateBins A B (R X)) (hp : 2^k ≤ p ∧ p < 2^(k+1)) :
    A * R X ≤ Real.log p ∧ Real.log p ≤ B * R X + 1 := by
  obtain ⟨h₁,h₂⟩ := d.late_bounds hk
  obtain ⟨h₃,h₄⟩ := log_bounds hp
  constructor <;> linarith

theorem edge_bounds (hi : i ∈ (make a A B (R X) ξ).s) :
    a * R X ≤ Real.log i ∧ Real.log i ≤ R X / 3 := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  exact d.in_first hk ((d.first.grid k hk).inside hi)

theorem edge_even (hi : i ∈ (make a A B (R X) ξ).s) :
    Even i ∧ 4 ≤ i := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  have hl := d.first.large k hk
  have h₁ := (d.first.grid k hk).inside hi
  exact ⟨Grid.even (by omega : 0 < k) hi,
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans h₁.1⟩

theorem first_bounds (hp : p ∈ (make a A B (R X) ξ).A) :
    a * R X ≤ Real.log p ∧ Real.log p ≤ R X / 3 := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  exact d.in_first hk ((d.first.grid k hk).prime_inside hi hp)

theorem second_bounds (hp : p ∈ (make a A B (R X) ξ).B) :
    A * R X ≤ Real.log p ∧ Real.log p ≤ B * R X + 1 := by
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  have he := strip_dyadic _ _ _ hp
  rw [← pow_succ'] at he
  exact d.in_second hk he

theorem edge_mass (hi : i ∈ (make a A B (R X) ξ).s) :
    1 / (4096*(R X)^2) ≤ mass (narrow ξ i) := by
  obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
  have hr := d.pos
  have hk' := d.first.large k hk
  have hp : 0 < k := by omega
  have hu := (d.early_bounds hk).2
  refine le_trans ?_ (d.first.narrow_mass hk hi)
  calc
    _ = (1 / R X) / (4096*R X) := by field_simp
    _ ≤ _ := div_le_div₀ ((by positivity : 0 < 1 / R X).le.trans d.wide)
      d.wide (by positivity) (by linarith)

theorem partition_narrow :
    Partition (make a A B (R X) ξ).A (make a A B (R X) ξ).s (narrow ξ) ∧
    required b ≤ mass (make a A B (R X) ξ).A := by
  obtain ⟨hn,hm⟩ := bins_mass d.lower d.pos (by have := d.exponents.pos; positivity)
    d.exponents.small d.exponents.first
  exact ⟨d.first.narrow_partition hn,hm.trans (d.first.narrow_total hn)⟩

theorem partition_broad :
    Partition (make a A B (R X) ξ).B (make a A B (R X) ξ).t (row 1) ∧
    required b ≤ mass (make a A B (R X) ξ).B := by
  have hl : 1 ≤ 2*A*R X := by linarith [d.middle,d.positive]
  obtain ⟨hn,hm⟩ := bins_mass hl d.pos (by have := d.A_pos; positivity)
    d.exponents.wide d.exponents.second
  exact ⟨d.second.broad_partition hn,hm.trans (d.second.broad_total hn)⟩

omit d in
private theorem small_card {S : Finset ℕ} (hx : 1 ≤ X)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : ∀ p ∈ S, Real.log p ≤ Real.log X) :
    (S.card:ℝ) ≤ 2*X := by
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := by
    intro p h
    have hh := (hp p h).pos
    exact mem_Icc.mpr ⟨hh,Nat.le_floor
      ((Real.log_le_log_iff (by positivity) (by linarith)).mp (hb p h))⟩
  have hcard := card_le_card hsub
  simp at hcard
  have hu : (S.card:ℝ) ≤ X := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
  linarith

theorem sound (hx : 1 ≤ X) (hb : 0 < b) (he : ξ = δ^10) :
    Sound (make a A B (R X) ξ) X a b δ := by
  have hn₁ : ∀ p ∈ (make a A B (R X) ξ).A, Nat.Prime p := by
    intro p hp
    obtain ⟨i,_,hp⟩ := mem_biUnion.mp hp
    exact strip_prime _ _ _ hp
  have hn₂ : ∀ p ∈ (make a A B (R X) ξ).B, Nat.Prime p := by
    intro p hp
    obtain ⟨k,_,hp⟩ := mem_biUnion.mp hp
    exact strip_prime _ _ _ hp
  obtain ⟨hw₁,hm₁⟩ := d.partition_narrow
  obtain ⟨hw₂,hm₂⟩ := d.partition_broad
  have hsep : Disjoint (make a A B (R X) ξ).A (make a A B (R X) ξ).B :=
    disjoint_left.mpr fun p hp hq =>
      (d.middle.trans_le (d.second_bounds hq).1).not_ge (d.first_bounds hp).2
  have hu : R X / 3 ≤ Real.log X :=
    (d.middle.le.trans (mul_le_mul_of_nonneg_right
      (show A ≤ B by linarith [d.exponents.large,d.exponents.wide]) d.pos.le)).trans
      (by linarith [d.upper])
  refine ⟨hw₁,hw₂,hn₁,hn₂,hsep,(required_two b).trans hm₁,(required_two b).trans hm₂,
    (required_error hb).trans (mul_le_mul_of_nonneg_right hm₁ (sq_nonneg _)),
    (required_error hb).trans (mul_le_mul_of_nonneg_right hm₂ (sq_nonneg _)),
    small_card hx hn₁ (fun p hp => (d.first_bounds hp).2.trans hu),
    small_card hx hn₂ (fun p hp => (d.second_bounds hp).2.trans d.upper),
    fun p hp => (d.first_bounds hp).1,?_,
    fun i hi => lt_of_lt_of_le (by decide) (d.edge_even hi).2,
    fun i hi => (d.edge_bounds hi).1,?_⟩
  · intro p hp
    have hm : a ≤ A := by linarith [d.exponents.small,d.exponents.large]
    exact (mul_le_mul_of_nonneg_right hm d.pos.le).trans (d.second_bounds hp).1
  · intro i _ p hp
    have h := (mem_strip (by linarith [d.small] : ξ/32 ≤ 1)).mp hp
    rw [← he]
    have hw : 0 ≤ ξ := (by have := d.pos; positivity : 0 ≤ 1/R X).trans d.wide
    exact ⟨h.2.1,h.2.2.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))⟩

end FixedBands
end Chowla.Ladder
end
end

-- Chowla.Ladder.Placement
/-! # Positions of the sliding intervals at the terminal level -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder

/-- These conditions hold at every sufficiently large base point
once the level count has been fixed. -/
structure Space (X : ℝ) (J : ℕ) : Prop extends Base X (height X) where
  large : 2 ≤ R X
  log : ((J:ℝ)+10)*R X ≤ Real.log X

/-- The dyadic start variable x has comparable double logarithm. -/
structure Nearby (X x : ℝ) : Prop where
  far : X/8 ≤ x
  gt : 1 < x
  lo : R X / 2 ≤ R x
  hi : R x ≤ 2 * R X

variable {X x Z : ℝ} {J H P Q : ℕ}

theorem space_eventually (J : ℕ) : ∀ᶠ X : ℝ in atTop, Space X J := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [base_eventually,R_tendsto.eventually_ge_atTop 2,
    h.eventually_ge_atTop ((J:ℝ)+10)] with X h₁ h₂ h₃
  change (J:ℝ)+10 ≤ Real.exp (R X) / R X ^ 1 at h₃
  rw [pow_one, le_div_iff₀ h₁.pos,show Real.exp (R X) = Real.log X from
    Real.exp_log (Real.log_pos h₁.gt)] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem log_power_bound (hJ : 0 ≤ R X) (hP : Real.log P ≤ R X / 3) :
    Real.log ((P:ℝ)^(J-1)) ≤ J * R X := by
  rw [Real.log_pow]
  exact (mul_le_mul_of_nonneg_left (show Real.log P ≤ R X by linarith)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le J 1)) hJ)

theorem log_twice (X x : ℝ) (hx : 1 < x) (hX : 1 < X)
    (h : Real.log x ≤ 2*Real.log X) : R x ≤ R X + 1 := by
  have h₁ := Real.log_le_log (Real.log_pos hx) h
  rw [Real.log_mul (by norm_num) (Real.log_pos hX).ne'] at h₁
  unfold R
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

namespace Space
variable (e : Space X J)
include e

theorem huge : 16 ≤ Real.log X := by
  linarith [e.log,e.large,mul_nonneg (Nat.cast_nonneg (α := ℝ) J) e.pos.le]

theorem height_pos : 0 < height X := Nat.ceil_pos.mpr (by have := e.pos; positivity)

theorem log_height : Real.log (height X) ≤ R X :=
  Real.log_le_log (by have := e.height_pos; positivity) e.log_size

theorem nearby (hp : 0 < P) (hp' : Real.log P ≤ R X / 3)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hx : Z*(P:ℝ)^(J-1)/16 ≤ x) (hx' : x ≤ 4*(Z*(P:ℝ)^(J-1))) :
    Nearby X x := by
  have hX := e.gt
  have hX' : 0 < X := by linarith
  have ht := e.height_pos
  have hf : X/8 ≤ x := by
    have h₁ : (1:ℝ) ≤ P := by exact_mod_cast hp
    have h₂ := le_mul_of_one_le_right (by linarith : 0 ≤ Z)
      (one_le_pow₀ h₁ (n := J-1))
    linarith
  have hg : 1 < x := by linarith [e.huge,Real.log_le_self hX'.le]
  have hl : Real.log X ≤ 2*Real.log x := by
    have h₁ := Real.log_le_log hX' (show X ≤ 8*x by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    linarith [e.huge,Real.log_le_self (by norm_num : (0:ℝ)≤8)]
  have hu : Real.log x ≤ 2*Real.log X := by
    have h₁ : x ≤ (8*X*(height X:ℝ))*(P:ℝ)^(J-1) := by
      have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (P:ℝ)^(J-1))
      linarith
    have h₂ := Real.log_le_log (by linarith : 0 < x) h₁
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h₂
    linarith [log_power_bound (J := J) e.pos.le hp',Real.log_le_self
      (by norm_num : (0:ℝ)≤8),e.log,e.large,e.log_height]
  exact ⟨hf,hg,by linarith [e.large,log_twice x X hX hg hl],
    by linarith [e.large,log_twice X x hg hX hu]⟩

theorem log_length (hp : 0 < P) (hp' : Real.log P ≤ R X / 3)
    (hh : 0 < H) (hh' : H ≤ height X) :
    Real.log ((3*(H*P^(J-1)):ℕ):ℝ) ≤ ((J:ℝ)+4)*R X := by
  have h₁ : Real.log H ≤ Real.log (height X) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hh')
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_self (by norm_num : (0:ℝ)≤3),e.large,e.log_height,
    log_power_bound (J := J) e.pos.le hp']

end Space

theorem long_enough {a B : ℝ} (hh : 0 < H) (hp : 0 < P) (hq : 0 < Q)
    (hr : 0 ≤ R X) (hl : a*R X ≤ Real.log P) (hu : Real.log Q ≤ B*R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a) :
    Q^20 ≤ 3*(H*P^(J-1)) := by
  have hlog : Real.log ((Q:ℝ)^20) ≤ Real.log ((P:ℝ)^(J-1)) := by
    rw [Real.log_pow,Real.log_pow]
    norm_num
    linarith [mul_le_mul_of_nonneg_right hj hr,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (J-1))]
  have hpq : Q^20 ≤ P^(J-1) := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact hpq.trans ((Nat.le_mul_of_pos_left _ hh).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem levels_eventually {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ J : ℕ in atTop, 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a := by
  filter_upwards [eventually_ge_atTop (max 2 (⌈20*B/a⌉₊+1))] with J hJ
  refine ⟨by omega,?_⟩
  rw [← div_le_iff₀ ha]
  exact Nat.ceil_le.mp (by omega)

theorem mass_budget {D : ℝ} (h : Nearby X x) (hr : 1 ≤ R X) (hd : 32*D ≤ R X) :
    D * (R X)^2 ≤ (R x)^5 := by
  have hr' : 0 < R X := by linarith
  have h₁ := hd.trans (le_self_pow₀ hr (by decide : 3 ≠ 0))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.lo 5)
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (R X))]

end Chowla.Ladder
end
end
