import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Gains104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

def spanR (L : ℝ) (t : ℕ) := (t:ℝ)/500 * L

def reserve (B L : ℝ) (I : Idl) (j t : ℕ) :=
  factor B L * H (weight L) ell (levels B L I j) (spanR L t)

structure Valid (B L : ℝ) (I : Idl) : Prop where
  pos : 0 < L
  range : B ≤ L
  big : 2 ≤ B
  rich : Rich L I
  cumul : Cumulative L
  bins : Weighed L

variable {t k c i : ℕ}

theorem Valid.regular (h : Valid B L I) (hj : j ≤ 1325) :
    Regular (weight L) (levels B L I j) := levels_reg h.pos h.range h.big hj

theorem Valid.base (h : Valid B L I) (ht : t < 2650) :
    tabR t ≤ reserve B L I 250 t := by
  rw [reserve,H_start]
  rcases tab_valid ht with he|⟨ha,he⟩
  · rw [he]
    exact cdf_nonneg (reg h.big _) _ _
  apply he.trans
  refine h.cumul B h.big (15*t-50) (by omega) _ ?_
  rw [Nat.cast_sub (by omega : 50 ≤ 15*t),spanR]
  push_cast
  exact le_of_eq (by ring)

theorem Valid.mono (h : Valid B L I) (hij : i ≤ j) (hj : j ≤ 1325) (t : ℕ) :
    reserve B L I i t ≤ reserve B L I j t :=
  mul_le_mul_of_nonneg_left (H_monotone (h.regular hj) (levels_le hij) le_rfl)
    (factor_pos h.big L).le

theorem Valid.step (h : Valid B L I) (hk : k ∈ Ico 250 1325) (hc : k+1 ≤ c)
    {x : ℝ} (hx : 0 ≤ x) (hz : t < 2*c → x = 0)
    (hv : x ≤ reserve B L I k (t-2*c)) :
    reserve B L I k t + lowR k * x ≤ reserve B L I (k+1) t := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  by_cases hsmall : t < 2*c
  · rw [hz hsmall,mul_zero,add_zero]
    exact h.mono (Nat.le_succ k) h₂ t
  have hu : ∀ p ∈ clean L I k, spanR L (t-2*c) + ell p ≤ spanR L t := by
    intro p hp
    have hb := (mem_band.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.2
    have hg : (k:ℝ)+1 ≤ c := by exact_mod_cast hc
    rw [spanR,spanR,Nat.cast_sub (by omega : 2*c ≤ t)]
    push_cast
    linarith only [hb,mul_le_mul_of_nonneg_right hg h.pos.le]
  have hg := h.regular (j := k+1) h₂
  rw [levels_succ _ _ _ h₁] at hg
  have hr := H_gain hg (levels_disj B I h.pos hk) hu
  have hs := mul_le_mul (h.bins.lower k hk I h.rich) hv hx (sum_nonneg fun p _ => wt_nn L p)
  refine (add_le_add le_rfl hs).trans ?_
  rw [reserve,reserve,reserve,levels_succ _ _ _ h₁,mul_left_comm (∑ p ∈ clean L I k, weight L p),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left hr (factor_pos h.big L).le

theorem Valid.group (h : Valid B L I) (ht : t < 2650)
    (hi : 250 ≤ i) (hij : i ≤ j) (hj : j ≤ 1325) (hc : j ≤ c) :
    reserve B L I i t + (prevR j - prevR i) * tabR (t-2*c) ≤ reserve B L I j t := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hk : k ∈ Ico 250 1325 := mem_Ico.mpr ⟨hi.trans hik,by omega⟩
    have he : tabR (t-2*c) ≤ reserve B L I k (t-2*c) :=
      (h.base (by omega : t-2*c < 2650)).trans (h.mono (hi.trans hik) (by omega) _)
    have hs := h.step hk hc (tab_nonneg _) (t := t)
      (fun hn => by rw [Nat.sub_eq_zero_of_le hn.le,tab_zero]) he
    rw [(bounds hk).1]
    linarith only [hs,ih (by omega) (by omega)]

theorem Valid.first (h : Valid B L I) (hk : k ∈ Ico 250 1325) (ht : t < 2650) :
    smallR k t ≤ reserve B L I k t := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  have h₁ : 250 ≤ cap k := by rw [cap_eq]; omega
  have h₂ : cap k ≤ k := by rw [cap_eq]; omega
  have ht₁ := h.group ht le_rfl h₁ (h₂.trans hb.le) le_rfl
  have ht₂ := h.group ht h₁ h₂ hb.le le_rfl
  rw [prev_start,sub_zero] at ht₁
  unfold smallR
  linarith only [h.base ht,ht₁,ht₂]

theorem Valid.grant (h : Valid B L I) (hj : j ∈ Ico 250 1325) (ht : t < 2650) :
    grantR t j ≤ reserve B L I j t := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  induction j, ha using Nat.le_induction with
  | base =>
    simpa [grantR] using h.base ht
  | succ k hk ih =>
    have he : k ∈ Ico 250 1325 := mem_Ico.mpr ⟨hk,by omega⟩
    have hs := h.step (t := t) he le_rfl (small_nonneg he _)
      (fun hn => by rw [Nat.sub_eq_zero_of_le hn.le,FineCert.small_zero])
      (h.first he (by omega : t-2*(k+1) < 2650))
    rw [grantR,sum_Ico_succ_top hk,← add_assoc]
    exact (add_le_add (ih he (by omega)) le_rfl).trans hs


end Disc104.Fine
end
