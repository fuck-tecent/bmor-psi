import Conjectures.Goldbach.Anon01Shift.RoughShift
import Conjectures.Goldbach.Ogp03IntervalOne.One

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
open ASingle Ogp
namespace DeltaShift

def Moves (H X h : ℕ) : Prop :=
  1 ≤ h ∧ h ∣ H ∧ h ≤ X ∧ (H:ℝ) * Real.exp (-(Real.log H ^ (3/5:ℝ))) ≤ X ∧ X ≤ H

lemma Moves.scales {H X h : ℕ} (hv : Moves H X h) (hL : 1 ≤ Real.log H) :
    ASingle.TI.Valid 1 H X 1 :=
  ⟨le_rfl,one_dvd _,by simpa only [Nat.cast_one,Real.rpow_one],hv.2.2.2⟩

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
/- SPDX-License-Identifier: Apache-2.0
Adapted from Ogp03IntervalOne.Terms, Funds and One by Goldbach-Proofs contributors.
Use the scale inequalities at the auxiliary shift 1.
Only the cancellation of the rough divisor weight needs a separate comparison. -/
open ASingle ChowlaPoolTypeI Ogp
open ASingle.TI (Cut Wall cutoff Lg topQ epsD masked_hit)
open ADouble.TI (Weight)
namespace DeltaShift

def MoveTest (term : Weight → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℝ) (ε A : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ [ρ : Weight], ∀ X h : ℕ, Moves H X h →
    ∀ (F σ : ℕ → ℂ), Good ε H F σ → (∀ v, F v ≠ 0 → v.Coprime h) →
    ∀ J ∈ (range (poolB ε H)).powersetCard (3 * k), ∀ Avoid ⊆ range (poolB ε H), Disjoint J Avoid →
      |term ρ (bigZ ε H) (Cut ε H) (Wall X) h X (masked ε H F J Avoid)| ≤ (X:ℝ)/(Real.log H)^A

theorem funds_shift {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Moves H X h →
    ASingle.TI.Funds X h (bigZ ε H) (Cut ε H) (Wall X) (cutoff A H) (topQ ε H X) ∧
    1000 * Lg X ^ 257 * ((Real.log H)^A)^2 ≤ (cutoff A H : ℝ) ∧
    ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Prime ∧ p.Coprime h ∧ cutoff A H < p ∧ p ≤ bigZ ε H := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  have hD : 0 < epsD A := by unfold epsD; positivity
  have h2 : 0 < 2 * epsD A + 1 := by positivity
  filter_upwards [Ogp.funded he he1 zero_lt_one hA, big_growth he1 (2 * epsD A + 4),
    Ogp.roughD_decay hGRH he he1 h2, eventually_ge_atTop 16, Ogp.log_up.eventually_ge_atTop 10]
    with H hf hg hr hH hL X h hv
  obtain ⟨b,hcost,hpool⟩ := hf X 1 (hv.scales (by linarith))
  have hXH := hv.2.2.2.2
  have hz := b.r.trans b.rz
  refine ⟨⟨b.x,hv.1,b.r,b.rz,b.zq,b.s,b.w,b.sx,b.wx,b.qx,b.qq,b.small,b.grow,b.tail,?_⟩,
    hcost,?_⟩
  · have ho := hr X 1 le_rfl hz hv.2.2.2.1 hXH
    have hall := rough_all (A := 2 * epsD A) hL hz b.w (b.wx.trans hXH) hv.1
      (hv.2.2.1.trans hXH) hg ho
    have hl : 0 ≤ Real.log H := by linarith
    have hcut : (cutoff A H:ℝ) ≤ (Real.log H)^(epsD A) :=
      Nat.floor_le (Real.rpow_nonneg hl _)
    have hp : 0 < (cutoff A H:ℝ) := Nat.cast_pos.mpr b.r
    rw [mul_comm (2:ℝ) (epsD A),Real.rpow_mul hl,Real.rpow_two] at hall
    exact hall.trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le hcut 2))
  · intro j hj p hp
    obtain ⟨hpr,_,hlo,hhi⟩ := hpool j hj p hp
    have hcop := (poolH_mem_bounds he he1 hH hj hp).2.1
    exact ⟨hpr,hcop.coprime_dvd_right hv.2.1,hlo,hhi⟩

theorem type_one {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A)
    (k : ℕ) (hk : 1 ≤ k) : MoveTest (@Ogp.first false) ε A k := by
  unfold MoveTest
  filter_upwards [funds_shift he he1 hA, eventually_ge_atTop 16] with H hfund hH
  intro ρ X h hv F σ hf hc J hJ Avoid hAvoid hd
  obtain ⟨b, hsave, hp⟩ := hfund X h hv
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have hcop : ∀ v, masked ε H F J Avoid v ≠ 0 → v.Coprime h := by
    intro v hne
    apply hc v
    intro hz
    simp [masked, hz] at hne
  have hi := masked_hit he he1 hH hf hsub hAvoid hd hj
  have hsq := Ogp.Bwd.finite_bound b (poolH ε H j) (hp j (mem_range.mp (hsub hj))) _ σ _ hi hcop
  have hL : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hr : (0:ℝ) < cutoff A H := by exact_mod_cast b.r
  apply le_of_sq_le_sq _ (by positivity)
  refine hsq.trans ?_
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hr (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsave (sq_nonneg (X:ℝ)))

end DeltaShift
end
