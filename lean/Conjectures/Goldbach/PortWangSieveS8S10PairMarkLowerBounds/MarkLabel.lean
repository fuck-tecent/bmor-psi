import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkDefs

/-! Full dyadic mark labels and their range and cardinality bounds.
Adapted from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkLabel,
Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.CountSaving,
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBinCore, and
Conjectures.Goldbach.RoughSemiprimeJointTenth.RosserAllocation
by the Goldbach-Proofs contributors (Apache-2.0). -/

open Finset Filter WangS4
open scoped Classical
noncomputable section
namespace PM.Mark

theorem raw_covers {k p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    (p:ℝ) ≤ (2^k:ℝ)^(raw k p) ∧ raw k p * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ)+Real.log 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  constructor
  · unfold raw
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_div_cancel₀ _ hk0, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) p).le
  · have hs := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 p)
      (by exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero : (2 : ℝ) ^ Nat.log 2 p ≤ p)
    rw [Real.log_pow] at hs ⊢
    unfold raw
    rw [← mul_assoc, div_mul_cancel₀ _ hk0, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

theorem up_mono (k : ℕ) : Monotone (up k) := by
  intro p q h
  unfold up raw
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right h)

theorem raw_close {k N p : ℕ} (hk : 0 < k) (hN : 2 ≤ N) (hl : 2^k ≤ 2*N)
    (hu : N ≤ 2^k) (hp : p.Prime) (hpN : p ≤ N) :
    |raw k p - Real.log p / Real.log N| ≤ 1 / (k : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN' : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have ht := h2.trans_le hN'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hlo : Real.log N ≤ Real.log (2^k : ℝ) :=
    Real.log_le_log hN0 (by exact_mod_cast hu)
  have hhi : Real.log (2^k : ℝ) ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) hN0.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpL : Real.log p ≤ Real.log N := Real.log_le_log hp0 (by exact_mod_cast hpN)
  have hx : Real.log p / Real.log N ≤ 1 := (div_le_one ht).mpr hpL
  have heq : 1 / (k : ℝ) * Real.log (2^k : ℝ) = Real.log 2 := by
    rw [Real.log_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0), one_mul]
  obtain ⟨hcov₀, hlog⟩ := raw_covers hk hp
  have hcov := Real.log_le_log hp0 hcov₀
  rw [Real.log_rpow (by positivity)] at hcov
  have hpos := div_nonneg (Real.log_natCast_nonneg p) ht.le
  have hsub := mul_le_mul_of_nonneg_left hlo hpos
  have hadd := mul_le_mul_of_nonneg_left hhi hpos
  rw [div_mul_cancel₀ _ ht.ne'] at hsub
  rw [mul_add, div_mul_cancel₀ _ ht.ne'] at hadd
  have hbound := mul_le_mul_of_nonneg_right hx h2.le
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hB
    rw [neg_mul, heq, sub_mul]
    linarith only [hadd, hbound, hcov]
  · apply le_of_mul_le_mul_right _ hB
    rw [heq, sub_mul]
    linarith only [hsub, hlog]

theorem up_bounds :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ a b : ℝ, ∀ p ∈ WangS4.marks N a b,
        Real.log p / Real.log N ≤ up k p ∧ up k p ≤ Real.log p / Real.log N + 0.000001 := by
  filter_upwards [eventually_ge_atTop 2000000] with k hk N hN hl hu a b p hp
  obtain ⟨hpN, hpr, _⟩ := mem_marks.mp hp
  have hh := abs_le.mp (raw_close (by omega : 0 < k) hN hl hu hpr hpN)
  have hstep : 1 / (k : ℝ) ≤ 1 / 2000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  unfold up
  constructor <;> linarith

theorem up_range :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ∀ p ∈ WangS4.marks N a b,
        a ≤ up k p ∧ up k p ≤ b + 0.000001 := by
  filter_upwards [up_bounds] with k hu N hN hl hh a b _ _ p hp
  obtain ⟨h₁, h₂⟩ := hu N hN hl hh a b p hp
  obtain ⟨_, hpr, _, _, hm, hm'⟩ := mem_marks.mp hp
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have ha := Real.log_le_log (by positivity) hm
  have hb := Real.log_le_log hp0 hm'.le
  rw [Real.log_rpow hN0] at ha hb
  have hlog := Real.log_pos hN'
  rw [div_le_iff₀ hlog] at h₁
  rw [← sub_le_iff_le_add, le_div_iff₀ hlog] at h₂
  exact ⟨le_of_mul_le_mul_right (by linarith only [ha, h₁]) hlog,
    le_of_mul_le_mul_right (by linarith only [hb, h₂, hlog]) hlog⟩

theorem up_card (k N : ℕ) (hu : N ≤ 2^k) (a b : ℝ) :
    ((WangS4.marks N a b).image (up k)).card ≤ k+1 := by
  let lab (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ)
  refine le_trans (card_le_card (t := (range (k+1)).image lab) ?_)
    (card_image_le.trans_eq (card_range _))
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨Nat.log 2 p, mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
  exact (Nat.log_mono_right ((WangS4.mem_marks.mp hp).1.trans hu)).trans_eq
    (Nat.log_pow (by decide : 1 < (2 : ℕ)) k)

end PM.Mark
end
