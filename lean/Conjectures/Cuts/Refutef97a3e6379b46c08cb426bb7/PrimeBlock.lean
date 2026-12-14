import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

/-!
For a fixed modulus, pass from the prime number theorem in each reduced
residue class to a simultaneous lower bound in a common dyadic block.
-/

noncomputable section
open Filter Finset Topology

namespace PreGcd

def primeBlock (X W : ℕ) (r : ZMod W) : Finset ℕ :=
  (Ioc (X / 8) (X / 2)).filter fun p => p.Prime ∧ (p : ZMod W) = r

private def upto (Y W b : ℕ) : Finset ℕ :=
  (Ioc 0 Y).filter fun p => p.Prime ∧ p ≡ b [MOD W]

private lemma primeBlock_card (X W : ℕ) [NeZero W] (r : ZMod W) :
    ((primeBlock X W r).card : ℝ) + ((upto (X / 8) W r.val).card : ℝ) =
      ((upto (X / 2) W r.val).card : ℝ) := by
  have hsub : upto (X / 8) W r.val ⊆ upto (X / 2) W r.val := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by obtain ⟨_,_⟩ := mem_Ioc.mp h; omega),h'⟩
  have he : primeBlock X W r = upto (X / 2) W r.val \ upto (X / 8) W r.val := by
    apply Finset.ext
    intro p
    have hm : p ≡ r.val [MOD W] ↔ (p : ZMod W) = r := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rw [Finset.mem_sdiff]
    simp only [primeBlock, upto, mem_filter, mem_Ioc, hm]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h⟩
      exact ⟨⟨⟨by omega,h₂⟩,h⟩, fun hx => (not_le_of_gt h₁) hx.1.2⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,h⟩,hx⟩
      exact ⟨⟨lt_of_not_ge (fun he => hx ⟨⟨h₁,he⟩,h⟩),h₂⟩,h⟩
  rw [he, ← Nat.cast_add, card_sdiff_add_card_eq_card hsub]

private lemma primeBlock_ge (W : ℕ) [NeZero W] (r : ZMod W) (hr : IsUnit r) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (8 * W.totient * Real.log X) ≤
      ((primeBlock X W r).card : ℝ) := by
  have hu : r.val.Coprime W := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hr
  have hp : 0 < (W.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos W)
  have hp' := inv_pos.mpr hp
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop hu
  have h₂ := (ht.comp (Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2)
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
      (lt_mem_nhds (show 7 / 8 * (W.totient : ℝ)⁻¹ < (W.totient : ℝ)⁻¹ by linarith))
  have h₈ := (ht.comp (Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 8)
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
      (gt_mem_nhds (show (W.totient : ℝ)⁻¹ < 9 / 8 * (W.totient : ℝ)⁻¹ by linarith))
  filter_upwards [eventually_ge_atTop 64,h₂,h₈] with X hx h2 h8
  have hx' : (64 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hl := Real.log_pos (by linarith : (1 : ℝ) < X)
  simp only [Function.comp_apply, Nat.floor_div_ofNat, Nat.floor_natCast] at h2 h8
  change 7 / 8 * (W.totient : ℝ)⁻¹ <
    ((upto (X / 2) W r.val).card : ℝ) * Real.log ((X : ℝ) / 2) / ((X : ℝ) / 2) at h2
  change ((upto (X / 8) W r.val).card : ℝ) * Real.log ((X : ℝ) / 8) / ((X : ℝ) / 8) <
    9 / 8 * (W.totient : ℝ)⁻¹ at h8
  rw [lt_div_iff₀ (by positivity)] at h2
  rw [div_lt_iff₀ (by positivity)] at h8
  have hL₂ : Real.log ((X : ℝ) / 2) ≤ Real.log X :=
    Real.log_le_log (by positivity) (by linarith)
  have hL₈ : Real.log X / 2 ≤ Real.log ((X : ℝ) / 8) := by
    have hc := Real.log_le_log (by norm_num : (0:ℝ) < 8*8) (by norm_num; exact hx : (8:ℝ)*8 ≤ X)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hc
    rw [Real.log_div hx0.ne' (by norm_num)]
    linarith
  have hA := h2.trans_le (mul_le_mul_of_nonneg_left hL₂ (Nat.cast_nonneg _))
  have hB := (mul_le_mul_of_nonneg_left hL₈ (Nat.cast_nonneg _)).trans_lt h8
  have hC := congrArg (fun y : ℝ => y * Real.log X) (primeBlock_card X W r)
  rw [show (X:ℝ) / (8 * W.totient * Real.log X) =
    (X : ℝ) * (W.totient : ℝ)⁻¹ / 8 / Real.log X by ring, div_le_iff₀ hl]
  linarith only [hA,hB,hC,mul_nonneg hx0.le hp'.le]

theorem primeBlock_bound (W : ℕ) [NeZero W] :
    ∀ᶠ X : ℕ in atTop, ∀ r : ZMod W, IsUnit r →
      (X : ℝ) / (8 * W.totient * Real.log X) ≤ ((primeBlock X W r).card : ℝ) := by
  refine eventually_all.mpr fun r => ?_
  by_cases hr : IsUnit r
  · exact (primeBlock_ge W r hr).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hr h).elim

end PreGcd
