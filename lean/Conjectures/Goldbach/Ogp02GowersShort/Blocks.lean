import Conjectures.Goldbach.Ogp02GowersShort.Sieve
import Conjectures.Goldbach.Ogp02GowersShort.DualStep

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem block_index {D : ℝ} {p : ℕ} (hp : p ∈ band D) :
    Nat.log 2 p ∈ Icc 0 ⌊2 * D ^ 24⌋₊ := by
  obtain ⟨hp', -, hu⟩ := band_mem hp
  have h : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp'.ne_zero
  have he := Real.log_le_log (by positivity) (h.trans hu)
  rw [Real.log_exp, Real.log_pow] at he
  refine mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩
  have hj := Nat.cast_nonneg (α := ℝ) (Nat.log 2 p)
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hj]

theorem prime_block {p : ℕ} (hp : p.Prime) : mark (2 ^ Nat.log 2 p) p := by
  refine ⟨hp, Nat.pow_log_le_self 2 hp.ne_zero, ?_⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) p

theorem block_choice {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X) (v : ℕ → ℝ)
    (hv : ∀ p, 0 ≤ v p) (hs : X / D ^ 6 ≤ ∑ p ∈ band D, v p) :
    ∃ A : ℕ, 0 < A ∧ Real.exp D < 2 * (A : ℝ) ∧ (A : ℝ) ≤ Real.exp (D ^ 24) ∧
      X / D ^ 32 ≤ ∑ p ∈ (range (2 * A)).filter (mark A), v p := by
  let J := Icc 0 ⌊2 * D ^ 24⌋₊
  let S := fun j => (band D).filter (fun p => Nat.log 2 p = j)
  let V := fun j => ∑ p ∈ S j, v p
  have h0 : 0 < D := by linarith
  have hc : (J.card : ℝ) ≤ D ^ 26 := by
    unfold J
    rw [Nat.card_Icc, Nat.sub_zero]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * D ^ 24), reserve hd (by decide : (24 : ℕ) < 26),
      one_le_pow₀ (show 1 ≤ D by linarith) (n := 24)]
  obtain ⟨j, _, hm⟩ := exists_max_image J V ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  have hsum : ∑ j ∈ J, V j = ∑ p ∈ band D, v p :=
    sum_fiberwise_of_maps_to (g := Nat.log 2) (fun _ hp => block_index hp) v
  have hxv : X / D ^ 6 ≤ D ^ 26 * V j := by
    rw [← hsum] at hs
    refine hs.trans ((sum_le_card_nsmul J V (V j) hm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun p _ => hv p)
  have hlow : X / D ^ 32 ≤ V j := by
    rw [show X / D ^ 32 = X / D ^ 6 / D ^ 26 by field_simp]
    exact (div_le_iff₀' (by positivity)).mpr hxv
  obtain ⟨p, hp⟩ : (S j).Nonempty := by
    by_contra hn
    have hz : V j = 0 := by simp [V, not_nonempty_iff_eq_empty.mp hn]
    exact (show 0 < X / D ^ 32 by positivity).not_ge (hlow.trans hz.le)
  have hm' : ∀ q ∈ S j, mark (2 ^ j) q := by
    intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    rw [← he]
    exact prime_block (band_mem hq).1
  obtain ⟨_, hA, hA'⟩ := hm' p hp
  obtain ⟨_, hlo, hup⟩ := band_mem (mem_filter.mp hp).1
  refine ⟨2 ^ j, by positivity, hlo.trans (by exact_mod_cast hA'),
    le_trans (by exact_mod_cast hA : ((2 ^ j : ℕ) : ℝ) ≤ p) hup, hlow.trans ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun q hq => mem_filter.mpr ⟨mem_range.mpr (hm' q hq).2.2, hm' q hq⟩)
    (fun q _ _ => hv q)

end OGPWindow.High
