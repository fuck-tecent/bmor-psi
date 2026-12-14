import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxDefs

/-! The cyclic orbit and uniformity over any full number of periods. -/

noncomputable section

open Finset
open scoped BigOperators

namespace Five.Aux

variable {p : ℕ} [Fact p.Prime]

private theorem local_two_ne (hp : p % 8 = 7) : (2 : ZMod p) ≠ 0 := by
  have h : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h)

theorem local_order_pos (hp : p % 8 = 7) : 0 < orderOf (2 : ZMod p) :=
  Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one (local_two_ne hp))
    (by omega)

theorem order_half (hp : p % 8 = 7) (hodd : Odd (orderOf (2 : ZMod p))) :
    2 * orderOf (2 : ZMod p) ≤ p - 1 := by
  have hd : 2 ∣ p - 1 := by omega
  exact Nat.le_of_dvd (by omega)
    (hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd hd
      (ZMod.orderOf_dvd_card_sub_one (local_two_ne hp)))

private theorem orbit_inj :
    Set.InjOn (fun i : ℕ => (2 : ZMod p)^i) ↑(range (orderOf (2 : ZMod p))) := by
  intro a ha b hb
  exact pow_injOn_Iio_orderOf (mem_range.mp ha) (mem_range.mp hb)

theorem orbit_card (p : ℕ) [Fact p.Prime] (_hp : p % 8 = 7) :
    (orbit p).card = orderOf (2 : ZMod p) := by
  rw [orbit, card_image_iff.mpr orbit_inj, card_range]

theorem orbit_mem (hp : p % 8 = 7) (i : ℕ) : (2 : ZMod p)^i ∈ orbit p := by
  exact mem_image.mpr ⟨i % orderOf (2 : ZMod p),
    mem_range.mpr (Nat.mod_lt _ (local_order_pos hp)), pow_mod_orderOf _ i⟩

theorem s_bounds {d : ℕ} (hp : p % 8 = 7) (hodd : Odd (orderOf (2 : ZMod p)))
    (t : ZMod p) (i : Fin d) : 0 ≤ s p t i ∧ s p t i ≤ 2 / (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hd : 2 * (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast ((order_half hp hodd).trans (Nat.sub_le _ _))
  have hu : 0 < (p : ℝ) - orderOf (2 : ZMod p) := by linarith
  unfold s
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, (div_le_div_iff₀ hu hp').mpr (by linarith)⟩

private theorem range_orbit (f : ZMod p → ℝ) (k : ℕ) :
    (∑ i ∈ range (orderOf (2 : ZMod p) * k), f ((2 : ZMod p)^i)) =
      (k : ℝ) * ∑ x ∈ orbit p, f x := by
  rw [orbit, sum_image orbit_inj]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, Nat.cast_succ, add_mul]

theorem orbit_expect {d : ℕ} [NeZero d] (hp : p % 8 = 7)
    (hd : orderOf (2 : ZMod p) ∣ d) (f : ZMod p → ℝ) :
    (𝔼 i : Fin d, f ((2 : ZMod p)^i.val)) = 𝔼 x ∈ orbit p, f x := by
  obtain ⟨k, hk⟩ := hd
  have k0 : k ≠ 0 := fun he => NeZero.ne d (by rw [hk, he, mul_zero])
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => f ((2 : ZMod p)^i)), hk, range_orbit, orbit_card p hp,
    Nat.cast_mul, mul_comm (orderOf (2 : ZMod p) : ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast k0)

theorem collision {d : ℕ} [NeZero d] (hp : p % 8 = 7)
    (hd : orderOf (2 : ZMod p) ∣ d) :
    (𝔼 i : Fin d, 𝔼 j : Fin d,
      if (2 : ZMod p)^i.val = (2 : ZMod p)^j.val then (1 : ℝ) else 0) =
      1 / (orderOf (2 : ZMod p) : ℝ) := by
  refine (expect_congr (s := (univ : Finset (Fin d))) rfl
    (g := fun _ => 1 / (orderOf (2 : ZMod p) : ℝ)) ?_).trans (Fintype.expect_const _)
  intro i _
  rw [orbit_expect hp hd (fun x => if (2 : ZMod p)^i.val = x then (1 : ℝ) else 0),
    expect_eq_sum_div_card, sum_ite_eq, ite_eq_left (orbit_mem hp i.val), orbit_card p hp]

end Five.Aux
