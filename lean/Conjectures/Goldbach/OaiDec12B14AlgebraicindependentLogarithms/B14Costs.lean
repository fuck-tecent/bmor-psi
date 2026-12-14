import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P023
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Room
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Mobile.Scales
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

omit [Big e] in
lemma idle_pos : 0 < Fintype.card e.Idle := Fintype.card_pos

lemma idle_size :
    (Fintype.card e.Idle : ℝ) ≤ exp (e.k * e.ℓ) := by
  have eq : Fintype.card e.Clock = (e.n ^ Fintype.card e.B) ^ Fintype.card e.B := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  unfold Idle
  rw [Fintype.card_prod, Fintype.card_prod, eq, Fintype.card_fun, ZMod.card]
  push_cast
  exact e.idle_room

lemma setup_valid : e.setup.Valid where
  pos := e.valid.b_pos
  idle := inferInstanceAs (Nonempty e.Idle)
  slack := by
    change 100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3
    exact e.slack_room
  size := by
    change ((e.s:ℝ)^3)^100 ≤ log e.k
    exact e.size_room
  length := by
    change 10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + log (Fintype.card e.Idle)) ≤
      (e.k:ℝ)^10 * e.ℓ
    exact e.setup_room ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr e.idle_pos)).mpr e.idle_size)

omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]

omit [Big e] in
lemma joint_card :
    Fintype.card e.JointIdx = 3 * Fintype.card e.B := by
  rw [Fintype.card_sum, mem_card]; omega

lemma format_aux (m : ℕ) (hm : m ≤ 3 * e.s) :
    ((e.deg + 1 : ℝ)^m) ≤ exp ((e.s:ℝ)^3 / 2) * (e.k:ℝ)^m := by
  calc
    _ ≤ ((e.s:ℝ)^2 * e.k)^m := by
      gcongr
      exact e.deg_room
    _ ≤ _ := by
      rw [mul_pow]; gcongr
      exact e.format_room m hm

lemma format_mon (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card X := by
  calc
    _ ≤ (d + 1 : ℝ)^Fintype.card X := by exact_mod_cast Mon.card_le X d
    _ ≤ (e.deg + 1 : ℝ)^Fintype.card X := by gcongr
    _ ≤ _ := (e.format_aux _ hm).trans (by gcongr; linarith only [show 0 ≤ (e.s:ℝ)^3 by positivity])

lemma format_Y {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card e.B :=
  e.format_mon _ hd (by have := e.valid.b_le; omega)

lemma format_joint :
    (Fintype.card e.MonIdx : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^(3 * Fintype.card e.B) := by
  rw [← joint_card]
  exact e.format_mon _ le_rfl (by rw [joint_card]; gcongr; exact e.valid.b_le)

lemma guess_size :
    (Fintype.card e.Guess : ℝ) ≤ exp ((e.s:ℝ)^3 / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  rw [Nat.cast_pow]; exact e.carry_room

lemma format_sector :
    (Fintype.card e.Sector : ℝ) ≤ exp ((e.s:ℝ)^3) *
      Fintype.card e.Idle * (e.k:ℝ)^Fintype.card e.B := by
  rw [Fintype.card_congr e.sectorEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have aux : (e.deg:ℝ)^Fintype.card e.B ≤ _ :=
    le_trans (by gcongr; simp)
      (e.format_aux (Fintype.card e.B) (by have := e.valid.b_le; omega))
  push_cast
  refine le_trans (mul_le_mul aux (mul_le_mul_of_nonneg_left e.guess_size (by positivity))
    (by positivity) (by positivity)) ?_
  nth_rw 3 [show (e.s:ℝ)^3 = (e.s:ℝ)^3/2 + (e.s:ℝ)^3/2 by ring]
  rw [Real.exp_add]
  exact le_of_eq (by ring)

lemma format_volume :
    e.volume ≤ exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle *
      (e.k:ℝ)^(4 * Fintype.card e.B) := by
  rw [volume, Fintype.card_prod, Nat.cast_mul]
  refine le_trans (mul_le_mul e.format_sector e.format_joint (by positivity) (by positivity)) ?_
  rw [two_mul, Real.exp_add, show 4 * Fintype.card e.B = Fintype.card e.B + 3 * Fintype.card e.B by omega, pow_add]
  exact le_of_eq (by ring)

omit [Big e] in
lemma slot_pos : 0 < Fintype.card e.Slot := by
  rw [Fintype.card_congr e.slotEquiv]
  exact Fintype.card_pos

omit [Big e] in
lemma volume_pos : 0 < e.volume := by
  have := Fintype.card_pos_iff.mp e.slot_pos
  unfold volume
  exact Nat.cast_pos.mpr Fintype.card_pos

lemma bit_cap : e.volume ≤ exp ((e.k:ℝ)^2*e.ℓ) :=
  e.format_volume.trans (e.bits_cost _ e.idle_size (Nat.mul_le_mul_left 4 e.valid.b_le))

lemma bit_size : e.bits ≤ (e.k:ℝ)^2*e.ℓ := by
  simpa [bits] using Real.log_le_log e.volume_pos e.bit_cap

omit [Big e] in
lemma move_bits : log (Fintype.card (e.J × e.MonIdx)) ≤ e.bits := by
  apply Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [volume, Nat.cast_le, Fintype.card_prod e.Sector, Fintype.card_prod e.Slot,
    Fintype.card_prod, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ e.slot_pos


lemma sectors_quota : (Fintype.card e.Sector : ℝ) ≤ exp e.quota := by
  apply le_trans (b := e.volume)
  · rw [volume, Nat.cast_le, Fintype.card_prod e.Sector]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · exact e.bit_cap.trans (Real.exp_le_exp.mpr e.bits_room)

private lemma mon_quota (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp e.quota :=
  (e.format_mon X hd hm).trans (e.mon_cost hm)

lemma Y_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.Y d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by have := e.valid.b_le; omega)

lemma M_quota {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.M d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by rw [mem_card]; have := e.valid.b_le; omega)


lemma degree_lt_edge : e.setup.degree < e.edge := by
  change 4 * (Fintype.card e.B + Fintype.card e.B) * e.k < _
  unfold edge
  have hk : 0 < e.k := by exact_mod_cast e.kPositive
  apply Nat.mul_lt_mul_of_pos_right _ hk
  have := e.valid.b_pos
  omega

omit [Big e] in
lemma edge_le_deg : e.edge ≤ e.deg := by rw [e.deg_eq]; omega

lemma threshold_le :
    e.setup.threshold e.quota ≤ (e.k:ℝ)^20*e.ℓ := by
  change (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ _
  exact e.threshold_room

def chip : ℝ := e.recipe.length * e.dust

omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg

lemma chips_fit :
    (e.maxDepth + 2) * (4 * e.chip) ≤ e.setup.budget := by
  change (_ + _) * (4 * (e.recipe.length * (e.rankRatio * e.volume))) ≤
    exp (-(((e.s:ℝ)^3)^12)) * Fintype.card e.Idle *
      (e.k:ℝ)^(2 * (Fintype.card e.B + Fintype.card e.B))
  rw [show 2 * (Fintype.card e.B + Fintype.card e.B) = 4 * Fintype.card e.B by omega]
  calc
    _ ≤ (e.maxDepth + 2) * (4 * (e.recipe.length * (e.rankRatio *
        (exp (2 * (e.s:ℝ)^3) * Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B))))) := by
        have hr : 0 ≤ e.rankRatio := Real.exp_nonneg _
        have hd : 0 ≤ e.maxDepth := Real.exp_nonneg _
        gcongr
        exact e.format_volume
    _ = ((e.maxDepth + 2) * 4 * e.recipe.length * e.rankRatio * exp (2 * (e.s:ℝ)^3)) *
        Fintype.card e.Idle * (e.k:ℝ)^(4 * Fintype.card e.B) := by simp only [mul_assoc]
    _ ≤ _ := by
      gcongr
      rw [recipe_length]
      exact e.rank_room



lemma bits_le_quota : e.bits ≤ e.quota :=
  e.bit_size.trans e.bits_room

lemma toll_le {a : ℝ} (h : a ≤ e.cap) :
    e.toll a 1 ≤ e.quota / 10 := by
  unfold toll
  rw [joint_card]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by positivity))
  exact e.toll_room

lemma dye_le {a : ℝ} (h : a ≤ e.cap) :
    e.dye a ≤ e.quota := by
  have hb : e.bits ≤ e.quota / 10 := e.bit_size.trans e.bits_tenth
  unfold dye; linarith [e.toll_le h, e.quota_pos]

lemma shift_le : e.deg * (e.cap + 3) ≤ e.quota := by
  exact e.shift_room

lemma gas_le {a : ℝ} (h : e.quota ≤ a) : e.gas a ≤ (e.s:ℝ)^2 * a := by
  unfold gas
  rw [recipe_length]
  have hq : 2 ≤ e.quota := (by norm_num : (2:ℝ) ≤ 100).trans e.hundred_le_quota
  exact e.gas_room (e.bits_le_quota.trans h) (hq.trans h)

lemma toll_to_quota {a : ℝ} (h : a ≤ e.cap) : e.toll a 1 ≤ e.quota :=
  (e.toll_le h).trans (by linarith [e.quota_pos])



lemma Machine.Small.opBound {e : Layout} [Big e]
    {K : Type} [NormedField K] {m : e.Machine K} {a : ℝ}
    (h : m.Small e.cap a) (ha : e.quota ≤ a) :
    m.OpBound a :=
  h.ops fee_one e.cap_pos.le ((e.toll_to_quota le_rfl).trans ha) le_rfl

private lemma alphabet_cost :
    log ((Fintype.card (e.Tile (7*e.frameBound)) ^ e.recipe.length : ℕ) : ℝ)^4 ≤ log e.k := by
  rw [recipe_length]
  have h := e.card_tile (r := 7 * e.frameBound) (by unfold Config.frameBound; positivity)
  exact e.tile_room h

private lemma degree_cost :
    ((e.recipe.length * e.deg : ℕ) : ℝ) ≤ exp ((e.s:ℝ)^3) * e.k := by
  rw [recipe_length]
  rw [Nat.cast_mul]; exact e.degree_room

private lemma plane_cost :
    e.planeCount * (e.k:ℝ)^(Fintype.card e.B - 1) ≤
      exp (((Fintype.card e.B : ℝ) - ((e.s:ℝ)^3)⁻¹) * log e.k) := by
  have hk : 0 < (e.k:ℝ) := e.kPositive
  have hk' : 0 ≤ log e.k := Real.log_natCast_nonneg _
  rw [Config.planeCount, ← Real.rpow_natCast, ← Real.rpow_add hk,
    Real.rpow_def_of_pos hk, mul_comm (log _), Nat.cast_sub e.valid.b_pos]
  gcongr
  have hh := one_div_le_one_div_of_le (show (0:ℝ) < e.s from zero_lt_one.trans_le e.s1)
    (le_self_pow₀ e.s1 (by decide : 3 ≠ 0))
  simp only [one_div] at hh
  push_cast
  linarith only [hh]

lemma down_terminal {e : Layout} [Big e] (G : Strategy e.setup)
    {w : e.WorldData} {f : Net w e.frameBound} {m : e.Machine ℂ}
    (hm : f.Local m)
    (l : Lifts m e.frameBound)
    {g : e.B → ℂ} (hg : g ≠ 0) {vals : Finset ℂ}
    (hv : (vals.card : ℝ) ≤ e.planeCount)
    (hc : ∀ i, g ⬝ᵥ l.point (w.P false) i ∈ vals)
    {t r} (ht : t ≤ 1) (hr : r ≤ e.setup.budget) :
    Down G t r m.full := by
  obtain ⟨_,hd,hsize,h⟩ := f.flat_expands l hm
  obtain ⟨_,h',hd',he⟩ := expands_rectified h hd
  refine Down.unwear (g := f.flat false) (g' := f.flat false) ?_
  exact G.terminal_of_expands h' e.format_sector (e.format_Y e.edge_le_deg)
    (e.format_Y le_rfl) hd' e.degree_cost
    (by rw [he,hsize]; exact e.alphabet_cost)
    (Compiler.Samples.covered_of_hyperplanes g hg vals hv (fun s => hc s.1.tag))
    (Nat.sub_le ..) e.plane_cost ht hr

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end
