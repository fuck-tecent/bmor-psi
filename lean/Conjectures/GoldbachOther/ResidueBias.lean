import Mathlib
import Conjectures.GoldbachOther.ClassSum
import Conjectures.GoldbachOther.PrimeColumn

open Filter
set_option maxHeartbeats 1000000 in

theorem Conjectures.GoldbachOther.ResidueBias : (by
  classical
  exact let R : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).card
    ∀ q r : ℕ, 0 < q → r < q →
      let G := ((Finset.range q).filter (fun u =>
        Nat.Coprime (r + q - ((2 * u ^ 2) % q)) q)).card
      Filter.Tendsto (fun H : ℕ =>
        ((∑ n ∈ Finset.Icc 1 (2 * H ^ 2), if Odd n ∧ Nat.ModEq q n r then R n else 0) : ℝ) * Real.log H / (H : ℝ) ^ 3)
        Filter.atTop (nhds (2 * (G : ℝ) / (3 * (q : ℝ) * Nat.totient q)))) := by
  have cs := Conjectures.GoldbachOther.ClassSum
  have pc := Conjectures.GoldbachOther.PrimeColumn
  classical
  dsimp only at cs ⊢
  intro q r hq hr
  let d (u : ℕ) := r + q - ((2 * u ^ 2) % q)
  let b (u : ℕ) := d u % q
  let C (u H a : ℕ) := ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
    (fun p => Nat.Prime p ∧ Nat.ModEq q p (b u))).card
  let F (u H : ℕ) := ∑ a ∈ Finset.Icc 1 H, if Nat.ModEq q a u then C u H a else 0
  let L := 2 / (3 * (q : ℝ) * Nat.totient q)
  have col (u : ℕ) (hu : u ∈ Finset.range q) :
      Tendsto (fun H : ℕ => (F u H : ℝ) * Real.log H / (H : ℝ)^3)
        atTop (nhds (if Nat.Coprime (d u) q then L else 0)) := by
    have hb : Nat.ModEq q (b u) (d u) := Nat.mod_modEq _ _
    split_ifs with h
    · exact pc q (b u) u hq (Nat.mod_lt _ hq) (Finset.mem_range.mp hu)
        (by rw [Nat.coprime_iff_gcd_eq_one, hb.gcd_eq]; exact h)
    have bd (H : ℕ) : F u H ≤ H * q := by
      calc
        _ ≤ ∑ _a ∈ Finset.Icc 1 H, q := by
          apply Finset.sum_le_sum
          intro a _
          split_ifs
          · have sub : ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
                (fun p => Nat.Prime p ∧ Nat.ModEq q p (b u))) ⊆ Finset.Icc 1 q := by
              intro p hp
              obtain ⟨_,pp,hp'⟩ := Finset.mem_filter.mp hp
              have hn : ¬ Nat.Coprime p q := by
                rw [Nat.coprime_iff_gcd_eq_one, (hp'.trans hb).gcd_eq]
                exact h
              exact Finset.mem_Icc.mpr ⟨pp.pos, Nat.le_of_dvd hq
                (by by_contra hnd; exact hn (pp.coprime_iff_not_dvd.mpr hnd))⟩
            simpa [C, Nat.card_Icc] using Finset.card_le_card sub
          · exact Nat.zero_le _
        _ = H * q := by simp [Nat.card_Icc]
    have up : Tendsto (fun H : ℕ => (q : ℝ) / H) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with H hH
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg (F u H)) (Real.log_nonneg (by exact_mod_cast hH))) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with H hH
      have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from hH)
      calc
        _ ≤ ((H : ℝ) * q) * H / (H : ℝ)^3 :=
          div_le_div_of_nonneg_right (mul_le_mul (show (F u H : ℝ) ≤ (H : ℝ) * q by exact_mod_cast bd H)
            (Real.log_le_self hpos.le) (Real.log_nonneg (by exact_mod_cast hH)) (by positivity)) (by positivity)
        _ = _ := by field_simp
  have eqcount (H : ℕ) :
      (∑ u ∈ Finset.range q, F u H) =
        ∑ a ∈ Finset.Icc 1 H, ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
          (fun p => Nat.Prime p ∧ Nat.ModEq q (p + 2 * a ^ 2) r)).card := by
    unfold F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single_of_mem (a % q) (Finset.mem_range.mpr (Nat.mod_lt _ hq))
      (by
        intro u hu hne
        exact if_neg (fun h => hne (by
          change a % q = u % q at h
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hu)] at h
          exact h.symm)))]
    rw [if_pos (Nat.mod_modEq a q).symm]
    have hd : Nat.ModEq q (b (a % q) + 2 * a ^ 2) r := by
      have e : Nat.ModEq q (2 * a ^ 2) ((2 * (a % q) ^ 2) % q) :=
        (((Nat.mod_modEq a q).symm.pow 2).mul_left 2).trans (Nat.mod_modEq _ _).symm
      apply ((Nat.mod_modEq (d (a % q)) q).add e).trans
      unfold d
      rw [Nat.sub_add_cancel (by have := Nat.mod_lt (2 * (a % q)^2) hq; omega)]
      exact Nat.add_modEq_right
    unfold C
    congr 1
    apply Finset.filter_congr
    intro p _
    exact and_congr_right fun _ => ⟨fun h => (h.add_right _).trans hd,
      fun h => Nat.ModEq.add_right_cancel' _ (h.trans hd.symm)⟩
  have lim := tendsto_finsetSum (Finset.range q) col
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at lim
  dsimp only [L] at lim
  rw [← mul_div_assoc, mul_comm _ (2 : ℝ)] at lim
  refine lim.congr' (Eventually.of_forall fun H => ?_)
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Nat.cast_sum, eqcount, ← cs H q r hq hr]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
