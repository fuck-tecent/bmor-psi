import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack067

namespace Chen1715.Li

theorem shift_lt {e : ℕ} (he : 1 ≤ e) (v : ℕ) : shift e v < e := by
  let : NeZero e := ⟨Nat.ne_of_gt he⟩
  exact ZMod.val_lt _

theorem shift_mul {e v : ℕ} (he : 1 ≤ e) (hv : v.Coprime e) :
    (shift e v : ZMod e) * (v : ZMod e) = -1 := by
  let : NeZero e := ⟨Nat.ne_of_gt he⟩
  rw [shift,ZMod.natCast_zmod_val,neg_mul,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hv)]

theorem lift_mul_eq {e i j v : ℕ} (he : 1 ≤ e) (hv : v.Coprime e) (hij : i % e = j % e) :
    e * lift e i j v = j + shift e v * i * v := by
  apply Nat.mul_div_cancel'
  apply Nat.modEq_zero_iff_dvd.mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hi : (i : ZMod e) = (j : ZMod e) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hij
  push_cast
  rw [mul_right_comm _ (i:ZMod e), shift_mul he hv, hi]
  ring

theorem lift_mul_modEq {e i j v : ℕ} (he : 1 ≤ e) (hv : v.Coprime e) (hij : i % e = j % e) :
    e * lift e i j v ≡ j [MOD i * v] := by
  rw [lift_mul_eq he hv hij, mul_assoc]
  exact (Nat.ModEq.add_left j (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (i*v) (shift e v))))

theorem lift_compat {e i j v V : ℕ} (he : 1 ≤ e) (hV : V.Coprime e) (hij : i % e = j % e)
    (hv : v ∣ V) : lift e i j V ≡ lift e i j v [MOD i * v] := by
  have hc := Nat.Coprime.of_dvd_left hv hV
  have heq : shift e V * V ≡ shift e v * v [MOD e] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_mul,shift_mul he hV,shift_mul he hc]
  have hmod : shift e V * V ≡ shift e v * v [MOD v] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hv _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm
  have hx := (Nat.modEq_and_modEq_iff_modEq_mul hc.symm).mp ⟨heq,hmod⟩
  apply Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt he)
  rw [lift_mul_eq he hV hij,lift_mul_eq he hc hij, mul_left_comm e i, mul_right_comm _ i,
    mul_right_comm (shift e v) i]
  apply Nat.ModEq.add_left
  simpa only [mul_comm i] using hx.mul_left' i

end Chen1715.Li
