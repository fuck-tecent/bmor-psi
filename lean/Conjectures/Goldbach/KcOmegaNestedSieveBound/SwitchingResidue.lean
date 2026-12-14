import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

namespace KcNestedSieve

lemma switched_residue {n d : ℕ} {b : ℤ} (hn : 0 < n)
    (hd : d.Coprime n) (hb : IsCoprime b (n : ℤ)) :
    ∃ a : ℕ, a < n ∧ a.Coprime n ∧ ∀ k : ℕ,
      ((n : ℤ) ∣ b + (d : ℤ) * (k : ℤ)) ↔ k ≡ a [MOD n] := by
  let : NeZero n := ⟨hn.ne'⟩
  let u := ZMod.unitOfCoprime d hd
  have hu : (u : ZMod n) = (d : ZMod n) := ZMod.coe_unitOfCoprime d hd
  obtain ⟨v, hv⟩ := (ZMod.isUnit_intCast_iff_isCoprime b n).mpr hb.symm
  let c : (ZMod n)ˣ := -(v * u⁻¹)
  have hc : (d : ZMod n) * (c : ZMod n) = -(b : ZMod n) := by
    rw [← hu]
    simp [c, mul_left_comm, hv]
  refine ⟨(c : ZMod n).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime c, fun k => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]
  push_cast
  constructor
  · intro h
    have hmul : (d : ZMod n) * (k : ZMod n) = (d : ZMod n) * (c : ZMod n) := by
      rw [hc]
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)
    rw [← hu] at hmul
    exact (Units.isUnit u).mul_left_cancel hmul
  · intro h
    rw [h, hc, add_neg_cancel]

end KcNestedSieve

