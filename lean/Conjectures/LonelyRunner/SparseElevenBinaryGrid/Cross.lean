import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Freq
namespace SGrid

lemma period_cancel {h a : ℕ} (hh : 0<h) (ha : 150000<h/Nat.gcd h a)
    {k : ℤ} (hk : k.natAbs ≤ 378) (hz : (k:ZMod h)*(a:ZMod h)=0) : k = 0 := by
  have hz' : k • (a : ZMod h) = 0 := by simpa only [zsmul_eq_mul] using hz
  have dv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz'
  rw [ZMod.addOrderOf_coe a hh.ne'] at dv
  have hn : h / Nat.gcd h a ∣ k.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv
  by_contra ne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hn
  omega

theorem sep_of_sparse {h a b : ℕ} (hh : 0<h) (ha : 150000<h/Nat.gcd h a)
    (hb : 150000<h/Nat.gcd h b)
    (hs : ∀ p q : ℤ, 0 < p.natAbs → p.natAbs ≤ 378 → 0 < q.natAbs → q.natAbs ≤ 378 →
      ¬ ((h:ℤ) ∣ p * a + q * b)) : Sep (a:ZMod h) b := by
  intro p q hp hq e
  by_cases h1 : p = 0
  · exact ⟨h1,period_cancel hh hb hq (by simpa [h1] using e)⟩
  by_cases h2 : q = 0
  · exact ⟨period_cancel hh ha hp (by simpa [h2] using e),h2⟩
  exfalso
  apply hs p q (Int.natAbs_pos.mpr h1) hp (Int.natAbs_pos.mpr h2) hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using e

end SGrid
