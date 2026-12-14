import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APDefs

/-! Uniform counts of unit classes lifted to a multiple of the modulus. -/
namespace TDAP.Mean
open Finset
noncomputable section

private theorem fiber_sum {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →* H) (hf : Function.Surjective f) (u : H) :
    (∑ x : G, if f x = u then (1:ℝ) else 0) = (Fintype.card G:ℝ) / Fintype.card H := by
  rw [eq_div_iff (by positivity : (Fintype.card H:ℝ) ≠ 0)]
  calc
    _ = ∑ _w : H, ∑ x : G, if f x = u then (1:ℝ) else 0 := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ w : H, ∑ x : G, if f x = w then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro w _
      obtain ⟨g,hg⟩ := hf (w*u⁻¹)
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
      intro x
      have he : f (g*x) = w ↔ f x = u := by
        rw [map_mul, hg, mul_assoc, mul_eq_left, inv_mul_eq_one]
        exact eq_comm
      simp only [Equiv.coe_mulLeft, he]
    _ = _ := by rw [sum_comm]; simp

theorem unit_sum (Q : ℕ) [NeZero Q] (F : ℕ → ℝ) :
    (∑ m ∈ range Q, if m.Coprime Q then F m else 0) =
      ∑ u : (ZMod Q)ˣ, F (u:ZMod Q).val := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => (u:ZMod Q).val) ?_ ?_ ?_ ?_
  · exact fun u _ => mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime u⟩
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective Q he)
  · intro m hm
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
    exact ⟨ZMod.unitOfCoprime m h₂,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp h₁)⟩
  · exact fun _ _ => rfl

theorem single_sum {Q r n : ℕ} {a : ℤ} (hQ : 0 < Q) (hr : r ∣ Q)
    (ha : r.Coprime a.natAbs) (hn : n.Coprime r) :
    (∑ m ∈ range Q, if m.Coprime Q then hit a r (m*n) else 0) =
      (Q.totient:ℝ) / r.totient := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr hQ).ne'⟩
  have hac : IsCoprime a (r:ℤ) := by
    rw [isCoprime_comm, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact ha
  let A := ZMod.unitOfIsCoprime a hac
  let N := ZMod.unitOfCoprime n hn
  rw [unit_sum Q (fun m => hit a r (m*n))]
  have hf := fiber_sum _ (ZMod.unitsMap_surjective hr) (A*N⁻¹)
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hf
  refine Eq.trans ?_ hf
  apply sum_congr rfl
  intro u _
  have he : (r:ℤ) ∣ ((u:ZMod Q).val*n:ℕ) - a ↔ ZMod.unitsMap hr u = A*N⁻¹ := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Nat.cast_mul,
      eq_mul_inv_iff_mul_eq, ← Units.val_inj, Units.val_mul, ZMod.unitsMap_val,
      ← ZMod.natCast_val]
    exact eq_comm
  simp only [hit,he]

end
end TDAP.Mean
