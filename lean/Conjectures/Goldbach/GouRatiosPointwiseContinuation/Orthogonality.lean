import Mathlib
open scoped Classical
namespace GouOrthogonality
noncomputable section

theorem parity_sum (N m n:ℕ) [NeZero N] :
    (∑χ:DirichletCharacter ℂ N,χ (-1)*χ (m:ZMod N)*χ⁻¹ (n:ZMod N))=
      if n.Coprime N ∧ N∣m+n then (N.totient:ℂ) else 0 := by
  by_cases hn:n.Coprime N
  · have hu:IsUnit (n:ZMod N):=(ZMod.isUnit_iff_coprime n N).mpr hn
    have he (χ:DirichletCharacter ℂ N):χ (-1)*χ (m:ZMod N)*χ⁻¹ (n:ZMod N)=
        χ (n:ZMod N)⁻¹*χ (-(m:ZMod N)):=by
      obtain ⟨u,hu⟩:=hu
      rw [← hu,MulChar.inv_apply,Ring.inverse_unit,← map_mul,neg_one_mul]
      rw [mul_comm]
      rw [ZMod.inv_coe_unit]
    simp_rw [he]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    have hiff:(n:ZMod N)=-(m:ZMod N) ↔ N∣m+n:=by
      rw [← ZMod.natCast_eq_zero_iff (m+n) N,Nat.cast_add]
      constructor <;> intro h <;> linear_combination h
    congr 1
    exact propext (hiff.trans (and_iff_right hn).symm)
  · have hnu:¬IsUnit (n:ZMod N):=by simpa only [ZMod.isUnit_iff_coprime] using hn
    simp only [MulChar.map_nonunit _ hnu,mul_zero,Finset.sum_const_zero,hn,false_and,ite_false]

end
end GouOrthogonality
