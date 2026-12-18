import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.BV

/-! Ray inversion for an arbitrary finite weighted family of principal ideals.
The input weights need not factor, and different tuples may have the same product. -/
open NumberField CMGold Finset MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

variable {ι : Type*} {d : Idl}

def rayError (s : Finset ι) (w : ι → ℝ) (I : ι → Idl) (a : (O ⧸ d)ˣ) :=
  |(∑ i ∈ s with generatorResidue (1:Idl⁰) a (I i), w i) -
    (∑ i ∈ s with IsCoprime (I i) d, w i) / rayIndex d|

theorem project_ray (hd : d ≠ 0) (s : Finset ι) (w : ι → ℝ) (I : ι → Idl)
    (hp : ∀ i ∈ s, I i ≠ 0 ∧ cl (I i) = 1)
    (a : (O ⧸ d)ˣ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
      ‖∑ i ∈ s, (w i:ℂ)*ξ (I i)‖ ≤ E) :
    rayError s w I a ≤ E := by
  let := red_finite hd
  let := Fintype.ofFinite (O ⧸ d)
  choose η hη using fun T => exists_realizing (residueCharacter d T) (residueCharacter_unit d T)
  let F (T : Residues d) := ∑ i ∈ s, (w i:ℂ)*η T (I i)
  let u (T : Residues d) := residueCharacter d T (↑(a⁻¹))
  have hu : u 1 = 1 := by unfold u; rw [residueCharacter_one,MulChar.one_apply_coe]
  have hwu (T : Residues d) : ‖u T‖ = 1 := by
    unfold u
    rw [residueCharacter_apply]
    exact ((residueDual d T).isOfFinOrder
      (isOfFinOrder_of_finite (QuotientGroup.mk' (unitImage d) a⁻¹))).norm_eq_one
  have gen (i) (hi : i ∈ s) : ∃ z : O, z ≠ 0 ∧ I i = spanI z := by
    obtain ⟨hn,hc⟩ := hp i hi
    obtain ⟨x,hx⟩ := (cl_principal hn).mp hc
    exact ⟨iso x,by simpa using ne_of_prin (hx ▸ hn),hx⟩
  have he : (∑ T, u T * F T) = (Fintype.card (Residues d):ℂ) *
      ∑ i ∈ s with generatorResidue (1:Idl⁰) a (I i), (w i:ℂ) := by
    rw [sum_filter]
    simp only [F,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    obtain ⟨z,hz,he⟩ := gen i hi
    have ht (T : Residues d) : u T * ((w i:ℂ) * η T (I i)) =
        (residueCharacter d T (↑(a⁻¹)) * residueCharacter d T (Ideal.Quotient.mk d z)) * (w i:ℂ) := by
      rw [he,hη T z hz]
      unfold u
      ring
    have hgen : I i * (1:Idl⁰).val = spanI z := by simpa using he
    rw [sum_congr rfl (fun T _ => ht T),← sum_mul,residue_orthogonality,generator_iff_unit _ _ hgen]
    split <;> simp
  have h1 : F 1 = ∑ i ∈ s with IsCoprime (I i) d, (w i:ℂ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    obtain ⟨z,hz,he⟩ := gen i hi
    rw [he,hη _ z hz,residueCharacter_one,← unit_residue]
    split
    · rename_i ht
      rw [MulChar.one_apply ht,mul_one]
    · rename_i ht
      rw [MulChar.map_nonunit _ ht,mul_zero]
  have hh := average_projection_bound hwu hu he
    (show ‖F 1 - ∑ i ∈ s with IsCoprime (I i) d, (w i:ℂ)‖ ≤ E by rw [h1,sub_self,norm_zero];exact hE)
    (fun T ht => h _ (residueCharacter_ne_one d ht) _ (hη T))
  rw [rayError,rayIndex,Nat.card_eq_fintype_card,← Real.norm_eq_abs,← Complex.norm_real,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_sum,Complex.ofReal_natCast]
  exact hh

end Disc35
end
