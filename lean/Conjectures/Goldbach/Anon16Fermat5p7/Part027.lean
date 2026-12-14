import Conjectures.Goldbach.Anon16Fermat5p7.Part020
import Conjectures.Goldbach.Anon16Fermat5p7.Part026

noncomputable section
namespace Fermat57.DSeptic.Residue
open NumberField Polynomial Fermat57.Descent
open scoped NumberField
local instance prime7Support : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem entry_identity (i : ℕ) (hi : i ≤ 6) :
    entry i hi * 5^6 = (5:O)^i * b^(7-i) := by
  apply (show Function.Injective (algebraMap O D7Field) from fun _ _ h => Subtype.ext h)
  have he : algebraMap O D7Field (entry i hi) = 2*t^i := rfl
  have hb : algebraMap O D7Field b = mu := rfl
  have hm : t*mu = 5 := by
    have hn : alpha ≠ 0 := by
      intro h
      have hh := alpha_power
      rw [h, zero_pow (by decide)] at hh
      norm_num at hh
    rw [t,mu]; field_simp; ring
  have hp : mu^7 = 2*5^6 := by rw [mu_power]; norm_num
  simp only [map_mul,map_pow,map_ofNat,he,hb]
  calc
    _ = t^i * mu^7 := by rw [hp]; ring
    _ = (t*mu)^i * mu^(7-i) := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (show i ≤ 7 by omega)]
    _ = _ := by rw [hm]

theorem residue_entry (i : ℕ) (hi : i ≤ 6) : residue (entry i hi) = root^(7-i) := by
  have h2 : residue 2 = 0 := by
    apply phi_bijective.1
    rw [map_zero]
    exact ((RingEquiv.ofBijective phi phi_bijective).apply_symm_apply _).trans reduce_two
  have h5 : residue 5 = 1 := by
    rw [show (5:O)=2*2+1 by norm_num,map_add,map_mul,map_one,h2,zero_mul,zero_add]
  have h := congrArg residue (entry_identity i hi)
  simpa only [map_mul,map_pow,h5,one_pow,mul_one,one_mul,residue_mu] using h

def poly (v : Vec) : F[X] :=
  C (v.v0:F) + C (v.v1:F)*X^6 + C (v.v2:F)*X^5 + C (v.v3:F)*X^4 +
    C (v.v4:F)*X^3 + C (v.v5:F)*X^2 + C (v.v6:F)*X^1

theorem residue_vec (v : Vec) : residue v.int = AdjoinRoot.mk p (poly v) := by
  simp only [Vec.int, poly,map_add,map_mul,map_pow,map_intCast,residue_entry,
    AdjoinRoot.mk_X]

theorem odd_zero {f : F[X]} (hs : IsSquare (AdjoinRoot.mk p f))
    (i : ℕ) (hi : i < 7) (hodd : ¬2 ∣ i) : f.coeff i = 0 := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [←sq, ←map_pow,AdjoinRoot.mk_eq_mk] at hz
  have h := X_pow_dvd_iff.mp hz i hi
  rw [coeff_sub,← map_frobenius_expand 2,coeff_map,coeff_expand (by decide : 0 < 2),
      ite_eq_right hodd,map_zero,sub_zero] at h
  exact h

theorem odd_coeffs (v : Vec) (hs : IsSquare (residue v.int)) :
    (v.v2:F) = 0 ∧ (v.v4:F) = 0 ∧ (v.v6:F) = 0 := by
  rw [residue_vec] at hs
  have h1 := odd_zero hs 1 (by decide) (by decide)
  have h3 := odd_zero hs 3 (by decide) (by decide)
  have h5 := odd_zero hs 5 (by decide) (by decide)
  simp only [poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] at h1 h3 h5
  norm_num at h1 h3 h5
  exact ⟨h5,h3,h1⟩

def chooseV (s : Bits) : Vec :=
  let e : Vec := ⟨1,0,0,0,0,0,0⟩
  (if s.1 then V₁ else e).mul
    ((if s.2.1 then V₂ else e).mul (if s.2.2 then V₃ else e))

theorem support_check : ∀ s : Bits, ((chooseV s).v2:F) = 0 → ((chooseV s).v4:F) = 0 →
    ((chooseV s).v6:F) = 0 → s = (false,false,false) := by decide +kernel

theorem rep_vec (s : Bits) : (rep s : O) = (chooseV s).int := by
  have he : (Vec.mk 1 0 0 0 0 0 0).int = 1 := by simp [Vec.int]
  simp only [rep,chooseV,Vec.int_mul]
  split_ifs <;> simp only [he,Units.val_mul,Units.val_one,eps₁_val,eps₂_val,eps₃_val]

theorem independent (s : Bits) (hs : IsSquare (residue (rep s : O))) :
    s = (false,false,false) := by
  rw [rep_vec] at hs
  obtain ⟨h1,h2,h3⟩ := odd_coeffs _ hs
  exact support_check s h1 h2 h3

end Fermat57.DSeptic.Residue
