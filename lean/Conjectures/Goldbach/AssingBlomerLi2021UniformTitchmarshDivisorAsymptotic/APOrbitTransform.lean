import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitPhase

/-! The periodic Fourier transform on the second variable, with one class modulo J and a unit constraint modulo t. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


variable {J t D : ℕ}

def transform {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (k : ℤ) : ℂ :=
  ∑ z : ZMod q, ch ((k:ZMod q)*z) * w z

def residue (D : ℕ) (a : ℤ) (u : ZMod J) (z : ZMod J × ZMod t) : ℂ :=
  if z.1 = u ∧ IsUnit z.2 then ch ((a:ZMod t) * ((D:ZMod t)*z.2)⁻¹) else 0

def weight (hc : J.Coprime t) (D : ℕ) (a : ℤ) (u : ZMod J) (z : ZMod (J*t)) : ℂ :=
  residue D a u (ZMod.chineseRemainder hc z)

theorem weight_cast (hc : J.Coprime t) (D : ℕ) (a : ℤ) (u : ZMod J) (w : ℕ) :
    weight hc D a u (w:ZMod (J*t)) =
    if (w:ZMod J) = u ∧ w.Coprime t then ch ((a:ZMod t) * ((D*w:ℕ):ZMod t)⁻¹) else 0 := by
  rw [weight,map_natCast,residue]
  simp only [Prod.fst_natCast,Prod.snd_natCast,ZMod.isUnit_iff_coprime,Nat.cast_mul]

variable [NeZero J] [NeZero t]

theorem ch_crt (hc : J.Coprime t) (k : ℤ) (z : ZMod (J*t)) :
    ch ((k:ZMod (J*t))*z) =
      ch ((k:ZMod t)*(ZMod.chineseRemainder hc z).2 * (J:ZMod t)⁻¹) *
      ch ((k:ZMod J)*(ZMod.chineseRemainder hc z).1 * (t:ZMod J)⁻¹) := by
  obtain ⟨w,rfl⟩ : ∃ w : ℤ, (w:ZMod (J*t)) = z :=
    ⟨z.val, by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩
  rw [map_intCast, ← Int.cast_mul, ch_int, Nat.cast_mul, phase_crt hc]
  simp only [Int.cast_mul, Prod.snd_intCast, Prod.fst_intCast]

omit [NeZero J] in
private theorem units_sum (hc : J.Coprime t) (f : ZMod t → ℂ) :
    (∑ z : ZMod t, if IsUnit z then f z else 0) =
      ∑ x : (ZMod t)ˣ, f ((J:ZMod t) * x) := by
  have hJ := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => (J:ZMod t)*x)
    (fun x _ => mem_filter.mpr ⟨mem_univ _,hJ.mul x.isUnit⟩) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ h => Units.ext (hJ.mul_left_cancel h)
  · intro z hz
    have hu := (mem_filter.mp hz).2
    refine ⟨hJ.unit⁻¹ * hu.unit, mem_univ _, ?_⟩
    rw [Units.val_mul,hu.unit_spec,← mul_assoc,← ZMod.inv_coe_unit,hJ.unit_spec,
      ZMod.coe_mul_inv_eq_one _ hc,one_mul]

omit [NeZero J] in
private theorem unit_transform (hc : J.Coprime t) (hd : D.Coprime t) (a k : ℤ) :
    (∑ z : ZMod t, if IsUnit z then
      ch ((k:ZMod t)*z*(J:ZMod t)⁻¹) * ch ((a:ZMod t)*((D:ZMod t)*z)⁻¹) else 0) =
      Geo.K (J*D) k a t := by
  rw [units_sum hc (fun z => ch ((k:ZMod t)*z*(J:ZMod t)⁻¹) *
      ch ((a:ZMod t)*((D:ZMod t)*z)⁻¹)),Geo.K_nat (NeZero.pos _) (hc.mul_left hd)]
  refine sum_congr rfl fun x _ => ?_
  have h₁ : (k:ZMod t) * ((J:ZMod t)*x) * (J:ZMod t)⁻¹ = (k:ZMod t)*x := by
    rw [mul_comm (J:ZMod t) _,← mul_assoc,mul_assoc _ (J:ZMod t),
      ZMod.coe_mul_inv_eq_one _ hc,mul_one]
  have h₂ : ((D:ZMod t)*((J:ZMod t)*x))⁻¹ = ((J*D:ℕ):ZMod t)⁻¹ * (↑x⁻¹:ZMod t) := by
    rw [← mul_assoc,mul_comm (D:ZMod t),← Nat.cast_mul]
    apply ZMod.inv_eq_of_mul_eq_one
    rw [mul_mul_mul_comm,ZMod.coe_mul_inv_eq_one _ (hc.mul_left hd),Units.mul_inv,mul_one]
  rw [h₁,h₂,ch_eq,ch_eq,← AddChar.map_add_eq_mul,← mul_assoc (a:ZMod t)]

theorem weight_transform (hc : J.Coprime t) (hd : D.Coprime t) (a k : ℤ) (u : ZMod J) :
    transform (weight hc D a u) k =
    ch ((k:ZMod J)*u*(t:ZMod J)⁻¹) * Geo.K (J*D) k a t := by
  let F (z : ZMod J × ZMod t) :=
    ch ((k:ZMod t)*z.2*(J:ZMod t)⁻¹) * ch ((k:ZMod J)*z.1*(t:ZMod J)⁻¹) * residue D a u z
  have he : transform (weight hc D a u) k = ∑ z, F z := by
    rw [← Equiv.sum_comp (ZMod.chineseRemainder hc).toEquiv F]
    exact sum_congr rfl fun z _ => by rw [ch_crt hc]; rfl
  rw [he, Fintype.sum_prod_type, ← unit_transform hc hd, mul_sum]
  rw [sum_eq_single u]
  · refine sum_congr rfl fun z _ => ?_
    simp only [F,residue,true_and,mul_ite,mul_zero]
    split
    · ring
    · rfl
  · intro v _ h
    exact sum_eq_zero fun z _ => by simp [F,residue,h]
  · simp

end TDAP.Complete
end
