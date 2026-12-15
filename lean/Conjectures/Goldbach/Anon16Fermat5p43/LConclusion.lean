import Conjectures.Goldbach.Anon16Fermat5p43.LDescent
import Conjectures.Goldbach.Anon16Fermat5p43.HHeight
/- Adapted from Anon16Fermat5p17.BTwist and BConclusion. -/

section
noncomputable section

namespace F543Real

theorem descent (inp : Inputs) {q b a : R} (h : Datum q b a) : False := by
  classical
  induction q using WellFounded.induction (measure ht).wf generalizing b a with
  | h q ih =>
    obtain ⟨d,x,y,hd,he,h'⟩ := h.step inp
    exact ih _ (ht_descend h.nz h.ram h.c hd he) h'

open Fermat543 F543Twist

theorem noRamified (inp : Inputs) : NoRamified := by
  apply from_D_integral
  intro u b v w hd
  obtain ⟨q,hq⟩ := to_lucas hd
  obtain ⟨hc,h5,h43⟩ := q43 hd hq
  have hqn : q ≠ 0 := by
    intro e
    have hu := hd.nz
    rw [e,zero_mul] at hq
    exact (by positivity : (5:ℤ)^83*u^86 ≠ 0) hq.symm
  have he : (q:R)*H (b:R) (5*(q:R)^2) = (5:R)^83*(u:R)^86 := by
    simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:R)) hq
  have hc' : IsCoprime (q:R) (b:R) := hc.map (Int.castRingHom R)
  have h5' : (5:R) ∣ (q:R) := by simpa only [map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h5
  have h43' : (43:R)^2 ∣ (q:R) := by
    simpa only [map_pow,map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h43
  have hl : lam^22 ∣ (q:R) := by
    apply dvd_trans _ h43'
    apply dvd_trans _ (pow_dvd_pow_of_dvd lam_ramified.dvd 2)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)
  apply descent inp (q:=q) (b:=b) (a:=5)
  refine ⟨by exact_mod_cast hqn,Or.inr rfl,hc',h5',hl,?_⟩
  have hs : Supported 5 := ⟨1,by rw [pow_one];exact dvd_mul_right _ _⟩
  refine ⟨5^3,(5*u:R)^2,hs.pow _,?_⟩
  rw [he]
  apply Associated.of_eq
  ring

end F543Real

end
end
