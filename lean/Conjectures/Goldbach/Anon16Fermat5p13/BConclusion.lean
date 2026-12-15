import Conjectures.Goldbach.Anon16Fermat5p13.BStep
import Conjectures.Goldbach.Anon16Fermat5p13.BHeight

noncomputable section

namespace F513Real

theorem descent {q b a : R} (h : Datum q b a) : False := by
  classical
  induction q using WellFounded.induction (measure ht).wf generalizing b a with
  | h q ih =>
    obtain ⟨d,x,y,hd,he,h'⟩ := h.step
    exact ih _ (ht_descend h.nz h.ram h.c hd he) h'

open Fermat513 F513Twist

theorem noRamified : NoRamified := by
  apply from_D_integral
  intro u b v w hd
  obtain ⟨q,hq⟩ := to_lucas hd
  obtain ⟨hc,h5,h13⟩ := q13 hd hq
  have hqn : q ≠ 0 := by
    intro e
    have hu := hd.nz
    rw [e,zero_mul] at hq
    exact (by positivity : (5:ℤ)^23*u^26 ≠ 0) hq.symm
  have he : (q:R)*H (b:R) (5*(q:R)^2) = (5:R)^23*(u:R)^26 := by
    simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:R)) hq
  have hc' : IsCoprime (q:R) (b:R) := hc.map (Int.castRingHom R)
  have h5' : (5:R) ∣ (q:R) := by simpa only [map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h5
  have h13' : (13:R)^2 ∣ (q:R) := by
    simpa only [map_pow,map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h13
  have hl : lam^7 ∣ (q:R) := by
    apply dvd_trans _ h13'
    apply dvd_trans _ (pow_dvd_pow_of_dvd lam_ramified.dvd 2)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)
  apply descent (q:=q) (b:=b) (a:=5)
  refine ⟨by exact_mod_cast hqn,Or.inr rfl,hc',h5',hl,?_⟩
  have hs : Supported 5 := ⟨1,by rw [pow_one];exact dvd_mul_right _ _⟩
  refine ⟨5^3,(5*u:R)^2,hs.pow _,?_⟩
  rw [he]
  apply Associated.of_eq
  ring

end F513Real

namespace Fermat513

theorem from_C13 (hC : ∀ x y : ℚ, 5*y^2=4*x^13+1 → x=1) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x*y*z ≠ 0 → x^5+y^5 ≠ z^13 :=
  from_C13_and_branch
    (fun u v hv => hC u (v/5) (by linear_combination hv / 5))
    F513Real.noRamified

end Fermat513
