import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p37.Part5Factors
import Conjectures.Goldbach.Anon16Fermat5p37.Part6Bounds
import Conjectures.Goldbach.Anon16Fermat5p37.Part9Dyadic
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Global

/- Descent and height induction adapted from kkkkkkyle, Anon16Fermat5p13
BStep and BConclusion (01d27d29b), with two additional places above 149. -/
noncomputable section
namespace F537Real
variable {P : Places} {q b a : R}

theorem Datum.step (h : Datum P q b a) :
    ∃ d x y : R, lam*d=a*q^2 ∧ Associated d (x^37-y^37) ∧ Datum P (x-y) (x*y) 1 := by
  obtain ⟨t⟩ := factorize class37 h
  obtain ⟨hr,hs⟩ := force_rows h t
  obtain ⟨x,y,hc,hxy⟩ := split_pair h t hr
  have he := t.eqn
  obtain ⟨u,hu⟩ := h.ram
  have ed : t.d = a*lam^37*u^2 := by
    apply mul_left_cancel₀ lam_prime.ne_zero
    rw [he,hu]
    ring
  have hd : q ∣ t.d := ⟨a*lam^18*u,by rw [ed,hu];ring⟩
  have hd37 : lam^37 ∣ t.d := by rw [ed]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ha : a ∣ q := h.c.elim (fun e => e.symm ▸ one_dvd q) (fun e => e.symm ▸ h.five)
  have hd0 : t.d ≠ 0 := by
    intro h0
    have han := ne_zero_of_dvd_ne_zero h.nz ha
    exact (mul_ne_zero han (pow_ne_zero 2 h.nz)) (he.symm.trans (by rw [h0,mul_zero]))
  have hn : x-y ≠ 0 := by
    intro h1
    rw [sub_eq_zero.mp h1,sub_self] at hxy
    exact hd0 ((associated_zero_iff_eq_zero _).mp hxy)
  have h5 : (5:R) ∣ x-y := by
    apply (five_coprime hc).dvd_of_dvd_mul_right
    rw [H_diff]
    exact (h.five.trans hd).trans hxy.dvd
  have hz (r : R →+* ZMod 149) (h0 : r q = 0) : r (x^37-y^37) = 0 := by
    obtain ⟨w,hw⟩ := hd.trans hxy.dvd
    rw [hw,map_mul,h0,zero_mul]
  refine ⟨t.d,x,y,he,hxy,hn,Or.inl rfl,diff_coprime hc,h5,diff_lam hc (hd37.trans hxy.dvd),?_,?_,?_⟩
  · rw [one_mul,H_diff]
    exact almost_next h.c he t.aq hxy
  · rw [one_mul,H_diff]; exact hz _ hr
  · rw [one_mul,H_diff]; exact hz _ hs

theorem descent {q b a : R} (h : Datum P q b a) : False := by
  classical
  induction q using WellFounded.induction (measure ht).wf generalizing b a with
  | h q ih =>
    obtain ⟨d,x,y,hd,he,h'⟩ := h.step
    exact ih _ (ht_descend h.nz h.ram h.c hd he) h'

open Fermat537 F537Twist

theorem noRamified : NoRamified := by
  apply from_D_integral
  intro u b v w hd

  obtain ⟨P⟩ := places_exist
  obtain ⟨q,hqn,hc,h5,h37,h149,hq⟩ := lucas37 hd
  have he : (q:R)*H (b:R) (5*(q:R)^2) = (5:R)^71*(u:R)^74 := by
    simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:R)) hq
  have hc' : IsCoprime (q:R) (b:R) := hc.map (Int.castRingHom R)
  have h5' : (5:R) ∣ (q:R) := by simpa only [map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h5
  have h37' : (37:R)^2 ∣ (q:R) := by
    simpa only [map_pow,map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h37
  have hl : lam^19 ∣ (q:R) := by
    apply dvd_trans _ h37'
    apply dvd_trans _ (pow_dvd_pow_of_dvd lam_ramified.dvd 2)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)

  have hz (r : R →+* ZMod 149) : r ((q:R)*H (b:R) (5*(q:R)^2)) = 0 := by
    have h0 : (u : ZMod 149) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 149).mpr h149
    rw [he,map_mul,map_pow,map_pow,map_intCast,h0,zero_pow (by decide : 74 ≠ 0),mul_zero]
  apply descent (P:=P) (q:=q) (b:=b) (a:=5)
  refine ⟨by exact_mod_cast hqn,Or.inr rfl,hc',h5',hl,?_,hz _,hz _⟩
  have hs : Supported 5 := ⟨1,by rw [pow_one];exact dvd_mul_right _ _⟩
  refine ⟨5^3,(5*u:R)^2,hs.pow _,?_⟩
  rw [he]
  apply Associated.of_eq
  ring

end F537Real

namespace F537Curve
local instance : Fact (Irreducible f) := ⟨irr⟩

theorem c37 {x y : ℚ} (h : 5*y^2 = 4*x^37+1) : x = 1 := by
  by_contra hx
  obtain ⟨k,d,hs⟩ := start_exists h hx
  obtain ⟨P,hns,hd⟩ := terminal hs
  obtain ⟨hv,hw,hu⟩ := reciprocity P.value P.ne P.support P.norm
  obtain ⟨⟨zi,hi⟩,⟨zo,ho⟩,⟨zt,ht⟩⟩ := local_tests
  rcases hd with hd|hd
  · exact hns (unramified_square odd_class _ P.ne P.norm (hu (of_local_square hd)) hd)
  have hf (hh : IsSquare (loc P.value / loc (if k = 1 then zOne else zTwo))) : False := by
    split at hh
    · exact ho (transfer P.ne zo hh hv)
    · exact ht (transfer P.ne zt hh hw)
  cases d with
  | pole => exact hi (transfer P.ne zi hd hv)
  | pos => exact hf hd
  | neg => exact hf hd

end F537Curve
end

theorem Conjectures.Goldbach.Anon16Fermat5p37 : (by
  classical
  exact
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^37) := by
  exact Fermat537.from_C37_and_branch
    (fun u v hv => F537Curve.c37 (x := u) (y := v/5) (by linear_combination hv / 5))
    F537Real.noRamified
