import Conjectures.Goldbach.Anon16Fermat7p5.Part7Point

/- The simple root lifting and square reduction follow
Part7Point, with residue chosen after reducing the abscissa. -/
noncomputable section
namespace Fermat75.R71
open DescentD4
open Polynomial
open Descent hiding norm_mul

local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

private theorem reduces_zero (z : ℤ_[71]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private theorem simple (g : Polynomial ℤ_[71]) (a : ℤ_[71])
    (h : PadicInt.toZMod (g.aeval a) = 0)
    (hd : PadicInt.toZMod (g.derivative.aeval a) ≠ 0) :
    ∃ z : ℤ_[71], g.aeval z = 0 ∧ PadicInt.toZMod z = PadicInt.toZMod a := by
  have h1 : ‖g.derivative.aeval a‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (reduces_zero _).mpr hd))
  have h2 : ‖g.aeval a‖ < ‖g.derivative.aeval a‖^2 := by
    rw [h1,one_pow,← reduces_zero]; exact h
  obtain ⟨z,hz,hm,_⟩ := hensels_lemma h2
  rw [h1,← reduces_zero,map_sub,sub_eq_zero] at hm
  exact ⟨z,hz,hm⟩

private theorem first_lift : ∃ i : K →+* ℚ_[71], ∃ a : ℤ_[71],
    i t = a ∧ PadicInt.toZMod a = 52 := by
  let g : Polynomial ℤ_[71] := X^3+X^2-2*X-1
  obtain ⟨a,ha,hr⟩ := simple g 52
    (by simp [g,map_ofNat]; decide)
    (by simp [g,map_ofNat,derivative_pow,derivative_mul]; decide)
  have ht : (a:ℚ_[71])^3+(a:ℚ_[71])^2-2*(a:ℚ_[71])-1 = 0 := by
    have h := congrArg (algebraMap ℤ_[71] ℚ_[71]) ha
    simp [g] at h
    exact h
  have hf : f.eval₂ (algebraMap ℚ ℚ_[71]) (2-(a:ℚ_[71])) = 0 := by
    rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_X,eval₂_pow]
    linear_combination -ht
  refine ⟨AdjoinRoot.lift _ _ hf,a,?_,by simpa [map_ofNat] using hr⟩
  rw [t,map_sub,map_ofNat,AdjoinRoot.lift_root,sub_sub_cancel]


private theorem liftB (i : K →+* ℚ_[71]) (a : ℤ_[71]) (ha : i t = a)
    (hr : PadicInt.toZMod a = 52) (r : ZMod 71) (h5 : r^5 = 32) :
    ∃ j : L →+* ℚ_[71], ∃ b : ℤ_[71],
      (∀ z : K, j (AdjoinRoot.of d4 z) = i z) ∧
      j (AdjoinRoot.root d4)⁻¹ = b ∧ PadicInt.toZMod b = r := by
  have h0 : r ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 5 ≠ 0)] at h5
    exact (by decide : (0:ZMod 71) ≠ 32) h5
  let g : Polynomial ℤ_[71] := X^5-C (4*(20*a^2+11*a-45))
  obtain ⟨b,hb,hs⟩ := simple g (r.val:ℤ_[71])
    (by simp [g,map_ofNat,hr,h5]; decide)
    (by simp [g,map_ofNat,derivative_pow]; exact ⟨by decide,h0⟩)
  rw [map_natCast,ZMod.natCast_zmod_val] at hs
  have ht : (b:ℚ_[71])^5 = 4*(20*(a:ℚ_[71])^2+11*(a:ℚ_[71])-45) := by
    have h := congrArg (algebraMap ℤ_[71] ℚ_[71]) hb
    simp [g,map_ofNat,sub_eq_zero] at h
    exact h
  have hn : (b:ℚ_[71]) ≠ 0 := by
    rw [PadicInt.coe_ne_zero]
    intro e
    rw [e,map_zero] at hs
    exact h0 hs.symm
  have hf : d4.eval₂ i (b:ℚ_[71])⁻¹ = 0 := by
    rw [d4,eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    simp only [map_mul,map_sub,
      map_add,map_pow,map_ofNat,ha,← ht,inv_pow,mul_inv_cancel₀ (pow_ne_zero 5 hn),sub_self]
  refine ⟨AdjoinRoot.lift _ _ hf,b,fun _ => AdjoinRoot.lift_of hf,?_,hs⟩
  rw [map_inv₀,AdjoinRoot.lift_root,inv_inv]

private theorem integral (u : ℚ_[71]) (k n : ℤ_[71])
    (hk : PadicInt.toZMod k ≠ 0) (he : (k:ℚ_[71])*u^5 = n) :
    ∃ z : ℤ_[71], u = z ∧ PadicInt.toZMod k * PadicInt.toZMod z ^ 5 = PadicInt.toZMod n := by
  have hk' : ‖(k:ℚ_[71])‖ = 1 := by
    rw [PadicInt.norm_coe]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (reduces_zero _).mpr hk))
  have hu : ‖u‖ ≤ 1 := by
    have h : ‖(n:ℚ_[71])‖ ≤ 1 := n.2
    rw [← he,norm_mul,hk',one_mul,norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by decide : 5 ≠ 0)).mp h
  let z : ℤ_[71] := ⟨u,hu⟩
  have h : k*z^5 = n := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_pow]
    exact he
  exact ⟨z,rfl,by rw [← map_pow,← map_mul,h]⟩

private theorem point_value (x : K) :
    value d4 (X - C x) = (1 - (AdjoinRoot.root d4)⁻¹ * AdjoinRoot.of d4 x) *
      ((AdjoinRoot.root d4)⁻¹ ^ 2)^2 := by
  have hr := (transport_shape target).1
  have hi : AdjoinRoot.of d4 (4*uD) = (AdjoinRoot.root d4)⁻¹ ^ 5 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left root_eq
  rw [value,natDegree_X_sub_C,leading,neg_neg,pow_one,map_mul,AdjoinRoot.mk_C,hi,
    map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
  field_simp

private theorem obstruction (i : K →+* ℚ_[71]) (a : ℤ_[71]) (ha : i t = a)
    (hr : PadicInt.toZMod a = 52) (x : K) (u : ℤ_[71]) (hu : i x = u)
    (h5 : PadicInt.toZMod u ^ 5 = 1) : ¬ Same d4 (X - C x) 1 := by
  rintro ⟨w,hw⟩
  have hroot := (transport_shape target).1
  rw [point_value,show value d4 1 = 1 by simp [value],one_mul] at hw
  have hs : IsSquare (1 - (AdjoinRoot.root d4)⁻¹ * AdjoinRoot.of d4 x) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨w / ((AdjoinRoot.root d4)⁻¹ ^ 2),?_⟩
    rw [div_pow,← hw,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hroot)))]
  let r := 2 * (PadicInt.toZMod u)^4
  have h5r : r^5 = 32 := by
    unfold r
    rw [mul_pow,pow_right_comm,h5,one_pow,mul_one]
    decide
  have hru : r * PadicInt.toZMod u = 2 := by
    unfold r
    rw [mul_assoc,← pow_succ,h5,mul_one]
  obtain ⟨j,b,hj,hb,hb'⟩ := liftB i a ha hr r h5r
  have hh := hs.map j
  rw [map_sub,map_one,map_mul,hb,hj,hu] at hh
  have hz : IsSquare ((1-b*u:ℤ_[71]) : ℚ_[71]) := by simpa using hh
  obtain ⟨c,hc⟩ := hz
  have hnorm : ‖c‖ ≤ 1 := by
    have h : ‖((1-b*u:ℤ_[71]) : ℚ_[71])‖ ≤ 1 := (1-b*u:ℤ_[71]).2
    rw [hc,norm_mul] at h
    nlinarith
  have he : IsSquare (1-b*u) := ⟨⟨c,hnorm⟩,Subtype.ext hc⟩
  have hx := he.map PadicInt.toZMod
  rw [map_sub,map_one,map_mul,hb',hru] at hx
  obtain ⟨z,hz⟩ := hx
  exact (by decide : ∀ z : ZMod 71, 1-2 ≠ z*z) z hz

end Fermat75.R71

namespace Fermat75
open R71

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

set_option maxHeartbeats 800000 in
theorem nontrivial71 {x y : ℤ} {X Y : K} (hc : IsCoprime x y) (hs : (71:ℤ) ∣ x+y)
    (h : OnD4 X Y)
    (he : Y * Q t₃ x y = (2*t^2+2*t-3)*((x:K)^2+(y:K)^2)+(-t^2-t+3)*((x:K)*y)) :
    ¬ Same d4 (Polynomial.X - Polynomial.C X) 1 := by
  obtain ⟨i,a,ha,hr⟩ := first_lift
  have hy : (y:ZMod 71) = -x := by
    have hxy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).mpr hs
    rw [Int.cast_add] at hxy
    exact eq_neg_of_add_eq_zero_right hxy
  have hx : (x:ZMod 71) ≠ 0 := by
    obtain ⟨m,n,hm⟩ := hc
    have eq : (m : ZMod 71)*x + n*y = 1 := by
      simpa using congrArg (Int.castRingHom (ZMod 71)) hm
    intro h0
    simp [hy,h0] at eq
  let D : ℤ_[71] := (x:ℤ_[71])^2 + (1-a-a^2)*x*y + (y:ℤ_[71])^2
  let N : ℤ_[71] := (2*a^2+2*a-3)*((x:ℤ_[71])^2+(y:ℤ_[71])^2)+(-a^2-a+3)*((x:ℤ_[71])*y)
  let k : ℤ_[71] := 4*(20*a^2+11*a-45)
  have hd : PadicInt.toZMod D = 59*(x:ZMod 71)^2 := by
    simp only [D,map_add,map_mul,map_sub,map_one,map_pow,map_intCast,hr,hy]
    rw [show (59:ZMod 71) = 1-(1-52-52^2)+1 by decide]
    ring
  have hn : PadicInt.toZMod N = 68*(x:ZMod 71)^2 := by
    simp only [N,map_add,map_mul,map_sub,map_ofNat,map_neg,map_pow,map_intCast,hr,hy]
    rw [show (68:ZMod 71) = (2*52^2+2*52-3)*2-(-52^2-52+3) by decide]
    ring
  have hk : PadicInt.toZMod k = 32 := by
    simp only [k,map_mul,map_sub,map_add,map_pow,map_ofNat,hr]
    decide
  have hu : PadicInt.toZMod (k*D^2) ≠ 0 := by
    rw [map_mul,map_pow,hk,hd]
    exact mul_ne_zero (by decide : (32:ZMod 71) ≠ 0)
      (pow_ne_zero _ (mul_ne_zero (by decide : (59:ZMod 71) ≠ 0) (pow_ne_zero _ hx)))
  have e : (↑(k*D^2):ℚ_[71]) * i X ^ 5 = ↑(D^2-N^2) := by
    have e1 : i Y * (D:ℚ_[71]) = N := by
      unfold Q t₃ at he
      simpa [D,N,map_ofNat,ha] using! congrArg i he
    have e2 : i Y ^ 2 = 1 - (k:ℚ_[71]) * i X ^ 5 := by
      unfold OnD4 at h
      simpa [k,map_ofNat,ha] using! congrArg i h
    rw [PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_pow,PadicInt.coe_pow,← e1,mul_pow,e2]
    ring
  obtain ⟨z,hz,hz'⟩ := integral (i X) _ _ hu e
  apply obstruction i a ha hr X z hz
  apply mul_left_cancel₀ hu
  rw [hz',mul_one,map_sub,map_pow,map_pow,map_mul,map_pow,hk,hd,hn]
  rw [mul_pow,mul_pow,← sub_mul,← mul_assoc]
  rw [show (59:ZMod 71)^2-68^2 = 32*59^2 by decide]

end Fermat75
end
