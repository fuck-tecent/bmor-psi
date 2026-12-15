import Conjectures.Goldbach.Anon16Fermat5p13.A083

/- Adapted from Anon16Fermat5p11.Part087 by bangbangcow. -/
noncomputable section
namespace F513Half.CPole
open Polynomial LocalTwo GoodTwo
open COverlap (unitLC)
variable {x y : ℚ}

theorem unit_or_den (x : ℚ) :
    (∃ a : B, up a=x) ∨ ∃ n : ℕ, 0<n ∧ ∃ a : B, down a ≠ 0 ∧ x*2^n=up a := by
  classical
  let n := Nat.find (clearQ x)
  obtain ⟨a,ha⟩ := Nat.find_spec (clearQ x)
  change x*2^n=up a at ha
  by_cases hz : n=0
  · left;exact ⟨a,by simpa [hz] using ha.symm⟩
  right
  refine ⟨n,Nat.pos_of_ne_zero hz,a,?_,ha⟩
  intro h
  obtain ⟨b,hb⟩ := downKer.mp h
  have he : x*2^(n-1)=up b := by
    rw [hb,map_mul,map_ofNat] at ha
    apply mul_right_cancel₀ (by norm_num : (2:ℚ) ≠ 0)
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),ha,mul_comm]
  exact (Nat.find_min (clearQ x) (show n-1 < n by omega)) ⟨b,he⟩

theorem inv_parameter (h : ¬∃ a : B, up a=x) : ∃ t : B, down t=0 ∧ x*up t=1 := by
  obtain ⟨n,hn,a,ha,he⟩ := (unit_or_den x).resolve_left h
  obtain ⟨b,hb⟩ := (unitLC ha).exists_right_inv
  refine ⟨2^n*b,?_,?_⟩
  · rw [map_mul,map_pow,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',zero_mul]
  · rw [map_mul,map_pow,map_ofNat,←mul_assoc,he,←map_mul,hb,map_one]

theorem integral_root {t : B} {z : ℚ}
    (he : z^2+15625*(up t)^7*z=up t+5^12*(up t)^14) :
    ∃ l : B, up l=z ∧ l^2+15625*t^7*l=t+5^12*t^14 := by
  rcases unit_or_den z with ⟨l,hl⟩|⟨n,hn,a,ha,heq⟩
  · refine ⟨l,hl,upInj ?_⟩
    simpa only [map_add,map_pow,map_mul,map_ofNat,hl] using he
  · have hu : a^2+15625*t^7*a*2^n=(t+5^12*t^14)*(2^n)^2 := by
      apply upInj
      simp only [map_add,map_mul,map_pow,map_ofNat,←heq]
      linear_combination (2^n)^2*he
    have hd := congrArg down hu
    simp only [map_pow,map_mul,map_add,map_ofNat,show (2:K)=0 by decide,zero_pow hn.ne',
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
    exact False.elim (pow_ne_zero 2 ha hd)

theorem prime_two : Prime (2:B) := by
  have h2 : (2:B) ≠ 0 := by
    intro h
    have he := congrArg up h
    rw [map_ofNat,map_zero] at he
    norm_num at he
  refine ⟨h2,?_,?_⟩
  · intro h
    have hn := (h.map down).ne_zero
    exact hn (by rw [map_ofNat];decide)
  · intro a b h
    rw [←downKer,map_mul,mul_eq_zero] at h
    exact h.imp downKer.mp downKer.mp

theorem max_order {l : B} (h0 : l ≠ 0) (h : down l = 0) :
    ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨e,he,he'⟩ := (FiniteMultiplicity.of_prime_left prime_two h0).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 l,?_,e,mt downKer.mp he',he⟩
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,pow_zero,one_mul] at he
  exact he' (downKer.mp (by rwa [←he]))

theorem pole_parameters (h : ¬∃ a : B, up a=x) (hy : y^2+15625*y=x^13+5^12) :
    ∃ t l w : B, down t=0 ∧ x*up t=1 ∧ y=up l*x^7 ∧
      l^2+15625*t^7*l=t+5^12*t^14 ∧ down l=0 ∧ down w=0 ∧ t=l*w ∧
      ∃ k : ℕ, 0<k ∧ ∃ e : B, down e ≠ 0 ∧ l=2^k*e := by
  obtain ⟨t,ht,hx⟩ := inv_parameter h
  have ht0 : t ≠ 0 := by intro hh;rw [hh,map_zero,mul_zero] at hx;exact zero_ne_one hx
  have he : (y*(up t)^7)^2 + 15625*(up t)^7*(y*(up t)^7)=up t+5^12*(up t)^14 := by
    have h0 : x^13*(up t)^14=up t := by rw [pow_succ (up t) 13,←mul_assoc,←mul_pow,hx,one_pow,one_mul]
    linear_combination (up t)^14*hy+h0
  obtain ⟨l,hl,heq⟩ := integral_root he
  have hd := congrArg down heq
  simp only [map_add,map_mul,map_pow,ht,zero_pow (by decide : 7 ≠ 0),zero_pow (by decide : 14 ≠ 0),
    mul_zero,zero_mul,add_zero] at hd
  have hl0 : down l=0 := by by_contra hh; exact pow_ne_zero 2 hh hd
  obtain ⟨c,hc⟩ := (unitLC (b:=1+5^12*t^13) (by rw [map_add,map_one,map_mul,map_pow,
    map_pow,ht,zero_pow (by decide),mul_zero,add_zero];exact one_ne_zero)).exists_right_inv
  let w := (l+15625*t^7)*c
  have hw : down w=0 := by
    rw [show w=(l+15625*t^7)*c by rfl,map_mul,map_add,map_mul,map_pow,ht,hl0,
      zero_pow (by decide),mul_zero,add_zero,zero_mul]
  have htw : t=l*w := by
    unfold w
    linear_combination -c*heq-t*hc
  have hn : l ≠ 0 := by intro h0;apply ht0;rw [htw,h0,zero_mul]
  refine ⟨t,l,w,ht,hx,?_,heq,hl0,hw,htw,max_order hn hl0⟩
  rw [hl,mul_assoc,←mul_pow,mul_comm (up t),hx,one_pow,mul_one]

end F513Half.CPole
