import Conjectures.Erdos.Oai14Nagell.Cubes.Thue
import Conjectures.Erdos.Oai14Nagell.Analysis

namespace NagellFive
open scoped ComplexConjugate

def Resp (x : ℝ) (z a b : ℂ) : Prop :=
  ‖a‖=1 ∧ ‖b‖=1 ∧ a*b=ratio x (z^2) ∧
  a^5=ratio x z*(ratio x (z^2))^2 ∧
  b^5=ratio x (conj z)*(ratio x (z^2))^3

def residual (j k : ℕ) (z a b : ℂ) : ℂ :=
  z^j*a+z^k*(z^(4*j)*b)-(1+z^k)

private theorem fifth_norm {z : ℂ} (h : z^5=1) : ‖z‖=1 :=
  Complex.norm_eq_one_of_pow_eq_one h (by decide)

private theorem fifth_pow {z : ℂ} (h : z^5=1) (i : ℕ) : (z^i)^5=1 := by
  rw [← pow_mul, Nat.mul_comm i 5, pow_mul, h, one_pow]

private theorem inverse_phase {z : ℂ} (h : z^5=1) (i : ℕ) :
    z^i*z^(4*i)=1 := by
  rw [← pow_add, show i+4*i=5*i by omega, pow_mul,h,one_pow]

private theorem resp_twist {x : ℝ} {z a b lam mu : ℂ}
    (h : Resp x z a b) (hl : lam^5=1) (hm : mu^5=1) (he : lam*mu=1) :
    Resp x z (lam*a) (mu*b) := by
  obtain ⟨ha,hb,hab,haf,hbf⟩ := h
  refine ⟨by rw [norm_mul,fifth_norm hl,ha,one_mul],
    by rw [norm_mul,fifth_norm hm,hb,one_mul],?_,?_,?_⟩
  · calc
      (lam*a)*(mu*b)=(lam*mu)*(a*b) := by ring
      _ = ratio x (z^2) := by rw [he,one_mul,hab]
  · rw [mul_pow,hl,one_mul,haf]
  · rw [mul_pow,hm,one_mul,hbf]

private theorem resp_rotate {x : ℝ} {z a b : ℂ} (hp : z^5=1)
    (h : Resp x z a b) (j : ℕ) :
    Resp x z (z^j*a) (z^(4*j)*b) :=
  resp_twist h (fifth_pow hp j) (fifth_pow hp (4*j)) (inverse_phase hp j)

private theorem ratio_not_one {x : ℝ} {z : ℂ}
    (hx : 1024≤ x) (hp : IsPrimitiveRoot z 5) : ratio x z≠1 := by
  have hn := fifth_norm hp.pow_eq_one
  have hxn : ‖(x:ℂ)‖=x := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤ x)]
  have hd := norm_sub_norm_le (x:ℂ) (conj z)
  rw [hxn,Complex.norm_conj,hn] at hd
  have he : (x:ℂ)-conj z≠0 := norm_pos_iff.mp (by linarith)
  intro h
  have hq : (x:ℂ)-z=(x:ℂ)-conj z := (div_eq_one_iff_eq he).mp h
  have hc : z=conj z := by linear_combination -hq
  have h2 : z^2=1 := by
    calc
      z^2=z*conj z := by rw [← hc];ring
      _ = 1 := by rw [Complex.mul_conj',hn];norm_num
  have hh := hp.dvd_of_pow_eq_one 2 h2
  norm_num at hh

private theorem partner_close {x : ℝ} {z a b : ℂ}
    (hx : 1024≤ x) (hz : ‖z‖=1) (h : Resp x z a b)
    (near : ‖a-1‖≤2/5) : ‖b-1‖≤1/2 := by
  have hu : a*conj a=1 := by rw [Complex.mul_conj',h.1];norm_num
  have he : b-1=conj a*(a*b-1)+(conj a-1) := by
    linear_combination -b*hu
  have hc : ‖conj a-1‖=‖a-1‖ := by
    rw [show conj a-1=conj (a-1) by rw [map_sub,map_one],Complex.norm_conj]
  have ht := norm_add_le (conj a*(a*b-1)) (conj a-1)
  rw [← he,norm_mul,Complex.norm_conj,h.1,one_mul,hc,h.2.2.1] at ht
  have hg := ratio_gap hx (show ‖z^2‖=1 by rw [norm_pow,hz,one_pow])
  have hh : (2:ℝ)/(x-1)≤1/10 := by
    apply (div_le_iff₀ (by linarith : 0< x-1)).2
    linarith
  linarith

private theorem response_errors {x : ℝ} {z a b : ℂ}
    (hx : 1024≤ x) (hz : ‖z‖=1) (h : Resp x z a b)
    (ha : ‖a-1‖≤1/2) (hb : ‖b-1‖≤1/2) :
    ‖(x:ℂ)*(a-1)+lin z/5‖≤1/20 ∧
    ‖(x:ℂ)*(b-1)+mid z/5‖≤1/20 := by
  have h1 := ratio_linear hx hz
  have h2 := ratio_middle hx hz
  rw [← h.2.2.2.1] at h1
  rw [← h.2.2.2.2] at h2
  exact ⟨near_fifth hx h.1 ha h1.2 h1.1,
    near_fifth hx h.2.1 hb h2.2 h2.1⟩

private theorem near_phase {x : ℝ} {z a b : ℂ}
    (hx : 1024≤ x) (hp : IsPrimitiveRoot z 5) (h : Resp x z a b) :
    ∃ i : ℕ, i<5 ∧ ‖a-z^i‖≤2/5 := by
  have hh := (ratio_linear hx (fifth_norm hp.pow_eq_one)).1
  rw [← h.2.2.2.1] at hh
  apply near_any_root hp h.1
  apply hh.trans
  apply (div_le_iff₀ (by linarith : 0< x-1)).2
  linarith

private theorem phase_close {a e : ℂ} (he : e^5=1)
    (hn : ‖a-e‖≤2/5) : ‖e^4*a-1‖≤2/5 := by
  have hh : e^4*a-1=e^4*(a-e) := by linear_combination he
  rw [hh,norm_mul,norm_pow,fifth_norm he,one_pow,one_mul]
  exact hn

private theorem perturb_bound {x : ℝ} {a b η L M : ℂ}
    (hx : 0≤ x) (hη : ‖η‖=1)
    (ha : ‖(x:ℂ)*(a-1)+L/5‖≤1/20)
    (hb : ‖(x:ℂ)*(b-1)+M/5‖≤1/20) :
    x*‖a+η*b-(1+η)‖≤‖L+η*M‖/5+1/10 := by
  have he : (x:ℂ)*(a+η*b-(1+η))+(L+η*M)/5 =
      ((x:ℂ)*(a-1)+L/5)+η*((x:ℂ)*(b-1)+M/5) := by ring
  have ht := norm_add_le ((x:ℂ)*(a-1)+L/5) (η*((x:ℂ)*(b-1)+M/5))
  rw [← he,norm_mul,hη,one_mul] at ht
  have herr : ‖(x:ℂ)*(a+η*b-(1+η))+(L+η*M)/5‖≤1/10 := by linarith
  have htri := norm_sub_le ((x:ℂ)*(a+η*b-(1+η))+(L+η*M)/5) ((L+η*M)/5)
  rw [add_sub_cancel_right,norm_mul,norm_div] at htri
  have hxn : ‖(x:ℂ)‖=x := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have hn5 : ‖(5:ℂ)‖=(5:ℝ) := by norm_num
  rw [hxn,hn5] at htri
  linarith

private theorem residual_nonzero {x : ℝ} {z a b η : ℂ}
    (hx : 1024≤ x) (hp : IsPrimitiveRoot z 5) (h : Resp x z a b)
    (hη : IsPrimitiveRoot η 5) : a+η*b-(1+η)≠0 := by
  have hn := fifth_norm hη.pow_eq_one
  have hne : η≠ -1 := by
    intro hneg
    have hh := hη.pow_eq_one
    rw [hneg] at hh
    norm_num at hh
  intro he
  have heq : a+η*b=1+η := sub_eq_zero.mp he
  have hh := sum_rigidity h.1 hn h.2.1 hne heq
  rw [h.2.2.1] at hh
  exact ratio_not_one hx (hp.pow_of_coprime 2 (by decide)) hh

private theorem product_small {f g X Y : ℝ}
    (hf : 0≤ f) (hg : 0≤ g) (hs : f^2+g^2≤3)
    (hX : 0≤ X) (hY : 0≤ Y) (bX : X≤ f+1/10) (bY : Y≤ g+1/10) :
    X*Y<2 := by
  have hf2 : f≤2 := by nlinarith only [hs,sq_nonneg g,sq_nonneg (f-2)]
  have hg2 : g≤2 := by nlinarith only [hs,sq_nonneg f,sq_nonneg (g-2)]
  have hfg : f*g≤3/2 := by nlinarith only [hs,sq_nonneg (f-g)]
  have hm := mul_le_mul bX bY hY (by linarith : 0≤ f+1/10)
  nlinarith only [hm,hfg,hf2,hg2]

theorem dual_bound {x : ℝ} {ζ a b c d : ℂ}
    (hx : 1024≤ x) (prim : IsPrimitiveRoot ζ 5)
    (one : Resp x ζ a b) (two : Resp x (ζ^2) c d) :
    ∃ j k : ℕ, residual j k ζ a b≠0 ∧
      (x*‖residual j k ζ a b‖)*(x*‖residual j k (ζ^2) c d‖)<2 := by
  have hp2 : IsPrimitiveRoot (ζ^2) 5 := prim.pow_of_coprime 2 (by decide)
  have hζ := fifth_norm prim.pow_eq_one
  have hζ2 := fifth_norm hp2.pow_eq_one
  have hx0 : 0≤ x := by linarith
  obtain ⟨r,hr,hnear⟩ := near_phase hx prim one
  let j : ℕ := 4*r
  let A : ℂ := ζ^j*a
  let B : ℂ := ζ^(4*j)*b
  let C : ℂ := (ζ^2)^j*c
  let D : ℂ := (ζ^2)^(4*j)*d
  have hAB : Resp x ζ A B := resp_rotate prim.pow_eq_one one j
  have hCD : Resp x (ζ^2) C D := resp_rotate hp2.pow_eq_one two j
  have hA : ‖A-1‖≤2/5 := by
    have hh := phase_close (fifth_pow prim.pow_eq_one r) hnear
    simpa only [A,j,← pow_mul,Nat.mul_comm r 4] using hh
  have hB := partner_close hx hζ hAB hA
  have hab := response_errors hx hζ hAB (by linarith : ‖A-1‖≤1/2) hB
  obtain ⟨i,hi,hci⟩ := near_phase hx hp2 hCD
  by_cases hi0 : i=0
  · have hC : ‖C-1‖≤2/5 := by simpa only [hi0,pow_zero] using hci
    have hD := partner_close hx hζ2 hCD hC
    have hcd := response_errors hx hζ2 hCD (by linarith : ‖C-1‖≤1/2) hD
    have b1 := perturb_bound hx0 hζ hab.1 hab.2
    have b2 := perturb_bound hx0 hζ2 hcd.1 hcd.2
    have hnon := residual_nonzero hx prim hAB prim
    have hprod := product_small
      (show 0≤‖lin ζ+ζ*mid ζ‖/5 by positivity)
      (show 0≤‖lin (ζ^2)+(ζ^2)*mid (ζ^2)‖/5 by positivity)
      (norm_table prim prim)
      (show 0≤ x*‖A+ζ*B-(1+ζ)‖ by positivity)
      (show 0≤ x*‖C+(ζ^2)*D-(1+ζ^2)‖ by positivity)
      b1 b2
    refine ⟨j,1,?_,?_⟩
    · simpa only [residual,pow_one,A,B] using hnon
    · simpa only [residual,pow_one,A,B,C,D] using hprod
  · have hipos : 1 ≤ i := by omega
    have hcop : Nat.Coprime i 5 := by
      interval_cases i <;> decide
    have hη : IsPrimitiveRoot (ζ^i) 5 := prim.pow_of_coprime i hcop
    have hηn := fifth_norm hη.pow_eq_one
    have he : ((ζ^2)^i)^5=1 := fifth_pow hp2.pow_eq_one i
    have hen := fifth_norm he
    let U : ℂ := ((ζ^2)^i)^4*C
    let V : ℂ := (ζ^2)^i*D
    have huv : Resp x (ζ^2) U V := by
      apply resp_twist hCD (fifth_pow he 4) he
      calc
        ((ζ^2)^i)^4*(ζ^2)^i=((ζ^2)^i)^5 := by ring
        _ = 1 := he
    have hU : ‖U-1‖≤2/5 := phase_close he hci
    have hV := partner_close hx hζ2 huv hU
    have huv_err := response_errors hx hζ2 huv (by linarith : ‖U-1‖≤1/2) hV
    have b1 := perturb_bound hx0 hηn hab.1 hab.2
    have b2 := perturb_bound hx0 hen huv_err.2 huv_err.1
    have hcoef : ‖mid (ζ^2)+(ζ^2)^i*lin (ζ^2)‖ =
        ‖lin (ζ^2)+(ζ^i)^2*mid (ζ^2)‖ := by
      have hpow : (ζ^2)^i=(ζ^i)^2 := by
        rw [← pow_mul,← pow_mul]
        congr 1
        omega
      calc
        ‖mid (ζ^2)+(ζ^2)^i*lin (ζ^2)‖ =
            ‖(ζ^2)^i*lin (ζ^2)+mid (ζ^2)‖ := by rw [add_comm]
        _ = ‖lin (ζ^2)+(ζ^2)^i*mid (ζ^2)‖ := swap_norm hen
        _ = ‖lin (ζ^2)+(ζ^i)^2*mid (ζ^2)‖ := by rw [hpow]
    rw [hcoef] at b2
    have hreturn : V+(ζ^2)^i*U-(1+(ζ^2)^i)=C+(ζ^2)^i*D-(1+(ζ^2)^i) := by
      dsimp [U,V]
      linear_combination C*he
    rw [hreturn] at b2
    have hnon := residual_nonzero hx prim hAB hη
    have hprod := product_small
      (show 0≤‖lin ζ+ζ^i*mid ζ‖/5 by positivity)
      (show 0≤‖lin (ζ^2)+(ζ^i)^2*mid (ζ^2)‖/5 by positivity)
      (norm_table prim hη)
      (show 0≤ x*‖A+ζ^i*B-(1+ζ^i)‖ by positivity)
      (show 0≤ x*‖C+(ζ^2)^i*D-(1+(ζ^2)^i)‖ by positivity)
      b1 b2
    refine ⟨j,i,?_,?_⟩
    · simpa only [residual,A,B] using hnon
    · simpa only [residual,A,B,C,D] using hprod

end NagellFive
