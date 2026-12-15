import Conjectures.Goldbach.Anon16Fermat7p11.Part10LocalD4
import Conjectures.Goldbach.Anon16Fermat7p11.Part5Selmer
import Conjectures.Goldbach.Anon16Fermat7p11.Part8D0Proofs

/- At the point at infinity the two pole orders are 10 and 11.
After scaling, the imaginary part of a power divided by its exponent
has a nonzero leading term even when seven divides the exponent. -/
noncomputable section
namespace F711.Infinity
open Polynomial LocalC
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def Hx (p : R[X]) : Ext p := ⟨X^5,1⟩

theorem real_red {p : R[X]} (hp : p.map red = 0) (n : ℕ) :
    ((Hx p ^ n).re).map red = (X^5)^n := by
  induction n with
  | zero => simp [QuadraticAlgebra.re_one]
  | succ n ih =>
    rw [pow_succ,QuadraticAlgebra.re_mul,Polynomial.map_add,Polynomial.map_mul,ih]
    simp [Hx,hp,pow_succ]

theorem im_red {p : R[X]} (hp : p.map red = 0) (n : ℕ) :
    ((Hx p ^ (n+1)).im).map red = C (n+1 : ZMod 7)*(X^5)^n := by
  induction n with
  | zero => simp [Hx]
  | succ n ih =>
    rw [pow_succ,QuadraticAlgebra.im_mul]
    simp only [zero_mul,add_zero,Polynomial.map_add,Polynomial.map_mul,ih,real_red hp]
    simp only [Hx,Polynomial.map_one,mul_one,Nat.cast_succ,map_add,map_one]
    rw [Polynomial.map_pow,map_X,pow_succ]
    ring

set_option maxHeartbeats 800000 in
theorem seventh {p : R[X]} (z : Ext p) :
    (z^7).im = z.im*(7*z.re^6 + 35*p*z.im^2*z.re^4 +
      21*p^2*z.im^4*z.re^2+p^3*z.im^6) := by
  simp only [pow_succ,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,pow_zero,
    zero_mul,add_zero,one_mul]
  ring

theorem scaled_im {p q : R[X]} (he : p = 7*q) (n : ℕ) (hn : 0 < n) :
    ∃ b : R[X], (Hx p ^ n).im = C (n:R)*b ∧ b.map red = (X^5)^(n-1) := by
  have hp : p.map red = 0 := by
    rw [he,Polynomial.map_mul,Polynomial.map_ofNat,← map_ofNat (C : ZMod 7 →+* (ZMod 7)[X]) 7,
      show (7:ZMod 7) = 0 by decide,map_zero,zero_mul]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 7 ∣ n
    · obtain ⟨m,rfl⟩ := h
      obtain ⟨b,hb,hr⟩ := ih m (by omega) (by omega)
      let z := Hx p ^ m
      let u := z.re^6 + 5*p*z.im^2*z.re^4 + 3*p^2*z.im^4*z.re^2 + p^2*q*z.im^6
      refine ⟨b*u,?_,?_⟩
      · rw [Nat.mul_comm,pow_mul,seventh,hb,Nat.cast_mul,Nat.cast_ofNat,map_mul,map_ofNat]
        have eq : p^3 = 7*(p^2*q) := by rw [he]; ring
        rw [eq]
        dsimp only [u,z]
        rw [hb]
        ring
      · have hu : u.map red = ((X^5)^m)^6 := by
          simp only [u,z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
            real_red hp,hp]
          simp
        rw [Polynomial.map_mul,hu,hr,← pow_mul (X^5) m 6,← pow_add,show m-1+m*6=7*m-1 by omega]
    · have h0 : red (n:R) ≠ 0 := by
        rw [map_natCast]
        exact mt (ZMod.natCast_eq_zero_iff _ _).mp h
      obtain ⟨c,hc⟩ := (J4.unit h0).exists_right_inv
      refine ⟨C c*(Hx p ^ n).im,by rw [← mul_assoc,← map_mul,hc,map_one,one_mul],?_⟩
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h1 := congrArg red hc
      rw [map_mul,map_natCast,Nat.cast_succ,map_one,mul_comm] at h1
      rw [Polynomial.map_mul,map_C,im_red hp,← mul_assoc,← map_mul,h1,map_one,one_mul,
        Nat.succ_sub_one]


theorem drop_degree {d e : R[X]} (hd : d.map red = 1)
    (h : d.map inc ∣ e.map inc) (he : e.map red ≠ 0) :
    (e.map red).natDegree + (d.map inc).natDegree ≤ (e.map inc).natDegree := by
  obtain ⟨g,hg⟩ := J4.gauss (hd ▸ one_ne_zero : d.map red ≠ 0) h
  rw [hg,Polynomial.map_mul,hd,one_mul] at he
  have hn : g ≠ 0 := by rintro rfl; exact he (Polynomial.map_zero _)
  have hm : d ≠ 0 := by rintro rfl; exact zero_ne_one ((Polynomial.map_zero _).symm.trans hd)
  rw [hg,Polynomial.map_mul,hd,one_mul,natDegree_map_eq_of_injective inc_inj,
    natDegree_map_eq_of_injective inc_inj,natDegree_mul hm hn,add_comm]
  exact Nat.add_le_add_left natDegree_map_le _

theorem exclude {a b d p u w : R[X]} {n : ℕ} (hn : 0 < n)
    (hd : d.map red = 1) (hdn : (d.map inc).natDegree = n)
    (hp : p.map red = 0)
    (hu : u.map red = (X^5)^n) (hw : w.map red = (X^5)^(n-1))
    (hs : a.map red ≠ 0 ∨ b.map red ≠ 0)
    (h₁ : d.map inc ∣ (a^2-p*b^2).map inc)
    (h₂ : ((a^2-p*b^2).map inc).natDegree ≤ n)
    (h₃ : d.map inc ∣ (a*w+b*u).map inc)
    (h₄ : (a*w+b*u).map inc ≠ 0 → 11+2*((a*w+b*u).map inc).natDegree ≤ 12*n) : False := by
  have ha : (a.map red).natDegree = 0 := by
    by_cases h : a.map red = 0
    · simp [h]
    have hh : (a^2-p*b^2).map red = (a.map red)^2 := by simp [hp]
    have hl := drop_degree hd h₁ (by rw [hh]; exact pow_ne_zero _ h)
    rw [hh,natDegree_pow,hdn] at hl
    omega
  have eq : (a*w+b*u).map red = (a.map red + b.map red*X^5)*(X^5)^(n-1) := by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hu,hw,add_mul,
      mul_assoc,← pow_succ',Nat.sub_add_cancel hn]
  have hne : a.map red + b.map red*X^5 ≠ 0 := by
    intro h
    have e := eq_neg_of_add_eq_zero_left h
    by_cases hb : b.map red = 0
    · exact hs.elim (fun h' => h' (by simpa [hb] using e)) (fun h' => h' hb)
    rw [e,natDegree_neg,natDegree_mul hb (pow_ne_zero 5 X_ne_zero),natDegree_X_pow] at ha
    omega
  have hx : (X^5 : (ZMod 7)[X])^(n-1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ X_ne_zero)
  have hz : (a*w+b*u).map red ≠ 0 := by rw [eq]; exact mul_ne_zero hne hx
  have hl := drop_degree hd h₃ hz
  have hb := h₄ (fun h => hz (by rw [Polynomial.map_injective inc inc_inj
    (h.trans (Polynomial.map_zero _).symm),Polynomial.map_zero]))
  rw [hdn,eq,natDegree_mul hne hx,natDegree_pow,natDegree_X_pow] at hl
  omega

end F711.Infinity
end
