import Mathlib
import Conjectures.Goldbach.FctQuartic.Part14OddPoints
import Conjectures.Goldbach.FctCube8.P03
import Conjectures.Goldbach.FctCube9.QuadSplit
import Conjectures.Goldbach.FctCube9.AP3Strict
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

-- Signed primitive signature (n,n,2), coefficient 2.
structure TwiceSquare (a b y : ℤ) (n : ℕ) : Prop where
  order : |b| < a
  nonzero : b ≠ 0
  large : 1 < y
  ab : IsCoprime a b
  oddA : Odd a
  ay : IsCoprime a (2*y)
  by2 : IsCoprime b (2*y)
  eqn : a^n + b^n = 2*y^2

namespace OddDescent

-- Coprime factorization for both sixth-power descents.

private theorem sqFactor {A B Z : ℤ} (hp : 0 < A) (hc : IsCoprime A B)
    (he : A*B = Z^2) : ∃ r : ℤ, 0 < r ∧ A = r^2 := by
  obtain ⟨r,h⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  rcases Int.associated_iff.mp h.symm with h|h
  · exact ⟨|r|, abs_pos.mpr (by intro h0; rw [h0] at h; norm_num at h; omega),
      by rw [sq_abs,h]⟩
  · nlinarith [sq_nonneg r]

private theorem splitSq {A B Z : ℤ} (ha : 0 < A) (hb : 0 < B) (hz : 0 < Z)
    (hc : IsCoprime A B) (he : A*B = Z^2) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ IsCoprime r s ∧ A = r^2 ∧ B = s^2 ∧ Z = r*s := by
  obtain ⟨r,hr,rfl⟩ := sqFactor ha hc he
  obtain ⟨s,hs,rfl⟩ := sqFactor hb hc.symm ((mul_comm _ _).trans he)
  rw [IsCoprime.pow_left_iff (by decide : 0 < 2), IsCoprime.pow_right_iff (by decide : 0 < 2)] at hc
  rw [← mul_pow] at he
  exact ⟨r,s,hr,hs,hc,rfl,rfl,by nlinarith [mul_pos hr hs]⟩

private theorem splitPrime {A B Z p : ℤ} (ha : 0 < A) (hb : 0 < B) (hz : 0 < Z)
    (hc : IsCoprime A B) (hp : Prime p) (hp0 : 0 < p) (he : A*B = p*Z^2) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ IsCoprime r s ∧ Z = r*s ∧
      ((A = r^2 ∧ B = p*s^2) ∨ (B = r^2 ∧ A = p*s^2)) := by
  have aux {C D : ℤ} (hc : IsCoprime C D) (hc0 : 0 < C) (hd0 : 0 < D)
      (e : C*D = p*Z^2) (hd : p ∣ D) :
      ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ IsCoprime r s ∧ Z = r*s ∧ C = r^2 ∧ D = p*s^2 := by
    obtain ⟨w,rfl⟩ := hd
    obtain ⟨r,s,hr,hs,hrs,er,es,ez⟩ := splitSq hc0 (pos_of_mul_pos_right hd0 hp0.le)
      hz hc.of_mul_right_right (mul_left_cancel₀ hp0.ne' (by linear_combination e))
    exact ⟨r,s,hr,hs,hrs,ez,er,by rw [es]⟩
  rcases hp.dvd_or_dvd (show p ∣ A*B from ⟨_,he⟩) with h|h
  · obtain ⟨r,s,hr,hs,hrs,ez,e⟩ := aux hc.symm hb ha ((mul_comm _ _).trans he) h
    exact ⟨r,s,hr,hs,hrs,ez,.inr e⟩
  · obtain ⟨r,s,hr,hs,hrs,ez,e⟩ := aux hc ha hb he h
    exact ⟨r,s,hr,hs,hrs,ez,.inl e⟩

private theorem noCommon {a b p : ℤ} (hc : IsCoprime a b) (hp : Prime p)
    (ha : p ∣ a) (hb : p ∣ b) : False :=
  hp.not_isUnit ((hc.of_isCoprime_of_dvd_left ha).isUnit_of_dvd hb)

private theorem sqMod {a : ℤ} : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  have h : ∀ x : ZMod 8, x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by decide
  have hh := h a
  simp only [← Int.cast_pow] at hh
  have aux (x y : ℤ) (e : (x : ZMod 8) = y) : x % 8 = y % 8 :=
    (ZMod.intCast_eq_intCast_iff x y 8).mp e
  rcases hh with h|h|h
  · left; exact aux _ 0 (by simpa using h)
  · right; left; exact aux _ 1 (by simpa using h)
  · right; right; exact aux _ 4 (by simpa using h)

private theorem sq3 (a : ℤ) : a^2 % 3 = 0 ∨ a^2 % 3 = 1 := by
  simp only [sq, Int.mul_emod a a 3]
  have := Int.emod_nonneg a (by decide : (3:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 3)
  interval_cases a % 3 <;> decide

private theorem halves {c t z : ℤ} (hc : 0 < c) (hz : 0 < z)
    (ho : (c-t) % 2 = 0) (he : c^2 - t^2 = 4*z) :
    ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ A+B = c ∧ A-B = t ∧ A*B = z := by
  refine ⟨(c+t)/2,(c-t)/2,?_,?_,by omega,by omega,?_⟩
  · have : 0 < c+t := by nlinarith
    omega
  · have : 0 < c-t := by nlinarith
    omega
  · have h₁ : c+t = 2*((c+t)/2) := by omega
    have h₂ : c-t = 2*((c-t)/2) := by omega
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    calc
      _ = (2*((c+t)/2)) * (2*((c-t)/2)) := by ring
      _ = _ := by rw [← h₁,← h₂]; linear_combination he

private theorem copThree {a b : ℤ} (hc : IsCoprime a b) :
    IsCoprime 3 (a^2+b^2) := by
  rw [Int.prime_three.coprime_iff_not_dvd]
  intro h
  have ha := sq3 a
  have hb := sq3 b
  exact noCommon hc.pow Int.prime_three (by omega : (3:ℤ) ∣ a^2) (by omega : (3:ℤ) ∣ b^2)

private theorem copThreeSub {a b : ℤ} (hc : IsCoprime a b) :
    IsCoprime 3 (a^2-2*b^2) := by
  convert (copThree hc).add_mul_right_right (-b^2) using 1
  ring

private theorem copDiff {A B : ℤ} (hc : IsCoprime (A-B) (A*B)) :
    IsCoprime A B := by
  convert hc.of_mul_right_right.add_mul_right_left 1 using 1
  ring

private theorem copSum {A B : ℤ} (hc : IsCoprime (A+B) (A*B)) :
    IsCoprime A B := by
  convert hc.of_mul_right_right.add_mul_right_left (-1) using 1
  ring

private theorem evenSq {x : ℤ} : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide

-- For odd a and b split the two halves of c ± ab.
private theorem oddChild {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : a ≠ b) (hab : IsCoprime a b) (ho : a % 2 = 1) (ho' : b % 2 = 1)
    (he : c^2 = a^4-a^2*b^2+b^4) :
    ∃ r s w : ℤ, 0 < r ∧ 0 < s ∧ 0 < w ∧ r ≠ s ∧ IsCoprime r s ∧
      w^2 = r^4-r^2*s^2+s^4 ∧ r^2+s^2 < a^2+b^2 := by
  have hdiff : a^2-b^2 ≠ 0 := by intro h; apply hne; nlinarith
  have h2 : 2 ∣ a^2-b^2 := by
    have := evenSq (x:=a)
    have := evenSq (x:=b)
    omega
  obtain ⟨d,hd⟩ := h2
  have hd0 : d ≠ 0 := by omega
  have h : c^2-(a*b)^2 = 4*d^2 := by
    linear_combination he + (a^2-b^2+2*d)*hd
  have ho'' : (c-a*b) % 2 = 0 := by
    have := evenSq (x:=c)
    have := evenSq (x:=a*b)
    omega
  obtain ⟨A,B,hA,hB,hc',ht,hp⟩ := halves hc (sq_pos_of_ne_zero hd0) ho'' h
  have hcAB : IsCoprime A B := by
    apply copDiff
    rw [ht,hp]
    have cp : IsCoprime (a*b) (a^2-b^2) := by
      apply IsCoprime.mul_left
      · convert (hab.pow_right (n:=2)).neg_right.add_mul_right_right a using 1; ring
      · convert (hab.symm.pow_right (n:=2)).add_mul_right_right (-b) using 1; ring
    rw [hd] at cp
    exact cp.of_mul_right_right.pow_right
  obtain ⟨r,s,hr,hs,hrs,er,es,_⟩ := splitSq hA hB (abs_pos.mpr hd0) hcAB
    (by rw [sq_abs,hp])
  subst A B
  have hw : 2 ∣ a^2+b^2 := by omega
  obtain ⟨w,hw⟩ := hw
  refine ⟨r,s,w,hr,hs,by nlinarith,?_,hrs,?_,?_⟩
  · intro e
    rw [e,sub_self] at ht
    exact (mul_pos ha hb).ne ht
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination -(a^2+b^2+2*w)*hw - (r^2+s^2+c)*hc' - 3*(r^2-s^2+a*b)*ht - he
  · nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hb.ne')]

-- For mixed parity a second split gives a smaller value of a² + b².
private theorem mixedFinish {a d u v : ℤ} (ha : 0 < a) (hd : 0 < d)
    (ho : a % 2 = 1) (hu : 0 < u) (hv : 0 < v) (huv : IsCoprime u v)
    (ed : d = u*v) (he : a^2 = u^4+2*u^2*v^2-3*v^4) :
    ∃ r s w : ℤ, 0 < r ∧ 0 < s ∧ 0 < w ∧ r ≠ s ∧ IsCoprime r s ∧
      w^2 = r^4-r^2*s^2+s^4 ∧ r^2+s^2 < a^2+(2*d)^2 := by
  have h : (u^2-v^2)*(u^2+3*v^2) = a^2 := by linear_combination -he
  have hp : 0 < u^2+3*v^2 := by positivity
  have hp' := pos_of_mul_pos_left (h.symm ▸ (sq_pos_of_ne_zero ha.ne') :
    0 < (u^2-v^2)*(u^2+3*v^2)) hp.le
  have hc : IsCoprime (u^2-v^2) (u^2+3*v^2) := by
    have h2 : IsCoprime (u^2-v^2) 2 := by
      have cp := (Int.isCoprime_two_left.mpr (Int.odd_iff.mpr ho)).symm.pow_left (m:=2)
      rw [← h] at cp
      exact cp.of_mul_left_left
    have cp : IsCoprime (u^2-v^2) v := by
      convert (huv.pow_left (m:=2)).add_mul_right_left (-v) using 1; ring
    convert ((h2.pow_right (n:=2)).mul_right (cp.pow_right (n:=2))).add_mul_right_right 1 using 1
    ring
  obtain ⟨m,k,hm,hk,hmk,em,ek,_⟩ := splitSq hp' hp ha hc h
  have e : k^2-m^2 = 4*v^2 := by omega
  have heven : (k-m) % 2 = 0 := by
    have := evenSq (x:=k)
    have := evenSq (x:=m)
    omega
  obtain ⟨A,B,hA,hB,es,et,ep⟩ := halves hk (sq_pos_of_ne_zero hv.ne') heven e
  have cp : IsCoprime A B := by
    rw [← es,← et] at hmk
    have hcp := hmk.symm.add_mul_right_right 1
    rw [show A-B+1*(A+B) = 2*A by ring] at hcp
    convert hcp.of_mul_right_right.symm.add_mul_right_right (-1) using 1
    ring
  obtain ⟨r,s,hr,hs,hrs,er,es',ev⟩ := splitSq hA hB hv cp ep
  subst A B
  refine ⟨r,s,u,hr,hs,hu,?_,hrs,?_,?_⟩
  · intro h
    rw [h,sub_self] at et
    omega
  · rw [ev,← et] at em
    linear_combination em
  · have hdu : u ≤ d := by nlinarith
    have hdv : v ≤ d := by nlinarith
    have : k ≤ 2*d := by nlinarith
    nlinarith

private theorem mixedChild {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : IsCoprime a b) (ho : a % 2 = 1) (ho' : b % 2 = 0)
    (he : c^2 = a^4-a^2*b^2+b^4) :
    ∃ r s w : ℤ, 0 < r ∧ 0 < s ∧ 0 < w ∧ r ≠ s ∧ IsCoprime r s ∧
      w^2 = r^4-r^2*s^2+s^4 ∧ r^2+s^2 < a^2+b^2 := by
  obtain ⟨d,rfl⟩ := Int.dvd_of_emod_eq_zero ho'
  have hd : 0 < d := by omega
  have e : c^2 - (a^2-2*d^2)^2 = 4*(3*(d^2)^2) := by linear_combination he
  have ho'' : (c-(a^2-2*d^2)) % 2 = 0 := by
    have := evenSq (x:=c)
    have := evenSq (x:=a^2-2*d^2)
    omega
  obtain ⟨A,B,hA,hB,es,et,ep⟩ := halves hc (by positivity) ho'' e
  have cp : IsCoprime A B := by
    apply copDiff
    rw [et,ep]
    apply (copThreeSub hab.of_mul_right_right).symm.mul_right
    have h : IsCoprime (a^2-2*d^2) d := by
      convert (hab.of_mul_right_right.pow_left (m:=2)).add_mul_right_left (-2*d) using 1
      ring
    exact h.pow_right.pow_right
  obtain ⟨x,y,hx,hy,hxy,ed,ex⟩ :=
    splitPrime hA hB (sq_pos_of_ne_zero hd.ne') cp Int.prime_three (by decide) ep
  obtain ⟨u,v,hu,hv,huv,eu,ev,ed'⟩ := splitSq hx hy hd hxy ed.symm
  subst x y
  rcases ex with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply mixedFinish ha hd ho hu hv huv ed'
    rw [ed'] at et
    linear_combination -et
  · have e : a^2 = 3*v^4+2*u^2*v^2-u^4 := by
      rw [ed'] at et
      linear_combination -et
    have f : ∀ a u v : ZMod 4, a^2 = 3*v^4+2*u^2*v^2-u^4 → a^2 ≠ 1 := by decide
    have h1 := sqMod (a:=a)
    have h2 := evenSq (x:=a)
    exfalso
    apply (f a u v (by simpa using congrArg (fun t : ℤ => (t : ZMod 4)) e))
    rw [← Int.cast_pow, ← Int.cast_one (R:=ZMod 4), ZMod.intCast_eq_intCast_iff]
    change a^2 % 4 = 1 % 4
    omega

private theorem quarticImpossible (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : a ≠ b) (hab : IsCoprime a b) (he : c^2 = a^4-a^2*b^2+b^4) : False := by
  have child : ∃ r s w : ℤ, 0 < r ∧ 0 < s ∧ 0 < w ∧ r ≠ s ∧ IsCoprime r s ∧
      w^2 = r^4-r^2*s^2+s^4 ∧ r^2+s^2 < a^2+b^2 := by
    rcases Int.emod_two_eq_zero_or_one a with h|h <;>
      rcases Int.emod_two_eq_zero_or_one b with k|k
    · exact (noCommon hab Int.prime_two (by omega) (by omega)).elim
    · rw [add_comm]
      exact mixedChild hb ha hc hab.symm k h (by linear_combination he)
    · exact mixedChild ha hb hc hab h k he
    · exact oddChild ha hb hc hne hab h k he
  obtain ⟨r,s,w,hr,hs,hw,hne',hrs,ew,hl⟩ := child
  exact quarticImpossible r s w hr hs hw hne' hrs ew
termination_by (a^2+b^2).toNat
decreasing_by
  have : 0 ≤ r^2+s^2 := by positivity
  omega

private theorem sixth {a b y : ℤ} (h : TwiceSquare a b y 6) : False := by
  have hab := h.ab
  have cp : IsCoprime (a^4-a^2*b^2+b^4) (a^2+b^2) := by
    have cp : IsCoprime (a^2+b^2) b := by
      convert (hab.pow_left (m:=2)).add_mul_right_left b using 1; ring
    convert ((copThree hab).symm.mul_right (cp.pow_right (n:=4))).add_mul_right_right
      (a^2-2*b^2) |>.symm using 1
    ring
  have cp2 : IsCoprime (a^4-a^2*b^2+b^4) 2 := by
    have ho := Int.odd_iff.mp h.oddA
    have hm : a^4-a^2*b^2+b^4 = (a^2-b^2)^2+(a*b)^2 := by ring
    rw [hm, isCoprime_comm, Int.isCoprime_two_left, Int.odd_iff, Int.add_emod, evenSq, evenSq,
      Int.sub_emod, evenSq, evenSq, Int.mul_emod,ho]
    rcases Int.emod_two_eq_zero_or_one b with hb|hb <;> rw [hb] <;> decide
  have he : (a^4-a^2*b^2+b^4)*(a^2+b^2) = 2*y^2 := by linear_combination h.eqn
  obtain ⟨z,hz⟩ := cp2.symm.dvd_of_dvd_mul_left (show (2:ℤ) ∣
    (a^4-a^2*b^2+b^4)*(a^2+b^2) from ⟨_,he⟩)
  rw [hz] at he cp
  have ha := h.order
  have hb := abs_pos.mpr h.nonzero
  have ha' : 0 < a := by omega
  have hp : 0 < a^4-a^2*b^2+b^4 := by
    nlinarith [sq_nonneg (a^2-b^2),sq_pos_of_ne_zero (mul_ne_zero ha'.ne' h.nonzero)]
  obtain ⟨c,hc,ec⟩ := sqFactor hp cp.of_mul_right_right (Z:=y)
    (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (by linear_combination he))
  apply quarticImpossible a |b| c ha' hb hc ha.ne.symm
  · rcases le_total 0 b with hl|hl
    · rwa [abs_of_nonneg hl]
    · rw [abs_of_nonpos hl]; exact hab.neg_right
  · rw [sq_abs, show |b|^4 = b^4 by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,← pow_mul]]
    exact ec.symm

-- The translated Mordell curve has equation Y² = x(x² + 6x + 12).
-- Its square class leads to c² = a⁴ + 6a²b² + 12b⁴.
private theorem sqCast (x : ℤ) : (x : ZMod 8)^2 = 0 ∨ (x : ZMod 8)^2 = 1 ∨ (x : ZMod 8)^2 = 4 := by
  exact (show ∀ z : ZMod 8, z^2 = 0 ∨ z^2 = 1 ∨ z^2 = 4 by decide) x

private theorem oddCast {x : ℤ} (h : x % 2 = 1) : (x : ZMod 8)^2 = 1 := by
  have := sqMod (a:=x)
  have := evenSq (x:=x)
  rw [← Int.cast_pow, ← Int.cast_one (R:=ZMod 8), ZMod.intCast_eq_intCast_iff]
  change x^2 % 8 = 1 % 8
  omega

private theorem primitiveParity {x y : ℤ} (h : IsCoprime x y) : x % 2 = 1 ∨ y % 2 = 1 := by
  by_contra! hn
  exact noCommon h Int.prime_two (by omega) (by omega)

private theorem parityQuartic {a b c : ℤ} (hab : IsCoprime a b)
    (he : c^2 = a^4+6*a^2*b^2+12*b^4) : a % 2 = 1 ∧ b % 2 = 0 := by
  rcases primitiveParity hab with ha|hb
  · refine ⟨ha,?_⟩
    by_contra hn
    have e := congrArg (fun t : ℤ => (t : ZMod 8)) he
    push_cast at e
    rw [show ∀ x : ZMod 8, x^4 = (x^2)^2 from fun x => pow_mul x 2 2, show (b:ZMod 8)^4 = ((b:ZMod 8)^2)^2 from pow_mul _ 2 2,
      oddCast ha,oddCast (show b % 2 = 1 by omega)] at e
    rcases sqCast c with h|h|h <;> rw [h] at e <;> revert e <;> decide
  · exfalso
    have ha : 2 ∣ a := by
      by_contra hn
      have e := congrArg (fun t : ℤ => (t : ZMod 8)) he
      push_cast at e
      rw [show ∀ x : ZMod 8, x^4 = (x^2)^2 from fun x => pow_mul x 2 2, show (b:ZMod 8)^4 = ((b:ZMod 8)^2)^2 from pow_mul _ 2 2,
        oddCast (show a % 2 = 1 by omega),oddCast hb] at e
      rcases sqCast c with h|h|h <;> rw [h] at e <;> revert e <;> decide
    obtain ⟨r,rfl⟩ := ha
    have hc : 2 ∣ c := Int.prime_two.dvd_of_dvd_pow (n:=2)
      ⟨8*r^4+12*r^2*b^2+6*b^4, by linear_combination he⟩
    obtain ⟨s,rfl⟩ := hc
    have h : s^2 = 4*r^4+6*r^2*b^2+3*b^4 := by
      apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
      linear_combination he
    have e := congrArg (fun t : ℤ => (t : ZMod 8)) h
    push_cast at e
    rw [show ∀ x : ZMod 8, x^4 = (x^2)^2 from fun x => pow_mul x 2 2, show (b:ZMod 8)^4 = ((b:ZMod 8)^2)^2 from pow_mul _ 2 2,oddCast hb] at e
    rcases sqCast r with k|k|k <;> rw [k] at e <;>
      rcases sqCast s with j|j|j <;> rw [j] at e <;> revert e <;> decide

private theorem splitTwelve {A B d : ℤ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < d)
    (hc : IsCoprime A B) (he : A*B = 12*d^4) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ IsCoprime u v ∧ d = u*v ∧
      ((A = u^4 ∧ B = 12*v^4) ∨ (B = u^4 ∧ A = 12*v^4) ∨
       (A = 4*u^4 ∧ B = 3*v^4) ∨ (B = 4*u^4 ∧ A = 3*v^4)) := by
  obtain ⟨r,s,hr,hs,hrs,ez,es⟩ := splitPrime ha hb (by positivity : 0 < 2*d^2)
    hc Int.prime_three (by decide) (by linear_combination he)
  obtain ⟨u,v,hu,hv,huv,ed,e⟩ := splitPrime hr hs hd hrs Int.prime_two (by decide) ez.symm
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨u,v,hu,hv,huv,ed,?_⟩
    rcases es with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left; constructor <;> ring
    · right; left; constructor <;> ring
  · refine ⟨v,u,hv,hu,huv.symm,ed.trans (mul_comm _ _),?_⟩
    rcases es with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right; right; left; constructor <;> ring
    · right; right; right; constructor <;> ring

private theorem firstShape {a A B d : ℤ} (ha : a % 2 = 1) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < d) (hc : IsCoprime A B) (he : A*B = 12*d^4)
    (ht : A-B = a^2+12*d^2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ IsCoprime u v ∧ d = u*v ∧
      A = u^4 ∧ B = 12*v^4 := by
  obtain ⟨u,v,hu,hv,huv,rfl,e⟩ := splitTwelve hA hB hd hc he
  have f : ∀ u v : ZMod 8,
      12*v^4-u^4 ≠ 1+12*(u*v)^2 ∧ 4*u^4-3*v^4 ≠ 1+12*(u*v)^2 ∧
      3*v^4-4*u^4 ≠ 1+12*(u*v)^2 := by decide
  have h := congrArg (fun t : ℤ => (t : ZMod 8)) ht
  push_cast at h
  rw [oddCast ha] at h
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,v,hu,hv,huv,rfl,e⟩
  · exact ((f u v).1 (by simpa using h)).elim
  · exact ((f u v).2.1 (by simpa using h)).elim
  · exact ((f u v).2.2 (by simpa using h)).elim

private theorem secondShape {u A B v : ℤ} (hu : u % 2 = 1) (hA : 0 < A) (hB : 0 < B)
    (hv : 0 < v) (hc : IsCoprime A B) (he : A*B = 12*v^4)
    (ht : A+B = u^2-6*v^2) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsCoprime x y ∧ v = x*y ∧
      u^2 = x^4+6*x^2*y^2+12*y^4 := by
  obtain ⟨x,y,hx,hy,hxy,rfl,e⟩ := splitTwelve hA hB hv hc he
  refine ⟨x,y,hx,hy,hxy,rfl,?_⟩
  have f : ∀ x y : ZMod 8, 4*x^4+3*y^4 ≠ 1-6*(x*y)^2 := by decide
  have h := congrArg (fun t : ℤ => (t : ZMod 8)) ht
  push_cast at h
  rw [oddCast hu] at h
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linear_combination -ht
  · linear_combination -ht
  · exact (f x y (by simpa using h)).elim
  · exact (f x y (by simpa [add_comm] using h)).elim

private theorem copTwelve {a b : ℤ} (h2 : a % 2 = 1) (h3 : IsCoprime 3 a)
    (hc : IsCoprime a b) : IsCoprime a (12*b^4) := by
  rw [show (12:ℤ) = 2^2*3 by decide]
  exact (((Int.isCoprime_two_left.mpr (Int.odd_iff.mpr h2)).symm.pow_right).mul_right
    h3.symm).mul_right hc.pow_right

-- Splitting twice replaces b by a divisor of b/2.
private theorem descend (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : IsCoprime a b) (he : c^2 = a^4+6*a^2*b^2+12*b^4) : False := by
  obtain ⟨ha2,hb2⟩ := parityQuartic hab he
  have ha3 : IsCoprime 3 a := by
    rw [Int.prime_three.coprime_iff_not_dvd]
    rintro ⟨r,rfl⟩
    have h : 3 ∣ c := Int.prime_three.dvd_of_dvd_pow (n:=2)
      ⟨27*r^4+18*r^2*b^2+4*b^4, by linear_combination he⟩
    obtain ⟨s,rfl⟩ := h
    have h : 3 ∣ b^4 := by
      use s^2-9*r^4-6*r^2*b^2-b^4
      apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
      linear_combination -he
    exact noCommon hab Int.prime_three (dvd_mul_right _ _) (Int.prime_three.dvd_of_dvd_pow h)
  obtain ⟨d,rfl⟩ := Int.dvd_of_emod_eq_zero hb2
  have hd : 0 < d := by omega
  have e : c^2-(a^2+12*d^2)^2 = 4*(12*d^4) := by linear_combination he
  have h2 : (c-(a^2+12*d^2)) % 2 = 0 := by
    have := evenSq (x:=c)
    have := evenSq (x:=a^2+12*d^2)
    omega
  obtain ⟨A,B,hA,hB,hs,ht,hp⟩ := halves hc (by positivity) h2 e
  have ht3 : IsCoprime 3 (a^2+12*d^2) := by
    convert (ha3.pow_right (n:=2)).add_mul_right_right (4*d^2) using 1
    ring
  have ht2 : (a^2+12*d^2) % 2 = 1 := by have := evenSq (x:=a); omega
  have hAB : IsCoprime A B := by
    apply copDiff
    rw [ht,hp]
    apply copTwelve ht2 ht3
    convert (hab.of_mul_right_right.pow_left (m:=2)).add_mul_right_left (12*d) using 1
    ring
  obtain ⟨u,v,hu,hv,huv,ed,rfl,rfl⟩ := firstShape ha2 hA hB hd hAB hp ht
  have hu2 : u % 2 = 1 := by
    have : u^4 % 2 = u % 2 := by rw [show 4 = 2*2 from rfl,pow_mul,evenSq,evenSq]
    omega
  have hu3 : IsCoprime 3 u := by
    rw [← ht] at ht3
    have h : IsCoprime 3 (u^4) := by
      convert ht3.add_mul_right_right (4*v^4) using 1
      ring
    exact (IsCoprime.pow_right_iff (by decide : 0 < 4)).mp h
  rw [ed] at ht
  have ee : (u^2-6*v^2)^2-a^2 = 4*(12*v^4) := by linear_combination ht
  have hpos : 0 < u^2-6*v^2 := by
    by_contra! h
    nlinarith only [ht, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg u), sq_nonneg (u*v),
      sq_nonneg a, show 0 < v^4 by positivity]
  have h2' : (u^2-6*v^2-a) % 2 = 0 := by have := evenSq (x:=u); omega
  obtain ⟨C,D,hC,hD,hS,hT,hP⟩ := halves hpos (by positivity) h2' ee
  have hCD : IsCoprime C D := by
    apply copSum
    rw [hS,hP]
    apply copTwelve (by have := evenSq (x:=u); omega)
    · convert (hu3.pow_right (n:=2)).add_mul_right_right (-2*v^2) using 1
      ring
    · convert (huv.pow_left (m:=2)).add_mul_right_left (-6*v) using 1
      ring
  obtain ⟨x,y,hx,hy,hxy,ev,ex⟩ := secondShape hu2 hC hD hv hCD hP hS
  exact descend x y u hx hy hu hxy ex
termination_by b.toNat
decreasing_by
  have hyv : y ≤ v := by nlinarith only [hx,hy,ev]
  have hvd : v ≤ d := by nlinarith only [hu,hv,ed]
  omega

private theorem intSquare {x : ℚ} {m : ℤ} (h : x^2 = (m:ℚ)) : ∃ z : ℤ, m = z^2 := by
  have hh := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at hh
  have hx := (Rat.den_eq_one_iff x).mp (by nlinarith [x.den_pos])
  refine ⟨x.num,?_⟩
  rw [← hx] at h
  exact_mod_cast h.symm

private theorem reducedPair {t : ℚ} (ht : 0 < t) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ IsCoprime p q ∧ t = (p:ℚ)/q := by
  refine ⟨t.num,t.den,Rat.num_pos.mpr ht,by exact_mod_cast t.den_pos,?_,?_⟩
  · simpa [Int.isCoprime_iff_nat_coprime] using t.reduced
  · push_cast
    exact t.num_div_den.symm

-- For x = p/q, the gcd of pq and p² + 6pq + 12q² divides 12.
private theorem getClass {p q : ℤ} {Y : ℚ} (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q)
    (he : Y^2 = ((p:ℚ)/q)*(((p:ℚ)/q)^2+6*((p:ℚ)/q)+12)) :
    ∃ g : ℕ, g ∣ 12 ∧ ∃ t : ℚ, 0 < t ∧ (p:ℚ)/q = g*t^2 := by
  let F := p^2+6*p*q+12*q^2
  have cf : IsCoprime F q := by
    unfold F
    convert (hc.pow_left (m:=2)).add_mul_right_left (6*p+12*q) using 1; ring
  let g := Int.gcd (p*q) F
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left F (mul_pos hp hq).ne'
  have hgp : (g:ℤ) ∣ p*q := Int.gcd_dvd_left _ _
  have hgf : (g:ℤ) ∣ F := Int.gcd_dvd_right _ _
  have cg := cf.of_isCoprime_of_dvd_left hgf
  have hgp' := cg.dvd_of_dvd_mul_right hgp
  have hg12 : (g:ℤ) ∣ 12 := by
    apply (cg.pow_right (n:=2)).dvd_of_dvd_mul_right
    convert dvd_sub hgf (dvd_mul_of_dvd_left hgp' (p+6*q)) using 1
    unfold F
    ring
  obtain ⟨m,n,hmn,hm,hn⟩ := Int.exists_gcd_one (m:=p*q) (n:=F) hg
  change p*q = m*g at hm
  change F = n*g at hn
  have hm0 : 0 < m := pos_of_mul_pos_left (hm ▸ mul_pos hp hq : 0 < m*g) (by positivity)
  have hq' : (q:ℚ) ≠ 0 := by positivity
  have hg' : (g:ℚ) ≠ 0 := by positivity
  have hh : (Y*(q:ℚ)^2/g)^2 = ((m*n:ℤ):ℚ) := by
    have h : (p:ℚ)*q*((p:ℚ)^2+6*p*q+12*(q:ℚ)^2) = (m:ℚ)*g*(n*g) := by
      exact_mod_cast (show p*q*(p^2+6*p*q+12*q^2) = m*g*(n*g) from congrArg₂ (· * ·) hm hn)
    push_cast
    rw [div_pow,mul_pow,he]
    field_simp
    linear_combination h
  obtain ⟨z,hz⟩ := intSquare hh
  obtain ⟨r,hr,er⟩ := sqFactor hm0 (Int.isCoprime_iff_gcd_eq_one.mpr hmn) hz
  rw [er] at hm
  refine ⟨g,by exact_mod_cast hg12,(r:ℚ)/q,by positivity,?_⟩
  have h : (p:ℚ)*q = (r:ℚ)^2*g := by exact_mod_cast hm
  field_simp
  linear_combination h

private theorem noEvenClass {t Y : ℚ} (ht : 0 < t)
    (he : Y^2 = (2*t^2)*((2*t^2)^2+6*(2*t^2)+12)) : False := by
  obtain ⟨p,q,hp,hq,hpq,rfl⟩ := reducedPair ht
  have h : (Y*(q:ℚ)^3/(2*p))^2 = ((2*p^4+6*p^2*q^2+6*q^4:ℤ):ℚ) := by
    push_cast
    rw [div_pow,mul_pow,he]
    field_simp
    ring
  obtain ⟨z,hz⟩ := intSquare h
  have f : ∀ x y : ZMod 4, 2*x^4+6*x^2*y^2+6*y^4 ≠ 0 ∨ (x^2 = 0 ∧ y^2 = 0) := by decide
  have e := congrArg (fun t : ℤ => (t : ZMod 4)) hz
  push_cast at e
  have f2 : ∀ x y : ZMod 4, 2*x^4+6*x^2*y^2+6*y^4 ≠ 1 := by decide
  rcases (show ∀ z : ZMod 4, z^2 = 0 ∨ z^2 = 1 by decide) z with h|h <;> rw [h] at e
  · obtain ⟨h1,h2⟩ := (f p q).resolve_left (not_not.mpr e)
    have aux (a : ℤ) (ha : (a:ZMod 4)^2 = 0) : 2 ∣ a := by
      rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      exact Int.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : (2:ℤ) ∣ 4) ha)
    exact noCommon hpq Int.prime_two (aux p h1) (aux q h2)
  · exact f2 p q e

private theorem noSquareClass {t Y : ℚ} (ht : 0 < t)
    (he : Y^2 = t^2*((t^2)^2+6*t^2+12)) : False := by
  obtain ⟨p,q,hp,hq,hpq,rfl⟩ := reducedPair ht
  have h : (Y*(q:ℚ)^3/p)^2 = ((p^4+6*p^2*q^2+12*q^4:ℤ):ℚ) := by
    push_cast
    rw [div_pow,mul_pow,he]
    field_simp
  obtain ⟨z,hz⟩ := intSquare h
  have hz0 : z ≠ 0 := by
    have : 0 < z^2 := by rw [← hz]; positivity
    intro e; rw [e] at this; norm_num at this
  exact descend p q |z| hp hq (abs_pos.mpr hz0) hpq (by rw [sq_abs,hz])

private theorem translated {x Y : ℚ} (hx : 0 < x)
    (he : Y^2 = x*(x^2+6*x+12)) : False := by
  have dual : (12*Y/x^2)^2 = (12/x)*((12/x)^2+6*(12/x)+12) := by
    field_simp
    linear_combination he
  obtain ⟨p,q,hp,hq,hpq,ep⟩ := reducedPair hx
  obtain ⟨g,hg,t,ht,et⟩ := getClass hp hq hpq (ep ▸ he)
  have h : x = g*t^2 := ep.trans et
  have cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6 ∨ g = 12 := by
    have := Nat.le_of_dvd (by decide : 0 < 12) hg
    interval_cases g <;> omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show x = t^2 by simpa using h] at he
    exact noSquareClass ht he
  · rw [show x = 2*t^2 by simpa using h] at he
    exact noEvenClass ht he
  · rw [show 12/x = (2/t)^2 by rw [h]; norm_num; field_simp; norm_num] at dual
    exact noSquareClass (by positivity) dual
  · rw [show x = (2*t)^2 by rw [h]; norm_num; ring] at he
    exact noSquareClass (by positivity) he
  · rw [show 12/x = 2*(1/t)^2 by rw [h]; norm_num; field_simp; norm_num] at dual
    exact noEvenClass (by positivity) dual
  · rw [show 12/x = (1/t)^2 by rw [h]; norm_num; field_simp] at dual
    exact noSquareClass (by positivity) dual

end OddDescent

namespace OddNine

-- The two integral descents below are shared with the Part5Small builder.
-- The original lemmas are private to Part5Small.
private theorem im3 (u : GaussianInt) : (u^3).im = u.im * (3*u.re^2-u.im^2) := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

private theorem odd_sq8 {x : ℤ} (h : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega)
    with e|e|e|e <;> rw [e] <;> decide

private theorem even_sq4 {x : ℤ} (h : x % 2 = 0) : x^2 % 4 = 0 := by
  obtain ⟨u,rfl⟩ := (show 2 ∣ x by omega)
  rw [mul_pow]; omega

private theorem sq8 (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  by_cases h : x % 2 = 1
  · exact Or.inr (Or.inl (odd_sq8 h))
  have := even_sq4 (show x % 2 = 0 by omega)
  omega

private theorem smaller {h w : ℤ} (hw : w ≠ 0) (hd : 3*h ∣ w) :
    h.natAbs < w.natAbs := by
  have := Int.natAbs_le_of_dvd_ne_zero hd hw
  rw [Int.natAbs_mul,show (3:ℤ).natAbs = 3 by decide] at this
  have := Int.natAbs_pos.mpr hw
  omega

private theorem cube_pair {w A B : ℤ} (hc : IsCoprime A B)
    (he : A*B = w^3) : ∃ c d : ℤ, A=c^3 ∧ B=d^3 ∧ w=c*d ∧ IsCoprime c d := by
  obtain ⟨c,hc'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hc (by decide : Odd 3) he
  obtain ⟨d,hd'⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hc (by decide : Odd 3) he
  refine ⟨c,d,hc',hd',?_,?_⟩
  · apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [mul_pow, ← hc', ← hd',he]
  · rw [hc',hd'] at hc
    exact (hc.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 3 ≠ 0))

private theorem cube_coprime {U w A B : ℤ} (hc : IsCoprime U w)
    (he : A*B = w^3) (hd : ∀ p : ℤ, Prime p → p ∣ A → p ∣ B → p ∣ w → p ∣ U) :
    IsCoprime A B := by
  by_contra h
  have hg : (Int.gcd A B : ℤ).natAbs ≠ 1 := by
    simpa [Int.isCoprime_iff_gcd_eq_one] using h
  obtain ⟨p,hp,hpg⟩ := Int.exists_prime_and_dvd hg
  have ha := hpg.trans (Int.gcd_dvd_left _ _)
  have hb := hpg.trans (Int.gcd_dvd_right _ _)
  have hw := hp.dvd_of_dvd_pow (n:=3) (he ▸ dvd_mul_of_dvd_left ha B)
  exact hp.not_isUnit (hc.isUnit_of_dvd' (hd p hp ha hb hw) hw)

private theorem cp12 {u : ℤ} (h2 : ¬ 2 ∣ u) (h3 : ¬ 3 ∣ u) : IsCoprime u 12 := by
  have h := (Int.prime_two.coprime_iff_not_dvd.mpr h2).symm
  exact (h.mul_right h).mul_right (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm

private theorem norm_cp {U Y B k : ℤ} (h : IsCoprime U B)
    (he : Y^2+k*B^2=U^3) : IsCoprime Y B := by
  have h' : IsCoprime (Y^2+B*(k*B)) B := by
    rw [show Y^2+B*(k*B)=U^3 by linear_combination he]
    exact h.pow_left
  have h'' := IsCoprime.of_add_mul_left_left h'
  rw [sq] at h''
  exact h''.of_mul_left_left

private theorem norm_gauss {U B Y : ℤ} (hc : IsCoprime U B)
    (ho : ¬ 2 ∣ U) (he : Y^2+B^2=U^3) :
    ∃ r s : ℤ, U=r^2+s^2 ∧ B=s*(3*r^2-s^2) := by
  let A : GaussianInt := ⟨Y,B⟩
  have hn : Zsqrtd.norm A = U^3 := by simp only [A,Zsqrtd.norm_def]; linear_combination he
  have hp : A*star A=(U:GaussianInt)^3 := by rw [← Zsqrtd.norm_eq_mul_conj,hn,Int.cast_pow]
  have hc' : IsCoprime U Y := by
    have h' := hc.pow_right (n:=2)
    have h'' : IsCoprime U (-(B^2)+U*U^2) := h'.neg_right.add_mul_left_right _
    rw [show -(B^2)+U*U^2=Y^2 by linear_combination -he, sq] at h''
    exact h''.of_mul_right_left
  have hsum : A+star A=((2*Y:ℤ):GaussianInt) := by ext <;> simp [A,two_mul]
  have hco : IsCoprime A (star A) := by
    have h : IsCoprime (A+star A) (A*star A) := by
      rw [hsum,hp,← Int.cast_pow]
      exact (((Int.prime_two.coprime_iff_not_dvd.mpr ho).mul_left hc'.symm).pow_right
        (n:=3)).map (Int.castRingHom GaussianInt)
    exact IsCoprime.of_add_mul_left_left (z:=1) (by simpa using h.of_mul_right_right)
  obtain ⟨z,e,hz⟩ := exists_associated_pow_of_mul_eq_pow' hco hp
  let v := z*(e:GaussianInt)^3
  have hv : v^3=A := by
    unfold v
    rw [mul_pow, ← pow_mul,show (3:ℕ)*3=4*2+1 by decide,pow_succ (e:GaussianInt),pow_mul,
      FctCube8.Bruin.unit_four,one_pow,one_mul,hz]
  refine ⟨v.re,v.im,?_,?_⟩
  · apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [← hn,← hv,show v.re^2+v.im^2=Zsqrtd.norm v by rw [Zsqrtd.norm_def]; ring]
    exact map_pow Zsqrtd.normMonoidHom v 3
  · rw [← im3,hv]

private theorem no_two {U w Y k B : ℤ} (hc : IsCoprime U w) (hk : k=1 ∨ k=3)
    (hb : B=w*(3*U-k^2*w^2)) (he : Y^2+k*B^2=U^3) : ¬ 2 ∣ U := by
  intro h
  have hw := Int.odd_iff.mp (Int.isCoprime_two_left.mp (hc.of_isCoprime_of_dvd_left h))
  have hb' : B % 2 = 1 := by
    have hw' := odd_sq8 hw
    rw [hb,Int.mul_emod,hw]
    have : (3*U-k^2*w^2) % 2 = 1 := by rcases hk with rfl|rfl <;> omega
    rw [this]; decide
  have h8 : 8 ∣ U^3 := pow_dvd_pow_of_dvd h 3
  have := odd_sq8 hb'
  have := sq8 Y
  rcases hk with rfl|rfl <;> omega

private theorem dual_odd {U w r s c d k : ℤ}
    (hu : U=r^2+k*s^2) (ho : ¬ 2 ∣ U) (hw : w=c*d)
    (hs : s-w=c^3) (hd : r^2 - (c^3+3*w)^2 = d^3 ∨
      3*r^2 - (c^3+3*w)^2 = 3*d^3) (hk : k=1 ∨ k=3) : ¬ 2 ∣ d := by
  intro h
  have h2 : 2 ∣ w := hw ▸ dvd_mul_of_dvd_right h _
  have h3 : 2 ∣ d^3 := dvd_pow h (by decide)
  have := FctCube9.Quad.sq_mod2 s
  have := FctCube9.Quad.sq_mod2 (c^3+3*w)
  rcases hk with rfl|rfl <;> omega

private theorem p9_first {U w Y : ℤ} (hc : IsCoprime U w)
    (he : Y^2+(w*(3*U-w^2))^2=U^3) :
    ∃ e d r : ℤ, w=3*e*d ∧ IsCoprime (3*e) d ∧ ¬ 2 ∣ d ∧
      r^2-3*(3*e*(3*e^2+d))^2=d^3 := by
  have ho := no_two (Y:=Y) (k:=1) (B:=w*(3*U-w^2)) hc (Or.inl rfl) (by ring) (by simpa using he)
  have hB : IsCoprime U (w*(3*U-w^2)) := by
    apply hc.mul_right
    convert (hc.pow_right (n:=2)).neg_right.add_mul_left_right 3 using 1; ring
  obtain ⟨r,s,hu,hs⟩ := norm_gauss hB ho he
  have h : 3*(s-w)*r^2=(s-w)*(s-w+3*w)^2+3*w^3 := by
    linear_combination -hs+3*w*hu
  have h3 : 3 ∣ (s-w)^3 := by
    exact ⟨(s-w)*r^2-2*w*(s-w)^2-3*w^2*(s-w)-w^3,by linear_combination -h⟩
  obtain ⟨j,hj⟩ := Int.prime_three.dvd_of_dvd_pow h3
  have he' : 3*j*(r^2-3*(j+w)^2)=w^3 := by
    rw [hj] at h
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination h
  have hcp : IsCoprime (3*j) (r^2-3*(j+w)^2) := by
    apply cube_coprime hc he'
    intro p _ hp hq hw
    have ps : p ∣ s := by rw [show s = 3*j+w by omega]; exact dvd_add hp hw
    have pj : p ∣ 3*(j+w)^2 := by
      rw [sq,← mul_assoc,mul_add 3 j w]
      exact dvd_mul_of_dvd_left (dvd_add hp (dvd_mul_of_dvd_right hw _)) _
    have pr := dvd_add hq pj
    rw [sub_add_cancel] at pr
    rw [hu]
    exact dvd_add pr (dvd_pow ps (by decide))
  obtain ⟨c,d,hc',hd,hw,hcd⟩ := cube_pair hcp he'
  obtain ⟨e,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3) (a:=c) (by omega)
  have hj' : j=9*e^3 := by ring_nf at hc' ⊢; omega
  refine ⟨e,d,r,hw,hcd,?_,?_⟩
  · apply dual_odd (k:=1) (r:=r) (s:=s) (by simpa using hu) ho hw (hj.trans hc')
      (Or.inr ?_) (Or.inl rfl)
    rw [← hc']
    linear_combination 3*hd
  · rw [hj',hw] at hd
    linear_combination hd

open FctCube9.Quad in
private theorem p9_real {d r B : ℤ} (hd : IsCoprime d B) (h2 : ¬ 2 ∣ d)
    (h3 : ¬ 3 ∣ d) (hb : 3 ∣ B) (he : r^2-3*B^2=d^3) :
    ∃ p q : ℤ, d=p^2-3*q^2 ∧ B=3*q*(p^2+q^2) := by
  let x : R := ⟨r,B⟩
  have hn : x.norm=d^3 := by simp only [x,Zsqrtd.norm_def]; linear_combination he
  have hco : IsCoprime x.re x.im :=
    norm_cp (Y:=r) (k:=-3) hd (by linear_combination he)
  have hcop : IsCoprime x.norm 12 := hn ▸ (cp12 h2 h3).pow_left
  obtain ⟨z,hz⟩ := cube_split_of_norm hn (coprime_conj hco hcop)
  have hx : x=z^3 := by
    have hm : 3 ∣ x.im := hb
    have hr : ¬ 3 ∣ x.re := by
      intro h
      exact Int.prime_three.not_isUnit (hco.isUnit_of_dvd' h hm)
    have hi : 3 ∣ (z^3).im := by rw [(coordinates_cube _).2]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rcases hz with h|h|h
    · exact h
    · rw [h,Zsqrtd.im_mul] at hm
      rw [h,Zsqrtd.re_mul] at hr
      dsimp [e] at hm hr
      omega
    · rw [h,Zsqrtd.im_mul] at hm
      rw [h,Zsqrtd.re_mul] at hr
      dsimp [f] at hm hr
      omega
  refine ⟨z.re,z.im,?_,?_⟩
  · apply (by decide : Odd 3).pow_injective
    dsimp only
    rw [← hn,hx,show z.re^2-3*z.im^2=z.norm by rw [Zsqrtd.norm_def]; ring]
    exact map_pow Zsqrtd.normMonoidHom z 3
  · exact (congrArg Zsqrtd.im hx).trans (coordinates_cube z).2

private theorem next_cp {d h u m : ℤ} (hc : IsCoprime h d)
    (he : u^3=d+h*m) : IsCoprime u h := by
  have h' := hc.symm.add_mul_left_left m
  rw [← he] at h'
  exact h'.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0))

-- The Gaussian branch and its descent through the real quadratic ring.
private theorem p9_curve_one (U w Y : ℤ) (hw : w ≠ 0) (hc : IsCoprime U w)
    (he : Y^2+(w*(3*U-w^2))^2=U^3) : False := by
  obtain ⟨e,d,r,hw',hcd,h2,hr⟩ := p9_first hc he
  have h3 := Int.prime_three.coprime_iff_not_dvd.mp hcd.of_mul_left_left
  have hB : IsCoprime d (3*e*(3*e^2+d)) := by
    apply hcd.symm.mul_right
    simpa using ((hcd.of_mul_left_left.symm.mul_right
      (hcd.of_mul_left_right.symm.pow_right (n:=2))).add_mul_left_right 1)
  obtain ⟨p,q,hd,hq⟩ := p9_real hB h2 h3 (by rw [mul_assoc]; exact dvd_mul_right _ _) hr
  let l := e-q
  let D := d+12*e^2-12*e*l+4*l^2
  have hl : l*D=e^3 := by
    unfold D l
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination hq-3*q*hd
  have hlc : IsCoprime l D := by
    apply cube_coprime hcd.of_mul_left_right.symm hl
    intro a _ ha hb he'
    have h1 : a ∣ 12*e^2-12*e*l+4*l^2 :=
      dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_pow he' (by decide)) _)
        (dvd_mul_of_dvd_right ha _)) (dvd_mul_of_dvd_right (dvd_pow ha (by decide)) _)
    convert dvd_sub hb h1 using 1
    unfold D; ring
  obtain ⟨h,u,hh,hu,he',_⟩ := cube_pair hlc hl
  have hdw : 3*h ∣ w := ⟨u*d,by rw [hw',he']; ring⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp [he'] at hw'; contradiction
  have hlw := smaller hw hdw
  have hc' : IsCoprime h d := hcd.of_mul_left_right.of_isCoprime_of_dvd_left ⟨u,he'⟩
  have heq : u^3 = d+12*(h*u)^2-12*(h*u)*h^3+4*(h^3)^2 := by
    rw [← hu]; unfold D; rw [hh,he']
  have hcu := next_cp (u:=u) (m:=12*h*u^2-12*u*h^3+4*h^5) hc'
    (by linear_combination heq)
  have hq' : q=h*u-h^3 := by unfold l at hh; omega
  have he'' : p^2+(h*(3*u-h^2))^2=u^3 := by
    rw [hq'] at hd
    linear_combination -heq-hd
  exact p9_curve_one u h p hh0 hcu he''
termination_by w.natAbs

private theorem p9_three {U w Y : ℤ} (hc : IsCoprime U w)
    (he : Y^2+3*(w*(3*U-9*w^2))^2=U^3) : ¬ 3 ∣ U := by
  rintro ⟨m,rfl⟩
  have hw := Int.prime_three.coprime_iff_not_dvd.mp hc.of_mul_left_left
  have h : Y^2+243*(w*(m-w^2))^2=27*m^3 := by linear_combination he
  obtain ⟨j,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=Y) (by omega)
  rw [mul_pow] at h
  obtain ⟨i,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=j) (by omega)
  rw [mul_pow 3 i] at h
  obtain ⟨n,hn⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3) (a:=m) (by omega)
  rw [hn,mul_pow 3 n] at h
  obtain ⟨k,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=i) (by omega)
  rw [mul_pow 3 k] at h
  have hw' := Int.prime_three.dvd_of_dvd_pow (n:=2) (a:=w*(3*n-w^2)) (by omega)
  have hm := (Int.prime_three.dvd_or_dvd hw').resolve_left hw
  exact hw (Int.prime_three.dvd_of_dvd_pow (n:=2) (by omega))

private theorem p9_second {U w Y : ℤ} (hc : IsCoprime U w)
    (he : Y^2+3*(w*(3*U-9*w^2))^2=U^3) :
    ∃ c d r : ℤ, w=c*d ∧ IsCoprime c d ∧ ¬ 2 ∣ d ∧ r^2-(c^3+3*w)^2=d^3 := by
  let B := w*(3*U-9*w^2)
  have ho := no_two (Y:=Y) (k:=3) (B:=B) hc (Or.inr rfl) (by unfold B; ring) he
  have h3 := p9_three hc he
  have hB : IsCoprime U B := by
    apply hc.mul_right
    have h9 : IsCoprime U 9 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right (n:=2)
    convert (h9.mul_right (hc.pow_right (n:=2))).neg_right.add_mul_left_right 3 using 1; ring
  have hodd : (Y+B) % 2 = 1 := by
    have := FctCube9.Quad.sq_mod2 Y
    have := FctCube9.Quad.sq_mod2 B
    have : ¬ 2 ∣ U^3 := fun h => ho (Int.prime_two.dvd_of_dvd_pow h)
    change Y^2+3*B^2=U^3 at he
    omega
  obtain ⟨r,s,_,hs,hu⟩ := FctCube9.norm_cube_param Y B U hodd
    (norm_cp hB he) (cp12 ho h3) he
  have h : (s-w)*(r^2-(s-w+3*w)^2)=w^3 := by
    unfold B at hs
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -hs+3*w*hu
  have hcp : IsCoprime (s-w) (r^2-(s-w+3*w)^2) := by
    apply cube_coprime hc h
    intro p _ hp hq hw
    have ps : p ∣ s := by simpa using dvd_add hp hw
    have pr := dvd_add hq (dvd_pow (dvd_add hp (dvd_mul_of_dvd_right hw 3)) (by decide : 2 ≠ 0))
    rw [sub_add_cancel] at pr
    rw [hu]
    exact dvd_add pr (dvd_mul_of_dvd_right (dvd_pow ps (by decide)) _)
  obtain ⟨c,d,hc',hd,hw,hcd⟩ := cube_pair hcp h
  rw [hc'] at hd
  exact ⟨c,d,r,hw,hcd,dual_odd hu ho hw hc' (Or.inl hd) (Or.inr rfl),hd⟩

private theorem p9_dual_split {c d r w : ℤ} (hw : w=c*d) (hc : IsCoprime c d)
    (ho : ¬ 2 ∣ d) (he : r^2-(c^3+3*w)^2=d^3) :
    ∃ p q : ℤ, d=p^2-q^2 ∧ 4*q^3+3*q*d=c^3+3*c*d := by
  let B := c^3+3*w
  have hB : IsCoprime B d := by
    unfold B
    rw [hw,← mul_assoc 3 c d]
    exact (hc.pow_left (m:=3)).add_mul_right_left _
  have hp : (r+B)*(r-B)=d^3 := by unfold B; linear_combination he
  have hcp : IsCoprime (r+B) (r-B) := by
    apply cube_coprime hB hp
    intro a _ ha hb hd
    have ha2 := (Int.prime_two.coprime_iff_not_dvd.mpr ho).of_isCoprime_of_dvd_right hd
    exact ha2.symm.dvd_of_dvd_mul_left (show a ∣ 2*B by
      convert dvd_sub ha hb using 1; ring)
  obtain ⟨m,n,hm,hn,hd,_⟩ := cube_pair hcp hp
  have hm' : m % 2 = 1 := by
    by_contra h
    exact ho (hd ▸ dvd_mul_of_dvd_left (show 2 ∣ m by omega) _)
  have hn' : n % 2 = 1 := by
    by_contra h
    exact ho (hd ▸ dvd_mul_of_dvd_right (show 2 ∣ n by omega) _)
  obtain ⟨q,hq⟩ := (show 2 ∣ m-n by omega)
  obtain ⟨p,hp'⟩ := (show 2 ∣ m+n by omega)
  have hm0 : m=p+q := by omega
  have hn0 : n=p-q := by omega
  simp only [hm0,hn0] at hd hm hn
  refine ⟨p,q,by linear_combination hd,?_⟩
  unfold B at hm hn
  rw [hw] at hm hn
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination hn-hm+6*q*hd

-- In the Eisenstein branch the second norm splits over the integers.
private theorem p9_curve_three (U w Y : ℤ) (hw : w ≠ 0) (hc : IsCoprime U w)
    (he : Y^2+3*(w*(3*U-9*w^2))^2=U^3) : False := by
  obtain ⟨c,d,r,hw',hcd,h2,hr⟩ := p9_second hc he
  obtain ⟨p,q,hd,hq⟩ := p9_dual_split hw' hcd h2 hr
  have h3 : 3 ∣ (c-q)^3 := by
    refine ⟨q*d-c*d+q^3-c^2*q+c*q^2,?_⟩
    linear_combination -hq
  obtain ⟨j,hj⟩ := Int.prime_three.dvd_of_dvd_pow h3
  have hq' : q=c-3*j := by omega
  let D := d+4*c^2-12*c*j+12*j^2
  have hl : (3*j)*D=c^3 := by
    unfold D
    rw [hq'] at hq
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination -hq
  have hlc : IsCoprime (3*j) D := by
    apply cube_coprime hcd.symm hl
    intro a _ ha hb he'
    have h1 : a ∣ 4*c^2-12*c*j+(3*j)*(4*j) :=
      dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_pow he' (by decide)) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he' _) _)) (dvd_mul_of_dvd_left ha _)
    convert dvd_sub hb h1 using 1
    unfold D; ring
  obtain ⟨h,u,hh,hu,hc',_⟩ := cube_pair hlc hl
  obtain ⟨v,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3) (a:=h) (by omega)
  have hj' : j=9*v^3 := by ring_nf at hh ⊢; omega
  have hdw : 3*v ∣ w := ⟨u*d,by rw [hw',hc']; ring⟩
  have hv : v ≠ 0 := by rintro rfl; simp [hc'] at hw'; contradiction
  have hlw := smaller hw hdw
  have hc'' : IsCoprime v d := hcd.of_isCoprime_of_dvd_left ⟨3*u,by rw [hc']; ring⟩
  have heq : u^3 = d+4*(3*v*u)^2-12*(3*v*u)*(9*v^3)+12*(9*v^3)^2 := by
    rw [← hu]; unfold D; rw [hj',hc']
  have hcu := next_cp (u:=u) (m:=36*v*u^2-324*u*v^3+972*v^5) hc''
    (by linear_combination heq)
  have he'' : p^2+3*(v*(3*u-9*v^2))^2=u^3 := by
    rw [hq',hj',hc'] at hd
    linear_combination -heq-hd
  exact p9_curve_three u v p hv hcu he''
termination_by w.natAbs

-- Convert the rational equation to a primitive integral equation.
private theorem clearCurve {k : ℤ} {x y : ℚ} (h : y^2+k*(3*x-(k:ℚ)^2)^2=x^3) :
    ∃ U w Y : ℤ, w ≠ 0 ∧ IsCoprime U w ∧ Y^2+k*(w*(3*U-k^2*w^2))^2=U^3 := by
  let U := x.num
  let v : ℤ := x.den
  let F := U^3-k*v*(3*U-k^2*v)^2
  have hv : 0 < v := by unfold v; exact_mod_cast x.den_pos
  have hx : x = (U:ℚ)/v := by unfold U v; push_cast; exact x.num_div_den.symm
  have cp : IsCoprime U v := by simpa [Int.isCoprime_iff_nat_coprime,U,v] using x.reduced
  have cf : IsCoprime F v := by
    unfold F
    convert (cp.pow_left (m:=3)).add_mul_right_left (-k*(3*U-k^2*v)^2) using 1; ring
  have he : y^2 = (F:ℚ)/((v^3:ℤ):ℚ) := by
    rw [eq_sub_iff_add_eq.mpr h]
    unfold F
    push_cast
    rw [hx]
    field_simp
  have hd : (y.den:ℤ)^2 = v^3 := by
    have e := congrArg (fun t : ℚ => (t.den : ℤ)) he
    rw [Rat.den_pow, Rat.den_div_eq_of_coprime (by positivity)
      (Int.isCoprime_iff_nat_coprime.mp (cf.pow_right (n:=3)))] at e
    push_cast at e
    exact e
  have ev : ((y.den:ℚ)/v)^2 = (v:ℚ) := by
    rw [div_pow,show (y.den:ℚ)^2 = (v:ℚ)^3 by exact_mod_cast hd]
    field_simp
  obtain ⟨w,ew⟩ := OddDescent.intSquare ev
  have ef : (y*(w:ℚ)^3)^2 = (F:ℚ) := by
    rw [mul_pow,he,ew]
    have hw : w ≠ 0 := by intro e; rw [e] at ew; norm_num at ew; omega
    push_cast
    field_simp
  obtain ⟨Y,eY⟩ := OddDescent.intSquare ef
  unfold F at eY
  rw [ew] at cp hv eY
  refine ⟨U,w,Y,?_,(IsCoprime.pow_right_iff (by decide : 0 < 2)).mp cp,?_⟩
  · exact (sq_pos_iff.mp hv)
  · linear_combination -eY

-- The degree-three maps exchange the two quotient curves with their duals.
private theorem toThree {t z : ℚ} (ht : t ≠ 0) (e : z^2 = t^3+(3*t+1)^2) :
    ∃ x y : ℚ, y^2+(3:ℤ)*(3*x-((3:ℤ):ℚ)^2)^2=x^3 := by
  refine ⟨t+12/t+4/t^2+12,z*(1-12/t^2-8/t^3),?_⟩
  push_cast
  field_simp
  linear_combination (t^3-12*t-8)^2*e

private theorem toOne {t z : ℚ} (ht : t ≠ 0) (e : z^2 = t^3+3*(3*t+9)^2) :
    ∃ x y : ℚ, y^2+(1:ℤ)*(3*x-((1:ℤ):ℚ)^2)^2=x^3 := by
  refine ⟨(t+324/t+972/t^2+36)/9,z*(1-324/t^2-1944/t^3)/27,?_⟩
  push_cast
  field_simp
  linear_combination 729*(t^3-324*t-1944)^2*e

-- The gcd of the cyclotomic factor and the complementary factor divides 3.
private theorem factor {a b y : ℤ} (h : TwiceSquare a b y 9) :
    ∃ z : ℤ, a^6-a^3*b^3+b^6 = z^2 ∨ a^6-a^3*b^3+b^6 = 3*z^2 := by
  let F := a^6-a^3*b^3+b^6
  have ha : 0 < a := (abs_nonneg b).trans_lt h.order
  have hp : 0 < F := by
    unfold F
    nlinarith [sq_nonneg (a^3-b^3),show 0 < a^6 by positivity,show 0 ≤ b^6 by positivity]
  have hb : Odd b := Int.isCoprime_two_left.mp h.by2.of_mul_right_left.symm
  have hd : 2 ∣ a^3+b^3 := by
    have := Int.odd_iff.mp (h.oddA.pow : Odd (a^3))
    have := Int.odd_iff.mp (hb.pow : Odd (b^3))
    omega
  obtain ⟨t,et⟩ := hd
  have e : F*t = y^2 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [mul_left_comm,← et]
    unfold F
    linear_combination h.eqn
  let g := Int.gcd F t
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left t hp.ne'
  have hgF : (g:ℤ) ∣ F := Int.gcd_dvd_left _ _
  have hgt : (g:ℤ) ∣ t := Int.gcd_dvd_right _ _
  have hgs : (g:ℤ) ∣ a^3+b^3 := et ▸ dvd_mul_of_dvd_right hgt _
  have cp : IsCoprime a (a^3+b^3) := by
    convert (h.ab.pow_right (n:=3)).add_mul_right_right (a^2) using 1; ring
  have cg := (cp.of_isCoprime_of_dvd_right hgs).symm
  have hg3 : (g:ℤ) ∣ 3 := by
    apply (cg.pow_right (n:=6)).dvd_of_dvd_mul_right
    convert dvd_sub hgF (dvd_mul_of_dvd_left hgs (b^3-2*a^3)) using 1
    unfold F
    ring
  obtain ⟨m,n,hmn,hm,hn⟩ := Int.exists_gcd_one (m:=F) (n:=t) hg
  change F = m*g at hm
  change t = n*g at hn
  have hm0 : 0 < m := pos_of_mul_pos_left (hm ▸ hp : 0 < m*g) (by positivity)
  rw [hm,hn] at e
  have hh : ((y:ℚ)/g)^2 = ((m*n:ℤ):ℚ) := by
    have e' : (m:ℚ)*g*(n*g) = (y:ℚ)^2 := by exact_mod_cast e
    push_cast
    field_simp
    linear_combination -e'
  obtain ⟨z,hz⟩ := OddDescent.intSquare hh
  obtain ⟨r,_,hr⟩ := OddDescent.sqFactor hm0 (Int.isCoprime_iff_gcd_eq_one.mpr hmn) hz
  refine ⟨r,?_⟩
  change F = r^2 ∨ F = 3*r^2
  rw [hm,hr]
  have hg3' : g ∣ 3 := by exact_mod_cast hg3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hg3' with e|e
  · left; rw [e]; simp
  · right; rw [e]; push_cast; ring

-- Bennett and Skinner, Section 7. The two quotients are translated to
-- place the kernel of the degree-three map above the origin.
private theorem quotientOne {a b z : ℚ} (hd : a-b ≠ 0)
    (e : a^6-a^3*b^3+b^6 = z^2) :
    (z/(a-b)^3)^2 = (a*b/(a-b)^2)^3+(3*(a*b/(a-b)^2)+1)^2 := by
  field_simp
  linear_combination -e

private theorem quotientThree {a b z : ℚ} (hd : a+b ≠ 0)
    (e : a^6-a^3*b^3+b^6 = 3*z^2) :
    (27*z/(a+b)^3)^2 = (-9*a*b/(a+b)^2)^3+3*(3*(-9*a*b/(a+b)^2)+9)^2 := by
  field_simp
  linear_combination -243*e

private theorem ninth {a b y : ℤ} (h : TwiceSquare a b y 9) : False := by
  have ha : (a:ℚ) ≠ 0 := by exact_mod_cast ((abs_nonneg b).trans_lt h.order).ne'
  have hb : (b:ℚ) ≠ 0 := by exact_mod_cast h.nonzero
  have ho := h.order
  have := le_abs_self b
  have := neg_le_abs b
  obtain ⟨z,hz|hz⟩ := factor h
  · have hd : (a:ℚ)-b ≠ 0 := by exact_mod_cast (show a-b ≠ 0 by omega)
    have he := quotientOne (z:=(z:ℚ)) hd (by exact_mod_cast hz)
    obtain ⟨x,y,e⟩ := toThree (div_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hd)) he
    obtain ⟨U,w,Y,hw,hc,hE⟩ := clearCurve (k:=3) e
    exact p9_curve_three U w Y hw hc (by norm_num at hE; exact hE)
  · have hd : (a:ℚ)+b ≠ 0 := by exact_mod_cast (show a+b ≠ 0 by omega)
    have he := quotientThree (z:=(z:ℚ)) hd (by exact_mod_cast hz)
    obtain ⟨x,y,e⟩ := toOne (div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) (pow_ne_zero 2 hd)) he
    obtain ⟨U,w,Y,hw,hc,hE⟩ := clearCurve (k:=1) e
    exact p9_curve_one U w Y hw hc (by norm_num at hE; exact hE)

end OddNine

namespace OddFive

-- The coprime fourth-power split is adapted from Part5Small.
private theorem pFive : Prime (5 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

private theorem pow4_split {A B y k : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime A B) (ha : IsCoprime 5 A) (hy : y ≠ 0)
    (h : A * B = 5*k^2*y^4) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime 5 u ∧ y^2 = (u*v)^2 ∧
      (A+B = u^4+5*k^2*v^4 ∨ A+B = -(u^4+5*k^2*v^4)) := by
  have hak : IsCoprime A (5*k^2) := by
    rcases hk with rfl|rfl
    · simpa using ha.symm
    · exact ha.symm.mul_right ha.symm.pow_right
  obtain ⟨C,hC⟩ := hak.dvd_of_dvd_mul_left (h ▸ dvd_mul_right A B)
  have hA : A ≠ 0 := by
    have hh : 5*k^2*y^4 ≠ 0 := by rcases hk with rfl|rfl <;> positivity
    exact left_ne_zero_of_mul (h.symm ▸ hh : A*B ≠ 0)
  have hB : B = 5*k^2*C := by
    apply mul_left_cancel₀ hA
    rw [h,hC]; ring
  rw [hB] at hc
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc.of_mul_right_right hC.symm
  obtain ⟨v,hv⟩ := exists_associated_pow_of_mul_eq_pow' hc.of_mul_right_right.symm
    ((mul_comm _ _).trans hC.symm)
  have du : u ∣ A := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hu.dvd
  have dv : v ∣ C := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hv.dvd
  refine ⟨u,v,(hc.of_mul_right_right.of_isCoprime_of_dvd_left du).of_isCoprime_of_dvd_right dv,
    ha.of_isCoprime_of_dvd_right du, ?_, ?_⟩
  · have hn : ((u*v)^4).natAbs = (y^4).natAbs := by
      rw [mul_pow, hC, Int.natAbs_mul, Int.natAbs_mul,Int.associated_iff_natAbs.mp hu,Int.associated_iff_natAbs.mp hv]
    rw [Int.natAbs_pow, Int.natAbs_pow] at hn
    have he := Nat.pow_left_injective (by decide : 4 ≠ 0) hn
    rcases Int.natAbs_eq_natAbs_iff.mp he with e|e
    · rw [e]
    · rw [e]; ring
  · rcases Int.associated_iff.mp hu with e|e <;> rcases Int.associated_iff.mp hv with f|f
    · left; rw [e,f,hB]
    · exfalso; nlinarith only [show 0 < y^4 by positivity, show 0 ≤ u^4*v^4 by positivity,
        show y^4 = -(u^4*v^4) by rw [hC,e,f]; ring]
    · exfalso; nlinarith only [show 0 < y^4 by positivity, show 0 ≤ u^4*v^4 by positivity,
        show y^4 = -(u^4*v^4) by rw [hC,e,f]; ring]
    · right; rw [e,f,hB]; ring

private theorem pow4_pair {M A B y k : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime M 5) (hd : IsCoprime M y) (hy : y ≠ 0)
    (hs : A+B = M) (hp : A*B = 5*k^2*y^4) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime 5 u ∧ y^2 = (u*v)^2 ∧
      (M = u^4+5*k^2*v^4 ∨ M = -(u^4+5*k^2*v^4)) := by
  have h : IsCoprime M (A*B) := by
    rw [hp]
    have hk' : IsCoprime M k := by
      rcases hk with rfl|rfl
      · exact isCoprime_one_right
      · exact hc
    exact (hc.mul_right hk'.pow_right).mul_right hd.pow_right
  have hab : IsCoprime A B := by
    rw [← hs] at h
    exact IsCoprime.of_add_mul_left_left (z := 1) (by simpa using h.of_mul_right_right)
  by_cases h5 : IsCoprime 5 A
  · rw [← hs]; exact pow4_split hk hab h5 hy hp
  have hf := (not_iff_not.mpr pFive.coprime_iff_not_dvd).mp h5
  have hb : IsCoprime 5 B := hab.of_isCoprime_of_dvd_left (not_not.mp hf)
  rw [← hs, add_comm]
  exact pow4_split hk hab.symm hb hy ((mul_comm _ _).trans hp)

private theorem odd_sq8 {x : ℤ} (h : x % 2 = 1) : x^2 % 8 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 by omega)
    with e|e|e|e <;> rw [e] <;> decide

private theorem odd_four8 {x : ℤ} (h : x % 2 = 1) : x^4 % 8 = 1 := by
  rw [show x^4 = (x^2)^2 by ring, sq (x^2), Int.mul_emod, odd_sq8 h]
  decide

private theorem even_sq4 {x : ℤ} (h : x % 2 = 0) : x^2 % 4 = 0 := by
  obtain ⟨u,rfl⟩ := (show 2 ∣ x by omega)
  rw [mul_pow]; omega

private theorem even_four8 {x : ℤ} (h : x % 2 = 0) : x^4 % 8 = 0 := by
  obtain ⟨u,rfl⟩ := (show 2 ∣ x by omega)
  rw [mul_pow]; omega

private theorem p5_coprime {x y k c : ℤ} (hc : IsCoprime x y) (h5 : IsCoprime 5 x) :
    IsCoprime (x^2+c*5*k*y^2) 5 ∧ IsCoprime (x^2+c*5*k*y^2) y := by
  constructor
  · convert (h5.symm.pow_left (m:=2)).add_mul_left_left (c*k*y^2) using 1; ring
  · convert (hc.pow_left (m:=2)).add_mul_left_left (c*5*k*y) using 1; ring

private theorem sq8 (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  by_cases h : x % 2 = 1
  · exact Or.inr (Or.inl (odd_sq8 h))
  have := even_sq4 (show x % 2 = 0 by omega)
  omega

private theorem fourth8 (x : ℤ) : x^4 % 8 = 0 ∨ x^4 % 8 = 1 := by
  by_cases h : x % 2 = 1
  · exact Or.inr (odd_four8 h)
  exact Or.inl (even_four8 (by omega))

private theorem pair_half {M y k z : ℤ} (hk : k = 1 ∨ k = 5)
    (hc : IsCoprime M 5) (hd : IsCoprime M y) (hy : y ≠ 0)
    (hm : M % 4 = 1) (he : M^2-z^2 = 20*k^2*y^4) :
    ∃ u v : ℤ, IsCoprime u v ∧ IsCoprime 5 u ∧ y^2 = (u*v)^2 ∧
      M = u^4+5*k^2*v^4 := by
  have hz : z % 2 = 1 := by
    by_contra h
    have := even_sq4 (show z % 2 = 0 by omega)
    have := odd_sq8 (show M % 2 = 1 by omega)
    rcases hk with rfl|rfl <;> omega
  obtain ⟨A,hA⟩ := (show 2 ∣ M+z by omega)
  obtain ⟨B,hB⟩ := (show 2 ∣ M-z by omega)
  have hp : A*B = 5*k^2*y^4 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination he - (M-z)*hA - 2*A*hB
  obtain ⟨u,v,huv,hu,hv,hs⟩ := pow4_pair hk hc hd hy (show A+B=M by omega) hp
  refine ⟨u,v,huv,hu,hv,hs.resolve_right ?_⟩
  have := fourth8 u
  have := fourth8 v
  rcases hk with rfl|rfl <;> omega

private theorem signed_split {p b F t : ℤ} (hp : Prime p)
    (hg : ∀ d : ℤ, d ∣ b → d ∣ F → d ∣ p)
    (hd : p ∣ b → p ∣ F) (he : b * F = t^2) :
    (IsCoprime p b ∧ ∃ z : ℤ, F = z^2 ∨ F = -z^2) ∨
    (p ∣ b ∧ ∃ z : ℤ, F = p*z^2 ∨ F = -(p*z^2)) := by
  by_cases h : p ∣ b
  · refine Or.inr ⟨h,?_⟩
    have ht := hp.dvd_of_dvd_pow (n:=2) (he ▸ dvd_mul_of_dvd_left h F)
    obtain ⟨c,hc⟩ := h
    obtain ⟨f,hf⟩ := hd ⟨_,hc⟩
    obtain ⟨u,hu⟩ := ht
    have hcf : IsCoprime c f := by
      let g : ℤ := Int.gcd c f
      have hg' := hg (p*g) (hc ▸ mul_dvd_mul_left p (Int.gcd_dvd_left c f))
        (hf ▸ mul_dvd_mul_left p (Int.gcd_dvd_right c f))
      obtain ⟨k,hk⟩ := hg'
      have hu' : IsUnit g := isUnit_of_dvd_one ⟨k,by
        apply mul_left_cancel₀ hp.ne_zero
        rw [← mul_assoc, ← hk, mul_one]⟩
      have := Int.isUnit_iff.mp hu'
      unfold g at this
      rw [Int.isCoprime_iff_gcd_eq_one]; omega
    have hfu : f*c = u^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      rw [hc,hf,hu] at he
      linear_combination he
    obtain ⟨z,hz|hz⟩ := Int.sq_of_isCoprime hcf.symm hfu
    · exact ⟨z,Or.inl (by rw [hf,hz])⟩
    · exact ⟨z,Or.inr (by rw [hf,hz,mul_neg])⟩
  · have hb := hp.coprime_iff_not_dvd.mpr h
    have hc : IsCoprime b F := by
      have h1 := Int.gcd_dvd_left b F
      have h2 := hg _ h1 (Int.gcd_dvd_right b F)
      have := Int.isUnit_iff.mp (hb.isUnit_of_dvd' h2 h1)
      rw [Int.isCoprime_iff_gcd_eq_one]; omega
    exact Or.inl ⟨hb, Int.sq_of_isCoprime hc.symm ((mul_comm _ _).trans he)⟩

private theorem odd_pair {x y z : ℤ} (hc : IsCoprime x y) (h5 : IsCoprime 5 x)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (he : z^2 = x^4+50*x^2*y^2+125*y^4) : False := by
  let M := x^2+25*y^2
  have hm : 0 < M := by
    have : y ≠ 0 := by omega
    unfold M
    positivity
  have hz : z % 2 = 0 := by
    have := odd_four8 hx
    have := odd_four8 hy
    have := OddDescent.evenSq (x:=z)
    rw [mul_assoc 50] at he
    omega
  have hm2 : M % 2 = 0 := by
    have := odd_sq8 hx
    have := odd_sq8 hy
    unfold M
    omega
  have h : M^2-z^2=4*(5*5^2*y^4) := by unfold M; linear_combination -he
  have hy0 : y ≠ 0 := by omega
  obtain ⟨A,B,hA,hB,hs,ht,hp⟩ := OddDescent.halves hm (by positivity) (by omega) h
  have hM5 : IsCoprime M 5 := by
    convert (h5.symm.pow_left (m:=2)).add_mul_right_left (5*y^2) using 1; unfold M; ring
  have hMy : IsCoprime M y := by
    convert (hc.pow_left (m:=2)).add_mul_right_left (25*y) using 1; unfold M; ring
  obtain ⟨u,v,_,_,ey,es⟩ := pow4_pair (.inr rfl) hM5 hMy hy0 hs hp
  have eo : (u*v)^2 % 8 = 1 := by rw [← ey,odd_sq8 hy]
  have eo' : Odd (u*v) := Int.odd_iff.mpr (by have := OddDescent.evenSq (x:=u*v); omega)
  obtain ⟨hu,hv⟩ := Int.odd_mul.mp eo'
  have h1 := odd_four8 (Int.odd_iff.mp hu)
  have h2 := odd_four8 (Int.odd_iff.mp hv)
  have h3 := odd_sq8 hx
  have h4 := odd_sq8 hy
  unfold M at es
  rcases es with h|h
  · omega
  · linarith only [h,show 0 ≤ u^4+5*5^2*v^4 by positivity,show 0 < x^2+25*y^2 from hm]

private theorem v_even {u v x : ℤ} (hc : IsCoprime u v) (h5 : IsCoprime 5 u)
    (he : x^2 = u^4-25*u^2*v^2+125*v^4) : 2 ∣ v := by
  by_contra h
  have ho : v % 2 = 1 := by omega
  have hu : u % 2 = 0 := by
    by_contra hn
    have hu' := odd_four8 (show u % 2 = 1 by omega)
    have hv' := odd_four8 ho
    have hu2 := odd_sq8 (show u % 2 = 1 by omega)
    have hv2 := odd_sq8 ho
    have hp : u^2*v^2 % 8 = 1 := by rw [Int.mul_emod,hu2,hv2]; decide
    have := sq8 x
    rw [mul_assoc 25] at he
    omega
  let M := 4*u^2-50*v^2
  have h4 : IsCoprime (4:ℤ) 5 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have h4' : IsCoprime 4 v := (Int.prime_two.coprime_iff_not_dvd.mpr h).pow_left (m:=2)
  have hm5 : IsCoprime M 5 := by
    convert (h4.mul_left (h5.symm.pow_left (m:=2))).add_mul_left_left (-10*v^2) using 1
    unfold M; ring
  have hmv : IsCoprime M v := by
    convert (h4'.mul_left (hc.pow_left (m:=2))).add_mul_left_left (-50*v) using 1
    unfold M; ring
  have hp : (2*u^2-25*v^2+2*x)*(2*u^2-25*v^2-2*x) = 5*5^2*v^4 := by
    linear_combination -4*he
  obtain ⟨s,t,hst,hs5,ev,es⟩ := pow4_pair (.inr rfl) hm5 hmv (by omega)
    (by unfold M; ring) hp
  have eo : (s*t)^2 % 8 = 1 := by rw [← ev,odd_sq8 ho]
  have eo' : Odd (s*t) := Int.odd_iff.mpr (by have := OddDescent.evenSq (x:=s*t); omega)
  obtain ⟨hs,ht⟩ := Int.odd_mul.mp eo'
  have hs' := Int.odd_iff.mp hs
  have ht' := Int.odd_iff.mp ht
  unfold M at es
  rcases es with e|e
  · apply odd_pair (z:=2*u) hst hs5 hs' ht'
    linear_combination e + 50*ev
  · have := odd_four8 hs'
    have := odd_four8 ht'
    have := even_sq4 hu
    have := odd_sq8 ho
    omega

private theorem noEven {x y z : ℤ} (hc : IsCoprime x y)
    (he : z^2 = x^4+50*x^2*y^2+125*y^4) : x % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ x := by omega
  have hy := Int.odd_iff.mp (Int.isCoprime_two_left.mp (hc.of_isCoprime_of_dvd_left h2))
  have := odd_four8 hy
  have := even_four8 (show x % 2 = 0 by omega)
  have h4 : 4 ∣ x^2*y^2 := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h2 2) _
  have := sq8 z
  rw [mul_assoc 50] at he
  omega

-- The twist with coefficient 125 has no nontrivial primitive point.
theorem noTwist (x y z : ℤ) (hc : IsCoprime x y) (h5 : IsCoprime 5 x) (hy : y ≠ 0)
    (he : z^2 = x^4+50*x^2*y^2+125*y^4) : False := by
  have hx := odd_sq8 (noEven hc he)
  have h2 : y % 2 = 0 := by
    by_contra hn
    exact odd_pair hc h5 (noEven hc he) (by omega) he
  obtain ⟨hM5,hMy⟩ := p5_coprime (k:=5) (c:=1) hc h5
  have hm : (x^2 + 1*5*5*y^2) % 4 = 1 := by have := even_sq4 h2; omega
  obtain ⟨u,v,huv,hu5,hyv,hs⟩ := pair_half (.inr rfl) hM5 hMy hy hm (z:=z)
    (by linear_combination -he)
  have hv : v ≠ 0 := by
    intro h; rw [h,mul_zero,zero_pow (by decide)] at hyv
    exact pow_ne_zero _ hy hyv
  have hu : x^2 = u^4-25*u^2*v^2+125*v^4 := by linear_combination hs - 25*hyv
  obtain ⟨w,rfl⟩ := v_even huv hu5 hu
  have hw := right_ne_zero_of_mul hv
  have hu2 := Int.odd_iff.mp (Int.isCoprime_two_right.mp huv.of_mul_right_left)
  obtain ⟨hN5,hNw⟩ := p5_coprime (k:=5) (c:=-2) huv.of_mul_right_right hu5
  have hn : (u^2 + -2*5*5*w^2) % 4 = 1 := by
    have := odd_sq8 hu2
    have : 2 ∣ w := by
      by_contra h
      have hwo := odd_sq8 (show w % 2 = 1 by omega)
      have hu' := odd_four8 hu2
      have h2' : u^2*w^2 % 8 = 1 := by rw [Int.mul_emod,odd_sq8 hu2,hwo]; decide
      rw [show x^2 = u^4-100*(u^2*w^2)+2000*w^4 by linear_combination hu] at hx
      omega
    have := even_sq4 (x:=w) (by omega)
    omega
  obtain ⟨s,t,hst,hs5,hwt,he'⟩ := pair_half (.inr rfl) hN5 hNw hw hn (z:=x)
    (by linear_combination -hu)
  have ht : t ≠ 0 := by
    intro h; rw [h,mul_zero,zero_pow (by decide)] at hwt
    exact pow_ne_zero _ hw hwt
  have hnext : u^2 = s^4+50*s^2*t^2+125*t^4 := by linear_combination he' + 50*hwt
  have hlt : t.natAbs < y.natAbs := by
    have hd : 2*t ∣ y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyv with e|e <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwt with f|f <;> rw [e,f] <;>
        first | (use u*s; ring1) | (use -(u*s); ring1)
    have := Int.natAbs_le_of_dvd_ne_zero hd hy
    rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] at this
    have := Int.natAbs_pos.mpr ht
    omega
  exact noTwist s t u hst hs5 ht hnext
termination_by y.natAbs

theorem quinticReduction {m n y : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hc : IsCoprime m n) (ho : (m+n) % 2 = 1)
    (he : m*(m^4+10*m^2*n^2+5*n^4) = y^2) :
    IsCoprime y 10 ∧ ∃ s u v : ℤ, 0 < s ∧ IsCoprime u v ∧ IsCoprime 5 u ∧ (u*v) % 2 = 0 ∧
      u*v ≠ 0 ∧ m = s^2 ∧ n^2 = (u*v)^2 ∧ s^4 = u^4-5*u^2*v^2+5*v^4 := by
  have hF : 0 < m^4+10*m^2*n^2+5*n^4 := by positivity
  have hg (d : ℤ) (hd : d ∣ m) (hf : d ∣ m^4+10*m^2*n^2+5*n^4) : d ∣ 5 := by
    apply ((hc.of_isCoprime_of_dvd_left hd).pow_right (n:=4)).dvd_of_dvd_mul_right
    convert dvd_sub hf (dvd_mul_of_dvd_left hd (m^3+10*m*n^2)) using 1
    ring
  have hd (h : 5 ∣ m) : 5 ∣ m^4+10*m^2*n^2+5*n^4 := by
    exact dvd_add (dvd_add (dvd_pow h (by decide))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)) (dvd_mul_right _ _)
  rcases signed_split pFive hg hd he with ⟨h5,z,hz⟩|⟨h5,z,hz⟩
  · have hz' := hz.resolve_right (by nlinarith [sq_nonneg z])
    have hcF : IsCoprime m (m^4+10*m^2*n^2+5*n^4) := by
      convert (h5.symm.mul_right (hc.pow_right (n:=4))).add_mul_right_right
        (m^3+10*m*n^2) using 1
      ring
    obtain ⟨s,hs,es⟩ := OddDescent.sqFactor hm hcF he
    have hm2 : m % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ m := by omega
      have hn2 : n % 2 = 1 := by omega
      have := odd_four8 hn2
      have := even_four8 (show m % 2 = 0 by omega)
      have h4 : 4 ∣ m^2*n^2 := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h2 2) _
      have := sq8 z
      rw [mul_assoc 10] at hz'
      omega
    have hn2 : n % 2 = 0 := by omega
    obtain ⟨hM5,hMn⟩ := p5_coprime (k:=1) (c:=1) hc h5
    have hM : (m^2+1*5*1*n^2) % 4 = 1 := by
      have := odd_sq8 hm2
      have := even_sq4 hn2
      omega
    obtain ⟨u,v,huv,hu5,ev,ef⟩ := pair_half (.inl rfl) hM5 hMn hn.ne' hM (z:=z)
      (by linear_combination hz')
    have hv : u*v ≠ 0 := by intro h; rw [h] at ev; nlinarith
    have h2 : (u*v) % 2 = 0 := by
      have := OddDescent.evenSq (x:=u*v)
      have := OddDescent.evenSq (x:=n)
      omega
    have hm2' := Int.isCoprime_two_left.mpr (Int.odd_iff.mpr hm2)
    have h10 : IsCoprime 10 m := hm2'.mul_left h5
    have hF2 : IsCoprime 2 (m^4+10*m^2*n^2+5*n^4) := by
      obtain ⟨w,hw⟩ := (show 2 ∣ n^4 from dvd_pow (by omega) (by decide))
      convert (hm2'.pow_right (n:=4)).add_mul_left_right (5*m^2*n^2+5*w) using 1
      linear_combination 5*hw
    have hF5 : IsCoprime 5 (m^4+10*m^2*n^2+5*n^4) := by
      convert (h5.pow_right (n:=4)).add_mul_left_right (2*m^2*n^2+n^4) using 1
      ring
    have hprod := h10.mul_right (hF2.mul_left hF5)
    rw [he,sq] at hprod
    refine ⟨hprod.of_mul_right_left.symm,s,u,v,hs,huv,hu5,h2,hv,es,ev,?_⟩
    rw [es] at ef
    linear_combination ef-5*ev
  · have hz' := hz.resolve_right (by nlinarith [sq_nonneg z])
    obtain ⟨r,rfl⟩ := h5
    exfalso
    apply noTwist n r z hc.of_mul_left_right.symm hc.of_mul_left_left (by omega)
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination -hz'

theorem parameters {a b y : ℤ} (h : TwiceSquare a b y 5) :
    IsCoprime y 10 ∧ ∃ m n s u v : ℤ, a = m+n ∧ b = m-n ∧ 0 < n ∧
      0 < s ∧ IsCoprime u v ∧ IsCoprime 5 u ∧ (u*v) % 2 = 0 ∧
      u*v ≠ 0 ∧ m = s^2 ∧ n^2 = (u*v)^2 ∧ s^4 = u^4-5*u^2*v^2+5*v^4 := by
  have ho := Int.odd_iff.mp h.oddA
  have hb := Int.odd_iff.mp (Int.isCoprime_two_left.mp h.by2.of_mul_right_left.symm)
  have ha := h.order
  have := le_abs_self b
  have := neg_le_abs b
  obtain ⟨m,hm⟩ := (show 2 ∣ a+b by omega)
  obtain ⟨n,hn⟩ := (show 2 ∣ a-b by omega)
  have ea : a = m+n := by omega
  have eb : b = m-n := by omega
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hc : IsCoprime m n := by
    obtain ⟨r,t,hert⟩ := h.ab
    exact ⟨r+t,r-t,by rw [ea,eb] at hert; linear_combination hert⟩
  have he : m*(m^4+10*m^2*n^2+5*n^4) = y^2 := by
    have e := h.eqn
    rw [ea,eb] at e
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination e
  obtain ⟨h10,s,u,v,hs,huv,hu5,h2,hv,es,ev,ef⟩ := quinticReduction hm0 hn0 hc (by omega) he
  exact ⟨h10,m,n,s,u,v,ea,eb,hn0,hs,huv,hu5,h2,hv,es,ev,ef⟩

theorem ofQuartic {a b y : ℤ} (h : TwiceSquare a b y 5)
    (hQ : ∀ s u v : ℤ, 0 < s → IsCoprime u v → IsCoprime 5 u → (u*v) % 2 = 0 →
      u*v ≠ 0 → s^4 = u^4-5*u^2*v^2+5*v^4 → s = 1 ∧ (u*v)^2 = 4) :
    a = 3 ∧ b = -1 ∧ y = 11 := by
  obtain ⟨_,m,n,s,u,v,ea,eb,hn0,hs,huv,hu5,h2,hv,es,ev,ef⟩ := parameters h
  obtain ⟨rfl,ep⟩ := hQ s u v hs huv hu5 h2 hv ef
  have : n = 2 := by nlinarith
  have : m = 1 := by norm_num at es; exact es
  have ea' : a = 3 := by omega
  have eb' : b = -1 := by omega
  have e := h.eqn
  rw [ea',eb'] at e
  exact ⟨ea',eb',by nlinarith [h.large]⟩


-- A second descent.  Normalise the dyadic denominator before splitting
-- the two conjugate factors of discriminant five.
theorem secondSplit {x w z : ℤ} (hc : IsCoprime x w) (h5 : IsCoprime 5 x)
    (hw : w ≠ 0) (ho : x % 2 = 1 ∨ 4 ∣ x)
    (he : z^4 = x^4-20*x^2*w^2+80*w^4) :
    ∃ a b : ℤ, IsCoprime a b ∧ IsCoprime 5 a ∧ w^2 = (a*b)^2 ∧
      x^2 = a^4+10*a^2*b^2+5*b^4 ∧ (z^2 = a^4-5*b^4 ∨ z^2 = 5*b^4-a^4) := by
  let M := x^2 - 10*w^2
  have hM5 : IsCoprime M 5 := by
    convert (h5.symm.pow_left (m := 2)).add_mul_right_left (-2*w^2) using 1
    unfold M; ring
  have hMw : IsCoprime M w := by
    convert (hc.pow_left (m := 2)).add_mul_right_left (-10*w) using 1
    unfold M; ring
  have hdiff : M^2 - (z^2)^2 = 20*w^4 := by unfold M; linear_combination -he
  have hpar : M % 2 = z^2 % 2 := by
    have := OddDescent.evenSq (x := M)
    have := OddDescent.evenSq (x := z^2)
    omega
  obtain ⟨A,hA⟩ := (show 2 ∣ M+z^2 by omega)
  obtain ⟨B,hB⟩ := (show 2 ∣ M-z^2 by omega)
  have hp : A*B = 5*1^2*w^4 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hdiff - (M-z^2)*hA - 2*A*hB
  obtain ⟨a,b,hab,ha,ew,hs⟩ := pow4_pair (.inl rfl) hM5 hMw hw (by omega) hp
  have hm : M = a^4 + 5*b^4 := by
    norm_num at hs
    apply hs.resolve_right
    have := fourth8 a
    have := fourth8 b
    unfold M
    rcases ho with h|⟨k,rfl⟩
    · have h1 := odd_sq8 h
      have h2 := sq8 w
      by_cases h3 : w % 2 = 1
      · have h4 := odd_four8 h
        have h5' := odd_sq8 h3
        have h6 : x^2*w^2 % 8 = 1 := by rw [Int.mul_emod,h1,h5']; decide
        have := fourth8 z
        rw [mul_assoc 20] at he
        omega
      · have h4 := even_sq4 (show w % 2 = 0 by omega)
        omega
    · have hw' := odd_sq8 (Int.odd_iff.mp (Int.isCoprime_two_left.mp
        (hc.of_isCoprime_of_dvd_left (show 2 ∣ 4*k from dvd_mul_of_dvd_left (by decide) _))))
      rw [mul_pow]
      omega
  refine ⟨a,b,hab,ha,ew,?_,?_⟩
  · unfold M at hm
    linear_combination hm+10*ew
  · have ez : (z^2)^2 = (a^4-5*b^4)^2 := by
      rw [hm, show w^4=(w^2)^2 by ring, ew] at hdiff
      linear_combination -hdiff
    rw [← neg_sub (a^4) (5*b^4)] 
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ez

theorem secondDescent {s u v : ℤ} (huv : IsCoprime u v) (hu5 : IsCoprime 5 u)
    (heven : (u*v) % 2 = 0) (hne : u*v ≠ 0) (he : s^4 = u^4-5*u^2*v^2+5*v^4) :
    ∃ d a b : ℤ, (d = 1 ∨ d = 2) ∧ IsCoprime a b ∧ IsCoprime 5 a ∧
      (d*v)^2 = 4*(a*b)^2 ∧ (d*u)^2 = a^4 + 10*a^2*b^2 + 5*b^4 ∧
      ((d*s)^2 = a^4-5*b^4 ∨ (d*s)^2 = 5*b^4-a^4) := by
  by_cases hv : 2 ∣ v
  · obtain ⟨w,rfl⟩ := hv
    have ho := Int.odd_iff.mp (Int.isCoprime_two_right.mp huv.of_mul_right_left)
    obtain ⟨a,b,hab,ha,ew,hx,hz⟩ := secondSplit (z:=s) huv.of_mul_right_right hu5
      (right_ne_zero_of_mul (right_ne_zero_of_mul hne)) (.inl ho) (by linear_combination he)
    exact ⟨1,a,b,.inl rfl,hab,ha,by rw [one_mul,mul_pow,ew]; ring,
      by rwa [one_mul], by simpa only [one_mul] using hz⟩
  · have hu : 2 ∣ u := (Int.prime_two.dvd_or_dvd (show 2 ∣ u*v by omega)).resolve_right hv
    have hc := (Int.prime_two.coprime_iff_not_dvd.mpr hv).mul_left huv
    have h5 : IsCoprime (5:ℤ) 2 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨a,b,hab,ha,ew,hx,hz⟩ := secondSplit (z:=2*s) hc (h5.mul_right hu5)
      (right_ne_zero_of_mul hne) (.inr (mul_dvd_mul_left 2 hu)) (by linear_combination 16*he)
    exact ⟨2,a,b,.inr rfl,hab,ha,by rw [mul_pow,ew]; ring,hx,hz⟩


-- Extract the square root of X+5+2√5 by a coprime splitting.
theorem thirdSplit {a b x : ℤ} (hc : IsCoprime a b) (h5 : IsCoprime 5 a) (hb : b ≠ 0)
    (hx : x^2 = a^4+10*a^2*b^2+5*b^4) :
    ∃ c e : ℤ, b^2 = (c*e)^2 ∧ a^2+5*b^2 = c^4+5*e^4 := by
  let M := a^2+5*b^2
  have hm : 0 < M := by unfold M; positivity
  have hm5 : IsCoprime M 5 := by
    convert (h5.symm.pow_left (m:=2)).add_mul_right_left (b^2) using 1
    unfold M; ring
  have hmb : IsCoprime M b := by
    convert (hc.pow_left (m:=2)).add_mul_right_left (5*b) using 1
    unfold M; ring
  have hd : M^2-x^2 = 4*(5*1^2*b^4) := by unfold M; linear_combination -hx
  have ho : (M-x) % 2 = 0 := by
    have := OddDescent.evenSq (x := M)
    have := OddDescent.evenSq (x := x)
    omega
  obtain ⟨A,B,_,_,hs,_,hp⟩ := OddDescent.halves hm (by positivity) ho hd
  obtain ⟨c,e,_,_,hce,hM⟩ := pow4_pair (.inl rfl) hm5 hmb hb hs hp
  norm_num at hM
  exact ⟨c,e,hce,hM.resolve_right (by nlinarith [show 0 ≤ c^4+5*e^4 by positivity])⟩

theorem onElliptic {a b x z : ℤ} (hc : IsCoprime a b) (h5 : IsCoprime 5 a) (hb : b ≠ 0)
    (hx : x^2 = a^4+10*a^2*b^2+5*b^4) (hz : z^2 = a^4-5*b^4 ∨ z^2 = 5*b^4-a^4) :
    let X := ((a:ℚ)/b)^2
    IsSquare |X^2-5| ∧ ∃ P Q : ℚ, P^2+5*Q^2 = |X^2-5| * (X+5) ∧ P*Q = |X^2-5| := by
  intro X
  obtain ⟨c,e,hb2,hm⟩ := thirdSplit hc h5 hb hx
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have h2 : |X^2-5| = (z:ℚ)^2/b^4 := by
    have e : |(a:ℚ)^4-5*b^4|=(z:ℚ)^2 := by
      rcases hz with h|h
      · rw [← show (z:ℚ)^2=(a:ℚ)^4-5*b^4 by exact_mod_cast h, abs_sq]
      · rw [abs_sub_comm, ← show (z:ℚ)^2=5*(b:ℚ)^4-a^4 by exact_mod_cast h, abs_sq]
    rw [show X^2-5 = ((a:ℚ)^4-5*b^4)/b^4 by unfold X; field_simp,
      abs_div,e,abs_of_nonneg (show 0 ≤ (b:ℚ)^4 by positivity)]
  have hm' : (a:ℚ)^2+5*b^2=c^4+5*(e:ℚ)^4 := by exact_mod_cast hm
  have hb2' : (b:ℚ)^2=((c:ℚ)*e)^2 := by exact_mod_cast hb2
  rw [h2]
  refine ⟨⟨(z:ℚ)/b^2,by ring⟩,(z:ℚ)*c^2/b^3,(z:ℚ)*e^2/b^3,?_⟩
  unfold X
  constructor
  · field_simp
    linear_combination -(z:ℚ)^2*hm'
  · field_simp
    linear_combination -(z:ℚ)^2*hb2'
theorem ofElliptic (hE : EllipticBound) {s u v : ℤ} (hs : 0 < s)
    (huv : IsCoprime u v) (hu5 : IsCoprime 5 u) (heven : (u*v) % 2 = 0)
    (hne : u*v ≠ 0) (he : s^4 = u^4-5*u^2*v^2+5*v^4) :
    s = 1 ∧ (u*v)^2 = 4 := by
  obtain ⟨d,a,b,hd,hab,ha5,ev,eu,es⟩ := secondDescent huv hu5 heven hne he
  have hv := right_ne_zero_of_mul hne
  have h0 : a*b ≠ 0 := by
    intro h
    rw [h] at ev
    norm_num at ev
    omega
  obtain ⟨h2,P,Q,hP,hQ⟩ := onElliptic hab ha5 (right_ne_zero_of_mul h0) eu es
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h0
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h0
  have e := (hE (((a:ℚ)/b)^2) P Q (pow_ne_zero 2 (div_ne_zero ha' hb'))
    ⟨(a:ℚ)/b,sq _⟩ h2 hP hQ).symm
  rw [div_pow,eq_div_iff (pow_ne_zero 2 (show (b:ℚ) ≠ 0 by exact_mod_cast right_ne_zero_of_mul h0)),
    one_mul] at e
  have ee : b^2 = a^2 := by exact_mod_cast e
  have hb : b^2 = 1 := by
    have h : b ∣ a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with h|h
      · rw [h]
      · rw [h]; simp
    rcases Int.isUnit_iff.mp (hab.isUnit_of_dvd' h (dvd_refl b)) with h|h <;> rw [h] <;> norm_num
  have ha := ee.symm.trans hb
  rw [show a^4=(a^2)^2 by ring, show b^4=(b^2)^2 by ring,ha,hb] at eu es
  rw [mul_pow a,ha,hb] at ev
  rcases hd with rfl|rfl <;> norm_num [mul_pow] at eu es ev
  · have : u^2 = 16 := by omega
    have : v^2 = 4 := by omega
    have := OddDescent.evenSq (x:=u)
    have := OddDescent.evenSq (x:=v)
    have : 2 ∣ u := by omega
    have := Int.odd_iff.mp (Int.isCoprime_two_left.mp (huv.of_isCoprime_of_dvd_left this))
    omega
  · rw [mul_pow]
    exact ⟨by have := sq_nonneg s; omega, by rw [show u^2 = 4 by omega]; rcases ev with rfl|rfl <;> decide⟩

end OddFive

theorem twiceFive {a b y : ℤ} (h : TwiceSquare a b y 5) :
    a = 3 ∧ b = -1 ∧ y = 11 := by
  apply OddFive.ofQuartic h
  exact fun _ _ _ => OddFive.ofElliptic OddFive.rationalPoints

theorem twiceSix {a b y : ℤ} (h : TwiceSquare a b y 6) : False := by
  exact OddDescent.sixth h

theorem twiceNine {a b y : ℤ} (h : TwiceSquare a b y 9) : False := by
  exact OddNine.ninth h

-- The sixth-power difference has a separate elliptic quotient.
theorem sixMinusMordell {X Y : ℚ} (h : Y^2 = X^3-8) : Y = 0 := by
  by_contra hy
  have hx : 0 < X-2 := by
    have h' : 0 < (X-2)*((X+1)^2+3) := by
      rw [show (X-2)*((X+1)^2+3) = Y^2 by linear_combination -h]
      exact sq_pos_of_ne_zero hy
    exact pos_of_mul_pos_left h' (by positivity)
  exact OddDescent.translated (Y:=Y) hx (by linear_combination h)

private theorem sixMinus {a b y : ℕ} (hb : 0 < b) (hy : 1 < y)
    (h : a^6 = b^6 + 2*y^2) : False := by
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have he : (a:ℚ)^6 = (b:ℚ)^6 + 2*(y:ℚ)^2 := by exact_mod_cast h
  have ht : (4*(y:ℚ)/(b:ℚ)^3)^2 = (2*(a:ℚ)^2/(b:ℚ)^2)^3 - 8 := by
    field_simp
    linear_combination -8 * he
  exact (show 4*(y:ℚ)/(b:ℚ)^3 ≠ 0 by positivity) (sixMinusMordell ht)

private theorem twiceCoprime {x z y : ℤ} {n : ℕ} (hn : 0 < n)
    (hc : IsCoprime x z) (he : x^n + z^n = 2*y^2) : IsCoprime x (2*y) := by
  have hp : IsCoprime (x^n) (z^n) := hc.pow
  have h : IsCoprime (x^n) (2*y^2) := by
    rw [← he]
    simpa only [mul_one] using hp.mul_add_left_right 1
  rw [IsCoprime.pow_left_iff hn, sq, ← mul_assoc] at h
  exact h.of_mul_right_left

theorem odd_reduction {a b n y : ℕ} (hn : n = 6 ∨ n = 9 ∨ (Nat.Prime n ∧ 5 ≤ n))
    (hc : Nat.Coprime a b) (ha : Odd a) (hb : Odd b) (hy : 1 < y)
    (hlt : b^n < a^n) (he : a^n+b^n = 2*y^2 ∨ a^n = b^n+2*y^2) :
    Nat.Prime n ∧ ∃ t : ℤ, |t| = (b:ℤ) ∧ TwiceSquare a t y n := by
  have hn' : 0 < n := by omega
  have hb' : 0 < b := by have := Nat.odd_iff.mp hb; omega
  have hba : b < a := lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_left h n)
  have hp : IsCoprime (a:ℤ) (b:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using hc
  have aux (t : ℤ) (ht : |t| = (b:ℤ)) (hcop : IsCoprime (a:ℤ) t)
      (h : (a:ℤ)^n + t^n = 2*(y:ℤ)^2) : Nat.Prime n ∧ ∃ w : ℤ, |w| = (b:ℤ) ∧ TwiceSquare a w y n := by
    have hs : TwiceSquare (a:ℤ) t (y:ℤ) n :=
      ⟨by omega, by intro ht0; rw [ht0, abs_zero] at ht; omega, by omega, hcop, by exact_mod_cast ha,
        twiceCoprime hn' hcop h, twiceCoprime hn' hcop.symm ((add_comm _ _).trans h), h⟩
    rcases hn with rfl | rfl | ⟨hp', _⟩
    · exact (twiceSix hs).elim
    · exact (twiceNine hs).elim
    · exact ⟨hp', t, ht, hs⟩
  rcases he with h | h
  · exact aux b (abs_of_nonneg (by positivity)) hp (by exact_mod_cast h)
  · by_cases h6 : n = 6
    · subst n
      exact (sixMinus hb' hy h).elim
    have ho : Odd n := by
      rcases hn with h | rfl | ⟨hp', hl⟩
      · contradiction
      · decide
      · exact hp'.odd_of_ne_two (by omega)
    apply aux (-(b:ℤ)) (by rw [abs_neg, abs_of_nonneg (by positivity : (0:ℤ) ≤ b)]) hp.neg_right
    rw [ho.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm]
    exact_mod_cast h

end FctQuarticProof
