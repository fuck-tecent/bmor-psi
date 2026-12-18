import Mathlib
import Conjectures.Goldbach.FctCube8.P05
import Conjectures.Goldbach.FctCube9.APDescent
import Conjectures.Goldbach.FctCube9.AP3Strict
import Conjectures.Goldbach.FctQuartic.Part7Field
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.
namespace FctQuarticProof

namespace DyadicFive

open NumberField DyadicFive.Field

-- A common divisor of the linear and quartic factors can only lie over 5.
-- But a multiple of 5 on the right would give a solution modulo 25.
private theorem fiveFree {x y t : ℤ} (hc : IsCoprime x y) (he : x^5+8*y^5=t^2) :
    IsCoprime t 5 := by
  have hf (a : ℤ) : a^5 % 25 = 0 ∨ a^5 % 25 = 1 ∨ a^5 % 25 = 7 ∨
      a^5 % 25 = 18 ∨ a^5 % 25 = 24 := by
    rw [((Int.mod_modEq a 25).pow 5).symm.eq]
    have h0 := Int.emod_nonneg a (by decide : (25:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 25)
    interval_cases a % 25 <;> decide
  apply (p5.coprime_iff_not_dvd.mpr _).symm
  rintro ⟨k,rfl⟩
  rw [mul_pow] at he
  have hx := hf x
  have hy := hf y
  exact p5.not_isUnit (hc.isUnit_of_dvd'
    (p5.dvd_of_dvd_pow (n:=5) (by omega)) (p5.dvd_of_dvd_pow (n:=5) (by omega)))

noncomputable def quartic (x y : 𝓞 K) : 𝓞 K :=
  x^4-x^3*y+x^2*y^2-x*y^3+y^4

private theorem factors {x y t : ℤ} (hc : IsCoprime x (2*y)) (he : x^5+8*y^5=t^2) :
    let L := (x:𝓞 K)+y*A^3
    let Q := quartic x (y*A^3)
    L*Q=(t:𝓞 K)^2 ∧ IsCoprime L Q := by
  intro L Q
  have prod : L*Q=(t:𝓞 K)^2 := by
    have h : (x:𝓞 K)^5+8*(y:𝓞 K)^5=(t:𝓞 K)^2 := by exact_mod_cast he
    have hA : (A^3)^5=8 := by rw [←pow_mul, mul_comm, pow_mul, A_relation]; norm_num
    unfold L Q quartic
    linear_combination h + (y:𝓞 K)^5*hA
  have h5 : IsCoprime (t:𝓞 K) 5 := by
    simpa using (fiveFree hc.of_mul_right_right he).map (Int.castRingHom (𝓞 K))
  have hL5 : IsCoprime L 5 :=
    (h5.pow_left (m:=2)).of_isCoprime_of_dvd_left ⟨Q,prod.symm⟩
  have hA : IsCoprime (x:𝓞 K) A := by
    apply (IsCoprime.pow_right_iff (by decide : 0 < 5)).mp
    rw [A_relation]
    simpa using hc.of_mul_right_left.map (Int.castRingHom (𝓞 K))
  have hy : IsCoprime (x:𝓞 K) (y:𝓞 K) := hc.of_mul_right_right.map (Int.castRingHom (𝓞 K))
  have hLx : IsCoprime L (x:𝓞 K) := by
    simpa [L, add_comm] using (hy.mul_right (hA.pow_right (n:=3))).symm.add_mul_left_left 1
  refine ⟨prod,?_⟩
  let X := (x:𝓞 K)
  let Y := (y:𝓞 K)*A^3
  have hsub : Q = 5*X^4 + L*(Y^3-2*X*Y^2+3*X^2*Y-4*X^3) := by
    unfold L Q X Y quartic
    ring
  rw [hsub]
  exact (hL5.mul_right hLx.pow_right).add_mul_left_right _

private theorem squareTest {p q r s t : ℤ}
    (h : IsSquare ((p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4)) :
    p % 4 ≤ 1 ∧ 2 ∣ q ∧ 2 ∣ s := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  refine ⟨?_,sq_parity z hz⟩
  obtain ⟨i,j,k,l,m,rfl⟩ := integralCoordinates z
  have h' := coordinates_unique A_relation
    (p:=p-(i^2+4*j*m+4*k*l)) (q:=q-2*(i*j+2*k*m+l^2))
    (r:=r-(2*i*k+j^2+4*l*m)) (s:=s-2*(i*l+j*k+m^2)) (t:=t-(2*i*m+2*j*l+k^2))
    (by
      push_cast
      linear_combination hz + ((m:𝓞 K)^2*A^3+(2*k*m+l^2:𝓞 K)*A+
        (2*j*m+2*k*l:𝓞 K)+2*l*m*A^2)*A_relation)
  have hi : i^2 % 4 ≤ 1 := by
    rw [((Int.mod_modEq i 4).pow 2).symm.eq]
    have h0 := Int.emod_nonneg i (by decide : (4:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos i (by decide : (0:ℤ) < 4)
    interval_cases i % 4 <;> decide
  rw [mul_assoc 4,mul_assoc 4] at h'
  omega

-- Of the eight unit classes only 1 and f survive. Parity of y
-- determines which of these two occurs.
private theorem select {x y : ℤ} (hx : x % 4 = 1) {d : 𝓞 K}
    (hd : d=1 ∨ d= -1 ∨ d=e ∨ d= -e ∨ d=f ∨ d= -f ∨ d=e*f ∨ d= -(e*f))
    (hs : IsSquare (d*((x:𝓞 K)+y*A^3))) : (d=1 ∧ 2 ∣ y) ∨ (d=f ∧ ¬ 2 ∣ y) := by
  have test (p q r s t : ℤ)
      (h : (p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4 = d*((x:𝓞 K)+y*A^3)) :=
    squareTest (h.symm ▸ hs : IsSquare ((p:𝓞 K)+q*A+r*A^2+s*A^3+t*A^4))
  rcases hd with h|h|h|h|h|h|h|h
  · have ht := test x 0 0 y 0 (by rw [h]; push_cast; ring)
    exact .inl ⟨h,ht.2.2⟩
  · have := test (-x) 0 0 (-y) 0 (by rw [h]; push_cast; ring)
    omega
  · have := test (-x) x 0 (-y) y (by rw [h]; unfold e; push_cast; ring)
    omega
  · have := test x (-x) 0 y (-y) (by rw [h]; unfold e; push_cast; ring)
    omega
  · have := test (2*y-x) (2*y) x (x-y) 0 (by
      rw [h]; unfold f; push_cast
      linear_combination -(y:𝓞 K)*(A+1)*A_relation)
    exact .inr ⟨h,by omega⟩
  · have := test (x-2*y) (-2*y) (-x) (y-x) 0 (by
      rw [h]; unfold f; push_cast
      linear_combination (y:𝓞 K)*(A+1)*A_relation)
    omega
  · have := test (x-2*y) (-x) (2*y-x) y (x-y) (by
      rw [h]; unfold e f; push_cast
      linear_combination -(y:𝓞 K)*(A^2-1)*A_relation)
    omega
  · have := test (2*y-x) x (x-2*y) (-y) (y-x) (by
      rw [h]; unfold e f; push_cast
      linear_combination (y:𝓞 K)*(A^2-1)*A_relation)
    omega

private theorem twist {L Q t : 𝓞 K} (hc : IsCoprime L Q) (hm : L*Q=t^2) :
    ∃ d : 𝓞 K, (d=1 ∨ d= -1 ∨ d=e ∨ d= -e ∨ d=f ∨ d= -f ∨ d=e*f ∨ d= -(e*f)) ∧
      IsSquare (d*L) := by
  let := quintic_pid
  obtain ⟨z,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc hm
  obtain ⟨w,hw⟩ := unit_cases u u.isUnit
  have aux (d : 𝓞 K) (hh : (u:𝓞 K)=d*w^2) : IsSquare (d*L) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨d*w*z,?_⟩
    rw [←hu,hh]
    ring
  rcases hw with h|h|h|h|h|h|h|h
  · exact ⟨1,by tauto,aux 1 (by simpa using h)⟩
  · exact ⟨-1,by tauto,aux (-1) (by simpa using h)⟩
  · exact ⟨e,by tauto,aux e h⟩
  · exact ⟨-e,by tauto,aux (-e) (by simpa using h)⟩
  · exact ⟨f,by tauto,aux f h⟩
  · exact ⟨-f,by tauto,aux (-f) (by simpa using h)⟩
  · exact ⟨e*f,by tauto,aux (e*f) h⟩
  · exact ⟨-(e*f),by tauto,aux (-(e*f)) (by simpa using h)⟩

-- A pair of square conditions over the pure quintic field.
def OnCover (x y : ℤ) : Prop :=
  let d := if 2 ∣ y then (1 : 𝓞 K) else f
  IsSquare (d*((x:𝓞 K)+y*A^3)) ∧ IsSquare (d*quartic x (y*A^3))

theorem covers {x y t : ℤ} (hc : IsCoprime x (2*y)) (ht : t ≠ 0)
    (he : x^5+8*y^5=t^2) : x % 8 = 1 ∧ IsCoprime t 5 ∧ OnCover x y := by
  have ho := Int.prime_two.coprime_iff_not_dvd.mp hc.of_mul_right_left.symm
  have hx : x^5 % 8=x % 8 := by
    rw [((Int.mod_modEq x 8).pow 5).symm.eq]
    rcases (show x % 8=1 ∨ x % 8=3 ∨ x % 8=5 ∨ x % 8=7 by omega) with h|h|h|h <;>
      rw [h] <;> decide
  have ht8 : t^2 % 8=1 := by
    have := FctCube9.AP.mod2_sq t
    rw [((Int.mod_modEq t 8).pow 2).symm.eq]
    rcases (show t % 8=1 ∨ t % 8=3 ∨ t % 8=5 ∨ t % 8=7 by omega) with h|h|h|h <;>
      rw [h] <;> decide
  refine ⟨by omega,fiveFree hc.of_mul_right_right he,?_⟩
  obtain ⟨hprod,hco⟩ := factors hc he
  obtain ⟨d,hd,hs⟩ := twist hco hprod
  have hsel := select (by omega : x % 4=1) hd hs
  have hd0 : d ≠ 0 := hsel.elim (fun h => h.1.symm ▸ one_ne_zero)
      (fun h => h.1.symm ▸ f_unit.ne_zero)
  have hL : (x:𝓞 K)+y*A^3 ≠ 0 :=
    left_ne_zero_of_mul (hprod ▸ (pow_ne_zero 2 (show (t:𝓞 K) ≠ 0 by exact_mod_cast ht)) :
      ((x:𝓞 K)+y*A^3)*quartic x (y*A^3) ≠ 0)
  have hd' : (if 2 ∣ y then (1 : 𝓞 K) else f)=d := by
    rcases hsel with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [h]
  unfold OnCover
  rw [hd']
  let := quintic_pid
  refine ⟨hs,IsSquare.of_mul_right (mul_ne_zero hd0 hL) ?_ hs⟩
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨d*(t:𝓞 K),?_⟩
  rw [mul_pow,←hprod]
  ring

-- The remaining point classification is needed only off the diagonal.
def PointBound : Prop := ∀ x y : ℤ, IsCoprime x (2*y) → x % 8=1 → y ≠ 0 →
  OnCover x y → x=y

theorem signed_cover {a b y : ℕ} (hc : Nat.Coprime a b) (ha : Odd a)
    (hb : 0 < b) (hy : 1 < y)
    (he : a^5 + 8*b^5 = y^2 ∨ a^5 = y^2 + 8*b^5 ∨ 8*b^5 = y^2 + a^5) :
    IsCoprime (y:ℤ) 10 ∧ ∃ r s : ℤ, |r| = (a:ℤ) ∧ |s| = (b:ℤ) ∧ IsCoprime r (2*s) ∧
      r % 8 = 1 ∧ s ≠ 0 ∧ OnCover r s ∧ r^5 + 8*s^5 = (y:ℤ)^2 := by
  have hcp : IsCoprime (a:ℤ) (2*(b:ℤ)) := by
    exact_mod_cast (ha.coprime_two_right.mul_right hc).cast (R := ℤ)
  obtain ⟨r,s,hr,hs,hrc,ee⟩ :
      ∃ r s : ℤ, |r| = (a:ℤ) ∧ |s| = (b:ℤ) ∧ IsCoprime r (2*s) ∧
        r^5+8*s^5=(y:ℤ)^2 := by
    rcases he with h|h|h
    · exact ⟨a,b,by simp,by simp,hcp,by exact_mod_cast h⟩
    · have h' : (a:ℤ)^5=(y:ℤ)^2+8*(b:ℤ)^5 := by exact_mod_cast h
      exact ⟨a,-(b:ℤ),by simp,by simp,by rw [mul_neg]; exact hcp.neg_right,
        by linear_combination h'⟩
    · have h' : 8*(b:ℤ)^5=(y:ℤ)^2+(a:ℤ)^5 := by exact_mod_cast h
      exact ⟨-(a:ℤ),b,by simp,by simp,hcp.neg_left,by linear_combination h'⟩
  obtain ⟨hr8,hy5,hcov⟩ := covers hrc (by omega : (y:ℤ) ≠ 0) ee
  have hy2 : IsCoprime (y:ℤ) 2 := by
    apply Int.isCoprime_two_right.mpr
    rw [Int.odd_iff, ← FctCube9.AP.mod2_sq, ← ee]
    have h : r^5 % 2 = 1 := by
      rw [((Int.mod_modEq r 2).pow 5).symm.eq, show r % 2 = 1 by omega]; decide
    omega
  exact ⟨hy2.mul_right hy5,r,s,hr,hs,hrc,hr8,by intro h; simp [h] at hs; omega,hcov,ee⟩

theorem of_points (bounds : PointBound) {a b y : ℕ} (hc : Nat.Coprime a b) (ha : Odd a)
    (hb : 0 < b) (hy : 1 < y)
    (he : a^5 + 8*b^5 = y^2 ∨ a^5 = y^2 + 8*b^5 ∨ 8*b^5 = y^2 + a^5) :
    a = 1 ∧ b = 1 ∧ y = 3 := by
  obtain ⟨_,r,s,hr,hs,hco,hr8,hs0,hcov,ee⟩ := signed_cover hc ha hb hy he
  have hrs := bounds _ _ hco hr8 hs0 hcov
  subst s
  have hab : a = b := by omega
  subst b
  have ha1 : a = 1 := by simpa using hc.gcd_eq_one
  subst a
  norm_num at hr
  have hr1 : r = 1 := by rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hr with h|h <;> omega
  rw [hr1] at ee
  norm_num at ee ⊢
  have h9 : 9 = y^2 := by exact_mod_cast ee
  nlinarith

-- Bruin, Chabauty methods using elliptic curves, Lemma 3.8.
-- Put t = -x/(a^3*y), so that Q(t) = t^4+t^3+t^2+t+1.
-- Translate the two quartics w^2=d*Q(t) using a known point (r,v).
-- The equation below uses the monic model of the twist in Table 4.
namespace Elliptic
noncomputable section

def Q (t : K) := t^4+t^3+t^2+t+1
def twistD : K := a^2 + a^3 - 1
def center : K := -1 / a^3
def root : K := (1-a-2*a^2-a^3+a^4)/(a^3)^2

theorem a_ne : a ≠ 0 := by
  intro h
  have := a_relation
  rw [h] at this
  norm_num at this

theorem twist_ne : twistD ≠ 0 := by
  have hm : twistD * (a^4-a^3+a^2-1) = 1 := by
    unfold twistD
    linear_combination a^2*a_relation
  exact left_ne_zero_of_mul (hm.symm ▸ one_ne_zero : twistD * (a^4-a^3+a^2-1) ≠ 0)

theorem root_ne : root ≠ 0 := by
  apply div_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ a_ne))
  intro h
  have hm : (1-a-2*a^2-a^3+a^4)*(1+a) = -3*a^2-3*a^3+3 := by
    linear_combination a_relation
  rw [h,zero_mul] at hm
  apply twist_ne
  unfold twistD
  linear_combination hm / 3

theorem basePoint : root^2 = twistD * Q center := by
  unfold root twistD Q center
  have := a_ne
  field_simp
  linear_combination -(a^10+a^9-2*a^7-a^6+2*a^5+4*a^4-2*a^2-a+1)*a_relation

def shift (d r : K) := d*(2*r^2+r+2)
def B (d r : K) := d*(1+2*r+3*r^2+4*r^3)
def N (d v c : K) := c^2-4*v^2*d
def M (d r v c : K) := B d r*c+2*v^2*d*(1+4*r)
def R (d r v c : K) := 4*v^2*(c+d*(1+3*r+6*r^2))-(B d r)^2
def cubic (d X : K) := X^3-5*d*X^2+5*d^2*X
def slope (d X : K) := 3*X^2-10*d*X+5*d^2

set_option maxHeartbeats 1500000 in
theorem identities (d r v c : K) (hv : v^2=d*Q r) :
    4*v^2*cubic d (c+shift d r) = (M d r v c)^2 + N d v c*R d r v c ∧
    4*v^2*slope d (c+shift d r) =
      2*M d r v c*B d r + 2*c*R d r v c + 4*v^2*N d v c := by
  unfold Q at hv
  unfold cubic slope shift M N R B
  constructor
  · linear_combination 4*d*v^2*(4*c+8*d*r^2+4*d*r+3*d)*hv
  · linear_combination 16*d*v^2*hv

theorem smooth (d X : K) (hd : d ≠ 0) (he : cubic d X = 0) (hs : slope d X = 0) :
    False := by
  apply (show 25*d^4 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
  unfold cubic at he
  unfold slope at hs
  linear_combination (-12*X+25*d)*he + (4*X^2-15*d*X+5*d^2)*hs

theorem quadratic (d r v h w c : K) (hv : v^2=d*Q r) (hw : w^2=d*Q (r+h))
    (hc : c*h^2=2*v*(w+v)+B d r*h) (hh : h ≠ 0) :
    N d v c*h^2 - 2*M d r v c*h = R d r v c := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hh)
  unfold Q at hv hw
  unfold N M R B
  unfold B at hc
  linear_combination (c*h^2+2*v*(w-v)-d*(1+2*r+3*r^2+4*r^3)*h)*hc + 4*v^2*hw - 4*v^2*hv

def Image (d r v t : K) : Prop :=
  ∃ X Y : K, Y^2 = cubic d X ∧
    let c := X - shift d r
    (N d v c ≠ 0 ∨ M d r v c ≠ 0) ∧
    (t-r)*N d v c = 2*v*Y+M d r v c ∧ (t-r)*(2*v*Y-M d r v c)=R d r v c

theorem to_image {d r v t w : K} (hd : d ≠ 0) (hv0 : v ≠ 0)
    (hv : v^2=d*Q r) (hw : w^2=d*Q t) (ht : t ≠ r) :
    Image d r v t := by
  let h := t-r
  have hh : h ≠ 0 := sub_ne_zero.mpr ht
  let c := (2*v*(w+v)+B d r*h)/h^2
  have hc : c*h^2=2*v*(w+v)+B d r*h := div_mul_cancel₀ _ (pow_ne_zero _ hh)
  have he := quadratic d r v h w c hv (by rw [show r+h=t by unfold h; ring]; exact hw) hc hh
  obtain ⟨hu,hs⟩ := identities d r v c hv
  have hreg : N d v c ≠ 0 ∨ M d r v c ≠ 0 := by
    by_contra! bad
    obtain ⟨hn,hm⟩ := bad
    have hr : R d r v c = 0 := by rw [← he,hn,hm]; ring
    have h4 : 4*v^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hv0)
    apply smooth d (c+shift d r) hd
    · apply mul_left_cancel₀ h4
      rw [hu,hm,hn]; ring
    · apply mul_left_cancel₀ h4
      rw [hs,hm,hr,hn]; ring
  let Y := (N d v c*h-M d r v c)/(2*v)
  have hy : 2*v*Y=N d v c*h-M d r v c :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hv0)
  refine ⟨c+shift d r,Y,?_,?_⟩
  · apply mul_left_cancel₀ (show 4*v^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv0))
    linear_combination (2*v*Y+N d v c*h-M d r v c)*hy + N d v c*he - hu
  · dsimp only
    rw [add_sub_cancel_right,hy]
    refine ⟨hreg,?_⟩
    change h*_ = _ ∧ h*_ = _
    exact ⟨by ring,by linear_combination he⟩

-- Checking both chart equations avoids introducing an entire fibre when
-- N vanishes. They recover a quartic point for every finite image.
theorem from_image {d r v t : K} (hv0 : v ≠ 0)
    (hv : v^2=d*Q r) (hi : Image d r v t) : ∃ w : K, w^2 = d*Q t := by
  obtain ⟨X,Y,_,_,h₁,h₂⟩ := hi
  let c := X-shift d r
  let h := t-r
  let w := (c*h^2-B d r*h-2*v^2)/(2*v)
  have hw : 2*v*w=c*h^2-B d r*h-2*v^2 :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hv0)
  have he : N d v c*h^2 - 2*M d r v c*h = R d r v c := by
    change h*N d v c = 2*v*Y+M d r v c at h₁
    change h*(2*v*Y-M d r v c) = R d r v c at h₂
    linear_combination h*h₁+h₂
  refine ⟨w,?_⟩
  rw [show t=r+h by unfold h; ring]
  apply mul_left_cancel₀ (show 4*v^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv0))
  unfold N M R B at he
  unfold B at hw
  unfold Q at hv ⊢
  linear_combination (2*v*w+c*h^2-d*(1+2*r+3*r^2+4*r^3)*h-2*v^2)*hw + h^2*he + 4*v^2*hv

theorem images_iff {d r v t : K} (hd : d ≠ 0) (hv0 : v ≠ 0)
    (hv : v^2=d*Q r) (ht : t ≠ r) :
    Image d r v t ↔ ∃ w : K, w^2=d*Q t :=
  ⟨from_image hv0 hv,fun ⟨_,hw⟩ => to_image hd hv0 hv hw ht⟩

-- The rational values in the affine chart suffice. The diagonal gives
-- t = center on the twisted curve and is handled before using Chabauty.
def RationalImages : Prop :=
  (∀ q : ℚ, Image 1 0 1 ((q:K)/a^3) → q = 0 ∨ q = -2) ∧
  (∀ q : ℚ, Image twistD center root ((q:K)/a^3) → q = -1)

theorem quartic_point {x y : ℤ} (hy : y ≠ 0) {d : 𝓞 K}
    (h : IsSquare (d * quartic x (y*A^3))) :
    ∃ w : K, w^2 = (d:K)*Q (((-(x:ℚ)/y:ℚ):K)/a^3) := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  have he := congrArg (algebraMap (𝓞 K) K) hz
  unfold quartic at he
  simp only [map_mul,map_pow,map_add,map_sub,map_intCast,
    show algebraMap (𝓞 K) K A = a from rfl] at he
  refine ⟨(z:K)/((y:K)*a^3)^2,?_⟩
  have hy' : (y:K) ≠ 0 := by exact_mod_cast hy
  have ha := a_ne
  rw [div_pow,←he]
  push_cast
  unfold Q
  field_simp
  ring

theorem of_images (hI : RationalImages) : PointBound := by
  intro x y _ hx hy cov
  let q : ℚ := -(x:ℚ)/y
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  have hq : q*(y:ℚ)= -(x:ℚ) := div_mul_cancel₀ _ hy'
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hq
    have hz' : x=0 := by exact_mod_cast neg_eq_zero.mp hq.symm
    omega
  have hq2 : q ≠ -2 := by
    intro hz
    rw [hz] at hq
    have hz' : -2*y = -x := by exact_mod_cast hq
    omega
  have hq1 : q = -1 → x = y := by
    intro hz
    rw [hz,neg_one_mul] at hq
    exact_mod_cast (neg_injective hq).symm
  have hh := cov.2
  by_cases h2 : 2 ∣ y
  · rw [ite_eq_left h2] at hh
    obtain ⟨w,hw⟩ := quartic_point hy hh
    rw [show ((1:𝓞 K):K) = (1:K) from rfl] at hw
    have ht : (q:K)/a^3 ≠ 0 :=
      div_ne_zero (by exact_mod_cast hq0) (pow_ne_zero _ a_ne)
    rcases hI.1 q (to_image one_ne_zero one_ne_zero (by simp [Q]) hw ht) with h|h
    · exact (hq0 h).elim
    · exact (hq2 h).elim
  · rw [ite_eq_right h2] at hh
    obtain ⟨w,hw⟩ := quartic_point hy hh
    have hf : (f:K) = twistD := by
      unfold f twistD
      rfl
    rw [hf] at hw
    by_cases he : (q:K)/a^3 = center
    · apply hq1
      unfold center at he
      have eq := (div_left_inj₀ (pow_ne_zero 3 a_ne)).mp he
      exact_mod_cast eq
    exact hq1 (hI.2 q (to_image twist_ne root_ne basePoint hw he))

end
end Elliptic
end DyadicFive
end FctQuarticProof
