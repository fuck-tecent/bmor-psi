import Mathlib
import Conjectures.Goldbach.FctQuartic.Part7Rational
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof
namespace DyadicFive
open DyadicFive.Field Elliptic

-- At a chart center use the other point of the quartic fibre.
-- Taking R = 0 determines its finite abscissa.
theorem centerImage {d r v : K} (hd : d ≠ 0) (hv0 : v ≠ 0)
    (hv : v^2=d*Q r) : Image d r v r := by
  have h4 : 4*v^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hv0)
  let c := B d r ^ 2/(4*v^2)-d*(1+3*r+6*r^2)
  have hr : R d r v c = 0 := by
    unfold R c
    rw [sub_add_cancel,mul_div_cancel₀ _ h4,sub_self]
  obtain ⟨hu,hs⟩ := identities d r v c hv
  let Y := -M d r v c/(2*v)
  have hy : 2*v*Y = -M d r v c :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hv0)
  refine ⟨c+shift d r,Y,?_,?_⟩
  · apply mul_left_cancel₀ h4
    rw [hu,hr,mul_zero,add_zero,show 4*v^2*Y^2=(2*v*Y)^2 by ring,hy,neg_sq]
  · dsimp only
    rw [add_sub_cancel_right,sub_self,zero_mul,zero_mul,hr,hy]
    refine ⟨?_,by ring,rfl⟩
    by_contra! h
    apply smooth d (c+shift d r) hd
    · apply mul_left_cancel₀ h4
      rw [hu,h.1,h.2]; ring
    · apply mul_left_cancel₀ h4
      rw [hs,h.1,h.2,hr]; ring

-- Here a⁵ = 2 and V n means divisibility by aⁿ at the prime over two.
-- Part7Rational separates q by its order at two and uses the reciprocal
-- quartic when necessary. Part7Lift moves the resulting small differences
-- to s = d/X on the cubic. Part7Disks records the required precision.
-- Part7Global and Part7Classes constrain the square classes on both sides
-- of a two-isogeny. Part7Isogeny uses these constraints to lift a point
-- through both isogenies, lowering the order of s by ten. Part7Terminal
-- excludes the final congruence classes. For the twist, Part7Translate
-- first adds or subtracts the point checked in Part7Point.
-- The two rational images are obtained by successive isogenies at A.
-- The twisted chart has a finite exception at q = -1.
theorem rationalImages : Elliptic.RationalImages := by
  constructor
  · intro q hi
    by_cases h0 : q = 0
    · exact .inl h0
    by_cases h2 : q = -2
    · exact .inr h2
    have ht : (q:K)/a^3 ≠ 0 :=
      div_ne_zero (by exact_mod_cast h0) (pow_ne_zero _ a_ne)
    obtain ⟨w,hw⟩ := (images_iff one_ne_zero one_ne_zero (by simp [Q]) ht).mp hi
    exact (Halving.firstAway h0 h2 (w:=w) (by rw [map_one]; exact hw)).elim
  · intro q hi
    by_cases ht : (q:K)/a^3 = center
    · have h := (div_left_inj₀ (pow_ne_zero 3 a_ne)).mp ht
      exact_mod_cast h
    obtain ⟨w,hw⟩ := (images_iff twist_ne root_ne basePoint ht).mp hi
    by_contra hn
    exact Halving.secondAway hn (w:=w) hw

theorem firstImage_iff (q : ℚ) : Image 1 0 1 ((q:K)/a^3) ↔ q = 0 ∨ q = -2 := by
  refine ⟨rationalImages.1 q,?_⟩
  rintro (rfl|rfl)
  · rw [Rat.cast_zero,zero_div]
    exact centerImage one_ne_zero one_ne_zero (by simp [Q])
  · rw [show ((-2:ℚ):K)/a^3 = -a^2 by
      rw [div_eq_iff (pow_ne_zero _ a_ne)]; push_cast
      linear_combination a_relation]
    have h := Halving.minusTwoBase
    rw [map_one] at h
    exact to_image one_ne_zero one_ne_zero (by simp [Q]) h
      (neg_ne_zero.mpr (pow_ne_zero _ a_ne))

theorem secondImage_iff (q : ℚ) : Image twistD center root ((q:K)/a^3) ↔ q = -1 := by
  refine ⟨rationalImages.2 q,?_⟩
  rintro rfl
  rw [Rat.cast_neg,Rat.cast_one]
  exact centerImage twist_ne root_ne basePoint

end DyadicFive

-- The coefficient of b^n is 2^(n-2). At n = 5 the positive sign
-- must retain (a,b,y) = (1,1,3).
theorem fiveDyadic {a b y : ℕ} (hc : Nat.Coprime a b) (ha : Odd a)
    (hb : 0 < b) (hy : 1 < y)
    (he : a^5 + 8*b^5 = y^2 ∨ a^5 = y^2 + 8*b^5 ∨ 8*b^5 = y^2 + a^5) :
    a = 1 ∧ b = 1 ∧ y = 3 := by
  exact DyadicFive.of_points (DyadicFive.Elliptic.of_images DyadicFive.rationalImages) hc ha hb hy he

namespace DyadicSix

open FctCube9.AP

-- Cubes are 0 or ±1 modulo 9. In the primitive case both bases
-- are odd, so their sum is also divisible by four.
private theorem twelve {x y z : ℤ} (hc : IsCoprime x y)
    (he : x^3+y^3=4*z^3) : 12 ∣ x+y := by
  have powmod (t n : ℤ) : t^3 % n = (t % n)^3 % n :=
    (Int.ModEq.pow 3 (show t ≡ t % n [ZMOD n] by simp [Int.ModEq])).eq
  have mod9 (t : ℤ) : t^3 % 9 = 0 ∨ t^3 % 9 = 1 ∨ t^3 % 9 = 8 := by
    have h : t^3 % 9 = (t % 9)^3 % 9 := powmod t 9
    rw [h]
    have h0 := Int.emod_nonneg t (by decide : (9 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 9)
    interval_cases t % 9 <;> decide
  have mod3 (t : ℤ) : t^3 % 3 = t % 3 := by
    rw [powmod]
    have h0 := Int.emod_nonneg t (by decide : (3 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 3)
    interval_cases t % 3 <;> decide
  have h3 : 3 ∣ x+y := by
    have := mod9 x
    have := mod9 y
    have := mod9 z
    have := mod3 x
    have := mod3 y
    omega
  have ho : x % 2 = 1 ∧ y % 2 = 1 := by
    have := mod2_cu x
    have := mod2_cu y
    by_contra hn
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hc.isUnit_of_dvd' (by omega) (by omega))
  have mod4 (t : ℤ) (ht : t % 2 = 1) : t^3 % 4 = t % 4 := by
    rw [powmod]
    rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h|h <;> rw [h] <;> decide
  have := mod4 x ho.1
  have := mod4 y ho.2
  omega

-- Extract the three coprime cubes giving the next solution.
private theorem nextCubes {r m d : ℤ} (hc : IsCoprime r (2*m))
    (he : m*((r-2*m)*(r+2*m))=d^3) :
    ∃ u v w : ℤ, IsCoprime u v ∧ u^3+v^3=4*w^3 ∧ m=w^3 := by
  have hp : IsCoprime (r-2*m) (2*m) := by
    convert hc.add_mul_left_left (-1) using 1
    ring
  have h2 := hp.of_mul_right_left
  have hq : IsCoprime (r-2*m) (r+2*m) := by
    convert (h2.mul_right hp).add_mul_left_right 1 using 1
    ring
  have hm : IsCoprime m ((r-2*m)*(r+2*m)) := by
    refine hp.of_mul_right_right.symm.mul_right ?_
    convert hc.of_mul_right_right.symm.add_mul_left_right 2 using 1
    ring
  obtain ⟨w,hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hm o3 he
  obtain ⟨t,ht⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hm o3 he
  obtain ⟨v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hq o3 ht
  obtain ⟨u,hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hq o3 ht
  refine ⟨u,-v,w,?_,?_,hw⟩
  · rw [hv,hu,IsCoprime.pow_iff (by decide) (by decide)] at hq
    exact hq.symm.neg_right
  · rw [o3.neg_pow,←hu,←hv,←hw]
    ring

private theorem step {k b z : ℤ} (hc : IsCoprime (6*k) b)
    (hz : z ≠ 0) (he : 9*k*(b^2+3*(2*k)^2)=z^3) :
    ∃ u v w : ℤ, IsCoprime u v ∧ u^3+v^3=4*w^3 ∧ w≠0 ∧ w.natAbs<z.natAbs := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hz (by simpa using he.symm)
  have h3 : IsCoprime (3:ℤ) b := hc.of_isCoprime_of_dvd_left ⟨2*k,by ring⟩
  have h2 : IsCoprime (2:ℤ) b := hc.of_isCoprime_of_dvd_left ⟨3*k,by ring⟩
  have ho := Int.prime_two.coprime_iff_not_dvd.mp h2
  have hkb := hc.of_mul_left_right
  have h3N : IsCoprime 3 (b^2+3*(2*k)^2) := (h3.pow_right (n:=2)).add_mul_left_right _
  have hkN : IsCoprime k (b^2+3*(2*k)^2) := by
    convert (hkb.pow_right (n:=2)).add_mul_left_right (12*k) using 1
    ring
  have hco : IsCoprime (9*k) (b^2+3*(2*k)^2) := by
    convert (h3N.pow_left (m:=2)).mul_left hkN using 1
    norm_num
  obtain ⟨f,hf⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hco o3 he
  obtain ⟨c,hc'⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hco o3 he
  have hf3 : 3 ∣ f := Int.prime_three.dvd_of_dvd_pow (n:=3) (by omega)
  obtain ⟨d,rfl⟩ := hf3
  have hkd : k=3*d^3 := by ring_nf at hf; omega
  have hb2k : IsCoprime b (2*k) := h2.symm.mul_right hkb.symm
  obtain ⟨r,s,hbr,hks,hrs,hop⟩ := param FctCube9.norm_cube_param (by omega) hb2k
    (Int.prime_three.coprime_iff_not_dvd.mp h3) hc'
  have hs : 2 ∣ s := by
    have hr : ¬ 2 ∣ r := fun hd => ho (hd.trans ⟨_,hbr⟩)
    omega
  obtain ⟨m,rfl⟩ := hs
  have hm : m*((r-2*m)*(r+2*m))=d^3 := by
    apply mul_left_cancel₀ (show (6 : ℤ) ≠ 0 by decide)
    linear_combination 2*hkd - hks
  obtain ⟨u,v,w,huv,huw,hw⟩ := nextCubes hrs hm
  have hmk : k=m*(3*(r^2-(2*m)^2)) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination hks
  have hm0 : m ≠ 0 := left_ne_zero_of_mul (hmk ▸ hk : m*(3*(r^2-(2*m)^2)) ≠ 0)
  refine ⟨u,v,w,huv,huw,fun h => hm0 (by simp [hw,h]),?_⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  rw [← Int.natAbs_pow,←hw,← Int.natAbs_pow,←he]
  have hne := pow_ne_zero 3 hz
  rw [←he] at hne
  apply lt_of_lt_of_le _ (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ _) hne)
  rw [Int.natAbs_mul]
  have hle := Int.natAbs_le_of_dvd_ne_zero (show m ∣ k from ⟨_,hmk⟩) hk
  change m.natAbs < 9*k.natAbs
  omega

theorem noFourCubes (x y z : ℤ) (hc : IsCoprime x y) (hz : z ≠ 0)
    (he : x^3+y^3=4*z^3) : False := by
  obtain ⟨k,hk⟩ := twelve hc he
  let b := x-6*k
  have hx : x=6*k+b := by unfold b; ring
  have hy : y=6*k-b := by unfold b; omega
  have hc' : IsCoprime (6*k) b := by
    rw [hx,hy] at hc
    obtain ⟨p,q,h⟩ := hc
    exact ⟨p+q,p-q,by linear_combination h⟩
  have he' : 9*k*(b^2+3*(2*k)^2)=z^3 := by
    rw [hx,hy] at he
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination he
  obtain ⟨u,v,w,huv,huw,hw,hl⟩ := step hc' hz he'
  exact noFourCubes u v w huv hw huw
termination_by z.natAbs
decreasing_by exact hl

-- The two signed half factors have product 4 times a cube.
-- Put the extra factor of two on the even half to complete a cube.
private theorem split {a r s t : ℤ} (hr : r % 2 = 1)
    (ht : t ≠ 0) (hc : IsCoprime a (2*t))
    (hsum : r+s=a^3) (he : r*s=4*t^3) : False := by
  have hcp : IsCoprime (a^3) (r*s) := by
    rw [he]
    have hc2 := hc.of_mul_right_left
    exact ((hc2.mul_right hc2).mul_right (hc.of_mul_right_right.pow_right (n:=3))).pow_left
  have hrd : IsCoprime a r :=
    (IsCoprime.pow_left_iff (by decide : 0 < 3)).mp hcp.of_mul_right_left
  have hrs : IsCoprime r s := by
    have h := hcp.of_mul_right_left.symm
    rw [←hsum] at h
    simpa using h.add_mul_left_right (-1)
  have hr2 := (Int.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ r by omega)).symm
  have he' : r*(2*s)=(2*t)^3 := by linear_combination 2*he
  obtain ⟨u,hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hr2.mul_right hrs) o3 he'
  obtain ⟨v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd_right (hr2.mul_right hrs) o3 he'
  have hv2 : 2 ∣ v := Int.prime_two.dvd_of_dvd_pow (n:=3) (by omega)
  obtain ⟨w,rfl⟩ := hv2
  have hs : s=4*w^3 := by ring_nf at hv; omega
  have hw : w ≠ 0 := by
    rintro rfl
    simp [hs,ht] at he
  rw [hu,IsCoprime.pow_right_iff (by decide)] at hrd
  apply noFourCubes a (-u) w hrd.neg_right hw
  rw [o3.neg_pow,←hu,←hsum,←hs]
  ring

theorem factor {a y t : ℤ} (ht : t ≠ 0) (hc : IsCoprime a (2*t))
    (he : a^6 = y^2 + 16*t^3) : False := by
  have ho := Int.prime_two.coprime_iff_not_dvd.mp hc.of_mul_right_left.symm
  have ha := mod2_cu a
  have hy := mod2_sq y
  have ha6 : a^6 % 2 = a^3 % 2 := by rw [show a^6=(a^3)^2 by ring, mod2_sq]
  let r := (a^3+y)/2
  let s := (a^3-y)/2
  have h1 : 2*r=a^3+y := by unfold r; omega
  have h2 : 2*s=a^3-y := by unfold s; omega
  have hsum : r+s=a^3 := by omega
  have hprod : r*s=4*t^3 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    rw [show 4*(r*s)=2*r*(2*s) by ring,h1,h2]
    linear_combination he
  by_cases hr : r % 2 = 1
  · exact split hr ht hc hsum hprod
  · exact split (r:=s) (s:=r) (by omega) ht hc (by omega) ((mul_comm s r).trans hprod)

end DyadicSix

theorem sixDyadic {a b y : ℕ} (hc : Nat.Coprime a b) (ha : Odd a)
    (hb : 0 < b) (_hy : 1 < y)
    (he : a^6 + 16*b^6 = y^2 ∨ a^6 = y^2 + 16*b^6) : False := by
  have hc' : IsCoprime (a:ℤ) (2*(b:ℤ)^2) := by
    exact_mod_cast (ha.coprime_two_right.mul_right (hc.pow_right 2)).cast (R := ℤ)
  have hb' : (b:ℤ) ≠ 0 := by omega
  rcases he with h|h
  · have h' : (a:ℤ)^6 + 16*(b:ℤ)^6 = (y:ℤ)^2 := by exact_mod_cast h
    apply DyadicSix.factor (y:=(y:ℤ)) (t:=-((b:ℤ)^2)) (neg_ne_zero.mpr (pow_ne_zero 2 hb'))
      (by rw [mul_neg]; exact hc'.neg_right)
    linear_combination h'
  · have h' : (a:ℤ)^6 = (y:ℤ)^2 + 16*(b:ℤ)^6 := by exact_mod_cast h
    apply DyadicSix.factor (y:=(y:ℤ)) (pow_ne_zero 2 hb') hc'
    linear_combination h'

-- The unit case is excluded separately since the modular theorem
-- for the dyadic coefficient assumes that the product is not a unit.
private theorem unitDyadic {y n : ℕ} (hn : 7 ≤ n) (hy : 1 < y)
    (he : 1 + 2^(n-2) = y^2 ∨ 1 = y^2 + 2^(n-2) ∨ 2^(n-2) = y^2 + 1) : False := by
  have ht : 32 ≤ 2^(n-2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ n-2)
  rcases he with h | h | h
  · have hp : 2^(n-2) = (y-1)*(y+1) := by
      rw [Nat.sub_mul, one_mul]
      have hh : y*(y+1) = y+1 + 2^(n-2) := by nlinarith
      omega
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show y-1 ∣ 2^(n-2) from ⟨y+1,hp⟩)
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show y+1 ∣ 2^(n-2) from ⟨y-1,hp.trans (mul_comm _ _)⟩)
    have hlt : i < j := lt_of_not_ge fun hj' => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hj'
      omega
    have hdiv : y-1 ∣ 2 := by
      have hd : y-1 ∣ y+1 := by rw [hi,hj]; exact Nat.pow_dvd_pow _ hlt.le
      simpa only [show y+1-(y-1) = 2 by omega] using Nat.dvd_sub hd (dvd_refl (y-1))
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    nlinarith [show y ≤ 3 by omega]
  · omega
  · have hd : 4 ∣ 2^(n-2) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ n-2)
    have hmod : y^2 % 4 ≤ 1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt y (by decide : 0 < 4)
      interval_cases r : y % 4 <;> decide
    omega

namespace DyadicNine

open FctCube8 FctCube8.Cubic

-- The regular root argument in FctCube8.P04, with a square norm.
private theorem regular {a b t : ℤ} (hc : IsCoprime a b) (ha : IsCoprime a 2)
    (he : a^3+2*b^3=t^2) :
    ∃ r : ℤ, t^2 ∣ r^3-2 ∧ t^2 ∣ a+b*r ∧ IsCoprime t (3*r^2) := by
  have hbt : IsCoprime b (t^2) := by
    rw [←he, show 2*b^3=(2*b^2)*b by ring]
    exact hc.symm.pow_right.add_mul_right_right _
  obtain ⟨u,v,huv⟩ := hbt
  let r := -a*u
  have hr : t^2 ∣ r^3-2 := by
    refine ⟨-u^3-2*v*((u*b)^2+u*b+1),?_⟩
    calc
      _ = -u^3*(a^3+2*b^3) + 2*(u*b-1)*((u*b)^2+u*b+1) := by unfold r; ring
      _ = _ := by rw [he,show u*b-1= -v*t^2 by linarith only [huv]]; ring
  have h3 : ¬ 3 ∣ t := by
    rintro ⟨k,rfl⟩
    have hd : 9 ∣ r^3-2 := dvd_trans (show (9 : ℤ) ∣ (3*k)^2 from ⟨k^2,by ring⟩) hr
    have h := ((Int.mod_modEq r 9).pow 3).symm.eq
    have h0 := Int.emod_nonneg r (by decide : (9 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 9)
    interval_cases r % 9 <;> norm_num at h <;> omega
  have h2 : ¬ 2 ∣ t := by
    intro h
    have h4 : 2 ∣ t^2 := dvd_pow h (by decide)
    have h' : 2 ∣ a^3 := by omega
    exact Int.prime_two.not_isUnit (ha.symm.isUnit_of_dvd (Int.prime_two.dvd_of_dvd_pow h'))
  have hc2 := (Int.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hc3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hcr : IsCoprime t (r^3) := by
    obtain ⟨w,hw⟩ := hr
    rw [show r^3 = 2+t*(t*w) by linarith only [hw]]
    exact hc2.add_mul_left_right _
  refine ⟨r,hr,⟨a*v,?_⟩,hc3.mul_right ((IsCoprime.pow_right_iff (by decide)).mp hcr).pow_right⟩
  unfold r
  linear_combination -a*huv

-- Since the linear coefficient is even, the nonsquare unit is impossible.
private theorem param {a b t : ℤ} (ht : 0 < t) (hc : IsCoprime a b) (ha : IsCoprime a 2)
    (hb : 2 ∣ b) (he : a^3+2*b^3=t^2) :
    ∃ s u : ℤ, a=s*(s^3-16*u^3) ∧ b=4*u*(s^3+2*u^3) := by
  obtain ⟨r,hr,hd,hreg⟩ := regular hc ha he
  let x : Cubic := ⟨a,b,0⟩
  have hn : Cubic.norm x = t^2 := by simpa [x,Cubic.norm] using he
  have hx : t^2 ∣ eval r x := by simpa [x,eval] using hd
  obtain ⟨p,_,hp⟩ := first_square ht hr hreg hn hx
  rcases hp with hp | hp
  · have h1 : a = p.a^2+4*p.b*p.c := by
      have h := congrArg FctCube8.Cubic.a hp
      simp only [x,sq,mul_a] at h
      linear_combination h
    have h2 : b = 2*p.a*p.b+2*p.c^2 := by
      have h := congrArg FctCube8.Cubic.b hp
      simp only [x,sq,mul_b] at h
      linear_combination h
    have h3 : p.b^2+2*p.a*p.c=0 := by
      have h := congrArg FctCube8.Cubic.c hp
      simp only [x,sq,mul_c] at h
      linear_combination -h
    obtain ⟨s,u,⟨hA,hB,hC⟩|⟨hA,hB,hC⟩⟩ :=
      Bruin03.untwisted_conic hc ha h1 h2 h3
    all_goals
      refine ⟨s,u,?_,?_⟩
      · rw [h1,hA,hB,hC]; ring
      · rw [h2,hA,hB,hC]; ring
  · have he' : (2:ℤ) ∣ a+b := by
      have h := congrArg (fun q : Cubic => q.a+q.b) hp
      refine ⟨(p^2).c-p.a*p.b-p.c^2,?_⟩
      change a+b = _ at h
      rw [h]
      simp only [sq,eta,mul_a,mul_b,mul_c]
      ring
    exact (Int.prime_two.coprime_iff_not_dvd.mp ha.symm (by omega)).elim

-- The second factor of the second coordinate must itself be a cube.
private theorem exclude {a b s u : ℤ} (hc : IsCoprime a b) (hb : b ≠ 0)
    (h1 : a^3=s*(s^3-16*u^3)) (h2 : b^3=u*(s^3+2*u^3)) : False := by
  have hsu : IsCoprime s u :=
    hc.pow.mono (show s ∣ a^3 from ⟨_,h1⟩) (show u ∣ b^3 from ⟨_,h2⟩)
  have hco : IsCoprime u (s^3+2*u^3) := by
    convert (hsu.symm.pow_right (n:=3)).add_mul_left_right (2*u^2) using 1
    ring
  have hu : u ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hb (by simpa using h2)
  obtain ⟨w,hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hco FctCube9.AP.o3 h2.symm
  have ha3 : w^3+(-s)^3=2*u^3 := by rw [←hw]; ring
  have hw' := (FctCube9.AP.ap3 FctCube9.norm_cube_param w (-s) u ha3).resolve_right hu
  have hsu' : u= -s := by
    apply FctCube9.AP.o3.pow_injective
    rw [hw'] at ha3
    change u^3=(-s)^3
    omega
  rw [hsu'] at hsu h1
  have hunit := Int.isUnit_iff.mp (hsu.isUnit_of_dvd (dvd_neg.mpr (dvd_refl s)))
  have h17 : a^3=17 := by rcases hunit with h|h <;> rw [h] at h1 <;> norm_num at h1 ⊢ <;> omega
  have hlo := FctCube9.AP.o3.pow_lt_pow.mp (show (2:ℤ)^3 < a^3 by omega)
  have hhi := FctCube9.AP.o3.pow_lt_pow.mp (show a^3 < (3:ℤ)^3 by omega)
  omega

end DyadicNine

theorem nineDyadic {a b t : ℤ} (hc : IsCoprime a (2*b))
    (_ha : a ≠ 0) (hb : b ≠ 0) (ht : 1 < t) (_hu : 1 < |a| ∨ 1 < |b|)
    (he : a^9 + 128*b^9 = t^2) : False := by
  have hc2 := hc.of_mul_right_left
  have hcab := hc.of_mul_right_right
  have hc' : IsCoprime (a^3) (4*b^3) :=
    ((hc2.mul_right hc2).mul_right hcab.pow_right).pow_left
  have he' : (a^3)^3+2*(4*b^3)^3=t^2 := by linear_combination he
  obtain ⟨s,u,h1,h2⟩ := DyadicNine.param (by omega) hc' hc2.pow_left
    (by exact dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _) he'
  apply DyadicNine.exclude hcab hb h1
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination h2

def SignedDyadic (n y : ℕ) : Prop :=
  ∃ r s : ℤ, IsCoprime r (2*s) ∧ r ≠ 0 ∧ s ≠ 0 ∧ (1 < |r| ∨ 1 < |s|) ∧
    r^n + 2^(n-2)*s^n = (y:ℤ)^2

theorem oddDyadic_reduction {a b n y : ℕ} (hn : n = 9 ∨ (Nat.Prime n ∧ 7 ≤ n))
    (hc : Nat.Coprime a b) (ha : Odd a) (hb : 0 < b) (hy : 1 < y)
    (he : a^n + 2^(n-2)*b^n = y^2 ∨ a^n = y^2 + 2^(n-2)*b^n ∨
      2^(n-2)*b^n = y^2 + a^n) : Nat.Prime n ∧ SignedDyadic n y := by
  have hn' : 7 ≤ n := by omega
  have ho : Odd n := by
    rcases hn with rfl | ⟨hp,_⟩
    · decide
    · exact hp.odd_of_ne_two (by omega)
  have ha' := Nat.odd_iff.mp ha
  have hu : 1 < a ∨ 1 < b := by
    by_contra! hh
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    exact unitDyadic hn' hy (by simpa using he)
  have hcp : IsCoprime (a:ℤ) (2*(b:ℤ)) := by
    exact_mod_cast ((ha.coprime_two_right.mul_right hc).cast (R := ℤ))
  have finish (r s : ℤ) (hr : |r| = a) (hs : |s| = b) (hco : IsCoprime r (2*s))
      (h : r^n + 2^(n-2)*s^n = (y:ℤ)^2) : Nat.Prime n ∧ SignedDyadic n y := by
    have hr0 : r ≠ 0 := by intro h0; rw [h0, abs_zero] at hr; omega
    have hs0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; omega
    rcases hn with rfl | ⟨hp,_⟩
    · exact (nineDyadic hco hr0 hs0 (by omega : 1 < (y:ℤ)) (by omega) h).elim
    · exact ⟨hp, r, s, hco, hr0, hs0, by omega, h⟩
  rcases he with he | he | he
  · exact finish a b (by simp) (by simp) hcp (by exact_mod_cast he)
  · apply finish a (-b) (by simp) (by simp) (by rw [mul_neg]; exact hcp.neg_right)
    rw [ho.neg_pow, mul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact_mod_cast he
  · apply finish (-a) b (by simp) (by simp) hcp.neg_left
    rw [ho.neg_pow, add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact_mod_cast he

theorem dyadic_reduction {a b n y : ℕ} (hn : n = 6 ∨ n = 9 ∨ (Nat.Prime n ∧ 5 ≤ n))
    (hc : Nat.Coprime a b) (ha : Odd a) (hb : 0 < b) (hy : 1 < y)
    (he : a^n + 2^(n-2)*b^n = y^2 ∨ a^n = y^2 + 2^(n-2)*b^n ∨
      2^(n-2)*b^n = y^2 + a^n) :
    Nat.Prime n ∧ (n = 5 ∨ SignedDyadic n y) := by
  by_cases h5 : n = 5
  · exact ⟨h5.symm ▸ (by decide : Nat.Prime 5), .inl h5⟩
  by_cases h6 : n = 6
  · subst n
    apply False.elim
    apply sixDyadic hc ha hb hy
    rcases he with h | h | h
    · exact .inl h
    · exact .inr h
    · have hodd : a^6 % 4 = 1 := by
        have ho := Nat.odd_iff.mp ha
        rw [Nat.pow_mod]
        rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with h | h <;> rw [h]
      have hmod : y^2 % 4 ≤ 1 := by
        rw [Nat.pow_mod]
        have hy4 := Nat.mod_lt y (by decide : 0 < 4)
        interval_cases r : y % 4 <;> decide
      change 16 * b^6 = y^2 + a^6 at h
      omega
  have h : n = 9 ∨ (Nat.Prime n ∧ 7 ≤ n) := by
    rcases hn with h | h | ⟨hp, hl⟩
    · contradiction
    · exact .inl h
    · exact .inr ⟨hp, by omega⟩
  obtain ⟨hp,hs⟩ := oddDyadic_reduction h hc ha hb hy he
  exact ⟨hp, .inr hs⟩

end FctQuarticProof
