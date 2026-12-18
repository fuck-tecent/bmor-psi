import Mathlib
import Conjectures.Goldbach.FctQuartic.Part3Gaussian
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.SixDescent

/- We use the pair of 2-isogenous curves
     E  : y² = x³ - 6k x² - 3k² x,
     E′ : y² = x³ + 12k x² + 48k² x.
   Translation by the point (0,0) lets us work on the positive component of E.
   The square classes there and on E′ allow two successive lifts, giving a
   descent on the absolute numerator of the square root of the x-coordinate. -/

-- Reduction modulo 3 forces both u and w to vanish there. Then 9 divides e.
private theorem noThree {a d e u v w : ℤ} (hp : IsCoprime u v)
    (ha : 3 ∣ a) (hd : (d : ZMod 3) = 2) (he : 3 ∣ e) (he' : ¬9 ∣ e)
    (h : w^2 = d*u^4 + a*u^2*v^2 + e*v^4) : False := by
  have hz (n : ℤ) : (n : ZMod 3) = 0 ↔ 3 ∣ n := ZMod.intCast_zmod_eq_zero_iff_dvd n 3
  have hh := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hh
  rw [hd, (hz a).mpr ha, (hz e).mpr he] at hh
  have test : ∀ x y : ZMod 3, y^2 = 2*x^4 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hu, hw⟩ := test u w (by simpa using hh)
  have hu' := (hz u).mp hu
  have hv : IsCoprime 3 v := hp.of_isCoprime_of_dvd_left hu'
  apply he'
  apply (hv.pow_left (m := 2)).pow_right (n := 4) |>.dvd_of_dvd_mul_right
  obtain ⟨s, rfl⟩ := hu'
  obtain ⟨t, rfl⟩ := (hz w).mp hw
  refine ⟨t^2 - 9*d*s^4 - a*s^2*v^2, ?_⟩
  linear_combination -h

-- The class 6 on E with k = 2 requires a separate obstruction modulo 16.
private theorem noSix {u v w : ℤ} (hp : IsCoprime u v)
    (h : w^2 = 6*u^4 + (-12)*u^2*v^2 + (-2)*v^4) : False := by
  have h2 : ¬(2 ∣ u ∧ 2 ∣ v) := by
    rintro ⟨hu,hv⟩
    exact Int.prime_two.coprime_iff_not_dvd.mp (hp.of_isCoprime_of_dvd_left hu) hv
  have test : ∀ x : ZMod 16, x^2 = 0 ∨ x^2 = 4 ∨ x^2 = 1 ∨ x^2 = 9 := by decide
  have ev (n : ℤ) (hn : (n : ZMod 16)^2 = 0 ∨ (n : ZMod 16)^2 = 4) : 2 ∣ n := by
    have h4 : (n : ZMod 16)^2 * 4 = 0 := by rcases hn with hn|hn <;> rw [hn] <;> decide
    have h16 : 16 ∣ n^2 * 4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n^2*4) 16).mp (by
      push_cast
      exact h4)
    exact Int.prime_two.dvd_of_dvd_pow (show 2 ∣ n^2 by omega)
  have hh := congrArg (Int.cast : ℤ → ZMod 16) h
  push_cast at hh
  rw [show (u:ZMod 16)^4 = ((u:ZMod 16)^2)^2 by ring,
      show (v:ZMod 16)^4 = ((v:ZMod 16)^2)^2 by ring] at hh
  have hw := test w
  rw [hh] at hw
  rcases test u with hu|hu|hu|hu <;> rcases test v with hv|hv|hv|hv
  all_goals first
    | apply h2; constructor <;> apply ev <;> first | left; assumption | right; assumption
    | rw [hu,hv] at hw; revert hw; decide

private theorem smallFactor {d b : ℤ} (hd : Squarefree d) (hb : b ∣ 6^6)
    (hdp : 0 < d) (hdb : d ∣ b) : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
  have h6 := (hd.dvd_pow_iff_dvd (show 6 ≠ 0 by decide)).mp (hdb.trans hb)
  have hle := Int.le_of_dvd (by decide : (0:ℤ) < 6) h6
  interval_cases d <;> first | decide | revert h6; decide

private theorem positiveClass {a b : ℤ} {x y : ℚ} (hx : 0 < x)
    (h : y^2 = x^3 + (a : ℚ)*x^2 + (b : ℚ)*x)
    (hab : a = -6 ∧ b = -3 ∨ a = -12 ∧ b = -12 ∨
           a = 12 ∧ b = 48 ∨ a = 24 ∧ b = 192) :
    ∃ r : ℚ, x = r^2 ∨ x = 3*r^2 ∧ 0 < b := by
  obtain ⟨d,e,u,v,w,hd,hde,hp,_,_,hx',hw⟩ :=
    FctCube8.QuarticDescent.fraction_curve_descent a b hx.ne' h
  change x = (d:ℚ)*((u:ℚ)/v)^2 at hx'
  have hd0 : 0 < d := by
    by_contra! hneg
    have hneg' : (d:ℚ) ≤ 0 := by exact_mod_cast hneg
    exact hx.not_ge (hx' ▸ mul_nonpos_of_nonpos_of_nonneg hneg' (sq_nonneg _))
  have hb : b ∣ 6^6 := by
    rcases hab with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  refine ⟨(u:ℚ)/v, ?_⟩
  rcases smallFactor hd hb hd0 ⟨e,hde.symm⟩ with rfl|rfl|rfl|rfl
  · left; simpa using hx'
  · exfalso
    apply noThree hp _ (by decide : ((2:ℤ) : ZMod 3) = 2) _ _ hw <;>
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · right
    refine ⟨by simpa using hx', ?_⟩
    by_contra! hb'
    have he : e = -1 ∨ e = -4 := by
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have ha : 3 ∣ a := by
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact noThree (w := w) hp.symm ha (show (e:ZMod 3) = 2 by rcases he with rfl|rfl <;> decide)
      (by decide : (3:ℤ) ∣ 3) (by decide) (by linear_combination hw)
  · exfalso
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · omega
    · rw [show e = -2 by omega] at hw
      exact noSix hp hw
    · rw [show e = 8 by omega] at hw
      exact noThree (w := w) hp.symm (by decide : (3:ℤ) ∣ 12)
        (by decide : ((8:ℤ) : ZMod 3) = 2) (by decide : (3:ℤ) ∣ 6) (by decide)
        (by linear_combination hw)
    · rw [show e = 32 by omega] at hw
      exact noThree (w := w) hp.symm (by decide : (3:ℤ) ∣ 24)
        (by decide : ((32:ℤ) : ZMod 3) = 2) (by decide : (3:ℤ) ∣ 6) (by decide)
        (by linear_combination hw)

/- For the lifted point write q = a/b in lowest terms and c = s q b².
   The doubling identity gives r = (a⁴ + 3k²b⁴)/(2abc). We show that the
   numerator is prime to 3, has at most two factors of 2, and shares no
   other prime factors with the denominator. -/
private theorem numThree {k a b c : ℤ} (hk : k = 1 ∨ k = 2) (hp : IsCoprime a b)
    (hc : c^2 = a^4 - 6*k*a^2*b^2 - 3*k^2*b^4) :
    ¬3 ∣ a^4 + 3*k^2*b^4 := by
  intro h
  have ha := Int.prime_three.dvd_of_dvd_pow
    ((dvd_add_left (show 3 ∣ 3*k^2*b^4 by exact ⟨k^2*b^4, by ring⟩)).mp h)
  have hb : IsCoprime 3 b := hp.of_isCoprime_of_dvd_left ha
  have h3 : 3 ∣ c := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    rw [hc]
    obtain ⟨s, rfl⟩ := ha
    exact ⟨27*s^4-18*k*s^2*b^2-k^2*b^4, by ring⟩
  have hk3 : IsCoprime 3 k := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    rcases hk with rfl|rfl <;> decide
  have hh := hk3.pow_right (n := 2) |>.mul_right (hb.pow_right (n := 4))
  apply Int.prime_three.coprime_iff_not_dvd.mp hh
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := h3
  refine ⟨9*s^4-6*k*s^2*b^2-t^2, ?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  linear_combination hc

private theorem numEight {k a b : ℤ} (hk : k = 1 ∨ k = 2) (hp : IsCoprime a b) :
    ¬8 ∣ a^4 + 3*k^2*b^4 := by
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h
  push_cast at hh
  have test : ∀ x : ZMod 8, x^4 = 0 ∨ x^4 = 1 := by decide
  have ev (n : ℤ) (hn : (n:ZMod 8)^4 = 0) : 2 ∣ n := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 4)
    exact (by decide : (2:ℤ) ∣ 8).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd (n^4) 8).mp
      (by push_cast; exact hn))
  rcases test a with ha|ha <;> rcases test b with hb|hb
  · exact Int.prime_two.coprime_iff_not_dvd.mp (hp.of_isCoprime_of_dvd_left (ev a ha)) (ev b hb)
  all_goals rw [ha,hb] at hh; rcases hk with rfl|rfl <;> revert hh <;> decide

private theorem numFactor {N : ℤ} (h3 : ¬3 ∣ N) (h8 : ¬8 ∣ N) :
    ∃ n : ℤ, n ∣ N ∧ N ∣ 4*n ∧ IsCoprime n 2 ∧ IsCoprime n 3 := by
  suffices ∃ n : ℤ, n ∣ N ∧ N ∣ 4*n ∧ ¬2 ∣ n by
    obtain ⟨n, hn, hm, h2⟩ := this
    exact ⟨n, hn, hm, (Int.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      (Int.prime_three.coprime_iff_not_dvd.mpr (fun h => h3 (h.trans hn))).symm⟩
  by_cases h4 : 4 ∣ N
  · obtain ⟨n,rfl⟩ := h4
    exact ⟨n, dvd_mul_left _ _, dvd_refl _, by omega⟩
  by_cases h2 : 2 ∣ N
  · obtain ⟨n,rfl⟩ := h2
    exact ⟨n, dvd_mul_left _ _, ⟨2, by ring⟩, by omega⟩
  exact ⟨N,dvd_refl _,dvd_mul_left _ _,h2⟩

private theorem numCoprime {k a b c n : ℤ} (hk : k = 1 ∨ k = 2) (hp : IsCoprime a b)
    (hc : c^2 = a^4 - 6*k*a^2*b^2 - 3*k^2*b^4)
    (hn : n ∣ a^4 + 3*k^2*b^4) (h2 : IsCoprime n 2) (h3 : IsCoprime n 3) :
    IsCoprime n (a*b*c) := by
  have hnb : IsCoprime n b := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ hn
    rw [show 3*k^2*b^4 = 3*k^2*b^3*b by ring]
    exact hp.pow_left.add_mul_right_left _
  have hnk : IsCoprime n k := by
    rcases hk with rfl|rfl
    · exact isCoprime_one_right
    · exact h2
  obtain ⟨m,hm⟩ := hn
  have hna : IsCoprime n (a^4) := by
    apply IsCoprime.of_add_mul_right_right (z := -m)
    rw [show a^4 + -m*n = -(3*k^2*b^4) by linear_combination hm]
    exact ((h3.mul_right hnk.pow_right).mul_right hnb.pow_right).neg_right
  have hns : IsCoprime n (a^2+k*b^2) := by
    have ht : IsCoprime n ((a^2+k*b^2)*(a^2-k*b^2)) := by
      apply IsCoprime.of_add_mul_right_right (z := -m)
      rw [show (a^2+k*b^2)*(a^2-k*b^2) + -m*n = -(2^2*k^2*b^4) by linear_combination hm]
      exact ((h2.pow_right.mul_right hnk.pow_right).mul_right hnb.pow_right).neg_right
    exact ht.of_mul_right_left
  have hnc : IsCoprime n (c^2) := by
    apply IsCoprime.of_add_mul_right_right (z := -m)
    rw [show c^2 + -m*n = -(2*3*k*b^2*(a^2+k*b^2)) by linear_combination hc+hm]
    exact ((((h2.mul_right h3).mul_right hnk).mul_right hnb.pow_right).mul_right hns).neg_right
  exact ((hna.of_isCoprime_of_dvd_right (by exact dvd_pow_self a (by decide : 4 ≠ 0))).mul_right
    hnb).mul_right (hnc.of_isCoprime_of_dvd_right (dvd_pow_self c (by decide : 2 ≠ 0)))

private theorem heightBound {k a b c : ℤ} {r : ℚ} (hk : k = 1 ∨ k = 2)
    (hp : IsCoprime a b) (hb : b ≠ 0) (hr : r ≠ 0)
    (hc : c^2 = a^4 - 6*k*a^2*b^2 - 3*k^2*b^4)
    (he : r*(2*(a:ℚ)*b*c) = (a:ℚ)^4 + 3*(k:ℚ)^2*b^4) :
    a.natAbs < r.num.natAbs := by
  obtain ⟨n, hn, hn', h2, h3⟩ := numFactor (numThree hk hp hc) (numEight hk hp)
  have hcop := numCoprime hk hp hc hn h2 h3
  have hi : r.num * (2*(a*b*c)) = (a^4+3*k^2*b^4)*(r.den:ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination (r.den:ℚ)*he
  have hnnum : n ∣ r.num := (h2.mul_right hcop).dvd_of_dvd_mul_right (by
    rw [hi]
    exact dvd_mul_of_dvd_left hn _)
  have hd := hn'.trans (mul_dvd_mul_left 4 hnnum)
  have hr' : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hu := Int.natAbs_le_of_dvd_ne_zero hd (mul_ne_zero (by decide) hr')
  rw [Int.natAbs_mul] at hu
  have hk' : 1 ≤ k := by omega
  have hb' : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb; omega
  have hkb : 1 ≤ k^2*b^4 := by
    rw [show b^4 = (b^2)^2 by ring]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk') (one_le_pow₀ hb')
  have ha : 2 ≤ a.natAbs := by
    by_contra! hsmall
    have h4 : a^4 ≤ 1 := by
      have h1 : -1 ≤ a := by omega
      have h2' : a ≤ 1 := by omega
      interval_cases a <;> decide
    have hh : 0 ≤ 6*k*a^2*b^2 := by
      have : 0 ≤ k := by omega
      positivity
    nlinarith only [hh,h4,hkb,hc,sq_nonneg c]
  have ha' : (2:ℤ) ≤ a.natAbs := by exact_mod_cast ha
  have hl : 4*(a.natAbs:ℤ) < a^4 + 3*k^2*b^4 := by
    have h8 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) ha' 3
    have hl' : (a.natAbs:ℤ)^4 = a^4 := by
      rw [show 4 = 2*2 by rfl, pow_mul, Int.natAbs_sq, ← pow_mul]
    nlinarith only [hl', hkb, ha', mul_le_mul_of_nonneg_right h8 (show (0:ℤ) ≤ a.natAbs by omega)]
  norm_num at hu
  omega

private theorem heightDrop {k : ℤ} {q r s : ℚ} (hk : k = 1 ∨ k = 2)
    (hr : r ≠ 0) (hs : (s*q)^2 = q^4 - 6*k*q^2 - 3*(k:ℚ)^2)
    (he : 2*r*q^2*s = q^4 + 3*(k:ℚ)^2) :
    q.num.natAbs < r.num.natAbs := by
  let a := q.num
  let b : ℤ := q.den
  have hp : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using q.reduced)
  have hb : b ≠ 0 := by unfold b; exact_mod_cast q.den_ne_zero
  have hq : (a:ℚ) = q*b := by simp [a,b]
  have hsq : (s*q*(b:ℚ)^2)^2 =
      algebraMap ℤ ℚ (a^4 - 6*k*a^2*b^2 - 3*k^2*b^4) := by
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    rw [hq]
    linear_combination (b:ℚ)^4*hs
  obtain ⟨c,hc,hc'⟩ := FctCube8.QuarticDescent.fraction_integral_square hsq
  change (c:ℚ) = _ at hc'
  apply heightBound hk hp hb hr hc
  rw [hq,hc']
  linear_combination (b:ℚ)^4*he

-- The models have coefficients (-6k,-3k²) and (12k,48k²).
private theorem primalSquare {k : ℤ} {x y : ℚ} (hk : k = 1 ∨ k = 2)
    (hx : 0 < x) (hy : y^2 = x^3 - 6*k*x^2 - 3*(k:ℚ)^2*x) :
    ∃ r : ℚ, x = r^2 := by
  have hh : y^2 = x^3 + ((-6*k:ℤ):ℚ)*x^2 + ((-3*k^2:ℤ):ℚ)*x := by
    push_cast
    linear_combination hy
  obtain ⟨r,hr⟩ := positiveClass hx hh (by rcases hk with rfl|rfl <;> decide)
  refine ⟨r,hr.resolve_right ?_⟩
  rintro ⟨_,hp⟩
  nlinarith [sq_nonneg k]

-- In the class 3, switch to the other preimage with coordinate 48k²/z.
private theorem dualSquare {k : ℤ} {r z : ℚ} (hk : k = 1 ∨ k = 2)
    (hz : 0 < z) (he : 4*r^2*z = z^2 + 12*k*z + 48*(k:ℚ)^2) :
    ∃ s : ℚ, s ≠ 0 ∧ 4*r^2*s^2 = s^4 + 12*k*s^2 + 48*(k:ℚ)^2 := by
  have hh : (2*r*z)^2 = z^3 + ((12*k:ℤ):ℚ)*z^2 + ((48*k^2:ℤ):ℚ)*z := by
    push_cast
    linear_combination z*he
  obtain ⟨t,ht|⟨ht,_⟩⟩ := positiveClass hz hh (by rcases hk with rfl|rfl <;> decide)
  · subst z
    exact ⟨t,by intro heq; simp [heq] at hz, by linear_combination he⟩
  · subst z
    have ht0 : t ≠ 0 := by intro heq; simp [heq] at hz
    have hk0 : (k:ℚ) ≠ 0 := by rcases hk with rfl|rfl <;> norm_num
    refine ⟨4*k/t, by positivity, ?_⟩
    field_simp
    linear_combination 16/3 * he

private theorem toDual {k : ℤ} {r w : ℚ} (hk : k = 1 ∨ k = 2)
    (hw : w^2 = r^4 - 6*k*r^2 - 3*(k:ℚ)^2) :
    ∃ s : ℚ, 0 ≤ r*s ∧ 4*r^2*s^2 = s^4 + 12*k*s^2 + 48*(k:ℚ)^2 := by
  have hk0 : (0:ℚ) < k := by rcases hk with rfl|rfl <;> norm_num
  have hr : 6*k < r^2 := by
    by_contra! h
    nlinarith only [sq_nonneg w, sq_pos_of_pos hk0, hw, mul_le_mul_of_nonneg_right h (sq_nonneg r)]
  let z := 2*r^2-6*k+2*|w|
  have hz : 0 < z := by unfold z; linarith [abs_nonneg w]
  have he : 4*r^2*z = z^2 + 12*k*z + 48*(k:ℚ)^2 := by
    unfold z
    linear_combination -4*hw - 4*sq_abs w
  obtain ⟨s,_,hs⟩ := dualSquare hk hz he
  rcases le_total 0 (r*s) with h|h
  · exact ⟨s,h,hs⟩
  · exact ⟨-s,by linarith,by linear_combination hs⟩

-- Choose the positive root of x² - (s² + 6k)x - 3k² = 0.
private theorem fromDual {k : ℤ} {r s : ℚ} (hk : k = 1 ∨ k = 2)
    (hrs : 0 ≤ r*s) (hs : 4*r^2*s^2 = s^4 + 12*k*s^2 + 48*(k:ℚ)^2) :
    ∃ q : ℚ, q ≠ 0 ∧ (s*q)^2 = q^4 - 6*k*q^2 - 3*(k:ℚ)^2 ∧
      2*r*q^2*s = q^4 + 3*(k:ℚ)^2 := by
  let x := (s^2 + 6*k + 2*r*s)/2
  have hk0 : (0:ℚ) < k := by rcases hk with rfl|rfl <;> norm_num
  have hx : 0 < x := by unfold x; nlinarith [sq_nonneg s]
  have he : s^2*x = x^2 - 6*k*x - 3*(k:ℚ)^2 := by
    unfold x
    linear_combination -hs/4
  obtain ⟨q,hq⟩ := primalSquare (y := s*x) hk hx (by linear_combination x*he)
  have hh : 2*q^2 = s^2+6*k+2*r*s := by rw [← hq]; unfold x; ring
  rw [hq] at he hx
  refine ⟨q,by intro h; simp [h] at hx,by linear_combination he,?_⟩
  linear_combination -q^2*hh - he

private theorem noQuartic {k : ℤ} (hk : k = 1 ∨ k = 2) {r w : ℚ}
    (hr : r ≠ 0) (hw : w^2 = r^4 - 6*k*r^2 - 3*(k:ℚ)^2) : False := by
  classical
  let P (n : ℕ) := ∃ t v : ℚ, t ≠ 0 ∧ v^2 = t^4 - 6*k*t^2 - 3*(k:ℚ)^2 ∧ t.num.natAbs = n
  have hex : ∃ n, P n := ⟨_,r,w,hr,hw,rfl⟩
  obtain ⟨t,v,ht,hv,hn⟩ := Nat.find_spec hex
  obtain ⟨s,hs,he⟩ := toDual hk hv
  obtain ⟨q,hq,hqv,hqe⟩ := fromDual hk hs he
  have hlt := heightDrop hk ht hqv hqe
  rw [hn] at hlt
  exact hlt.not_ge (Nat.find_min' hex ⟨q,s*q,hq,hqv,rfl⟩)

private theorem noPositive {k : ℤ} {x y : ℚ} (hk : k = 1 ∨ k = 2)
    (hx : 0 < x) (hy : y^2 = x^3 - 6*k*x^2 - 3*(k:ℚ)^2*x) : False := by
  obtain ⟨r,rfl⟩ := primalSquare hk hx hy
  have hr : r ≠ 0 := by intro h; simp [h] at hx
  apply noQuartic (w := y/r) hk hr
  field_simp
  linear_combination hy

theorem vanishing {k : ℤ} {x y : ℚ} (hk : k = 1 ∨ k = 2)
    (hy : y^2 = x^3 - 6*k*x^2 - 3*(k:ℚ)^2*x) : y = 0 := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hk0 : (0:ℚ) < k := by rcases hk with rfl|rfl <;> norm_num
    have hpos : 0 < -3*(k:ℚ)^2/x := div_pos_of_neg_of_neg (by
      nlinarith [sq_pos_of_pos hk0]) hx
    exfalso
    apply noPositive (y := 3*(k:ℚ)^2*y/x^2) hk hpos
    have hx0 := hx.ne
    field_simp
    linear_combination hy
  · simpa [hx] using hy
  · exact (noPositive hk hx hy).elim

end FctQuarticProof.SixDescent

namespace FctQuarticProof

-- Nils Bruin, Compositio Math. 118 (1999), Theorem 2, pp. 308-309.
-- The two quotient curves have Cremona labels 144A2 and 576A2.
theorem six144 {X Y : ℚ} (h : Y^2 = (X-1)*(X^2-14*X+1)) : Y = 0 := by
  apply SixDescent.vanishing (k := 2) (x := X-1) (.inr rfl)
  push_cast
  linear_combination h

theorem six576 {X Y : ℚ} (h : 8*Y^2 = (X-1)*(X^2-14*X+1)) : Y = 0 := by
  -- Scale the translated model with u = 2*(X-1) by x = u/4 and y = v/8.
  apply SixDescent.vanishing (k := 1) (x := (X-1)/2) (.inl rfl)
  push_cast
  linear_combination h/8

private theorem sixCurve {d s t y : ℤ} (hd : d = 1 ∨ d = 8)
    (ht : t ≠ 0) (hy : y ≠ 0)
    (h : d*y^2 = (s^2-t^2)*(s^4-14*s^2*t^2+t^4)) : False := by
  have he : (d:ℚ)*(y:ℚ)^2 =
      ((s:ℚ)^2-(t:ℚ)^2)*((s:ℚ)^4-14*(s:ℚ)^2*(t:ℚ)^2+(t:ℚ)^4) := by exact_mod_cast h
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  let X := (s:ℚ)^2 / (t:ℚ)^2
  let Y := (y:ℚ) / (t:ℚ)^3
  have hh : (d:ℚ)*Y^2 = (X-1)*(X^2-14*X+1) := by
    unfold X Y
    field_simp
    linear_combination he
  apply (div_ne_zero hy' (pow_ne_zero 3 ht'))
  rcases hd with rfl | rfl
  · apply six144 (X := X)
    simpa using hh
  · apply six576 (X := X)
    simpa using hh

private theorem sixParameters {a b y z : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0)
    (hy : y ≠ 0) (he : y^2 = a*(a^2-3*b^2)) (hz : a^2+b^2=z^2) : False := by
  have ht : PythagoreanTriple a b z := by unfold PythagoreanTriple; simpa only [sq] using hz
  obtain ⟨s,t,hst,_⟩ := PythagoreanTriple.coprime_classification.mp
    ⟨ht, Int.isCoprime_iff_gcd_eq_one.mp hab⟩
  rcases hst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ht' : t ≠ 0 := by intro h; apply hb; rw [h, mul_zero]
    apply sixCurve (s := s) (.inl rfl) ht' hy
    rw [he]
    ring
  · have ht' : s-t ≠ 0 := by intro h; apply hb; rw [sub_eq_zero.mp h, sub_self]
    apply sixCurve (s := s+t) (.inr rfl) ht' hy
    rw [he]
    ring

theorem six {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (hxy : Nat.Coprime x y)
    (_hxz : Nat.Coprime x z) (_hyz : Nat.Coprime y z) (he : x^2+y^4=z^6) : False := by
  have he' : x^2+y^4=(z^2)^3 := by rw [he, ← pow_mul]
  obtain ⟨⟨b,c⟩,hr,hi,hn⟩ := gaussian_power hx hy (one_lt_pow₀ hz (by decide : 2 ≠ 0))
    (by decide : 2 ≤ 3) (by decide) hxy he'
  simp [pow_succ] at hr hi
  have hb : b ≠ 0 := by intro h; rw [h] at hr; simp at hr; omega
  have hx' : (x:ℤ) = b*(b^2-3*c^2) := by linear_combination -hr
  have hy' : (y:ℤ)^2 = (-c)*((-c)^2-3*b^2) := by linear_combination -hi
  have hz' : (-c)^2+b^2=(z:ℤ)^2 := by
    simp only [Zsqrtd.norm_def, Nat.cast_pow] at hn
    linear_combination hn
  have hc : IsCoprime (y : ℤ) (x : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using hxy.symm
  have hcp := hc.pow_left (m := 2)
  rw [hy', hx'] at hcp
  exact sixParameters hcp.of_mul_left_left.of_mul_right_left hb (by omega) hy' hz'

end FctQuarticProof
