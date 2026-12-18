import Conjectures.Goldbach.FctQuartic.Part7Classes
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field
noncomputable section
variable {x y s t : K} {n m i j : ℕ} {d : 𝓞 K} {b : ℤ}

-- In reciprocal coordinates s=d/X, the equation becomes y²=d*s*G(s).
def G (b : ℤ) (s : K) := 1+(b:K)*s+5*s^2
def On (b : ℤ) (d : 𝓞 K) (s : K) := ∃ y : K, y^2=emb d*s*G b s

theorem unitD (hd : IsUnit d) : emb d ≠ 0 := (hd.map emb).ne_zero

theorem On.cls (h : On b d s) (hd : IsUnit d) (hs : s ≠ 0) (hg : G b s ≠ 0) :
    Class (G b s) := by
  obtain ⟨y,hy⟩ := h
  have hn := unitD hd
  apply globalClass (u:=s/emb d) (b:=(b:𝓞 K)*d) hd _ (div_ne_zero hs hn) hg
  · refine ⟨y/emb d,?_⟩
    rw [div_pow,hy]; field_simp
  · change G b s=1+emb ((b:𝓞 K)*d)*(s/emb d)+5*emb d^2*(s/emb d)^2
    rw [map_mul,map_intCast]
    unfold G; field_simp

theorem V.Gsub (h : V n s) (b : ℤ) : V n (G b s-1) :=
  ((h.left (vz b)).add (((h.right h.int).left (vnat 5)))).eq (by unfold G; ring)

theorem V.raise (h : V n x) (m : ℕ) : V (m+n) (a^m*x) := (vpow m).mul h

theorem V.divide2 (h : V (5+n) x) : V n (x/2) := by
  rw [←a_relation]; exact h.divpow

theorem V.divide4 (h : V (10+n) x) : V n (x/4) := by
  rw [show (4:K)=a^10 by rw [show 10=5*2 by decide,pow_mul,a_relation]; norm_num]
  exact h.divpow

theorem V.changeDiv (h : V n x) (hy : V i (y-1)) (hi : 1 ≤ i) :
    V (n+i) (x/y-x) :=
  ((h.mul hy).div hy hi).neg.eq (by have := hy.ne hi; field_simp; ring)

theorem V.avoid (h : V (n+1) (x-a^n)) : x ≠ 0 := by
  rintro rfl; exact exactPow n (h.neg.eq (by ring))

theorem V.nonzero (h : V i (x-a^n)) (hi : n < i) : x ≠ 0 :=
  (h.down (show n+1 ≤ i by omega)).avoid

theorem V.base (h : V i (x-a^n)) (hi : n ≤ i) : V n x :=
  ((h.down hi).add (vpow _)).eq (by ring)

theorem divideOn (h : On b d s) (hr : x^2=G b s) (hx : x ≠ 0)
    (k : K) (hk : k ≠ 0) (l : K) (b' : ℤ)
    (he : k^2+b'*s*k+5*s^2=l^2*k) : On b' d (s/k) := by
  obtain ⟨y,hy⟩ := h
  have hsq : (y/x)^2=emb d*s := by rw [div_pow,hy,←hr]; field_simp
  refine ⟨(y/x)*l/k,?_⟩
  rw [div_pow,mul_pow,hsq]
  unfold G
  field_simp
  linear_combination -emb d*s*he

-- When b = -5, the isogeny in the first direction replaces s by s/k,
-- where k = 2 - 5s + 2√G. Choose the sign making k/4 close to one.
-- The global square root follows from the local precision at A.
set_option maxHeartbeats 800000 in
theorem first (h : On (-5) d s) (hd : IsUnit d) (hn : 2 ≤ n)
    (hs : V (10+n) s) (hs0 : s ≠ 0) (hi : i ≤ n+5) (hi' : i ≤ n+n) (ip : 1 ≤ i) :
    ∃ t : K, On 10 d t ∧ V n t ∧ t ≠ 0 ∧ V (n+i) (t-s/4) := by
  have hg := hs.Gsub (-5)
  obtain ⟨r,hr⟩ := classSquare (h.cls hd hs0 (hg.ne (by omega))) (hg.down (by omega))
  obtain ⟨w,hw,hw1⟩ := chooseSign (n:=5+n) (x:=r) (y:=1) (by omega)
    (by simpa using vzero 1) (by rw [hr,one_pow,show 5+(5+n)=10+n by omega]; exact hg)
  rw [hr] at hw
  let k := 2-5*s+2*w
  have hk : V i (k/4-1) := by
    have hh : V (10+i) (k-4) := by
      have h1 := (vtwo.mul hs).down (by omega : 10+i ≤ 5+(10+n))
      have h2 := hs.sq.down (by omega : 10+i ≤ (10+n)+(10+n))
      have h3 := hw1.sq.down (by omega : 10+i ≤ (5+n)+(5+n))
      apply (((h2.sub h1).left (vnat 5)).sub h3).eq
      unfold k
      norm_num [G] at hw
      linear_combination -hw
    exact hh.divide4.eq (by ring)
  have hk0 := left_ne_zero_of_mul (show k*(4:K)⁻¹ ≠ 0 by rw [←div_eq_mul_inv]; exact hk.ne ip)
  have hs4 := hs.divide4
  refine ⟨s/k, divideOn h hw (hw1.ne (by omega)) k hk0 2 10 ?_,(hs4.div hk ip).eq ?_,
    div_ne_zero hs0 hk0,(hs4.changeDiv hk ip).eq ?_⟩
  · unfold k
    norm_num [G] at hw ⊢
    linear_combination 4*hw
  · field_simp
  · field_simp

-- For b = 10 compare G to (1+5t)². Their difference has the extra
-- factor four. The return isogeny therefore preserves t to first order.
set_option maxHeartbeats 800000 in
theorem second (h : On 10 d t) (hd : IsUnit d) (hn : 2 ≤ n)
    (ht : V n t) (ht0 : t ≠ 0) :
    ∃ u : K, On (-5) d u ∧ V n u ∧ u ≠ 0 ∧ V (n+n) (u-t) ∧
      V (n+n+n) (u-t+5*t^2) := by
  let c := 1+5*t
  have hc : V n (c-1) := (ht.left (vnat 5)).eq (by unfold c; ring)
  have hc1 := hc.down (by omega : 1 ≤ n)
  have hh : V (10+(n+n)) (G 10 t-c^2) :=
    ((vfour.mul ht.sq).left (vnat 5)).neg.eq (by unfold c; norm_num [G]; ring)
  have hcl := h.cls hd ht0 ((ht.Gsub 10).ne (by omega))
  have hpair := classPair hcl hc1 (hh.down (by omega))
  have hc2 : V 1 (c^2-1) := (hc1.unitMul hc1).eq (by ring)
  have hm : V 11 (G 10 t/c^2-1) :=
    ((hh.down (by omega : 11 ≤ 10+(n+n))).div hc2).eq (by have := hc1.ne; field_simp)
  have hp : PairSq (G 10 t/c^2) := by
    obtain ⟨z,hz|hz⟩ := hpair
    · exact ⟨z/c,.inl (by rw [hz,div_pow])⟩
    · exact ⟨z/c,.inr (by rw [hz,div_pow]; ring)⟩
  obtain ⟨r,hr⟩ := hp.square hm
  have hr' : (r*c)^2=G 10 t := by rw [mul_pow,hr,div_mul_cancel₀ _ (pow_ne_zero _ hc1.ne)]
  obtain ⟨w,hw,hwc⟩ := chooseSign (n:=5+(n+n)) (x:=r*c) (by omega) hc1
    (by rw [hr',show 5+(5+(n+n))=10+(n+n) by omega]; exact hh)
  rw [hr'] at hw
  let k := (1+5*t+w)/2
  have hk : V (n+n) (k-c) := hwc.divide2.eq (by unfold k c; ring)
  have hk1 : V n (k-1) := ((hk.down (by omega : n ≤ n+n)).add hc).eq (by ring)
  have hw1 : V 1 (w-1) := ((hwc.down (by omega : 1 ≤ 5+(n+n))).add hc1).eq (by ring)
  have hk0 := hk1.ne (by omega)
  refine ⟨t/k, divideOn h hw hw1.ne k hk0 1 (-5) ?_,ht.div hk1 (by omega),
    div_ne_zero ht0 hk0,ht.changeDiv hk1 (by omega),?_⟩
  · unfold k
    norm_num [G] at hw ⊢
    linear_combination hw / 4
  · apply ((((ht.sq.mul hk1).left (vnat 5)).sub (hk.mul ht)).div hk1 (by omega)).eq
    unfold c; field_simp; ring

theorem halve (h : On (-5) d s) (hd : IsUnit d) (hs : V (10+n) s)
    (hs0 : s ≠ 0) (hi : i ≤ n) (ip : 1 ≤ i) (hn : 2 ≤ n) :
    ∃ t : K, On (-5) d t ∧ V n t ∧ t ≠ 0 ∧ V (n+i) (t-s/4) := by
  obtain ⟨t,ht,vt,ht0,h1⟩ := first h hd hn hs hs0 (by omega : i ≤ n+5) (by omega) ip
  obtain ⟨u,hu,vu,hu0,h2,_⟩ := second ht hd hn vt ht0
  exact ⟨u,hu,vu,hu0,((h2.down (by omega : n+i ≤ n+n)).add h1).eq (by ring)⟩

end
end FctQuarticProof.DyadicFive.Halving
