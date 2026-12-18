import Conjectures.Goldbach.FctQuartic.Part7Cover
import Conjectures.Goldbach.FctQuartic.Part7Translate
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field Elliptic
noncomputable section
variable {d : 𝓞 K} {v w h r p k c t : K} {n i : ℕ}

def OddUnit (p : K) := V 5 (p-1) ∧ V 15 (p^2-1)
theorem OddUnit.ne (hp : OddUnit p) : p ≠ 0 := hp.1.ne
theorem OddUnit.int (hp : OddUnit p) : V 0 p := hp.1.norm
theorem zeroTwo : V 2 0 := vzero _
theorem dOne : V 2 (emb 1-1) := by simpa using vzero 2
theorem dfour : V 4 (emb f-1-a^2-a^3) :=
  (vtwo.neg.down (by decide : 4 ≤ 5)).eq (by unfold f; rw [map_sub,map_add,map_pow,map_pow,map_one,embA]; ring)
theorem dTwo : V 2 (emb f-1) :=
  (((dfour.down (by decide : 2 ≤ 4)).add (vpow 2)).add ((vpow 3).down (by decide))).eq (by ring)

theorem V.qsub (ht : V i t) : V i (Q t-1) :=
  (ht.right ((((ht.int.pow 3).add (ht.int.pow 2)).add ht.int).add vone)).eq (by unfold Q; ring)
theorem V.qlinear (ht : V i t) : V (i+i) (Q t-1-t) :=
  (ht.sq.right (((ht.int.pow 2).add ht.int).add vone)).eq (by unfold Q; ring)

theorem rootUnit (hd : V 2 (emb d-1)) (hr : V 2 r) (hv : v^2=emb d*Q r) :
    V 1 (v-1) := close (by decide) vone ((hd.unitMul hr.qsub).eq (by rw [hv,one_pow]))

theorem deriv (hd : V 2 (emb d-1)) (hr : V 2 r) :
    V 2 (B (emb d) r-1) := by
  apply hd.unitMul
  apply (hr.right ((vtwo.int.add (hr.int.left (vnat 3))).add
    ((hr.int.pow 2).left vfour.int))).eq
  ring

theorem changeQ (hr : V 0 r) (hv : v^2=emb d*Q r) (hw : w^2=emb d*Q (r+h))
    (hh : V n h) : V (n+n) (w^2-v^2-B (emb d) r*h) := by
  have hv' := (((((vone.add (hr.left (vnat 3))).add ((hr.pow 2).left (vnat 6))).add
    hh.int).add ((hr.right hh.int).left vfour.int)).add (hh.int.pow 2))
  apply (hh.sq.right (hv'.left (vint d))).eq
  rw [hw,hv]
  unfold Q B; ring

theorem smallGap (hd : V 2 (emb d-1)) (hr : V 2 r) (hv : v^2=emb d*Q r)
    (hw : w^2=emb d*Q (r+a^n*p)) (hp : OddUnit p) (hn : 2 ≤ n) :
    V (n+2) (w^2-v^2-a^n) := by
  have hh := (vpow n).right hp.int
  apply (((changeQ hr.int hv hw hh).down (by omega : n+2 ≤ n+n)).add
    (((deriv hd hr).unitMul (hp.1.down (by decide))).raise n)).eq
  ring

theorem short (hd : V 2 (emb d-1)) (hr : V 2 r) (hv : v^2=emb d*Q r)
    (hw : w^2=emb d*Q (r+a^n*p)) (hp : OddUnit p) (hn : n=3 ∨ n=7 ∨ n=8) : False := by
  have hh := smallGap hd hr hv hw hp (by omega)
  have hv1 := rootUnit hd hr hv
  rcases hn with rfl|rfl|rfl
  · exact oddObstruction 1 (by decide) hv1.norm (hh.down (by decide))
  · exact oddObstruction 3 (by decide) hv1.norm (hh.down (by decide))
  · apply oddObstruction 4 (by decide) (hv1.norm.add (vpow 4).int) (x:=w)
    apply ((hh.sub (hv1.raise 9)).sub ((vtwo.mul (vpow 9)).down (by decide))).eq
    norm_num
    linear_combination -v*a^4*a_relation

def H (d r v w h : K) := 2*v*(w+v)+B d r*h+shift d r*h^2

-- The numerator in the chart is close to four times the base square.
theorem approxH (hd : V 2 (emb d-1)) (hr : V 2 r) (hv : v^2=emb d*Q r)
    (hw : w^2=emb d*Q (r+h)) (hh : V (5+n) h) (_hn : 7 ≤ n) :
    V (10+n) (H (emb d) r v w h-4*v^2+(w-v)^2) := by
  have hb := (deriv hd hr).norm
  have hs : V 0 (shift (emb d) r) :=
    ((((hr.int.pow 2).left vtwo.int).add hr.int).add vtwo.int).left (vint d)
  have hq := (changeQ hr.int hv hw hh).down (by omega : 10+n ≤ 5+n+(5+n))
  have hm := (vtwo.mul (hh.left hb)).down (by omega : 10+n ≤ 5+(5+n))
  apply ((hq.add hm).add ((hh.sq.down (by omega)).left hs)).eq
  unfold H; ring

set_option maxHeartbeats 600000 in
theorem liftOn (hv : v^2=emb d*Q r) (hv0 : v ≠ 0)
    (hw : w^2=emb d*Q (r+h)) (hh : h ≠ 0)
    (hk : H (emb d) r v w h = 4*emb d*k) (hk0 : k ≠ 0) (hd : emb d ≠ 0) :
    On (-5) d (h^2/(4*k)) := by
  let D := emb d
  let c := (2*v*(w+v)+B D r*h)/h^2
  have hc : c*h^2=2*v*(w+v)+B D r*h := div_mul_cancel₀ _ (pow_ne_zero _ hh)
  have he := quadratic D r v h w c hv hw hc hh
  have hu := (identities D r v c hv).1
  let Y := (N D v c*h-M D r v c)/(2*v)
  have hy : 2*v*Y=N D v c*h-M D r v c :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hv0)
  let X := c+shift D r
  have heq : Y^2 = cubic D X := by
    apply mul_left_cancel₀ (show 4*v^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv0))
    unfold X
    linear_combination (2*v*Y+N D v c*h-M D r v c)*hy + N D v c*he - hu
  have hx : X*h^2=4*D*k := by
    unfold X; rw [add_mul,hc]; exact hk
  have hx0 := left_ne_zero_of_mul (show X*h^2 ≠ 0 by
    rw [hx]; exact mul_ne_zero (mul_ne_zero (by norm_num) hd) hk0)
  rw [show h^2/(4*k)=D/X by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hk0) hx0,mul_comm,hx]; ring]
  refine ⟨D*Y/X^2,?_⟩
  rw [div_pow,mul_pow,heq]
  change _ = D*(D/X)*G (-5) (D/X)
  norm_num [cubic,G]; field_simp; ring

-- Write the change in quartic parameter as h = a^(5+n) p.
-- After a choice of sign, w-v is divisible by a^n. The denominator
-- k = H/(4d) then approximates Q(r). At n = 8 the square of w-v
-- contributes one extra term, which determines the translation case.
set_option maxHeartbeats 800000 in
theorem chartLift (hd : V 2 (emb d-1)) (hr : V 2 r) (hv : v^2=emb d*Q r)
    (hw : w^2=emb d*Q (r+a^(5+n)*p)) (hp : OddUnit p) (hn : 7 ≤ n) :
    ∃ k, V 1 (k-1) ∧ On (-5) d (a^(n+n)*(p^2/k)) ∧
      (∀ i : ℕ, i ≤ n → 10+i ≤ n+n → V i (k-Q r)) ∧
      (n=8 → V 7 (k-Q r+a^6)) := by
  let h := a^(5+n)*p
  have hh : V (5+n) h := (vpow _).right hp.int
  have hv1 := rootUnit hd hr hv
  have he : V (5+n+2) (w^2-v^2-a^(5+n)) := smallGap hd hr hv hw hp (by omega)
  obtain ⟨u,hu,huv⟩ := chooseSign (n:=n) (x:=w) (by omega) hv1
    (((he.down (by omega : 5+n ≤ 5+n+2)).add (vpow _)).eq (by ring))
  have hw' := hu.trans hw
  let k := H (emb d) r v u h/(4*emb d)
  have hd0 := hd.ne
  have hk : H (emb d) r v u h=4*emb d*k :=
    (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hd0)).symm
  have hA := approxH hd hr hv hw' hh hn
  have high (i : ℕ) (hi : i ≤ n) (hi' : 10+i ≤ n+n) : V i (k-Q r) := by
    have h0 := (hA.down (by omega : 10+i ≤ 10+n)).sub (huv.sq.down hi')
    apply (h0.divide4.div hd).eq
    rw [hk,hv]; field_simp; ring
  have hk1 : V 1 (k-1) :=
    ((high 1 (by omega) (by omega)).add (hr.qsub.down (by decide))).eq (by ring)
  refine ⟨k,hk1,?_,high,?_⟩
  · have h0 : h ≠ 0 := mul_ne_zero (pow_ne_zero _ an) hp.ne
    have hh' := liftOn hv hv1.ne hw' h0 hk hk1.ne hd0
    rw [show a^(n+n)*(p^2/k)=h^2/(4*k) by
      unfold h; rw [pow_add a 5,a_relation,pow_add]; ring]
    exact hh'
  · intro hn8
    subst n
    have h9 : ¬V 9 (u-v) := by
      intro hv9
      have h5 : V 5 (u+v) := ((hv9.down (by decide : 5 ≤ 9)).add
        (vtwo.right hv1.norm)).eq (by ring)
      have hh14 : V 14 (w^2-v^2) := (hv9.mul h5).eq (by rw [←hu]; ring)
      exact exactPow 13 ((hh14.sub (he.down (by decide))).eq (by ring))
    have h8 := V.divpow (i:=8) (j:=0) huv
    have hl : V 1 ((u-v)/a^8-1) := by
      apply h8.residue.resolve_left
      intro bad
      exact h9 ((bad.raise 8).eq (mul_div_cancel₀ _ (pow_ne_zero _ an)))
    have hh17 : V 17 ((u-v)^2-a^16*emb d) := by
      apply ((((hl.unitMul hl).sub (hd.down (by decide))).raise 16)).eq
      have := an
      field_simp; ring
    apply ((((hA.down (by decide : 17 ≤ 10+8)).sub hh17).divide4 (n:=7)).div hd).eq
    rw [hk,hv,show a^16=a^6*(a^5)^2 by ring,a_relation]; field_simp; ring

end
end FctQuarticProof.DyadicFive.Halving
