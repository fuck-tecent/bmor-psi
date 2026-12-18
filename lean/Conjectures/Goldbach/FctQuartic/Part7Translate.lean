import Conjectures.Goldbach.FctQuartic.Part7Point
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field
noncomputable section
variable {s t b r : K} {n : ℕ}

def mid (s t : K) := (s+t)*(1+5*s*t)-10*s*t
def den (s t : K) := (1-5*s*t)^2

-- The chord law followed by the involution x ↦ 1/(5x).
set_option maxHeartbeats 900000 in
theorem chord {y z : K} (hy : y^2=emb f*s*G (-5) s)
    (hz : z^2=emb f*t*G (-5) t) (he : emb f*r=y*z)
    (hne : s ≠ t) (hd : den s t ≠ 0) : On (-5) f ((mid s t+2*r)/den s t) := by
  have hf := unitD f_unit
  have hst := sub_ne_zero.mpr hne
  let m := (y-z)/(s-t)
  let u := m^2/(5*emb f)+1-s-t
  let L := fun x => y+m*(x-s)
  have hm : m*(s-t)=y-z := div_mul_cancel₀ _ hst
  have hu : m^2=5*emb f*(u+s+t-1) := by unfold u; field_simp; ring
  have ht : L t=z := by unfold L; linear_combination -hm
  have hu' : (L u)^2=emb f*u*G (-5) u := by
    apply mul_left_cancel₀ hst
    have hs' : (L s)^2=emb f*s*G (-5) s := by simpa [L] using hy
    have ht' : (L t)^2=emb f*t*G (-5) t := by rw [ht,hz]
    unfold L at hs' ht' ⊢
    simp only [G,Int.cast_neg,Int.cast_ofNat] at hs' ht' ⊢
    linear_combination (u-t)*hs'-(u-s)*ht'+(s-t)*(u-s)*(u-t)*hu
  have hr : r^2=s*t*G (-5) s*G (-5) t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hf)
    rw [←mul_pow,he,mul_pow,hy,hz]; ring
  have hv : 5*u*(s-t)^2=mid s t-2*r := by
    apply mul_left_cancel₀ hf
    unfold mid
    have h := congrArg (fun x : K => x^2) hm
    norm_num [G] at hy hz
    linear_combination (h-(s-t)^2*hu)+hy+hz+2*he
  have hh : 5*u*(mid s t+2*r)=den s t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hst)
    unfold mid den at *
    norm_num [G] at hr
    linear_combination ((s+t)*(1+5*s*t)-10*s*t+2*r)*hv - 4*hr
  have hu0 : u ≠ 0 := by intro h; apply hd; rw [←hh,h]; ring
  rw [show (mid s t+2*r)/den s t=1/(5*u) by
    rw [div_eq_div_iff hd (by exact mul_ne_zero (by norm_num) hu0),mul_comm,hh,one_mul]]
  refine ⟨L u/(5*u^2),?_⟩
  rw [div_pow,hu']
  norm_num [G]; field_simp; ring

-- The sign of the chord can be chosen after taking a square root.
theorem translate {u : K} (hp : On (-5) f (a^16*t)) (hb : On (-5) f (a^16*b))
    (htb : t ≠ b) (hd : den (a^16*t) (a^16*b) ≠ 0)
    (hr : u^2=t*b*G (-5) (a^16*t)*G (-5) (a^16*b)) :
    On (-5) f ((mid (a^16*t) (a^16*b)+2*(a^16*u))/den (a^16*t) (a^16*b)) := by
  obtain ⟨y,hy⟩ := hp
  obtain ⟨z,hz⟩ := hb
  have hh : (emb f*(a^16*u))^2=(y*z)^2 := by
    rw [mul_pow,mul_pow,mul_pow,hr,hy,hz]; ring
  have hn : a^16*t ≠ a^16*b := fun e => htb (mul_left_cancel₀ (pow_ne_zero _ an) e)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · exact chord hy hz h hn hd
  · exact chord hy (z:=-z) (by rw [neg_sq,hz]) (by rw [mul_neg]; exact h) hn hd

def B0 : K := 1+a^3+a^8+a^9+a^11
def R0 : K := 1+a^3+a^4+a^5+a^7

theorem bnear (hb : V 12 (b-B0)) : V 8 (b-(1+a^3)) := by
  apply ((((hb.down (by decide : 8 ≤ 12)).add (vpow 8)).add
    ((vpow 9).down (by decide))).add ((vpow 11).down (by decide))).eq
  unfold B0; ring

theorem bunit (hb : V 12 (b-B0)) : V 1 (b-1) :=
  (((bnear hb).down (by decide : 1 ≤ 8)).add (plusClose (m:=3))).eq (by ring)

theorem rnear : V 1 (R0-1) := by
  apply ((((plusClose (m:=3)).add ((vpow 4).down (by decide))).add
    ((vpow 5).down (by decide))).add ((vpow 7).down (by decide))).eq
  unfold R0; ring

theorem rootApprox (ht : V 12 (t-(1+a^3))) (hb : V 12 (b-B0)) :
    V 12 (t*b-R0^2) := by
  have h : V 12 (R0^2-(1+a^3)*B0) := by
    apply ((((((vpow 3).int.left vtwo.int).add (vpow 2).int).add va.int).add
      (vnat 3)).raise 12).eq
    unfold R0 B0
    linear_combination (2*a^10+a^9+a^8+2*a^7+a^5+a^4)*a_relation
  exact (((ht.right (bunit hb).norm).add (hb.left (plusClose (m:=3)).norm)).sub h).eq (by ring)

theorem highRoot (ht : V 12 (t-(1+a^3))) (hb : V 12 (b-B0))
    (hr : V 16 (r^2-t*b)) :
    ∃ u : K, u^2=r^2 ∧ V 14 (t+b+2*u-a^8*(1+a^3)) := by
  obtain ⟨u,hu,hc⟩ := chooseSign (n:=7) (x:=r) (by decide) rnear
    ((((hr.down (by decide : 12 ≤ 16)).add (rootApprox ht hb))).eq (by ring))
  have h7 : V 7 (b+u-a^4) := by
    apply ((((((bnear hb).down (by decide : 7 ≤ 8)).add hc).add (vpow 7)).add
      ((vtwo.mul (vpow 3)).down (by decide))).add (vfour.down (by decide))).eq
    unfold R0; rw [a_relation]; ring
  have hh : V 14 ((b+u)^2-a^8) := by
    apply (h7.sq.add (((vtwo.mul (vpow 4)).mul h7).down (by decide))).eq
    ring
  have h6 : V 6 (b*(1+a^3)-1) := by
    apply (((((bnear hb).down (by decide : 6 ≤ 8)).right (plusClose (m:=3)).norm).add
      ((vtwo.mul (vpow 3)).down (by decide))).add (vpow 6)).eq
    ring
  have hh' : V 14 (b*(t+b+2*u-a^8*(1+a^3))) := by
    apply ((hh.sub (hr.down (by decide))).sub (h6.raise 8)).eq
    linear_combination hu
  exact ⟨u,hu,(hh'.div (bunit hb)).eq (mul_div_cancel_left₀ _ (bunit hb).ne)⟩


theorem lowRoot (ht : V 7 (t-(1+a^3)-a^6)) (hb : V 12 (b-B0))
    (hr : V 16 (r^2-t*b)) : V 7 (t+b+2*r-a^6) := by
  have h6 : V 6 (t-b) :=
    (((ht.sub ((bnear hb).down (by decide))).down (by decide : 6 ≤ 7)).add (vpow 6)).eq (by ring)
  have h3 : V 3 (r-b) := close (by decide) (bunit hb).norm
    (((hr.down (by decide : 6 ≤ 16)).add (h6.right (bunit hb).norm)).eq (by ring))
  apply (((ht.sub ((bnear hb).down (by decide))).add
    ((vtwo.mul h3).down (by decide))).add ((vfour.down (by decide)).right (bunit hb).norm)).eq
  ring

theorem translated {i j : ℕ} {c : K}
    (h : On (-5) f ((mid (a^16*t) (a^16*b)+2*(a^16*r))/den (a^16*t) (a^16*b)))
    (ht : V 0 t) (hb : V 0 b) (hr : V 0 r)
    (he : V (i+j) (t+b+2*r-a^i*c)) (hij : i+j ≤ 16) :
    ∃ s, On (-5) f s ∧ Disk (16+i) j c s := by
  let S := a^16*t
  let T := a^16*b
  have vs := ht.raise 16
  have vt := hb.raise 16
  have hst : V 32 (S*T) := (vs.mul vt).down (by decide : 32 ≤ 16+16)
  have hk : V 32 (1-5*S*T-1) := (hst.left (vnat 5)).neg.eq (by ring)
  have hd : V 32 (den S T-1) := (hk.unitMul hk).eq (by unfold den; ring)
  have hm : V 32 (mid S T-(S+T)) := by
    apply (hst.right (((vs.add vt).int.left (vnat 5)).sub (vnat 10))).eq
    unfold mid S T; ring
  have hv : V 16 (mid S T+2*(a^16*r)) :=
    (((hm.down (by decide : 16 ≤ 32)).add (vs.add vt)).add
      ((hr.raise 16).left vtwo.int)).eq (by unfold S T; ring)
  refine ⟨_,h,?_⟩
  unfold Disk
  rw [Nat.add_assoc]
  apply ((((hv.changeDiv hd (by decide)).down (by omega : 16+(i+j) ≤ 16+32)).add
    (hm.down (by omega))).add (he.raise 16)).eq
  unfold S T; rw [pow_add]; ring

-- At order sixteen there are two cases for the normalized coordinate t.
-- The chord with the fixed point gives order twenty-two or twenty-four.
-- The first case reaches terminalTwo after two halvings. The second
-- requires six digits of precision to use terminalTwist.
set_option maxHeartbeats 800000 in
theorem twistEnd (hp : On (-5) f (a^16*t))
    (ht : V 7 (t-(1+a^3)-a^6) ∨ V 12 (t-(1+a^3))) : False := by
  obtain ⟨b,hb,hb0⟩ := translationPoint
  have htb : t ≠ b := by
    rintro rfl
    rcases ht with ht|ht
    · exact exactPow 6 ((((bnear hb0).down (by decide : 7 ≤ 8)).sub ht).eq (by ring))
    · exact exactPow 8 ((((((ht.sub hb0).down (by decide : 9 ≤ 12)).sub
        (vpow 9)).sub ((vpow 11).down (by decide)))).eq (by ring))
  have vt : V 0 t := by
    rcases ht with ht|ht
    · exact ((ht.int.add (plusClose (m:=3)).norm).add (vpow 6).int).eq (by ring)
    · exact (ht.int.add (plusClose (m:=3)).norm).eq (by ring)
  have vb := (bunit hb0).norm
  have vs := vt.raise 16
  have vw := vb.raise 16
  have hd : den (a^16*t) (a^16*b) ≠ 0 := by
    apply pow_ne_zero
    have hv := ((vs.mul vw).left (vnat 5)).neg
    exact (hv.eq (show _ = 1-5*(a^16*t)*(a^16*b)-1 by ring)).ne (by decide)
  have hex : ∃ r, r^2=t*b*G (-5) (a^16*t)*G (-5) (a^16*b) := by
    obtain ⟨y,hy⟩ := hp
    obtain ⟨z,hz⟩ := hb
    refine ⟨y*z/(emb f*a^16),?_⟩
    have hf := unitD f_unit
    have ha := an
    rw [div_pow,mul_pow,hy,hz]; field_simp
  obtain ⟨r,hr⟩ := hex
  have hv : V 16 (r^2-t*b) := by
    apply (((vs.Gsub (-5)).unitMul (vw.Gsub (-5))).left (vt.right vb)).eq
    rw [hr]; ring
  have vr : V 0 r := V.sqrt (i:=0) ((hv.int.add (vt.right vb)).eq (by ring))
  rcases ht with ht|ht
  · have hh := translate hp hb htb hd hr
    have h7 := (lowRoot ht hb0 hv).eq (show _ = t+b+2*r-a^6*1 by ring)
    obtain ⟨u,hu,hs⟩ := translated (i:=6) (j:=1) hh vt vb vr h7 (by decide)
    obtain ⟨s,hp',hs'⟩ := descend (n:=2) hu f_unit oneClose (by decide : 1 ≤ 1)
      (by decide) (by decide) 2 hs
    exact terminalTwo hp' hs'
  · obtain ⟨u,hu,h14⟩ := highRoot ht hb0 hv
    have vu : V 0 u := V.sqrt (i:=0) (hu.symm ▸ vr.sq)
    have hh := translate hp hb htb hd (hu.trans hr)
    obtain ⟨v,hv',hs⟩ := translated (i:=8) (j:=6) hh vt vb vu h14 (by decide)
    obtain ⟨s,hp',hs'⟩ := descend (n:=14) hv' f_unit (plusClose (m:=3))
      (by decide : 1 ≤ 6) (by decide) (by decide) 1 hs
    exact terminalTwist hp' f_unit hs'

end
end FctQuarticProof.DyadicFive.Halving
