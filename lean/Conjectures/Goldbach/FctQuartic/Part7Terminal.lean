import Conjectures.Goldbach.FctQuartic.Part7Isogeny
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field
noncomputable section
variable {s t c : K} {n i j : ℕ} {d : 𝓞 K}

-- The leading coefficient c of s at order n is fixed modulo a^i.
-- One halving step subtracts ten from n and preserves c at this precision.
def Disk (n i : ℕ) (c s : K) := V (n+i) (s-a^n*c)

theorem Disk.size (h : Disk n i c s) (hc : V 1 (c-1)) (hi : 1 ≤ i := by decide) :
    V n s ∧ s ≠ 0 := by
  have hh : V (n+1) (s-a^n) :=
    (((show V (n+i) _ from h).down (by omega : n+1 ≤ n+i)).add (hc.raise n)).eq (by ring)
  exact ⟨hh.base (by omega),hh.avoid⟩

theorem descend (h : On (-5) d s) (hd : IsUnit d) (hc : V 1 (c-1))
    (hi : 1 ≤ i) (lo : 2 ≤ n) (hin : i ≤ n) (k : ℕ) (hs : Disk (n+10*k) i c s) :
    ∃ t, On (-5) d t ∧ Disk n i c t := by
  induction k generalizing s with
  | zero => exact ⟨s,h,by simpa using hs⟩
  | succ k ih =>
    rw [show n+10*(k+1)=10+(n+10*k) by omega] at hs
    obtain ⟨vs,hs0⟩ := hs.size hc hi
    obtain ⟨t,ht,_,_,he⟩ := halve h hd vs hs0 (by omega : i ≤ n+10*k) hi (by omega)
    apply ih ht
    unfold Disk at *
    rw [Nat.add_assoc] at hs
    apply (he.add hs.divide4).eq
    rw [pow_add a 10,show a^10=4 by rw [show 10=5*2 by decide,pow_mul,a_relation]; norm_num]
    ring

theorem oneClose : V 1 ((1:K)-1) := by simpa using vzero 1

theorem plusClose {m : ℕ} (hm : 1 ≤ m := by decide) : V 1 (1+a^m-1) :=
  ((vpow m).down hm).eq (by ring)

theorem V.OddFail (h : V (i+i+2) (G (-5) s-c^2-a^(i+i+1)))
    (hi : 3 ≤ i) (hi' : i < 5) (hc : V 1 (c-1)) (hs : V n s) (hn : 1 ≤ n)
    (hs0 : s ≠ 0) (hp : On (-5) d s) (hd : IsUnit d) : False := by
  have hg := hs.Gsub (-5)
  have h6 : V 6 (G (-5) s-c^2) :=
    ((h.down (by omega : 6 ≤ i+i+2)).add ((vpow (i+i+1)).down (by omega))).eq (by ring)
  exact (classPair (hp.cls hd hs0 (hg.ne hn)) hc h6).excl hg.norm i hi' hc.norm h

set_option maxHeartbeats 600000 in
theorem terminalFour (hp : On (-5) d s) (hd : IsUnit d)
    (hs : Disk 4 4 1 s ∨ Disk 4 4 (1+a^2) s) : False := by
  have aux (c : K) (hc : V 1 (c-1)) (h : Disk 4 4 c s) (v : K) (hv : V 1 (v-1))
      (he : V 8 (1-a^4*c-v^2-a^7)) : False := by
    obtain ⟨vs,h0⟩ := h.size hc
    have h' : V 8 (G (-5) s-v^2-a^7) := by
      have h4 := (vfour.mul vs).down (by decide : 8 ≤ 10+4)
      unfold Disk at h
      apply (((he.sub h).sub h4).add (vs.sq.left (vnat 5))).eq
      norm_num [G]; ring
    exact V.OddFail (i:=3) h' (by decide) (by decide) hv vs (by decide) h0 hp hd
  have h7 : V 8 (1-a^4-(1+a^2)^2-a^7) := by
    apply (((vtwo.mul (vpow 4)).down (by decide : 8 ≤ 5+4)).neg.sub
      ((vtwo.mul (vpow 7)).down (by decide))).eq
    linear_combination -a^2*a_relation
  rcases hs with h|h
  · exact aux 1 oneClose h _ (plusClose (m:=2)) (by simpa using h7)
  · apply aux _ (plusClose (m:=2)) h (1+a^2+a^3)
      (((plusClose (m:=2)).add ((vpow 3).down (by decide))).eq (by ring))
    apply (h7.sub ((vtwo.mul (vpow 3)).right
      ((vone.add (vpow 2).int).add (vpow 3).int))).eq
    ring

set_option maxHeartbeats 600000 in
theorem terminalSix (hp : On (-5) d s) (hd : IsUnit d)
    (hs : Disk 6 4 1 s) : False := by
  obtain ⟨vs,h0⟩ := hs.size oneClose
  let c := 1+a^3+a^4
  have hc : V 1 (c-1) :=
    ((plusClose (m:=3)).add ((vpow 4).down (by decide))).eq (by unfold c; ring)
  have he : V 10 (G (-5) s-c^2-a^9) := by
    have h4 := (vfour.mul vs).down (by decide : 10 ≤ 10+6)
    have h2 := (vtwo.mul (vpow 6)).down (by decide : 10 ≤ 5+6)
    have h3 := (vtwo.mul (vpow 7)).down (by decide : 10 ≤ 5+7)
    have h8 := (vtwo.mul (vpow 8)).down (by decide : 10 ≤ 5+8)
    have h9 := (vtwo.mul (vpow 9)).down (by decide : 10 ≤ 5+9)
    unfold Disk at hs
    apply (((((((vs.sq.down (by decide : 10 ≤ 6+6)).left (vnat 5)).sub h4).sub hs).sub h2).sub h3).sub h8).sub h9 |>.eq
    unfold c
    norm_num [G]
    linear_combination -(a^3+a^4)*a_relation
  exact V.OddFail (i:=4) he (by decide) (by decide) hc vs (by decide) h0 hp hd

-- The last dual isogeny on the translated twist needs two more digits.
set_option maxHeartbeats 600000 in
theorem terminalTwist (hp : On (-5) d s) (hd : IsUnit d)
    (hs : Disk 14 6 (1+a^3) s) : False := by
  obtain ⟨vs,h0⟩ := hs.size (plusClose (m:=3))
  obtain ⟨t,ht,vt,ht0,h1⟩ := first hp hd (n:=4) (by decide) vs h0
    (by decide : 6 ≤ 4+5) (by decide) (by decide)
  obtain ⟨u,hu,vu,hu0,h2,h3⟩ := second ht hd (by decide) vt ht0
  have ht' : V 10 (t-a^4*(1+a^3)) := by
    unfold Disk at hs
    apply (h1.add (V.divide4 (n:=10) hs)).eq
    rw [show a^14=a^4*(a^5)^2 by ring,a_relation]; ring
  have he : V 10 (G (-5) u-(1+a^2)^2-a^9) := by
    have h4 := (vfour.mul vt).down (by decide : 10 ≤ 10+4)
    have h5 := (vtwo.mul vt.sq).down (by decide : 10 ≤ 5+(4+4))
    have h6 := (h2.mul (vu.add vt)).down (by decide : 10 ≤ (4+4)+4)
    have h7 := (vtwo.mul (vpow 7)).down (by decide : 10 ≤ 5+7)
    have h9 := (vtwo.mul (vpow 9)).down (by decide : 10 ≤ 5+9)
    apply (((((((h6.left (vnat 5)).add (h5.left (vnat 15))).sub h4).sub ht').sub
      ((h3.down (by decide : 10 ≤ 4+4+4)).left (vnat 5))).sub h7).sub h9).eq
    norm_num [G]
    linear_combination -(a^2+a^4)*a_relation
  exact V.OddFail (i:=4) he (by decide) (by decide) (plusClose (m:=2))
    vu (by decide) hu0 hu hd

open NumberField.InfinitePlace

theorem signAtReal (hp : On (-5) f s) (hn : G (-5) s ≠ 0) : ¬ PairSq (-(G (-5) s)) := by
  classical
  obtain ⟨w,hw⟩ := Fintype.card_pos_iff.mp (show 0 < nrRealPlaces K by rw [real_places]; decide)
  let σ := embedding_of_isReal hw
  have ha : 1 < σ a := by
    apply (show Odd (5:ℕ) by decide).pow_lt_pow.mp
    rw [← map_pow,a_relation,map_ofNat]; norm_num
  have hd : 0 < σ (emb f) := by
    unfold f
    rw [map_sub,map_add,map_pow,map_pow,map_one,embA,map_sub,map_add,map_pow,map_pow,map_one]
    nlinarith [one_lt_pow₀ ha (by decide : (3:ℕ) ≠ 0)]
  rintro ⟨z,hz⟩
  have hlt : σ (G (-5) s) < 0 := by
    have hne := (map_ne_zero σ).mpr hn
    refine lt_of_le_of_ne ?_ hne
    rcases hz with hz|hz <;> apply_fun σ at hz <;>
      simp only [map_neg,map_pow,map_mul,map_ofNat] at hz <;> nlinarith [sq_nonneg (σ z)]
  have hs : 0 < σ s := by
    by_contra! h
    norm_num [G] at hlt
    simp only [map_ofNat] at hlt
    nlinarith [sq_nonneg (σ s)]
  obtain ⟨y,hy⟩ := hp
  apply_fun σ at hy
  rw [map_pow,map_mul,map_mul] at hy
  exact (not_lt_of_ge (sq_nonneg (σ y))) (hy.trans_lt (mul_neg_of_pos_of_neg (mul_pos hd hs) hlt))

set_option maxHeartbeats 240000 in
theorem terminalTwo (hp : On (-5) f s) (hs : Disk 2 1 1 s) : False := by
  obtain ⟨vs,h0⟩ := hs.size oneClose
  have hg := vs.Gsub (-5)
  have hn := hg.ne (by decide)
  have h3 : V 3 (s-a^2) := by simpa [Disk] using hs
  obtain ⟨y,hy⟩ := hp
  have hf : V 4 (emb f-1-a^2-a^3) :=
    (vtwo.neg.down (by decide : 4 ≤ 5)).eq (by unfold f; rw [map_sub,map_add,map_pow,map_pow,map_one,embA]; ring)
  have hf2 : V 2 (emb f-1) := (((hf.down (by decide : 2 ≤ 4)).add (vpow 2)).add
    ((vpow 3).down (by decide))).eq (by ring)
  have hy4 : V 4 (y^2-s) :=
    (vs.mul (hf2.unitMul hg)).eq (by rw [hy]; ring)
  have hy3 : V 3 (y^2-a^2) := ((hy4.down (by decide : 3 ≤ 4)).add h3).eq (by ring)
  have hs4 : V 4 (s-a^2) :=
    ((V.liftOdd (i:=1) hy3 (by decide) va.int).sub hy4).eq (by ring)
  have vy : V 1 y := (V.sqrt (i:=1) ((hy4.down (by decide : 2 ≤ 4)).add vs |>.eq (by ring)))
  have hfg : V 4 (emb f*G (-5) s-1-a^3) := by
    apply ((((((hf2.mul hg).down (by decide : 4 ≤ 2+2)).add hf).sub hs4).sub
      ((vfour.mul vs).down (by decide : 4 ≤ 10+2))).add ((vs.sq.down (by decide : 4 ≤ 2+2)).left (vnat 5))).eq
    norm_num [G]; ring
  have hy6 : V 6 (y^2-s-a^5) :=
    (((vs.mul hfg).down (by decide : 6 ≤ 2+4)).add ((h3.mul (vpow 3)).down (by decide : 6 ≤ 3+3))).eq (by rw [hy]; ring)
  let c := 1+y+a^2
  have hc : V 1 (c-1) := (vy.add ((vpow 2).down (by decide))).eq (by unfold c; ring)
  have he : V 6 (G (-5) s-c^2-a^5) := by
    have hh := (((hs4.mul (vs.add (vpow 2))).down (by decide : 6 ≤ 4+2)).left (vnat 5))
    have h6 := ((vtwo.mul vy).down (by decide : 6 ≤ 5+1)).right (vone.add (vpow 2).int)
    have h7 := (vtwo.mul (vpow 2)).down (by decide : 6 ≤ 5+2)
    have h8 := ((vtwo.mul vs).down (by decide : 6 ≤ 5+2)).left (vnat 3)
    have h9 := (vtwo.mul (vpow 5)).down (by decide : 6 ≤ 5+5)
    have h10 := (vfour.mul (vpow 4)).down (by decide : 6 ≤ 10+4)
    apply ((((((hh.sub hy6).sub h6).sub h7).sub h8).sub h9).add h10).eq
    unfold c; norm_num [G]; ring
  have hh : V 4 (G (-5) s-c^2) := ((he.down (by decide : 4 ≤ 6)).add
    ((vpow 5).down (by decide))).eq (by ring)
  have hp' : On (-5) f s := ⟨y,hy⟩
  have pair := (classSign (hp'.cls f_unit h0 hn) hc hh).resolve_right (signAtReal hp' hn)
  exact pair.excl hg.norm 2 (by decide) hc.norm he

end
end FctQuarticProof.DyadicFive.Halving
