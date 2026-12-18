import Conjectures.Goldbach.FctQuartic.Part7Lift
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field Elliptic
noncomputable section
variable {v w r p k t : K} {n i : ℕ}

theorem inDisk {c : K} (hp : OddUnit p) (hk : V 1 (k-1)) (hi : i ≤ 15)
    (he : V i (k*c-1)) : V i (p^2/k-c) := by
  apply (((hp.2.down hi).sub he).div hk).eq
  have := hk.ne; field_simp; ring

theorem scaleDisk {c : K} (n : ℕ) (h : V i (t-c)) : Disk n i c (a^n*t) :=
  (h.raise n).eq (by ring)

theorem firstDisk (hr : V 2 r) (hv : v^2=emb 1*Q r)
    (hc : r=0 ∨ r= -a^2) (hw : w^2=emb 1*Q (r+a^(12+5*n)*p)) (hp : OddUnit p) :
    False := by
  rw [show 12+5*n=5+(7+5*n) by omega] at hw
  obtain ⟨k,hk,hon,hq,_⟩ := chartLift dOne hr hv hw hp (by omega)
  have h4 := hq 4 (by omega) (by omega)
  rw [show 7+5*n+(7+5*n)=4+10*(n+1) by omega] at hon
  rcases hc with rfl|rfl
  · have h4' : V 4 (k*1-1) := by simpa [Q] using h4
    have hs := scaleDisk (4+10*(n+1)) (inDisk hp hk (by decide) h4')
    obtain ⟨s,h,hc⟩ := descend (n:=4) hon isUnit_one oneClose (by decide : 1 ≤ 4)
      (by decide) (by decide) (n+1) hs
    exact terminalFour h isUnit_one (.inl hc)
  · have h4' : V 4 (k*(1+a^2)-1) := by
      have hh := ((h4.add hr.qlinear).right (plusClose (m:=2)).norm).sub (vpow 4)
      exact hh.eq (by ring)
    have hs := scaleDisk (4+10*(n+1)) (inDisk hp hk (by decide) h4')
    obtain ⟨s,h,hc⟩ := descend (n:=4) hon isUnit_one (plusClose (m:=2)) (by decide : 1 ≤ 4)
      (by decide) (by decide) (n+1) hs
    exact terminalFour h isUnit_one (.inr hc)

theorem reciprocalDisk (hw : w^2=emb 1*Q (0+a^(13+5*n)*p)) (hp : OddUnit p) :
    False := by
  rw [show 13+5*n=5+(8+5*n) by omega] at hw
  obtain ⟨k,hk,hon,hq,_⟩ := chartLift dOne zeroTwo (v:=1) (by simp [Q]) hw hp (by omega)
  have h4 := hq 4 (by omega) (by omega)
  rw [show 8+5*n+(8+5*n)=6+10*(n+1) by omega] at hon
  have h4' : V 4 (k*1-1) := by simpa [Q] using h4
  have hs := scaleDisk (6+10*(n+1)) (inDisk hp hk (by decide) h4')
  obtain ⟨s,h,hc⟩ := descend (n:=6) hon isUnit_one oneClose (by decide : 1 ≤ 4)
    (by decide) (by decide) (n+1) hs
  exact terminalSix h isUnit_one hc

theorem recQ {D : K} (ht : t ≠ 0) (hw : w^2=D*Q t) :
    (w/t^2)^2=D*Q t⁻¹ := by
  rw [div_pow,hw]
  unfold Q; field_simp; ring

theorem twistBase : ∃ v : K, v^2=emb f*Q (-a^3) := by
  have h0 : center ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ an)
  have hh := recQ h0 basePoint
  rw [show center⁻¹= -a^3 by unfold center; rw [inv_div]; ring] at hh
  exact ⟨_,hh⟩

theorem oddTwist (hw : w^2=emb f*Q (-a^3+a^(13+5*n)*p)) (hp : OddUnit p) :
    False := by
  obtain ⟨v,hv⟩ := twistBase
  rw [show 13+5*n=5+(8+5*n) by omega] at hw
  obtain ⟨k,hk,hon,hq,h8⟩ := chartLift dTwo ((vpow 3).neg.down (by decide)) hv hw hp (by omega)
  rw [show 8+5*n+(8+5*n)=16+10*n by omega] at hon
  cases n with
  | zero =>
    have he : V 7 (k*(1+a^3+a^6)-1) := by
      have h7 : V 7 (k-(1-a^3)) := by
        apply (((h8 rfl).add ((vpow 12).down (by decide : 7 ≤ 12))).sub
          ((vpow 9).down (by decide))).eq
        unfold Q; ring
      apply ((h7.right ((plusClose (m:=3)).norm.add (vpow 6).int)).sub
        ((vpow 9).down (by decide))).eq
      ring
    exact twistEnd hon (.inl ((inDisk hp hk (by decide) he).eq (by ring)))
  | succ n =>
    have h12 := hq 12 (by omega) (by omega)
    have he : V 12 (k*(1+a^3)-1) := by
      apply ((h12.right (plusClose (m:=3)).norm).add
        ((vpow 15).down (by decide))).eq
      unfold Q; ring
    have hh := scaleDisk (16+10*(n+1)) (inDisk hp hk (by decide) he)
    obtain ⟨s,hs,hs'⟩ := descend (n:=16) hon f_unit (plusClose (m:=3))
      (by decide : 1 ≤ 12) (by decide) (by decide) (n+1) hh
    have ha := an
    have ht : s=a^16*(s/a^16) := (mul_div_cancel₀ _ (pow_ne_zero _ ha)).symm
    apply twistEnd (t:=s/a^16) (by rw [←ht]; exact hs)
    right
    unfold Disk at hs'
    exact (hs'.divpow (i:=16) (j:=12)).eq (by field_simp)

-- The twist cannot occur in the other two residue classes.
theorem noTwistFar (hw : w^2=emb f*Q t) (ht : V 4 t) : False := by
  apply oddObstruction 1 (by decide) (vone.add va.int) (x:=w)
  apply (((ht.qsub.left (vint f)).add dfour).sub
    ((vtwo.mul va).down (by decide))).eq
  rw [hw]; ring

theorem noTwistNear (hw : w^2=emb f*Q (a^2*p)) (hp : OddUnit p) : False := by
  have ht := (vpow 2).right hp.int
  have ht' : V 4 (a^2*p-a^2) :=
    (((vpow 2).mul hp.1).down (by decide : 4 ≤ 2+5)).eq (by ring)
  apply oddObstruction 1 (by decide) vone (x:=w)
  apply ((((((dTwo.mul ht.qsub).down (by decide : 4 ≤ 2+2)).add dfour).add ht.qlinear).add
    ht').add ((vtwo.mul (vpow 2)).down (by decide))).eq
  rw [hw]; ring

end
end FctQuarticProof.DyadicFive.Halving
