import Mathlib

set_option maxHeartbeats 1600000 in
private theorem smallCheck :
    ∀ i j : Fin 2, ∀ k : Fin 27,
      (((i.val : ℤ) + 1)^2 + ((j.val : ℤ) + 1)^2 + ((k.val : ℤ) + 1)^2).natAbs.Prime →
      (k.val : ℤ) + 1 ≤ 21 ∧ ((k.val : ℤ) + 1 = 1 ∨ ((k.val : ℤ) + 1) % 3 = 0) := by
  decide +kernel

private theorem restrict (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ax : x ≤ 2) (ay : y ≤ 2) (az : z ≤ 27)
    (hp : (x^2 + y^2 + z^2).natAbs.Prime) :
    z ≤ 21 ∧ (z = 1 ∨ z % 3 = 0) := by
  have h := smallCheck ⟨(x-1).toNat, by omega⟩ ⟨(y-1).toNat, by omega⟩
    ⟨(z-1).toNat, by omega⟩
  dsimp only at h
  rw [show ((x-1).toNat : ℤ) + 1 = x by omega,
    show ((y-1).toNat : ℤ) + 1 = y by omega,
    show ((z-1).toNat : ℤ) + 1 = z by omega] at h
  exact h hp

theorem Conjectures.Cuts.Refute22238161550c5263b4b79d85 : ¬ (by
  classical
  exact
    let isPurePosPrime : Quaternion ℤ → Prop := fun q =>
      q.re = 0 ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2).natAbs.Prime
    (¬ ∃ p q r : Quaternion ℤ, isPurePosPrime p ∧ isPurePosPrime q ∧ isPurePosPrime r ∧ p + q + r = ⟨0, 3, 4, 4⟩) ∧
    (∀ w : Quaternion ℤ,
      w.re = 0 → 4 ≤ w.imI → 4 ≤ w.imJ → 4 ≤ w.imK →
      Odd (w.imI + w.imJ + w.imK) →
      ∃ p q r : Quaternion ℤ, isPurePosPrime p ∧ isPurePosPrime q ∧ isPurePosPrime r ∧ p + q + r = w)) := by
  intro h
  obtain ⟨p,q,r,⟨_,px,py,pz,hp⟩,⟨_,qx,qy,qz,hq⟩,⟨_,rx,ry,rz,hr⟩,e⟩ :=
    h.2 ⟨0,4,4,29⟩ rfl (by decide) (by decide) (by decide) ⟨18, by decide⟩
  have ex : p.imI + q.imI + r.imI = 4 := congrArg (fun v : Quaternion ℤ => v.imI) e
  have ey : p.imJ + q.imJ + r.imJ = 4 := congrArg (fun v : Quaternion ℤ => v.imJ) e
  have ez : p.imK + q.imK + r.imK = 29 := congrArg (fun v : Quaternion ℤ => v.imK) e
  have a := restrict _ _ _ px py pz (by omega) (by omega) (by omega) hp
  have b := restrict _ _ _ qx qy qz (by omega) (by omega) (by omega) hq
  have c := restrict _ _ _ rx ry rz (by omega) (by omega) (by omega) hr
  omega
