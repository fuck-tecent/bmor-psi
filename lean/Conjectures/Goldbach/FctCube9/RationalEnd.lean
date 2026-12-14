import Conjectures.Goldbach.FctCube9.RationalHeight

namespace FctCube9.Rational

private theorem reduce_bound {d U w Y u z y : ℤ} (hd : Cases d)
    (hi : IP d U w Y) (hj : IP d u z y)
    (he : U * D d u (z^2) = w^2 * N d u (z^2)) :
    H u (z^2) ^ 4 ≤ 1008 * H U (w^2) := by
  obtain ⟨hw,hc,_⟩ := hi
  obtain ⟨hz,hcz,hF⟩ := hj
  obtain ⟨k,hD⟩ := (hc.pow_right (n:=2)).symm.dvd_of_dvd_mul_left
    (show w^2 ∣ U * D d u (z^2) from ⟨_,he⟩)
  have hn : N d u (z^2) = U*k := by
    apply mul_left_cancel₀ (show w^2 ≠ 0 by positivity)
    rw [← he,hD]
    ring
  have hN : k ∣ N d u (z^2) := ⟨U,by rw [hn]; ring⟩
  have hdv : k ∣ D d u (z^2) := ⟨w^2,by rw [hD]; ring⟩
  have hk := Int.le_of_dvd (show (0:ℤ) < 144 by decide)
    (common_divisor hd (hcz.pow_right (n:=2)) hF hN hdv)
  have hkp : 0 ≤ k := by
    apply nonneg_of_mul_nonneg_right _ (show 0<w^2 by positivity)
    rw [← hD]
    unfold D
    rw [← hF]
    positivity
  have hm : H (N d u (z^2)) (D d u (z^2)) = H U (w^2)*k := by
    unfold H
    rw [hD,hn,abs_mul,abs_of_nonneg hkp,max_mul_of_nonneg _ _ hkp]
  have hb := height_bound hd (show 0<z^2 by positivity) hF
  rw [hm] at hb
  have hUp : 0 ≤ H U (w^2) := le_trans (sq_nonneg w) (le_max_right _ _)
  linarith only [hb,mul_le_mul_of_nonneg_left hk hUp]

private theorem propagate {d U w u z : ℤ} (hz : 0 < z)
    (he : U * D d u (z^2) = w^2 * N d u (z^2))
    (hg : d=1 ∧ u=3*z^2) : d=1 ∧ U=3*w^2 := by
  obtain ⟨rfl,rfl⟩ := hg
  refine ⟨rfl,?_⟩
  apply mul_right_cancel₀ (show 144*z^8 ≠ 0 by positivity)
  unfold N D F at he
  linear_combination he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem tiny {d u w y : ℤ} (hd : Cases d) (hw : 0<w)
    (hs : y^2 = F d u (w^2)) (hh : H u (w^2) ≤ 10) :
    d=1 ∧ u=3*w^2 := by
  have ht : ∀ i : Fin 21, ∀ j : Fin 3,
      let x := (i.val : ℤ)-10
      let z := (j.val : ℤ)+1
      Int.sqrt (F d x (z^2)) ^ 2 = F d x (z^2) → d=1 ∧ x=3*z^2 := by
    rcases hd with rfl|rfl|rfl <;> decide +kernel
  unfold H at hh
  have h1 : |u| ≤ 10 := (max_le_iff.mp hh).1
  rw [abs_le] at h1
  have h2 : w^2 ≤ 10 := (max_le_iff.mp hh).2
  have h3 : w ≤ 3 := by nlinarith
  let i : Fin 21 := ⟨(u+10).toNat,by omega⟩
  let j : Fin 3 := ⟨(w-1).toNat,by omega⟩
  have hi : (i.val:ℤ)-10=u := by unfold i; simp; omega
  have hj : (j.val:ℤ)+1=w := by unfold j; simp; omega
  specialize ht i j
  dsimp only at ht
  rw [hi,hj] at ht
  apply ht
  rw [← hs, pow_two y, Int.sqrt_eq, Int.natCast_natAbs,sq_abs,pow_two]

private theorem small_of_min {a b : ℤ} (ha : 0<a) (hle : b ≤ a)
    (h : a^4 ≤ 1008*b) : a ≤ 10 := by
  by_contra! hn
  have hc : (11:ℤ)^3 ≤ a^3 := by gcongr; omega
  linarith only [mul_le_mul_of_nonneg_right hc ha.le,h,hle,ha]

theorem classify_ip (fiber : Fiber) {d U w Y : ℤ} (hd : Cases d)
    (hi : IP d U w Y) : d=1 ∧ U=3*w^2 := by
  classical
  by_contra hbad
  let bad (n : ℕ) : Prop :=
    ∃ u z y : ℤ, IP d u z y ∧ ¬(d=1 ∧ u=3*z^2) ∧ H u (z^2) = (n:ℤ)
  have hbad' : ∃ n, bad n :=
    ⟨(H U (w^2)).toNat,U,w,Y,hi,hbad,(Int.toNat_of_nonneg
      (le_trans (sq_nonneg w) (le_max_right _ _))).symm⟩
  obtain ⟨u,z,y,hj,hn,hmin⟩ := Nat.find_spec hbad'
  obtain ⟨q,r,s,hk,he⟩ := halve_ip fiber hd hj
  have hnew : ¬(d=1 ∧ q=3*r^2) := fun t => hn (propagate hk.1 he t)
  have hr := hk.1
  have hp : 0 < H q (r^2) := lt_of_lt_of_le (by positivity : (0:ℤ)<r^2) (le_max_right _ _)
  have hm := Nat.find_min' hbad' (m:=(H q (r^2)).toNat)
    ⟨q,r,s,hk,hnew,(Int.toNat_of_nonneg hp.le).symm⟩
  have hl : H u (z^2) ≤ H q (r^2) := by omega
  have ht := small_of_min hp hl (reduce_bound hd hj hk he)
  exact hnew (tiny hd hk.1 hk.2.2 ht)

theorem classify_E (fiber : Fiber) {d : ℤ} (hd : Cases d)
    {X Y : ℚ} (he : E (d:ℚ) X Y) : d=1 ∧ X=3 := by
  obtain ⟨u,w,y,hi,hx,_⟩ := to_ip he
  obtain ⟨hd1,hu⟩ := classify_ip fiber hd hi
  have hw := hi.1
  refine ⟨hd1,?_⟩
  rw [hx,hu]
  push_cast
  field_simp



end FctCube9.Rational
