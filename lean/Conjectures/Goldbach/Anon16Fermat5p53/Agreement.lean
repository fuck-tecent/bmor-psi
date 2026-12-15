import Conjectures.Goldbach.Anon16Fermat5p53.Comparison

namespace F553Half.COverlap
open Polynomial CLocalTwo F553Profile Fermat553.C53
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]
variable {ι : B →+* D} {b x y : D} {t : K}
variable {p q : B[X]} {k i j n : ℕ} {J : Ideal Integral} {H G : Integral}

theorem weighted_agree {f : B[X]} (ha : Perturb down k n i p f)
    (hb : Perturb down k n j q f) (ht : TopAgree k n p q) (he : b^53=2) (ι : B →+* D) :
    2^k*b^12 ∣ weighted ι b n p - weighted ι b n q := by
  obtain ⟨u,hu,_⟩ := ha
  obtain ⟨v,hv,_⟩ := hb
  rw [weighted,weighted,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro m _
  rw [←sub_mul,←sub_mul,←map_sub]
  by_cases hm : n ≤ m+26
  · have hd := map_dvd ι (ht m hm)
    rw [map_pow,map_ofNat,pow_succ] at hd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((mul_dvd_mul_left _ (smallTwo he)).trans hd) _) _
  · have hd : (2:B)^k ∣ p.coeff m - q.coeff m := by
      rw [hu,hv,coeff_add,coeff_add,add_sub_add_left_eq_sub,
        ←map_ofNat (C:B →+* B[X]) 2,←map_pow,coeff_C_mul,coeff_C_mul,←mul_sub]
      exact dvd_mul_right _ _
    have hh := map_dvd ι hd
    rw [map_pow,map_ofNat] at hh
    exact mul_dvd_mul (dvd_mul_of_dvd_left hh _) (pow_dvd_pow b (by omega))

theorem dir_eq [IsDomain D] {f g h : D} (hb : Prime b) (he : b^53=2) (hg : IsUnit g)
    (ha : Dir b k f g x) (hc : Dir b k f h y) (ht : 2^k*b^12 ∣ g-h) :
    b^12 ∣ y-x := by
  have h2 : (2:D) ≠ 0 := he ▸ pow_ne_zero 53 hb.ne_zero
  have hh : 2^k*b^12 ∣ 2^k*(g*(y-x)) := by
    convert dvd_sub (dvd_sub ha hc) (dvd_mul_of_dvd_left ht (-(1+2^k*y))) using 1
    ring
  have hz := (mul_dvd_mul_iff_left (pow_ne_zero k h2)).mp hh
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hg
  simpa only [mul_right_comm g (y-x) d,hd,one_mul] using dvd_mul_of_dvd_left hz d

variable [IsDomain D] (a : Place ι b t)
include a

theorem Place.unit (h : Full down n p) : IsUnit (weighted ι b n p) := by
  obtain ⟨w,hw,hn⟩ := a.dy.low (i:=0) (by decide) h.1 (by rw [h.2,add_zero])
  rw [hw,mul_zero,pow_zero,one_mul]
  exact a.localUnit _ hn

set_option maxHeartbeats 1200000 in
theorem Place.same (s : Signal J p H k i) (r : Signal J p G n j) (hk : n ≤ k)
    (ha : Points ι b p H k x) (hc : Points ι b p G n y)
    {g : Fiber} (he : J.map red = Ideal.span {g}) (hd : g.norm.natDegree=p.natDegree)
    (hs : ∀ t : Integral, 2*t ∈ J → t ∈ J) : b^12 ∣ y-x := by
  have ht := compare he hs r.near (r.degree.trans hd.symm).le r.red_ne
    (s.near.weaken hk) (s.degree.trans hd.symm).le r.depth
  dsimp at ht
  rw [hd,←s.degree,coeff_natDegree,s.degree,←r.degree,coeff_natDegree,r.degree] at ht
  have hA := (PerturbFlip s.error).mul_left
    (full_unit (q:=C G.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact r.unit))
  have hB := (PerturbFlip r.error).mul_left
    (full_unit (q:=C H.norm.leadingCoeff) (natDegree_C _) (by rw [coeff_C_zero];exact s.unit))
  rw [zero_add,mul_left_comm (C G.norm.leadingCoeff) (C H.norm.leadingCoeff)] at hA
  rw [zero_add] at hB
  obtain hlt|rfl := lt_or_eq_of_le hk
  · exact (hB.no_top r.gap.2 (by decide) (ht.symm.trans (top_of_perturb hlt hA))).elim
  have hh := weighted_agree hA hB ht a.dy.two ι
  rw [a.const _ s.degree.le,a.const _ r.degree.le] at hh
  unfold Points at ha hc
  have h := ha.scale (ι G.norm.leadingCoeff)
  rw [mul_left_comm] at h
  exact dir_eq a.dy.prime a.dy.two ((r.unit.map ι).mul (a.unit s.full)) h
    (hc.scale (ι H.norm.leadingCoeff)) hh

end
end F553Half.COverlap
