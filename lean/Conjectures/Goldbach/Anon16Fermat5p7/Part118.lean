import Conjectures.Goldbach.Anon16Fermat5p7.Part112
import Conjectures.Goldbach.Anon16Fermat5p7.Part117

section
namespace F57Profile
open Polynomial F57BoundedPole F57Half F57Half.CLocalTwo F57Half.COverlap
open F57Half.LocalTwo (B down downP)
noncomputable section

def seedF : Integral := ⟨seedA (X-5), seedB (X-5)⟩
def seedZ : Integral := ⟨0,1⟩

theorem normF : seedF.norm = baseNorm B := by
  rw [QuadraticAlgebra.norm_def]
  simp only [seedF,baseNorm,normPoly]
  ring

theorem normZ : seedZ.norm = -(X^7+5^6) := by
  rw [QuadraticAlgebra.norm_def]
  simp [seedZ]

def Head (a : B[X]) (n : ℕ) : Prop :=
  a.natDegree=n ∧ a.leadingCoeff=(-1:B)^n

theorem Head.ne {a : B[X]} {n : ℕ} (h : Head a n) : a ≠ 0 := by
  intro ha
  have hh := h.2
  rw [ha,leadingCoeff_zero] at hh
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hh.symm

theorem Head.mul {a b : B[X]} {n m : ℕ} (ha : Head a n) (hb : Head b m) :
    Head (a*b) (n+m) := by
  unfold Head
  rw [natDegree_mul ha.ne hb.ne,ha.1,hb.1,leadingCoeff_mul,ha.2,hb.2,pow_add]
  exact ⟨rfl,rfl⟩

theorem Head.pow {a : B[X]} {n : ℕ} (ha : Head a n) (m : ℕ) :
    Head (a^m) (n*m) := by
  unfold Head
  rw [natDegree_pow,ha.1,leadingCoeff_pow,ha.2,pow_mul,mul_comm]
  exact ⟨rfl,rfl⟩

theorem Head.extract {H : Integral} {q : B[X]} {n : ℕ} (h : Head H.norm n)
    (hq : q.natDegree=n) : CLocalTwo.red H ≠ 0 ∧ H.norm.natDegree ≤ q.natDegree ∧
         H.norm.coeff q.natDegree = (-1:B)^n := by
  refine ⟨?_,by rw [hq,h.1],by rw [hq,←h.1,coeff_natDegree,h.2,h.1]⟩
  intro he
  have he' := redNorm H
  rw [he,QuadraticAlgebra.norm_zero] at he'
  have hz : H.norm.map down = 0 := he'.symm
  have hcoeff := congrArg (fun p : F57Half.GoodTwo.K[X] => p.coeff n) hz
  dsimp at hcoeff
  rw [coeff_map,←h.1,coeff_natDegree,h.2,map_pow,map_neg,map_one] at hcoeff
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcoeff

theorem geomF : (X^7+5^6 : B[X]).natDegree = 7 ∧ (X^7+5^6 : B[X]).Monic := by
  rw [←map_ofNat (C : B →+* B[X]) 5,←map_pow,natDegree_X_pow_add_C]
  exact ⟨rfl,monic_X_pow_add_C _ (by decide)⟩

theorem headZ : Head seedZ.norm 7 := by
  rw [normZ]
  unfold Head
  rw [natDegree_neg,geomF.1,leadingCoeff_neg,geomF.2.leadingCoeff,
    (by decide : Odd 7).neg_one_pow]
  exact ⟨rfl,rfl⟩

theorem headF : Head seedF.norm 11 := by
  let t : B[X] := X - 5
  have ht : t.natDegree = 1 := by
    unfold t
    rw [←map_ofNat (C : B →+* B[X]) 5,natDegree_X_sub_C]
  have hmon : t.Monic := by
    unfold t
    rw [←map_ofNat (C : B →+* B[X]) 5]
    exact monic_X_sub_C _
  have hsmall : (1+t).natDegree < (t^2).natDegree := by
    have hb := natDegree_add_le (1:B[X]) t
    rw [natDegree_one,ht] at hb
    rw [natDegree_pow,ht];omega
  have hB : (seedB t).natDegree = 2 := by
    unfold seedB
    rw [natDegree_add_eq_right_of_natDegree_lt hsmall,natDegree_pow,ht]
  have hBc : (seedB t).leadingCoeff = 1 := by
    unfold seedB
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hsmall),
      leadingCoeff_pow,hmon.leadingCoeff,one_pow]
  have hA : (seedA t).natDegree ≤ 5 := by
    unfold seedA
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · omega
      · rw [natDegree_pow,ht];decide
    · rw [natDegree_pow,ht]
  have h125 : (125:B[X]).natDegree ≤ 3 := by
    rw [←map_ofNat (C : B →+* B[X]) 125,natDegree_C];decide
  have h := norm_odd (a := seedA t) (b := seedB t) geomF.1 geomF.2 h125
    (ne_zero_of_natDegree_gt (show 0<(seedB t).natDegree by omega)) (Or.inr (by omega))
  rw [hB,hBc,one_pow] at h
  rw [normF]
  unfold Head baseNorm
  rw [(by decide : Odd 11).neg_one_pow]
  exact h


end
end F57Profile
end

section
namespace F57Half.COverlap
open Polynomial GoodTwo CLocalTwo F57Profile
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero

private theorem q_degree {p : B[X]} (hm : p.Monic) (m : ℕ) :
    ((p*(X-C 5)^m)^11).natDegree = 11*p.natDegree + 11*m := by
  rw [natDegree_pow,natDegree_mul hm.ne_zero ((monic_X_sub_C 5).pow m).ne_zero,
    natDegree_pow,natDegree_X_sub_C,mul_one,mul_add]

private theorem q_simp (p : B[X]) (m : ℕ) :
    (p*(X-C 5)^m)^11 = p^11*(X-5)^(11*m) := by
  rw [map_ofNat,mul_pow,←pow_mul,Nat.mul_comm m 11]

theorem no_finite_near {k : ℕ} (I : Ideal Rational) (hi : Good I) {x u : B}
    (hk : 0 < k) (hx : x = 5 + 2^k*u) (hu : down u ≠ 0)
    (hn : ∀ m : ℕ, ∀ t ∈ ((I.comap inc)*(pointP.comap inc)^m)^11,
        ((X - C x)*(X-C 5)^m)^11 ∣ t.norm)
    (ha : ∀ m : ℕ, ∃ t ∈ ((I.comap inc)*(pointP.comap inc)^m)^11,
        ∃ e : Integral, F57Profile.seedF^(m+1) = t + 2^(depth k (m+1))*e) : False := by
  obtain ⟨m,_,hr⟩ := readout k I hi
  have hq := q_degree (monic_X_sub_C x) m
  rw [natDegree_X_sub_C,mul_one] at hq
  have h : Head (F57Profile.seedF^(m+1)).norm (11+11*m) := by
    rw [map_pow,add_comm 11,←Nat.mul_succ]
    exact headF.pow _
  obtain ⟨hz,hd,hc⟩ := h.extract hq
  have hr' := hr _ _ _ _ (((monic_X_sub_C x).mul ((monic_X_sub_C 5).pow m)).pow 11)
    (hn m) (depth_pos hk _) (depth_le k _) hz hd hc (ha m)
  rw [hq,map_pow,normF,q_simp] at hr'
  exact no_finite_top down (by decide) hk hx hu m hr'

theorem no_infinite_near {k : ℕ} (I : Ideal Rational) (hi : Good I) (p : B[X])
    (hm : p.Monic) (hd : p.natDegree=7) (hk : 0 < k)
    (hp : Perturb down k 7 3 p (X^7+5^6))
    (hn : ∀ m : ℕ, ∀ t ∈ ((I.comap inc)*(pointP.comap inc)^m)^11,
        (p*(X-C 5)^m)^11 ∣ t.norm)
    (ha : ∀ m : ℕ, ∃ t ∈ ((I.comap inc)*(pointP.comap inc)^m)^11,
        ∃ e : Integral, F57Profile.seedZ^11 * F57Profile.seedF^m = t + 2^(depth k m)*e) :
    False := by
  obtain ⟨m,_,hr⟩ := readout k I hi
  have hq := q_degree hm m
  rw [hd,show 11*7 = 77 by decide] at hq
  have h : Head (F57Profile.seedZ^11*F57Profile.seedF^m).norm (77+11*m) := by
    rw [map_mul,map_pow,map_pow]
    exact (headZ.pow 11).mul (headF.pow m)
  obtain ⟨hz,hd',hc⟩ := h.extract hq
  have hr' := hr _ _ _ _ ((hm.mul ((monic_X_sub_C 5).pow m)).pow 11)
    (hn m) (depth_pos hk _) (depth_le k _) hz hd' hc (ha m)
  rw [hq,map_mul,map_pow,map_pow,normF,normZ,q_simp] at hr'
  exact no_infinite_top down (by decide) hk hp m hr'

end
end F57Half.COverlap
end
