import Conjectures.Goldbach.Anon16Fermat5p13.A097
import Conjectures.Goldbach.Anon16Fermat5p13.A027
import Conjectures.Goldbach.Anon16Fermat5p13.A077

/- Adapted from Anon16Fermat5p11.Part102 by bangbangcow. -/
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513BoundedPole
open LocalTwo (B down downP downSurj)
noncomputable section

theorem baseZero : CharZero B := by
  constructor
  intro m n h
  have hh := congrArg LocalTwo.up h
  rw [map_natCast,map_natCast] at hh
  exact Nat.cast_injective hh
local instance : CharZero B := baseZero

def Near (I : Ideal Integral) (k : ℕ) (H : Integral) :=
  ∃ t ∈ I, ∃ e : Integral, H=t+2^k*e

variable {I : Ideal Integral} {n m k : ℕ} {H G Y : Integral}

theorem Near.zero (I : Ideal Integral) (n : ℕ) : Near I n 0 :=
  ⟨0,I.zero_mem,0,by rw [mul_zero,add_zero]⟩

theorem Near.weaken (h : Near I n H) (h' : m ≤ n) : Near I m H := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨d,hd⟩ := pow_dvd_pow (2:Integral) h'
  exact ⟨t,ht,d*e,by rw [he,hd,mul_assoc]⟩

theorem Near.sub (h : Near I n H) (h' : Near I n G) : Near I n (H-G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t-u,I.sub_mem ht hu,e-d,by rw [he,hd];ring⟩

theorem Near.compose (h : Near I (n+1) H) (h' : Near I n G) :
    Near I (n+1) (H+2*G) := by
  obtain ⟨t,ht,e,he⟩ := h
  obtain ⟨u,hu,d,hd⟩ := h'
  exact ⟨t+2*u,I.add_mem ht (I.mul_mem_left _ hu),e+d,
    by rw [he,hd,pow_succ (2:Integral) n];ring⟩

theorem Near.of_double (h : Near I (n+1) (2*H)) (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I) :
    Near I n H := by
  obtain ⟨t,ht,e,he⟩ := h
  refine ⟨H-2^n*e,hs _ ?_,e,by ring⟩
  rw [mul_sub,←mul_assoc,←pow_succ' (2:Integral) n,he,add_sub_cancel_right]
  exact ht

theorem Near.redmem (h : Near I n H) (hn : 0 < n) : CLocalTwo.red H ∈ I.map CLocalTwo.red := by
  obtain ⟨t,ht,e,he⟩ := h
  rw [he,map_add,redPow hn,add_zero]
  exact Ideal.mem_map_of_mem CLocalTwo.red ht

theorem Near.fixed {g : Fiber} (h : Near I n H) (hn : 0 < n)
    (he : I.map CLocalTwo.red=Ideal.span {g})
    (hr : CLocalTwo.red H ≠ 0) (hb : H.norm.natDegree ≤ g.norm.natDegree) :
    CLocalTwo.red H = g := by
  have hh := h.redmem hn
  rw [he,Ideal.mem_span_singleton] at hh
  obtain ⟨r,hrr⟩ := hh
  have hm := ASNormNe chartThirteen hr
  have hg := congrArg QuadraticAlgebra.norm hrr
  rw [map_mul] at hg
  have h0 := mul_ne_zero_iff.mp (hg ▸ hm : g.norm*r.norm ≠ 0)
  have h1 := congrArg natDegree hg
  rw [natDegree_mul h0.1 h0.2] at h1
  have h2 : (CLocalTwo.red H).norm.natDegree ≤ H.norm.natDegree := by
    rw [redNorm];exact natDegree_map_le
  have hd : r.norm.natDegree=0 := by omega
  have hu : IsUnit r := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hd
    exact Polynomial.isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr
      (fun e => h0.2 (by rw [←hc,e,map_zero])),hc⟩
  rw [hrr,LocalTwo.fiber_unit hu,mul_one]

theorem decompose {H G E : Integral} (he : G=H+2^k*E) :
    G.re=H.re+2^k*E.re ∧ G.im=H.im+2^k*E.im := by
  rw [he,←map_ofNat affine 2,←map_pow]
  change H.re+(2^k*E.re+(X^13+5^12)*0*E.im)=_ ∧
    H.im+(2^k*E.im+0*E.re+(-15625)*0*E.im)=_
  simp

theorem halveBudget {R : Integral} (hH : H.norm.natDegree ≤ m)
    (hG : G.norm.natDegree ≤ m) (hr : H-G=2*R) : R.norm.natDegree ≤ m := by
  have he : H=G+2^1*R := by rw [pow_one];linear_combination hr
  have hc := decompose he
  rw [integralBounds] at hH hG ⊢
  exact F513Profile.bounded_diff hG hH hc.1 hc.2

theorem combineBudget {R : Integral} (hG : G.norm.natDegree ≤ m)
    (hR : R.norm.natDegree ≤ m) : (G+2*R).norm.natDegree ≤ m := by
  have hc := decompose (show G+2*R=G+2^1*R by rw [pow_one])
  rw [integralBounds] at hG hR ⊢
  rw [hc.1,hc.2]
  have h2 : Weight 0 0 ((2:B[X])^1) := by
    right;rw [pow_one,← map_ofNat (C:B →+* B[X]) 2,natDegree_C]
  constructor
  · exact add_weight hG.1 (by simpa using mul_weight h2 hR.1)
  · exact add_weight hG.2 (by simpa using mul_weight h2 hR.2)

theorem extend_one {g : Fiber} (he : I.map CLocalTwo.red=Ideal.span {g})
    (hs : ∀ t : Integral, 2*t ∈ I → t ∈ I)
    (hY : Near I (k+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : CLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hH' : H.norm.natDegree ≤ g.norm.natDegree) :
    ∃ G : Integral, Near I (k+1) G ∧ G.norm.natDegree ≤ g.norm.natDegree ∧
      ∃ E : Integral, G=H+2^k*E := by
  induction k generalizing H with
  | zero => exact ⟨0,Near.zero _ _,by simp,-H,by simp⟩
  | succ k ih =>
    have chooseY : ∃ A : Integral, Near I (k+2) A ∧ A.norm.natDegree ≤ g.norm.natDegree ∧
        CLocalTwo.red H=CLocalTwo.red A := by
      by_cases h0 : CLocalTwo.red H=0
      · exact ⟨0,Near.zero _ _,by simp,by rw [h0,map_zero]⟩
      · exact ⟨Y,hY,hY',(hH.fixed (Nat.succ_pos _) he h0 hH').trans
          (hY.fixed (Nat.succ_pos _) he hyr hY').symm⟩
    obtain ⟨A,hA,hA',hra⟩ := chooseY
    obtain ⟨R,hR⟩ := redZero.mp (show CLocalTwo.red (H-A)=0 by rw [map_sub,hra,sub_self])
    have hh := hH.sub (hA.weaken (Nat.le_succ _))
    rw [hR] at hh
    obtain ⟨S,hS,hS',E,hE⟩ := ih (hY.weaken (Nat.le_succ _)) (hh.of_double hs)
      (halveBudget hH' hA' hR)
    refine ⟨A+2*S,hA.compose hS,combineBudget hA' hS',E,?_⟩
    rw [hE,pow_succ (2:Integral) k]
    linear_combination -hR

theorem near_degree {g : Fiber} (he : I.map CLocalTwo.red=Ideal.span {g})
    (hH : Near I k H) (hk : 0 < k) (hH' : CLocalTwo.red H ≠ 0) :
    g.norm.natDegree ≤ H.norm.natDegree := by
  have hm := hH.redmem hk
  rw [he] at hm
  have hl : g.norm.natDegree ≤ (CLocalTwo.red H).norm.natDegree :=
    fiber_le hH' ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  apply hl.trans
  rw [redNorm]
  exact natDegree_map_le

theorem match_degree {g : Fiber} {q : B[X]} (hq : q.Monic)
    (he : I.map CLocalTwo.red=Ideal.span {g})
    (hd : ∀ t ∈ I, q ∣ t.norm)
    (hY : Near I (n+1) Y) (hY' : Y.norm.natDegree ≤ g.norm.natDegree)
    (hyr : CLocalTwo.red Y ≠ 0)
    (hH : Near I k H) (hk : 0 < k) (hH' : CLocalTwo.red H ≠ 0)
    (hN : H.norm.natDegree ≤ q.natDegree) :
    g.norm.natDegree=q.natDegree := by
  apply le_antisymm ((near_degree he hH hk hH').trans hN)
  have hh := hY.fixed (Nat.succ_pos n) he hyr hY'
  have hg : g ≠ 0 := hh ▸ hyr
  obtain ⟨t,ht,e,hT⟩ := hY
  rw [hT,map_add,redPow (Nat.succ_pos n),add_zero] at hh
  have h : q.map down ∣ g.norm := by
    rw [←hh, redNorm]
    obtain ⟨v,hv⟩ := hd _ ht
    refine ⟨downP v,?_⟩
    rw [hv,map_mul];rfl
  obtain ⟨z,hz⟩ := h
  have h0 : q.map down*z ≠ 0 := by rw [←hz];exact ASNormNe chartThirteen hg
  rw [hz,natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),hq.natDegree_map]
  exact Nat.le_add_right _ _

end
end F513Half.COverlap
