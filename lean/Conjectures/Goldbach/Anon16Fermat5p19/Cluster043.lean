import Conjectures.Goldbach.Anon16Fermat5p19.Cluster040
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster028
import Mathlib.Topology.Algebra.Order.Polynomial
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster031
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster041
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster042
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster027
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster023

section
/- The IVT argument follows our F511 proof, replacing five roots by nine.
   In this module the roots of the transformed polynomial are ordered increasingly. -/
noncomputable section
namespace Fermat519.RealNine
open Polynomial F519Half
local instance nineHir : Fact (Irreducible F519Half.f) := ⟨F519Half.f_irreducible⟩
private abbrev curveK := AdjoinRoot F519Half.f
private abbrev curveB : curveK := AdjoinRoot.root F519Half.f
private def sgn (x : ℝ) := decide (x < 0)

def realAt (A : ℚ[X]) : ℝ[X] := A.map (Rat.castHom ℝ)

theorem emb_eval (p : curveK →+* ℝ) (A : ℚ[X]) :
    p (AdjoinRoot.mk f A) = (realAt A).eval (p curveB) := by
  unfold realAt curveB
  induction A using Polynomial.induction_on' with
  | add A D ha hd =>
    simp only [map_add,Polynomial.map_add,eval_add,ha,hd]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,eval_mul,eval_pow,eval_C,eval_X]
    have : (AdjoinRoot.of f) b = (b:curveK) := by
      simp
    rw [this,map_ratCast]
    rfl

theorem emb_root (p : curveK →+* ℝ) : (realAt f).eval (p curveB) = 0 := by
  rw [← emb_eval,AdjoinRoot.mk_self,map_zero]

theorem emb_ne {A : ℚ[X]} (ha : A ≠ 0) (hd : A.natDegree ≤ 4)
    (p : curveK →+* ℝ) : (realAt A).eval (p curveB) ≠ 0 := by
  rw [← emb_eval]
  intro he
  have h := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp (p.injective (he.trans (map_zero p).symm))) ha
  rw [f_deg] at h
  omega

private theorem peel {n : ℕ} {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = n+1)
    {a : ℝ} (ha : p.eval a = 0) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧ p = (X-C a)*q ∧
    ∀ z : ℝ, z < a → p.eval z = 0 → q.eval z = 0 := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p a from ha)
  rw [hq] at hm hd
  have hM := (monic_X_sub_C a).of_mul_monic_left hm
  rw [natDegree_mul (monic_X_sub_C a).ne_zero hM.ne_zero,natDegree_X_sub_C] at hd
  refine ⟨q,hM,by omega,hq,?_⟩
  intro z hz he
  rw [hq,eval_mul,eval_sub,eval_X,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz.ne)


private theorem at_nine {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 9)
    (r : Fin 9 → ℝ) (ho : StrictMono r)
    (hr : ∀ i, p.eval (r i) = 0) (z : ℝ) :
    p.eval z = (z-r 8)*((z-r 7)*((z-r 6)*((z-r 5)*((z-r 4)*((z-r 3)*((z-r 2)*((z-r 1)*(z-r 0)))))))) := by
  obtain ⟨p1,m1,d1,h1,w1⟩ := peel (n:=8) hm hd (hr 8)
  obtain ⟨p2,m2,d2,h2,w2⟩ := peel (n:=7) m1 d1 (w1 (r 7) (ho (by decide : (7:Fin 9)<8)) (hr 7))
  obtain ⟨p3,m3,d3,h3,w3⟩ := peel (n:=6) m2 d2 (w2 (r 6) (ho (by decide : (6:Fin 9)<7)) (w1 (r 6) (ho (by decide : (6:Fin 9)<8)) (hr 6)))
  obtain ⟨p4,m4,d4,h4,w4⟩ := peel (n:=5) m3 d3 (w3 (r 5) (ho (by decide : (5:Fin 9)<6)) (w2 (r 5) (ho (by decide : (5:Fin 9)<7)) (w1 (r 5) (ho (by decide : (5:Fin 9)<8)) (hr 5))))
  obtain ⟨p5,m5,d5,h5,w5⟩ := peel (n:=4) m4 d4 (w4 (r 4) (ho (by decide : (4:Fin 9)<5)) (w3 (r 4) (ho (by decide : (4:Fin 9)<6)) (w2 (r 4) (ho (by decide : (4:Fin 9)<7)) (w1 (r 4) (ho (by decide : (4:Fin 9)<8)) (hr 4)))))
  obtain ⟨p6,m6,d6,h6,w6⟩ := peel (n:=3) m5 d5 (w5 (r 3) (ho (by decide : (3:Fin 9)<4)) (w4 (r 3) (ho (by decide : (3:Fin 9)<5)) (w3 (r 3) (ho (by decide : (3:Fin 9)<6)) (w2 (r 3) (ho (by decide : (3:Fin 9)<7)) (w1 (r 3) (ho (by decide : (3:Fin 9)<8)) (hr 3))))))
  obtain ⟨p7,m7,d7,h7,w7⟩ := peel (n:=2) m6 d6 (w6 (r 2) (ho (by decide : (2:Fin 9)<3)) (w5 (r 2) (ho (by decide : (2:Fin 9)<4)) (w4 (r 2) (ho (by decide : (2:Fin 9)<5)) (w3 (r 2) (ho (by decide : (2:Fin 9)<6)) (w2 (r 2) (ho (by decide : (2:Fin 9)<7)) (w1 (r 2) (ho (by decide : (2:Fin 9)<8)) (hr 2)))))))
  obtain ⟨p8,m8,d8,h8,w8⟩ := peel (n:=1) m7 d7 (w7 (r 1) (ho (by decide : (1:Fin 9)<2)) (w6 (r 1) (ho (by decide : (1:Fin 9)<3)) (w5 (r 1) (ho (by decide : (1:Fin 9)<4)) (w4 (r 1) (ho (by decide : (1:Fin 9)<5)) (w3 (r 1) (ho (by decide : (1:Fin 9)<6)) (w2 (r 1) (ho (by decide : (1:Fin 9)<7)) (w1 (r 1) (ho (by decide : (1:Fin 9)<8)) (hr 1))))))))
  have h9 := w8 (r 0) (ho (by decide : (0:Fin 9)<1)) (w7 (r 0) (ho (by decide : (0:Fin 9)<2)) (w6 (r 0) (ho (by decide : (0:Fin 9)<3)) (w5 (r 0) (ho (by decide : (0:Fin 9)<4)) (w4 (r 0) (ho (by decide : (0:Fin 9)<5)) (w3 (r 0) (ho (by decide : (0:Fin 9)<6)) (w2 (r 0) (ho (by decide : (0:Fin 9)<7)) (w1 (r 0) (ho (by decide : (0:Fin 9)<8)) (hr 0))))))))
  have he := m8.eq_X_add_C d8
  rw [he,eval_add,eval_X,eval_C] at h9
  have hc : p8.coeff 0 = -r 0 := by linarith
  rw [h1,h2,h3,h4,h5,h6,h7,h8,he,hc]
  simp only [eval_mul,eval_neg,eval_X,eval_C,eval_add,sub_eq_add_neg]

private def w (A : ℚ[X]) (t : ℝ) : ℝ := (-1:ℝ)^A.natDegree * (realAt A).eval t

private theorem nonzero_on {A V : ℚ[X]} (hv : A ∣ f-V^2)
    (z : ℝ) (hz : (realAt f).eval z < 0) : w A z ≠ 0 := by
  intro hw
  have he : (realAt A).eval z = 0 := (mul_eq_zero.mp hw).resolve_left (by simp)
  obtain ⟨r,hr⟩ := hv
  have hi := congrArg (fun p : ℚ[X] => (realAt p).eval z) hr
  unfold realAt at he hi
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,eval_sub,eval_pow,
    eval_mul,he,zero_mul] at hi
  unfold realAt at hz
  linarith only [hi,hz,sq_nonneg ((V.map (Rat.castHom ℝ)).eval z)]

private theorem sameSign {A : ℚ[X]} {a b : ℝ} (hab : b < a)
    (ha : w A a ≠ 0) (hb : w A b ≠ 0)
    (hn : ∀ z : ℝ, b < z → z < a → w A z ≠ 0) : sgn (w A a) = sgn (w A b) := by
  have hc : Continuous (w A) := continuous_const.mul (realAt A).continuous
  have hi : w A a < 0 ↔ w A b < 0 := by
    constructor
    · intro h
      by_contra! h'
      obtain ⟨z,⟨hz,hy⟩,he⟩ := intermediate_value_Ioo' hab.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Ioo (w A a) (w A b) from ⟨h,h'.lt_of_ne hb.symm⟩)
      exact hn z hz hy he
    · intro h
      by_contra! h'
      obtain ⟨z,⟨hz,hy⟩,he⟩ := intermediate_value_Ioo hab.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Ioo (w A b) (w A a) from ⟨h,h'.lt_of_ne ha.symm⟩)
      exact hn z hz hy he
  simp only [sgn,hi]


private theorem far_left {A : ℚ[X]} (hA : A.Monic) (hl : 1 ≤ A.natDegree)
    (e : ℝ) : ∃ t : ℝ, t < e ∧ 0 < w A t := by
  let q : ℝ[X] := (-1)^(realAt A).natDegree * (realAt A).comp (-X)
  have hm : q.Monic := (hA.map (Rat.castHom ℝ)).neg_one_pow_natDegree_mul_comp_neg_X
  have hg : (realAt A).natDegree = A.natDegree := natDegree_map _
  have hd : 0 < q.degree := by
    rw [←natDegree_pos_iff_degree_pos]
    unfold q
    rw [natDegree_mul (by simp) (by rw [Ne,comp_neg_X_eq_zero_iff]; exact (hA.map _).ne_zero),
      natDegree_comp,natDegree_neg,natDegree_X,mul_one,hg]
    omega
  have ht := q.tendsto_atTop_of_leadingCoeff_nonneg hd (by rw [hm.leadingCoeff]; exact zero_le_one)
  obtain ⟨x,hx,hy⟩ := ((ht.eventually_gt_atTop 0).and (Filter.eventually_gt_atTop (-e))).exists
  refine ⟨-x,by linarith,?_⟩
  simpa only [q,eval_mul,eval_pow,eval_neg,eval_one,eval_comp,eval_X,hg,w] using hx

private theorem increasing (T : curveK) (hT : curveB * (T-2) = 1805) (P : Fin 9 → curveK →+* ℝ)
    (ho : StrictAnti (fun i => P i T)) (h2 : ∀ i, P i T < 2) :
    StrictMono (fun i => P i curveB) := by
  have hm (i : Fin 9) : P i curveB * (P i T - 2) = 1805 := by
    simpa only [map_mul,map_sub,map_ofNat] using congrArg (P i) hT
  intro i j hij
  have hi : P i T - 2 < 0 := sub_neg.mpr (h2 i)
  have hj : P j curveB < 0 := by
    by_contra! hc
    linarith only [hm j,mul_nonpos_of_nonneg_of_nonpos hc (sub_neg.mpr (h2 j)).le]
  have hl : P j T < P i T := ho hij
  change P i curveB < P j curveB
  by_contra! ht
  have h := mul_lt_mul_of_neg_left (sub_lt_sub_right hl 2) hj
  have k := mul_le_mul_of_nonpos_right ht hi.le
  linarith only [h,k,hm i,hm j]

theorem allowed_real {A V : ℚ[X]} (hA : A.Monic) (hl : 1 ≤ A.natDegree)
    (hd : A.natDegree ≤ 4) (hv : A ∣ f-V^2)
    (T : AdjoinRoot f) (hT : AdjoinRoot.root f * (T-2) = 1805)
    (P : Fin 9 → AdjoinRoot f →+* ℝ) (ho : StrictAnti (fun i => P i T)) (h2 : ∀ i, P i T < 2) :
    Allowed (signs P (AdjoinRoot.mk f ((-1)^A.natDegree*A))) := by
  let r : Fin 9 → ℝ := fun i => P i curveB
  have h : StrictMono r := increasing T hT P ho h2
  have hf := at_nine (p:=realAt f) (f_monic.map _)
    (by unfold realAt; rw [natDegree_map,f_deg]) r h (fun i => emb_root (P i))
  have hw (i : Fin 9) : P i (AdjoinRoot.mk f ((-1)^A.natDegree*A)) = w A (r i) := by
    simp only [map_mul,map_pow,map_neg,map_one,emb_eval (P i) A,w,r]
  have hn (i : Fin 9) : w A (r i) ≠ 0 :=
    mul_ne_zero (by simp) (emb_ne hA.ne_zero hd (P i))
  have hsg (i : Fin 9) : signs P (AdjoinRoot.mk f ((-1)^A.natDegree*A)) i = sgn (w A (r i)) := by
    simp only [signs,hw,sgn]
  simp only [Allowed,hsg]
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨t,ht,hp⟩ := far_left hA hl (r 0)
    rw [sameSign ht (hn 0) hp.ne' ?_]
    · exact decide_eq_false (not_lt.mpr hp.le)
    intro z _ hz
    apply nonzero_on hv
    rw [hf]
    have s0 : z-r 0 < 0 := sub_neg.mpr hz
    have s1 : z-r 1 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<1)))
    have s2 : z-r 2 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<2)))
    have s3 : z-r 3 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<3)))
    have s4 : z-r 4 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<4)))
    have s5 : z-r 5 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<5)))
    have s6 : z-r 6 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<6)))
    have s7 : z-r 7 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<7)))
    have s8 : z-r 8 < 0 := sub_neg.mpr (hz.trans (h (by decide : (0:Fin 9)<8)))
    exact mul_neg_of_neg_of_pos s8 (mul_pos_of_neg_of_neg s7 (mul_neg_of_neg_of_pos s6 (mul_pos_of_neg_of_neg s5 (mul_neg_of_neg_of_pos s4 (mul_pos_of_neg_of_neg s3 (mul_neg_of_neg_of_pos s2 (mul_pos_of_neg_of_neg s1 s0)))))))
  · symm
    apply sameSign (h (by decide : (1 : Fin 9) < 2)) (hn _) (hn _)
    intro z hlz hz
    apply nonzero_on hv
    rw [hf]
    have s0 : 0 < z-r 0 := sub_pos.mpr ((h (by decide : (0:Fin 9)<1)).trans hlz)
    have s1 : 0 < z-r 1 := sub_pos.mpr hlz
    have s2 : z-r 2 < 0 := sub_neg.mpr hz
    have s3 : z-r 3 < 0 := sub_neg.mpr (hz.trans (h (by decide : (2:Fin 9)<3)))
    have s4 : z-r 4 < 0 := sub_neg.mpr (hz.trans (h (by decide : (2:Fin 9)<4)))
    have s5 : z-r 5 < 0 := sub_neg.mpr (hz.trans (h (by decide : (2:Fin 9)<5)))
    have s6 : z-r 6 < 0 := sub_neg.mpr (hz.trans (h (by decide : (2:Fin 9)<6)))
    have s7 : z-r 7 < 0 := sub_neg.mpr (hz.trans (h (by decide : (2:Fin 9)<7)))
    have s8 : z-r 8 < 0 := sub_neg.mpr (hz.trans (h (by decide : (2:Fin 9)<8)))
    exact mul_neg_of_neg_of_pos s8 (mul_pos_of_neg_of_neg s7 (mul_neg_of_neg_of_pos s6 (mul_pos_of_neg_of_neg s5 (mul_neg_of_neg_of_pos s4 (mul_pos_of_neg_of_neg s3 (mul_neg_of_neg_of_pos s2 (mul_pos s1 s0)))))))
  · symm
    apply sameSign (h (by decide : (3 : Fin 9) < 4)) (hn _) (hn _)
    intro z hlz hz
    apply nonzero_on hv
    rw [hf]
    have s0 : 0 < z-r 0 := sub_pos.mpr ((h (by decide : (0:Fin 9)<3)).trans hlz)
    have s1 : 0 < z-r 1 := sub_pos.mpr ((h (by decide : (1:Fin 9)<3)).trans hlz)
    have s2 : 0 < z-r 2 := sub_pos.mpr ((h (by decide : (2:Fin 9)<3)).trans hlz)
    have s3 : 0 < z-r 3 := sub_pos.mpr hlz
    have s4 : z-r 4 < 0 := sub_neg.mpr hz
    have s5 : z-r 5 < 0 := sub_neg.mpr (hz.trans (h (by decide : (4:Fin 9)<5)))
    have s6 : z-r 6 < 0 := sub_neg.mpr (hz.trans (h (by decide : (4:Fin 9)<6)))
    have s7 : z-r 7 < 0 := sub_neg.mpr (hz.trans (h (by decide : (4:Fin 9)<7)))
    have s8 : z-r 8 < 0 := sub_neg.mpr (hz.trans (h (by decide : (4:Fin 9)<8)))
    exact mul_neg_of_neg_of_pos s8 (mul_pos_of_neg_of_neg s7 (mul_neg_of_neg_of_pos s6 (mul_pos_of_neg_of_neg s5 (mul_neg_of_neg_of_pos s4 (mul_pos s3 (mul_pos s2 (mul_pos s1 s0)))))))
  · symm
    apply sameSign (h (by decide : (5 : Fin 9) < 6)) (hn _) (hn _)
    intro z hlz hz
    apply nonzero_on hv
    rw [hf]
    have s0 : 0 < z-r 0 := sub_pos.mpr ((h (by decide : (0:Fin 9)<5)).trans hlz)
    have s1 : 0 < z-r 1 := sub_pos.mpr ((h (by decide : (1:Fin 9)<5)).trans hlz)
    have s2 : 0 < z-r 2 := sub_pos.mpr ((h (by decide : (2:Fin 9)<5)).trans hlz)
    have s3 : 0 < z-r 3 := sub_pos.mpr ((h (by decide : (3:Fin 9)<5)).trans hlz)
    have s4 : 0 < z-r 4 := sub_pos.mpr ((h (by decide : (4:Fin 9)<5)).trans hlz)
    have s5 : 0 < z-r 5 := sub_pos.mpr hlz
    have s6 : z-r 6 < 0 := sub_neg.mpr hz
    have s7 : z-r 7 < 0 := sub_neg.mpr (hz.trans (h (by decide : (6:Fin 9)<7)))
    have s8 : z-r 8 < 0 := sub_neg.mpr (hz.trans (h (by decide : (6:Fin 9)<8)))
    exact mul_neg_of_neg_of_pos s8 (mul_pos_of_neg_of_neg s7 (mul_neg_of_neg_of_pos s6 (mul_pos s5 (mul_pos s4 (mul_pos s3 (mul_pos s2 (mul_pos s1 s0)))))))
  · symm
    apply sameSign (h (by decide : (7 : Fin 9) < 8)) (hn _) (hn _)
    intro z hlz hz
    apply nonzero_on hv
    rw [hf]
    have s0 : 0 < z-r 0 := sub_pos.mpr ((h (by decide : (0:Fin 9)<7)).trans hlz)
    have s1 : 0 < z-r 1 := sub_pos.mpr ((h (by decide : (1:Fin 9)<7)).trans hlz)
    have s2 : 0 < z-r 2 := sub_pos.mpr ((h (by decide : (2:Fin 9)<7)).trans hlz)
    have s3 : 0 < z-r 3 := sub_pos.mpr ((h (by decide : (3:Fin 9)<7)).trans hlz)
    have s4 : 0 < z-r 4 := sub_pos.mpr ((h (by decide : (4:Fin 9)<7)).trans hlz)
    have s5 : 0 < z-r 5 := sub_pos.mpr ((h (by decide : (5:Fin 9)<7)).trans hlz)
    have s6 : 0 < z-r 6 := sub_pos.mpr ((h (by decide : (6:Fin 9)<7)).trans hlz)
    have s7 : 0 < z-r 7 := sub_pos.mpr hlz
    have s8 : z-r 8 < 0 := sub_neg.mpr hz
    exact mul_neg_of_neg_of_pos s8 (mul_pos s7 (mul_pos s6 (mul_pos s5 (mul_pos s4 (mul_pos s3 (mul_pos s2 (mul_pos s1 s0)))))))
end Fermat519.RealNine
end
end

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField Module IsDedekindDomain
local instance hirForNineFinish : Fact (Irreducible F519Half.f) := Fermat519.RealNine.hir

def EvenInput : Prop := ∀ {A V : ℚ[X]}, A.Monic → 1 ≤ A.natDegree → A.natDegree ≤ 4 →
  A ∣ f - V^2 → ∀ v : HeightOneSpectrum O, ∃ z : K,
  v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree*A)) = v.valuation K z ^ 2

theorem rep_of_even (hE : EvenInput) {A V : ℚ[X]} (hA : A.Monic)
    (hl : 1 ≤ A.natDegree) (hd : A.natDegree ≤ 4) (hv : A ∣ f - V^2) : HasRep A := by
  have : IsPrincipalIdealRing O := pid degree (totally_real degree theta_eq) theta_eq
  exact global_class degree theta_eq (signed_ne hA hd) (hE hA hl hd hv)
    (allowed_real hA hl hd hv T Btheta)

theorem near_of_even (hE : EvenInput) {m : ℕ} {A V : ℚ[X]} (hm : 1 ≤ m) (hA : A.Monic)
    (hl : 1 ≤ A.natDegree) (hd : A.natDegree ≤ 4) (hv : A ∣ f - V^2) (h : Shape m A) :
    IsSquare (AdjoinRoot.mk f ((-1)^A.natDegree*A)) :=
  near_rep hm hA hd h (rep_of_even hE hA hl hd hv)

theorem terminal_of_even (hE : EvenInput) {A V : ℚ[X]} {u : ℤ[X]} {c : ℚ}
    (hA : A.Monic) (hd : A.natDegree = 4) (hv : A ∣ f - V^2) (hc : C c*A = u.map rat)
    (hu : Odd (u.coeff 4)) (hm : (4 : ℤ[X]) ∣ u - C (u.coeff 4)*lastQ) : False :=
  terminal_rep hA hd hc hu hm (rep_of_even hE hA (by omega) hd.le hv)

end Fermat519.RealNine
end
end

section
noncomputable section
namespace Fermat519.RealNine
open F519Half Polynomial NumberField IsDedekindDomain
local instance hirForEven : Fact (Irreducible f) := ⟨f_irreducible⟩

theorem good_even {A V : ℚ[X]} (hA : A.Monic) (hV : A ∣ f-V^2)
    (v : HeightOneSpectrum O) (h5 : (5:O) ∉ v.asIdeal) (h19 : (19:O) ∉ v.asIdeal) :
    ∃ z : K, v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree * A)) = v.valuation K z ^ 2 := by
  let ι := algebraMap ℚ K
  have hB : (f.map ι).eval B = 0 := by
    rw [eval_map_algebraMap]
    exact (AdjoinRoot.aeval_eq (f:=f) f).trans AdjoinRoot.mk_self
  have hD := good_deriv v h5 h19 hB
  have ht : v.valuation K B ≤ 1 := v.valuation_le_one beta
  have hF : F519Good.VInt (v.valuation K) (f.map ι) := by
    have hf : f.map ι = (fZ.map (algebraMap ℤ O)).map (algebraMap O K) := by
      rw [map_map,← IsScalarTower.algebraMap_eq ℤ O K,IsScalarTower.algebraMap_eq ℤ ℚ K,
          ← map_map,RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ),fZ_rat]
    intro n
    rw [hf,coeff_map]
    exact v.valuation_le_one _
  have h := Polynomial.map_dvd ι hV
  rw [Polynomial.map_sub,Polynomial.map_pow] at h
  obtain ⟨z,hz⟩ := F519Good.parity v hF (f_monic.map ι)
    ((f_monic.natDegree_map ι).trans f_deg) ht hB hD (hA.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,← AdjoinRoot.aeval_eq]
  exact hz

theorem signed_even {A V : ℚ[X]} (hA : A.Monic) (hV : A ∣ f-V^2)
    (v : HeightOneSpectrum O) :
    ∃ z : K, v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree*A)) = v.valuation K z ^ 2 := by
  by_cases hp : (5:O) ∈ v.asIdeal ∨ (19:O) ∈ v.asIdeal
  · exact bad_even degree theta_eq (F519Norm.signed_norm_square f_monic hA hV) v hp
  · exact good_even hA hV v (not_or.mp hp).1 (not_or.mp hp).2

theorem even_input : EvenInput := fun hA _ _ hV v => signed_even hA hV v

end Fermat519.RealNine
end
end
