import Conjectures.Goldbach.BuchstabD1aMultibandL1.Zone
namespace ChenMass.Pack.Hybrid
open WangS1.Split
variable {α : Type*} {v : α → ℝ} {xs : List α} {m H ν : ℝ}
def Good (v : α → ℝ) (xs : List α) (m H ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    mass v q ≤ ν - 0.000135 - m ∧
    mass v w + mass v t/2 ≤ max 0 (0.49997-ν) ∧
    mass v u + mass v t/2 ≤ 1.248617 - 2*H ∧
    mass v w + mass v t + mass v u ≤ H+0.000135-ν

theorem Good.step {z : α} (h : Good v xs m H ν)
    (hs : m + mass v xs + 2 * v z ≤ H)
    (hy : m + mass v xs + 5/2 * v z ≤ 0.499835+(1.248617-2*H)) :
    Good v (xs ++ [z]) m H ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg,hr⟩ := h
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [z]).Perm (z :: (q ++ (w ++ (t ++ u)))) :=
    (List.perm_append_comm.trans (hp.append_left [z]))
  have hx := le_max_right 0 (0.49997 - ν)
  by_cases ha : m + mass v q + v z ≤ ν - 0.000135
  · exact ⟨z::q,w,t,u,hp',by rw [mass_cons]; linarith only [ha],hc,hg,hr⟩
  have hj : mass v w + mass v t + mass v u + v z ≤ H+0.000135-ν := by
    linarith only [hs,ha,hsum]
  by_cases hb : mass v u + mass v t/2 + v z ≤ 1.248617-2*H
  · refine ⟨q,w,t,z::u,?_,hq,hc,by rw [mass_cons]; linarith only [hb],
      by rw [mass_cons]; linarith only [hj]⟩
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=z) (l₁:=q++w++t) (l₂:=u)).symm
  by_cases hd : mass v u + mass v t/2 + v z/2 ≤ 1.248617-2*H
  · refine ⟨q,w,z::t,u,?_,hq,?_,by rw [mass_cons]; linarith only [hd],
      by rw [mass_cons]; linarith only [hj]⟩
    · apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=z) (l₁:=q++w) (l₂:=t++u)).symm
    rw [mass_cons]
    linarith only [hy,hsum,hx,ha,hb]
  exact ⟨q,z::w,t,u,hp'.trans List.perm_middle.symm,hq,
    by rw [mass_cons]; linarith only [hy,hsum,hx,ha,hd],hg,
    by rw [mass_cons]; linarith only [hj]⟩

theorem Good.finish (h : Good v xs m H ν) (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
    (hm : m + mass v xs ≤ H) : WangS3.Geometry.Flexible v xs m ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg,hr⟩ := h
  have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
  simp only [mass_append] at he
  refine ⟨q,w,t,u,hp,by linarith only [hq],?_,Or.inr ⟨?_,?_,?_⟩⟩
  · convert hc using 3 <;> norm_num
  · linarith
  · linarith
  · linarith

end ChenMass.Pack.Hybrid
