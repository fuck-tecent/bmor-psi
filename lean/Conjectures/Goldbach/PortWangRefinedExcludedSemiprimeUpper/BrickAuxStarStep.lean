import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar

/- BrickAuxStarStep -/
section

/-! A small insertion preserving two payment options. -/
namespace EXBrick.Star

theorem step {ν x : ℝ} {l w d : Multiset ℝ}
    (h : State ν l.sum w.sum d.sum)
    (hp : d.sum ≤ 0.1969 ∨ d.sum + (ν - l.sum)/2 ≤ 0.24692)
    (hx : 0 ≤ x)
    (hs : l.sum + w.sum + d.sum + 2*x ≤ 0.5949)
    (hd : 1.5*x - 0.05691 ≤ 0.5949 - (l.sum + w.sum + d.sum) - 2*x) :
    ∃ L W D : Multiset ℝ, x ::ₘ (l+w+d) = L+W+D ∧ State ν L.sum W.sum D.sum ∧
      (D.sum ≤ 0.1969 ∨ D.sum + (ν - L.sum)/2 ≤ 0.24692) := by
  by_cases hl : x + l.sum ≤ ν - 0.00002
  · have hp' : d.sum ≤ 0.1969 ∨ d.sum + (ν - (x + l.sum))/2 ≤ 0.24692 :=
      hp.imp_right (fun hn => by linarith only [hn,hx])
    refine ⟨x ::ₘ l,w,d,by simp only [Multiset.cons_add],?_⟩
    rw [Multiset.sum_cons]
    exact ⟨⟨hl,h.width,h.span,hp'.imp_right Or.inl⟩,hp'⟩
  have hspan : x + w.sum + d.sum ≤ 0.59492 - ν := by linarith only [hl,hs]
  by_cases hpay : x + d.sum + (ν - l.sum)/2 ≤ 0.24692
  · refine ⟨l,w,x ::ₘ d,by simp only [Multiset.add_cons],?_⟩
    rw [Multiset.sum_cons]
    exact ⟨⟨h.small,h.width,by linarith only [hspan],Or.inr (Or.inl hpay)⟩,Or.inr hpay⟩
  have hw : x + w.sum ≤ 0.40492 - ν := by linarith only [hl,hpay,hd]
  refine ⟨l,x ::ₘ w,d,by simp only [Multiset.add_cons,Multiset.cons_add],?_⟩
  rw [Multiset.sum_cons]
  exact ⟨⟨h.small,hw,hspan,hp.imp_right Or.inl⟩,hp⟩

end EXBrick.Star

end
