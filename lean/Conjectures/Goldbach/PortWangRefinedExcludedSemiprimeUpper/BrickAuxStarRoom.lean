import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarGrid

/- BrickAuxStarRoom -/
section

/-! Reserve the last group and pack the remaining entries in their given order.
At each step the first bin is used whenever the entry fits. Each of the two
width constraints on the second bin is tracked by a separate remaining budget. -/

namespace EXBrick.Star

def Good (B : ℝ) : List ℝ → Prop
  | [] => True
  | z :: zs => 2*z ≤ B ∧ Good (B-z) zs

private theorem two_bins (u : List ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : Good (a+b) u) (h₂ : Good (a+c) u) :
    ∃ q w : Multiset ℝ, (u : Multiset ℝ) = q+w ∧
      q.sum ≤ a ∧ w.sum ≤ b ∧ w.sum ≤ c := by
  induction u generalizing a b c with
  | nil => exact ⟨0,0,by simp,by simpa using ha,by simpa using hb,by simpa using hc⟩
  | cons z zs ih =>
    rw [Good] at h₁ h₂
    by_cases hz : z ≤ a
    · obtain ⟨q,w,he,hq,hw,hw'⟩ := ih (sub_nonneg.mpr hz) hb hc
        (by rw [show a-z+b = a+b-z by ring]; exact h₁.2)
        (by rw [show a-z+c = a+c-z by ring]; exact h₂.2)
      refine ⟨z ::ₘ q,w,?_,?_,hw,hw'⟩
      · rw [Multiset.cons_add,← Multiset.cons_coe,he]
      · rw [Multiset.sum_cons]
        linarith
    · have hzb : 0 ≤ b-z := by linarith only [h₁.1,hz]
      have hzc : 0 ≤ c-z := by linarith only [h₂.1,hz]
      obtain ⟨q,w,he,hq,hw,hw'⟩ := ih ha hzb hzc
        (by rw [show a+(b-z) = a+b-z by ring]; exact h₁.2)
        (by rw [show a+(c-z) = a+c-z by ring]; exact h₂.2)
      refine ⟨q,z ::ₘ w,?_,hq,?_,?_⟩
      · rw [Multiset.add_cons,← Multiset.cons_coe,he]
      · rw [Multiset.sum_cons]
        linarith
      · rw [Multiset.sum_cons]
        linarith

theorem room {x u v : List ℝ} (h : x.Perm (u ++ v)) (hv : v.sum ≤ 0.1969)
    (h₁ : Good 0.4049 u) (h₂ : Good (0.5949-v.sum) u)
    {ν : ℝ} (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.39802) :
    ∃ q w d : Multiset ℝ, (x : Multiset ℝ) = q+w+d ∧ State ν q.sum w.sum d.sum := by
  obtain ⟨q,w,he,hq,hw,hw'⟩ := two_bins u
    (show 0 ≤ ν-0.00002 by linarith)
    (show 0 ≤ 0.40492-ν by linarith)
    (show 0 ≤ 0.59492-ν-v.sum by linarith)
    (by rw [show ν-0.00002+(0.40492-ν) = 0.4049 by ring]; exact h₁)
    (by rw [show ν-0.00002+(0.59492-ν-v.sum) = 0.5949-v.sum by ring]; exact h₂)
  refine ⟨q,w,v,?_,?_⟩
  · rw [Multiset.coe_eq_coe.mpr h, ← Multiset.coe_add,he]
  · rw [Multiset.sum_coe]
    exact ⟨hq,hw,by linarith,Or.inl hv⟩

theorem room_of_good {x u v : List ℝ} (h : x.Perm (u ++ v))
    (_hx : ∀ z ∈ x, 0 ≤ z) (hv : v.sum ≤ 0.1969)
    (h₁ : Good 0.4049 u) (h₂ : Good (0.5949-v.sum) u)
    {ν : ℝ} (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.39802) :
    ∃ q w d : Multiset ℝ, (x : Multiset ℝ) = q+w+d ∧ State ν q.sum w.sum d.sum :=
  room h hv h₁ h₂ hν hν'

end EXBrick.Star

end
