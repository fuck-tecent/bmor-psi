import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarRoom
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveGeom

/- BrickAuxStarFiveRoom -/
section

/-! Split off the reserved entries while retaining the order of all other entries. -/
namespace EXBrick.Star.Five

private def Seats (xs : List ℝ) (B C V : ℝ) : Prop :=
  ∃ u v : List ℝ, xs.Perm (u ++ v) ∧ v.sum ≤ V ∧ Good B u ∧ Good (C - v.sum) u

private lemma seats_cons {xs : List ℝ} {a B C V : ℝ} {e : ℕ} (he : e ≤ 1)
    (h : e = 0 → 2*a ≤ B ∧ 2*a + V ≤ C)
    (ht : Seats xs (B - (1-(e:ℝ))*a) (C-a) V) :
    Seats (a :: xs) B C (e*a + V) := by
  obtain ⟨u,v,hp,hv,hu,hc⟩ := ht
  rcases Nat.eq_zero_or_pos e with he0 | he1
  · obtain ⟨hb,hb'⟩ := h he0
    subst e
    norm_num at hu ⊢
    refine ⟨a :: u,v,hp.cons a,hv,?_,?_⟩
    · exact ⟨hb,hu⟩
    · rw [Good]
      exact ⟨by linarith only [hv,hb'],by rwa [sub_right_comm]⟩
  · have heq : e = 1 := by omega
    subst e
    norm_num at hu ⊢
    refine ⟨u,a :: v,(hp.cons a).trans List.perm_middle.symm,?_,hu,?_⟩
    · rw [List.sum_cons]
      exact add_le_add_right hv _
    · rwa [List.sum_cons,← sub_sub]

private lemma seats_last {t y B C : ℝ} {z : ℕ} (hz : z ≤ 2)
    (ht : 0 ≤ t) (hy : y ≤ t) (hc : 3*t ≤ C)
    (hb : z < 2 → (3-(z:ℝ))*t ≤ B) : Seats [t,y] B C (z*t) := by
  interval_cases z
  · specialize hb (by decide)
    refine ⟨[t,y],[],List.Perm.refl _,?_,?_,?_⟩ <;>
      norm_num [Good] at hb ⊢ <;> constructor <;> linarith
  · specialize hb (by decide)
    refine ⟨[y],[t],List.Perm.swap y t [],?_,?_,?_⟩ <;>
      norm_num [Good] at hb ⊢ <;> linarith
  · refine ⟨[],[t,y],List.Perm.refl _,?_,trivial,trivial⟩
    norm_num
    linarith

theorem room_fits {a b c d t : ℝ} {e f g h z : ℕ}
    (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1) (hh : h ≤ 1) (hz : z ≤ 2)
    (ht : 0 ≤ t) (hgap : 0 ≤ 0.5949-a-b-c-d-3*t)
    (hs : Room a b c d t e f g h z) :
    Fits (t ::ₘ a ::ₘ b ::ₘ c ::ₘ d ::ₘ (0 : Multiset ℝ)) t := by
  intro ν hν hν' y _ hy
  obtain ⟨hv,ha,hb,hc,hd,hz'⟩ := hs
  have hseats : Seats [a,b,c,d,t,y] 0.4049 0.5949 (e*a+(f*b+(g*c+(h*d+z*t)))) := by
    apply seats_cons he
    · intro i
      exact ⟨(ha i).1,by linarith only [(ha i).2]⟩
    apply seats_cons hf
    · intro i
      exact ⟨by linarith only [(hb i).1],by linarith only [(hb i).2]⟩
    apply seats_cons hg
    · intro i
      exact ⟨by linarith only [(hc i).1],by linarith only [(hc i).2]⟩
    apply seats_cons hh
    · intro i
      exact ⟨by linarith only [(hd i).1],by linarith only [(hd i).2]⟩
    apply seats_last hz ht hy (by linarith only [hgap])
    intro i
    linarith only [hz' i]
  obtain ⟨u,v,hperm,hv',hu,hc'⟩ := hseats
  have hp : [y,t,a,b,c,d].Perm (u ++ v) :=
    (List.Perm.swap t y [a,b,c,d]).trans
      ((List.perm_append_comm (l₁ := [t,y]) (l₂ := [a,b,c,d])).trans hperm)
  exact room hp (by linarith only [hv,hv']) hu hc' hν hν'

end EXBrick.Star.Five

end
