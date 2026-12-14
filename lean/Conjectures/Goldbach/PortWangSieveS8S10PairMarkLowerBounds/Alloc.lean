import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.AllocProfile
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.AllocGreedy

/-! Adapted from the companion proof PortWangSieveSbbSameBandPairLowerPremise.
Allocate both marks and the Rosser factors between the three blocks. -/

noncomputable section
namespace PM.Alloc
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {s t : α} {xs : List α} {A B H : ℝ}

private def Fits (v : α → ℝ) (xs : List α) (A B H : ℝ) : Prop :=
  ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
    mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
    2*mass v w + mass v d ≤ 2*B - reserve H ∧
    (mass v d + (H - 0.495)/2 ≤ 0.2469 ∨ mass v d + (A - mass v l)/2 ≤ 0.2469)

private lemma free_right (p : Profile H v s t xs) (ht : v t < reserve H)
    (he : A + B = H - v s - v t) (ha : 0 ≤ A) (hb : reserve H - v s ≤ B) :
    ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
      mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
      2*mass v w + mass v d ≤ 2*B - (reserve H - v s) ∧
      (d = [] ∨ v s + mass v d + (A - mass v l)/2 ≤ 0.2469) := by
  have h : Free v (v s) (reserve H - v s) (A+B) xs := by
    rw [he]
    exact ⟨p.room,p.pos,p.mono,p.room_large ht⟩
  exact h.pack ha hb (by linarith [p.st]) (p.slope ht)

private lemma fits_main (p : Profile H v s t xs) (ha : 0 ≤ A) (hb : reserve H ≤ B)
    (he : A + B = H) : Fits v (s::t::xs) A B H := by

  by_cases h₀ : B ≤ 0.196 ∨ B ≤ v t
  · obtain ⟨l,d,hp,hl,hd⟩ := Room.pack (p.full_room.mono he.ge) ha (by unfold reserve at hb;linarith [p.low] : 0 ≤ B)
    refine ⟨l,[],d,by simpa using (List.Perm.swap t s xs).trans hp,hl,by simpa,
      by rw [mass_nil];linarith,Or.inl ?_⟩
    rcases h₀ with h|h <;> linarith [p.high,p.thi]
  push Not at h₀
  by_cases ht : reserve H ≤ v t
  · have h : Room v (A + (B - v t)) (s::xs) := by
      rw [Room]
      exact ⟨by linarith [p.gap,p.shi],p.room.mono (by linarith)⟩
    obtain ⟨l,w,hp,hl,hw⟩ := h.pack ha (by linarith)
    refine ⟨l,w,[t],?_,hl,?_,?_,Or.inl ?_⟩
    · exact (List.Perm.swap t s xs).trans
        ((hp.cons t).trans (List.perm_append_comm (l₁ := [t])))
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]; linarith [p.thi]
  by_cases hleft : v t ≤ A
  · obtain ⟨l,w,d,hp,hl,hw,hd,hg⟩ := free_right p (lt_of_not_ge ht)
      (A:= A-v t) (B:= B-v s) (by linarith) (by linarith) (by linarith)
    refine ⟨t::l,w,s::d,?_,?_,?_,?_,?_⟩
    · exact ((hp.cons t).cons s).trans (List.perm_middle (l₁:= (t::l) ++ w)).symm
    · rw [mass_cons]; linarith
    · rw [mass_cons]; linarith
    · rw [mass_cons]; linarith
    · rw [mass_cons, mass_cons]
      rcases hg with rfl|hg
      · left; rw [mass_nil];linarith [p.high,p.shi]
      · right; linarith
  obtain ⟨l,w,d,hp,hl,hw,hd,hg⟩ := free_right p (lt_of_not_ge ht)
    (A:= A) (B:= B-v s-v t) (by linarith) ha (by unfold reserve at *; linarith [p.high])
  refine ⟨l,t::w,s::d,?_,hl,?_,?_,?_⟩
  · have hp' : (t::xs).Perm (l ++ (t::w) ++ d) := by
      rw [List.append_assoc] at hp ⊢
      rw [List.cons_append]
      exact (hp.cons t).trans List.perm_middle.symm
    exact (hp'.cons s).trans List.perm_middle.symm
  · rw [mass_cons,mass_cons]; linarith
  · rw [mass_cons,mass_cons]; linarith
  · rw [mass_cons]
    rcases hg with rfl|hg
    · left; rw [mass_nil]; linarith [p.high,p.shi]
    · right; linarith

theorem allocate_sharp {α : Type*} (v : α → ℝ) (s t : α) (xs : List α) (ν : ℝ)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (p : Profile H v s t xs) (htotal : 0.495 ≤ mass v (s :: t :: xs)) :
    ∃ l w d : List α, (s :: t :: xs).Perm (l ++ w ++ d) ∧
      mass v l ≤ ν - 0.00002 ∧
      mass v w + mass v d ≤ 0.59497 - ν ∧
      2*mass v w + mass v d ≤ 0.99984 - 2*ν ∧
      mass v d + (ν - mass v l)/2 ≤ 0.24691 := by
  obtain ⟨l,w,d,he,hl,hr,hd,hg⟩ := fits_main (A:=ν-0.00002) (B:=H+0.00002-ν) p
    (by linarith) (by unfold reserve;linarith [p.high]) (by ring)
  unfold reserve at hd
  refine ⟨l,w,d,he,hl,by linarith [p.high],by linarith,?_⟩
  rw [perm_mass he v, mass_append,mass_append] at htotal
  rcases hg with hg|hg <;> linarith

end PM.Alloc
end
