import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.ACExtraGreedy

/-! Choose the retained right group after filling the two bins.
Adapted from the Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise/Alloc.lean. -/

noncomputable section
namespace PM.Extra
open WangS1.Split hiding reserve
open PM.Alloc (reserve perm_mass)

variable {α : Type*} {v : α → ℝ} {s t : α} {xs : List α} {A B H : ℝ}

private def Fits (v : α → ℝ) (xs : List α) (A B H : ℝ) : Prop :=
  ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
    mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
    2*mass v w + mass v d ≤ 2*B - reserve H ∧
    (mass v d + (H - 0.495)/2 ≤ 0.2469 ∨ mass v d + (A - mass v l)/2 ≤ 0.2469)

private lemma fits_main (p : Profile H v s t xs) (ha : 0 ≤ A) (hb : reserve H ≤ B)
    (he : A + B = H) : Fits v (s::t::xs) A B H := by

  have hb₀ : 0 ≤ B := by unfold reserve at hb; linarith [p.low]
  have hL : reserve H - v s ≤ max 0 (reserve H - v s) := le_max_right _ _
  by_cases hleft : v t ≤ A
  · by_cases hsm : B ≤ v s
    · obtain ⟨l,d,hp,hl,hd⟩ := Room.pack (p.full_room.mono he.ge) ha hb₀
      refine ⟨l,[],d,by simpa using (List.Perm.swap t s xs).trans hp,hl,by simpa,
        by rw [mass_nil];linarith,Or.inl ?_⟩
      linarith [p.high,p.shi]
    obtain ⟨l,w,d,hp,hl,hw,hd,hg⟩ := p.free_right
      (A:=A-v t) (B:=B-v s) (by linarith) (by linarith) (max_le (by linarith) (by linarith))
    refine ⟨t::l,w,s::d,?_,?_,?_,?_,?_⟩
    · exact ((hp.cons t).cons s).trans (List.perm_middle (l₁:= (t::l) ++ w)).symm
    · rw [mass_cons]; linarith
    · rw [mass_cons]; linarith
    · rw [mass_cons]; linarith
    · rw [mass_cons, mass_cons]
      rcases hg with rfl|hg
      · left; rw [mass_nil];linarith [p.high,p.shi]
      · right; linarith
  by_cases hright : max 0 (reserve H - v s) ≤ B - v s - v t
  · obtain ⟨l,w,d,hp,hl,hw,hd,hg⟩ := p.free_right
      (A:=A) (B:=B-v s-v t) (by linarith) ha hright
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
  have ht : A < v t := lt_of_not_ge hleft
  have hr : B - v s - v t < 0 ∨ B - v s - v t < reserve H - v s :=
    lt_max_iff.mp (lt_of_not_ge hright)
  have hA : 0 ≤ A - v s := by
    rcases hr with h|h
    · linarith [p.gap,p.shi]
    · unfold reserve at h
      linarith [p.high,p.thi,p.shi]
  have hB : 0 ≤ B - v t := by linarith [p.low,p.thi]
  have hpmt {l r : List α} (ht' : xs.Perm (l ++ r)) :
      (s::t::xs).Perm ((s::l) ++ [t] ++ r) := by
    rw [List.append_assoc,List.cons_append]
    exact ((ht'.cons t).trans List.perm_middle.symm).cons s
  by_cases hwide : A ≤ 0.9998 - H - v t
  · have hB' : B - v t ≤ v s := by
      rcases hr with h|h
      · linarith
      · unfold reserve at h
        linarith
    obtain ⟨l,r,hp,hl,hr'⟩ := Room.pack (p.room.mono
      (show H - v s - v t ≤ A - v s + (B - v t) by linarith)) hA hB
    refine ⟨s::l,[t],r,hpmt hp,?_,?_,?_,Or.inl ?_⟩
    · rw [mass_cons]; linarith
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]
      unfold reserve
      linarith
    · linarith [p.high,p.shi]
  have hgap : 0.9998 - H - v t < A := lt_of_not_ge hwide
  rcases p.split with h|⟨h₃,h₇⟩
  · linarith
  obtain ⟨l,r,hp,hl₀,hl,hr',hφ|hR⟩ := p.narrow he hgap ht h₃ h₇
  · refine ⟨s::l,r,[t],?_,?_,?_,?_,Or.inr ?_⟩
    · exact ((hp.cons t).trans (List.perm_append_comm (l₁ := [t]))).cons s
    · rw [mass_cons]; linarith
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]
      unfold reserve
      linarith [p.high,p.tlo]
    · rw [mass_cons,mass_cons,mass_nil]; linarith
  · refine ⟨s::l,[t],r,hpmt hp,?_,?_,?_,Or.inr ?_⟩
    · rw [mass_cons]; linarith
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]
      unfold reserve
      linarith
    · rw [mass_cons]; linarith [p.high,p.slo]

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

end PM.Extra
end
