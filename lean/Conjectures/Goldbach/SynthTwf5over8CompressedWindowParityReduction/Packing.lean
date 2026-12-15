import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.TailBalance

/-! Compressed window. The first prime pays for the last column.
Two further primes can be put in the first or second column. The
subsequent refactorization depends on both tail excesses. -/

noncomputable section
namespace Compressed
open WangS1.Split (mass mass_cons mass_nil mass_append)
variable {α : Type*} {v : α → ℝ} {xs ys : List α} {i j k : α}
variable {U V A K E R ν M : ℝ}

def Packed (v : α → ℝ) (l : List α) (ν : ℝ) : Prop :=
  ∃ q w d : List α, l.Perm (q ++ w ++ d) ∧
    BB.WinPack.Limits ν (mass v q) (mass v w) (mass v d)

private lemma join (q w d l m r : List α) :
    (q ++ w ++ d ++ (l ++ m ++ r)).Perm (q ++ l ++ (w ++ m) ++ (d ++ r)) := by
  have p : (d ++ (l ++ m)).Perm ((l ++ m) ++ d) := List.perm_append_comm
  have t : (w ++ l).Perm (l ++ w) := List.perm_append_comm
  have p₁ := ((p.append_right r).append_left w).append_left q
  have p₂ := (t.append_right (m ++ d ++ r)).append_left q
  simp only [List.append_assoc] at p₁ p₂ ⊢
  exact p₁.trans p₂

structure Start (v : α → ℝ) (xs : List α) (A M : ℝ) : Prop where
  parts : ∃ q w d : List α, xs.Perm (q ++ w ++ d) ∧ mass v q ≤ A ∧
    A + mass v w ≤ M ∧ mass v d ≤ 0.21001 ∧
    2*M + mass v d ≤ 0.99978 ∧ M + 3*mass v d ≤ 0.9943

set_option maxHeartbeats 950000 in
lemma Start.pack (p : Start v xs (ν-0.000025) M)
    (t : Profile v U ys)
    (hU : mass v xs + U ≤ 0.624715) (hE : M + mass v xs + U ≤ 0.99978)
    (hl : 0.495 ≤ mass v (xs ++ ys)) : Packed v (xs ++ ys) ν := by
  obtain ⟨q,w,d,h₀,hq,hw,hd,hm,hn⟩ := p.parts
  have head : mass v xs = mass v q + mass v w + mass v d := by
    rw [← mass_append,← mass_append]; exact (h₀.map v).sum_eq
  rw [mass_append] at hl
  let z := excess v 1 ys
  let C := 0.24965-z/2
  let B := ν-0.000025-mass v q
  obtain ⟨_,ha,_,hb⟩ := t.balance
  change 1.75*z ≤ U - mass v ys at ha
  change excess v 2 ys + 1.5*z ≤ _ at hb
  have c : mass v d ≤ C := by unfold C; linarith only [hd,ha,hU,hl]
  obtain ⟨l,m,r,h₁,hl',hr,hs,ht⟩ :=
    greedy v ys (show 0 ≤ B by unfold B; linarith only [hq]) (sub_nonneg.mpr c)
  have tail : mass v ys = mass v l + mass v m + mass v r := by
    rw [← mass_append,← mass_append]; exact (h₁.map v).sum_eq
  have hz := excess_pos v 1 ys
  change 0 ≤ z at hz
  have small : mass v q + mass v l ≤ ν - 0.000025 := by unfold B at hl'; linarith only [hl']
  have dual : mass v d + mass v r + (ν - 0.000025 - (mass v q + mass v l))/2 ≤ 0.24965 := by
    rcases hs with ⟨hm',hr'⟩|hs
    · rw [hm',hr',mass_nil] at tail
      rw [hr',mass_nil]
      linarith only [hl,head,tail,hw,hn]
    · change B - mass v l ≤ z at hs
      unfold B at hs
      unfold C at hr
      linarith only [hr,hs]
  have near : 2*(ν - 0.000025 + (mass v w + mass v m)) +
      (mass v d + mass v r) ≤ 0.99978 := by
    rcases ht with hm'|ht
    · rw [hm',mass_nil] at tail ⊢
      rcases hs with ⟨_,hr'⟩|hs
      · rw [hr',mass_nil]; linarith only [hw,hm]
      · change B - mass v l ≤ z at hs
        unfold B at hs
        linarith only [hw,hE,tail,head,hs,ha,hz]
    · unfold B C at ht
      rcases hs with ⟨hm',hr'⟩|hs
      · rw [hm',hr',mass_nil]; linarith only [hw,hm]
      · change B - mass v l ≤ z at hs
        unfold B at hs
        linarith only [ht,hs,hb,hU,head,tail]
  refine ⟨q ++ l,w ++ m,d ++ r,(h₀.append h₁).trans (join _ _ _ _ _ _),?_⟩
  rw [mass_append,mass_append,mass_append]
  constructor <;> linarith only [small,dual,near]

def Can (v : α → ℝ) (xs : List α) (R : ℝ) : Prop :=
  ∀ (ys : List α) (ν : ℝ), Profile v (R+0.00012) ys →
    0.014 ≤ ν → ν ≤ 0.3345 → 0.495 ≤ mass v (xs ++ ys) → Packed v (xs ++ ys) ν

lemma Can.intro (hU : mass v xs + R ≤ 0.62459) (hE : M + mass v xs + R ≤ 0.99965)
    (h : ∀ A : ℝ, 0 ≤ A → A ≤ 0.3345 → Start v xs A M) : Can v xs R := by
  intro ys ν ht hν hν' hl
  refine (h (ν-0.000025) (by linarith) (by linarith)).pack ht ?_ ?_ hl <;> linarith

lemma Can.append (h : Can v xs U) (hi : 0 ≤ v i)
    (hc : 2.75*v i ≤ U) (h₁ : V ≤ U-v i) (h₂ : V ≤ 2*U - 4*v i) :
    Can v (xs ++ [i]) V := by
  intro ys ν ht ha hb hl
  rw [List.append_assoc,List.singleton_append] at hl ⊢
  refine h (i::ys) ν ?_ ha hb hl
  rw [Profile]
  exact ⟨hi,by linarith,_,by linarith only [h₁],by linarith only [h₂],ht⟩

lemma Can.one (hi : v i ≤ 0.21001) (ht : v i + R ≤ 0.62459) : Can v [i] R := by
  apply Can.intro (M := 0.3345)
  · simpa using ht
  · simp; linarith
  intro A ha hA
  exact ⟨[],[],[i],List.Perm.refl _,by simpa,by simpa,by simpa,by simp; linarith,by simp; linarith⟩

lemma Can.two (hi : v i ≤ 0.21001) (hj : 2*v j ≤ 0.3345)
    (ht : v i + v j + R ≤ 0.62459) : Can v [i,j] R := by
  apply Can.intro (M := 0.3345)
  · simpa using ht
  · simp; linarith
  intro A ha hA
  by_cases h : v j ≤ A
  · exact ⟨[j],[],[i],List.Perm.swap _ _ _,by simpa,by simpa,by simpa,
      by simp; linarith,by simp; linarith⟩
  · exact ⟨[],[j],[i],List.Perm.swap _ _ _,by simpa,by simp; linarith,by simpa,
      by simp; linarith,by simp; linarith⟩

lemma Can.three (hi : v i ≤ 0.21001) (hj : 2*v j ≤ M) (hk : v j + 2*v k ≤ M)
    (hm : 0.3345 ≤ M) (ha : 2*M + v i ≤ 0.99978) (hb : M + 3*v i ≤ 0.9943)
    (ht : v i + v j + v k + R ≤ 0.62459)
    (he : M + v i + v j + v k + R ≤ 0.99965) : Can v [i,j,k] R := by
  apply Can.intro (M := M)
  · simp; linarith
  · simp; linarith
  intro A hA hA'
  have p : [i,j,k].Perm [j,k,i] :=
    (List.perm_middle (a := i) (l₁ := [j,k]) (l₂ := [])).symm
  by_cases h : v j ≤ A
  · by_cases h' : v j + v k ≤ A
    · exact ⟨[j,k],[],[i],p,by simpa,by simp; linarith,by simpa,by simpa,by simpa⟩
    exact ⟨[j],[k],[i],p,by simpa,by simp; linarith,by simpa,by simpa,by simpa⟩
  · by_cases h' : v k ≤ A
    · exact ⟨[k],[j],[i],p.trans (List.Perm.swap _ _ _),by simpa,by simp; linarith,
        by simpa,by simpa,by simpa⟩
    exact ⟨[],[j,k],[i],p,by simpa,by simp; linarith,by simpa,by simpa,by simpa⟩

end Compressed
