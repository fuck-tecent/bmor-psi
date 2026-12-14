import Conjectures.LonelyRunner.CoreForbiddenOverlap.Families

open Finset
namespace CoreOverlap

theorem first_pair {T : Finset ℕ} (hc : 2 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ ∀ z ∈ T, z ≠ x → z ≠ y → y < z := by
  have ht : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' ht
  have hx : x ∈ T := T.min'_mem ht
  have hr : (T.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  let y := (T.erase x).min' hr
  have hy : y ∈ T.erase x := (T.erase x).min'_mem hr
  obtain ⟨hn,hy'⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hy',lt_of_le_of_ne (T.min'_le y hy') hn.symm,?_⟩
  intro z hz h₁ h₂
  exact lt_of_le_of_ne ((T.erase x).min'_le z (mem_erase.mpr ⟨h₁,hz⟩)) h₂.symm

theorem first_dvd {x y z : ℕ} (hx : 0 < x) (hs : special x y z) :
    Nat.gcd x y ∣ z := by
  rcases hs with h|h
  · rw [← h]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨g,u,v,w,_,_,rfl,rfl,rfl,_,he⟩ := normalize_three (b:=y) (c:=z) hx
  rw [he] at h
  have hc := (listed_props h).2.2.2.2.1
  rw [Nat.gcd_mul_left, hc, mul_one]
  exact dvd_mul_right g w

theorem first_coprime {T : Finset ℕ} {x y : ℕ}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
    (hf : ∀ z ∈ T, z ≠ x → z ≠ y → y < z)
    (hp : positive T) (hg : T.gcd id = 1) (hs : structuredSet T) :
    Nat.gcd x y = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← hg]
  apply Finset.dvd_gcd
  intro z hz
  change Nat.gcd x y ∣ z
  by_cases e : z = x
  · exact e.symm ▸ Nat.gcd_dvd_left x y
  by_cases e' : z = y
  · exact e'.symm ▸ Nat.gcd_dvd_right x y
  exact first_dvd (hp x hx) (hs x y z hx hy hz hxy (hf z hz e e'))

theorem primitive_tail {x y z : ℕ} (hg : Nat.gcd x y = 1) (hs : special x y z) :
    x+y = z ∨ (x,y,z) ∈ exceptions := by
  have ht : Nat.gcd (Nat.gcd x y) z = 1 := by rw [hg,Nat.gcd_one_left]
  rwa [special, primitive_one ht] at hs

theorem tail_mem {x y z : ℕ} (h : x+y = z ∨ (x,y,z) ∈ exceptions) :
    z ∈ tails x y := by
  apply List.mem_cons.mpr
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (List.mem_map.mpr ⟨(x,y,z),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩)

theorem start_exists {T : Finset ℕ} {x y : ℕ}
    (hc : 4 ≤ T.card) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
    (ht : ∀ z ∈ T, z ≠ x → z ≠ y → x+y = z ∨ (x,y,z) ∈ exceptions) :
    (x,y) ∈ starts := by
  have hy' : y ∈ T.erase x := mem_erase.mpr ⟨hxy.ne',hy⟩
  have hn : 1 < ((T.erase x).erase y).card := by
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_ne hn (x+y)
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have he := (ht z hz hzx hzy).resolve_left hz'.symm
  exact of_decide_eq_true (List.all_eq_true.mp start_data.1 (x,y,z) he)

theorem classify {T : Finset ℕ} (hc : 4 ≤ T.card)
    (hp : positive T) (hg : T.gcd id = 1) (hs : structuredSet T) :
    T ∈ fourSet ∨ T ∈ fiveSet := by
  obtain ⟨x,hx,y,hy,hxy,hf⟩ := first_pair (T:=T) (by omega)
  have hcop := first_coprime hx hy hxy hf hp hg hs
  have ht : ∀ z ∈ T, z ≠ x → z ≠ y → x+y = z ∨ (x,y,z) ∈ exceptions :=
    fun z hz h₁ h₂ => primitive_tail hcop (hs x y z hx hy hz hxy (hf z hz h₁ h₂))
  have hstart := start_exists hc hx hy hxy ht
  let l := (tails x y).filter (fun z => decide (z ∈ T))
  have hl : l ∈ (tails x y).sublists := List.mem_sublists.mpr (List.filter_sublist)
  have he : (x :: y :: l).toFinset = T := by
    ext z
    simp only [List.mem_toFinset,List.mem_cons,l,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl|h)
      · exact hx
      · exact hy
      · exact h.2
    · intro hz
      by_cases e : z = x
      · exact Or.inl e
      by_cases e' : z = y
      · exact Or.inr (Or.inl e')
      exact Or.inr (Or.inr ⟨tail_mem (ht z hz e e'),hz⟩)
  have h := List.all_eq_true.mp start_data.2 (x,y) hstart
  have h' : familyCheck (x :: y :: l) = true := List.all_eq_true.mp h l hl
  rw [← he] at hc hs ⊢
  exact family_sound h' hc hs

theorem classification (T : Finset ℕ) :
    (T ∈ fourSet ↔ small 4 T) ∧ (T ∈ fiveSet ↔ small 5 T) ∧ ¬ small 6 T := by
  refine ⟨⟨four_small,?_⟩,⟨five_small,?_⟩,?_⟩
  · rintro ⟨hc,hp,hg,hs⟩
    exact (classify hc.ge hp hg hs).resolve_right fun h => by
      have := (five_small h).1
      omega
  · rintro ⟨hc,hp,hg,hs⟩
    exact (classify (by omega) hp hg hs).resolve_left fun h => by
      have := (four_small h).1
      omega
  · rintro ⟨hc,hp,hg,hs⟩
    rcases classify (by omega) hp hg hs with h|h
    · have := (four_small h).1
      omega
    · have := (five_small h).1
      omega

end CoreOverlap
