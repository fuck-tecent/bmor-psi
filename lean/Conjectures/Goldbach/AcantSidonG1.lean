import Mathlib

theorem Conjectures.Goldbach.AcantSidonG1 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = 2*A.card^2-A.card) := by
  classical
  intro A hs
  let T := (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)
  let v (a b c d : ℤ) (i : Fin 4) : ℤ :=
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have hi := i.isLt
    have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hv with hv | hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
  have ext4 (f g : Fin 4 → ℤ)
      (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) (h₃ : f 3 = g 3) : f = g := by
    funext i
    rcases cases4 i with rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  let e₁ : (ℤ × ℤ) ↪ (Fin 4 → ℤ) := ⟨fun z => v z.1 z.2 z.1 z.2, by
    intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 1)⟩
  let e₂ : (ℤ × ℤ) ↪ (Fin 4 → ℤ) := ⟨fun z => v z.1 z.2 z.2 z.1, by
    intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 1)⟩
  let e₀ : ℤ ↪ (Fin 4 → ℤ) := ⟨fun x => v x x x x, by
    intro x y h
    exact congrFun h 0⟩
  let P := A ×ˢ A
  let S₁ := P.map e₁
  let S₂ := P.map e₂
  let S₀ := A.map e₀
  have hunion : T = S₁ ∪ S₂ := by
    apply Finset.ext
    intro f
    constructor
    · intro hf
      obtain ⟨hA, he⟩ := Finset.mem_filter.mp hf
      have hm (i : Fin 4) : f i ∈ A := Fintype.mem_piFinset.mp hA i
      have hms := hs (f 0) (hm 0) (f 1) (hm 1) (f 2) (hm 2) (f 3) (hm 3) he
      have hc : f 0 ∈ Multiset.ofList [f 2, f 3] := by
        rw [← hms]
        change f 0 ∈ (([f 0, f 1] : List ℤ) : Multiset ℤ)
        simp only [Multiset.mem_coe, List.mem_cons, true_or]
      change f 0 ∈ (([f 2, f 3] : List ℤ) : Multiset ℤ) at hc
      have hf₀ : f 0 = f 2 ∨ f 0 = f 3 := by
        simpa only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] using hc
      have hmP : (f 0, f 1) ∈ P := Finset.mem_product.mpr ⟨hm 0, hm 1⟩
      apply Finset.mem_union.mpr
      rcases hf₀ with h₂ | h₃
      · have h₁ : f 1 = f 3 := by omega
        exact Or.inl (Finset.mem_map.mpr ⟨(f 0, f 1), hmP, ext4 _ _ rfl rfl h₂ h₁⟩)
      · have h₁ : f 1 = f 2 := by omega
        exact Or.inr (Finset.mem_map.mpr ⟨(f 0, f 1), hmP, ext4 _ _ rfl rfl h₁ h₃⟩)
    · intro hf
      rcases Finset.mem_union.mp hf with h₁ | h₂
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, rfl⟩
        intro i
        rcases cases4 i with rfl | rfl | rfl | rfl
        · exact hz₁
        · exact hz₂
        · exact hz₁
        · exact hz₂
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h₂
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, Int.add_comm z.1 z.2⟩
        intro i
        rcases cases4 i with rfl | rfl | rfl | rfl
        · exact hz₁
        · exact hz₂
        · exact hz₂
        · exact hz₁
  have hinter : S₁ ∩ S₂ = S₀ := by
    apply Finset.ext
    intro f
    constructor
    · intro hf
      obtain ⟨hf₁, hf₂⟩ := Finset.mem_inter.mp hf
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hf₁
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hf₂
      have he₁ : y.2 = z.2 := congrFun he 1
      have he₂ : y.2 = z.1 := congrFun he 2
      have hz₀ := he₂.symm.trans he₁
      exact Finset.mem_map.mpr ⟨z.1, (Finset.mem_product.mp hz).1, ext4 _ _ rfl hz₀ rfl hz₀⟩
    · intro hf
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hf
      have hzP : (z,z) ∈ P := Finset.mem_product.mpr ⟨hz,hz⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨(z,z), hzP, rfl⟩,
        Finset.mem_map.mpr ⟨(z,z), hzP, rfl⟩⟩
  have hc₁ : S₁.card = A.card * A.card := by
    simp only [S₁, P, Finset.card_map, Finset.card_product]
  have hc₂ : S₂.card = A.card * A.card := by
    simp only [S₂, P, Finset.card_map, Finset.card_product]
  have hc₀ : S₀.card = A.card := by
    simp only [S₀, Finset.card_map]
  have hc := Finset.card_union_add_card_inter S₁ S₂
  rw [hinter, hc₁, hc₂, hc₀] at hc
  change T.card = 2*A.card^2-A.card
  rw [hunion, Nat.pow_two]
  omega
