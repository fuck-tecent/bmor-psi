import Mathlib

theorem Conjectures.Goldbach.WeakChenLeakySmallLabelBudget : (by
  classical
  exact
    ∀ (N R s t : ℕ) (S : Finset ℕ), 4 ≤ N → Even N → 0 < R → 0 < s → s < t →
      2^s*R^(s+t) ≤ N^s →
      let P := (Finset.range (N+1)).filter Nat.Prime
      let rep := fun p r q : ℕ => q.Prime ∧ (r=1 ∨ r.Prime) ∧ r ≤ q ∧ N=p+r*q
      let bad := fun p r q : ℕ => rep p r q ∧ r.Prime ∧ q^s < r^t
      let C := P.filter (fun p => ∃ r q, rep p r q)
      let G := P.filter (fun p => ∃ r q, rep p r q ∧ r^t ≤ q^s)
      let U := P.filter (fun p => ∃ r q, bad p r q ∧ 2*(r*q) ≤ N)
      let V := P.filter (fun p => ∃ r q, bad p r q ∧ N < 2*(r*q) ∧ r ∉ S)
      C.card ≤ G.card+U.card+V.card+S.card*(N/R)) := by
  classical
  intro N R s t S _ _ hR hs _ hsize P rep bad C G U V
  let Q := Finset.Icc 1 (N/R)
  let B := (S ×ˢ Q).image (fun z : ℕ × ℕ => N-z.1*z.2)
  have sub : C ⊆ G ∪ U ∪ V ∪ B := by
    intro p hp
    obtain ⟨hpP,r,q,hrq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hr,hrle,heq⟩ := hrq
    simp only [Finset.mem_union]
    by_cases hgood : r^t ≤ q^s
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr
        ⟨hpP,r,q,⟨hq,hr,hrle,heq⟩,hgood⟩)))
    have hbad : q^s < r^t := by omega
    have hrp : r.Prime := hr.resolve_left (by
      intro h
      subst r
      simp only [one_pow] at hbad
      have := Nat.pow_pos hq.pos (n := s)
      omega)
    have hb : bad p r q := ⟨⟨hq,hr,hrle,heq⟩,hrp,hbad⟩
    by_cases hsmall : 2*(r*q) ≤ N
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpP,r,q,hb,hsmall⟩)))
    by_cases hS : r ∈ S
    · right
      have hlo : R ≤ r := by
        by_contra! h
        have hpow : (2*(r*q))^s ≤ N^s := calc
          (2*(r*q))^s = 2^s*(r^s*q^s) := by simp [mul_pow]
          _ ≤ 2^s*(r^s*r^t) := by gcongr
          _ = 2^s*r^(s+t) := by rw [pow_add]
          _ ≤ 2^s*R^(s+t) := by gcongr
          _ ≤ N^s := hsize
        exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left (by omega) (by omega))
      have bound : q*R ≤ N := calc
        q*R ≤ q*r := Nat.mul_le_mul_left _ hlo
        _ = r*q := Nat.mul_comm _ _
        _ ≤ N := by omega
      exact Finset.mem_image.mpr ⟨(r,q),Finset.mem_product.mpr
        ⟨hS,Finset.mem_Icc.mpr ⟨hq.one_le,(Nat.le_div_iff_mul_le hR).mpr bound⟩⟩,
        by simpa using (show N-r*q=p by omega)⟩
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpP,r,q,hb,by omega,hS⟩))
  have hB : B.card ≤ S.card*(N/R) := by
    simpa [B,Q] using (Finset.card_image_le (s := S ×ˢ Q) (f := fun z : ℕ × ℕ => N-z.1*z.2))
  have h0 := Finset.card_le_card sub
  have h1 := Finset.card_union_le G U
  have h2 := Finset.card_union_le (G ∪ U) V
  have h3 := Finset.card_union_le (G ∪ U ∪ V) B
  omega
