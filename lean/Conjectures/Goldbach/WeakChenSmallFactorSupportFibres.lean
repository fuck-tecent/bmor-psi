import Mathlib

theorem Conjectures.Goldbach.WeakChenSmallFactorSupportFibres : (by
  classical
  exact
    ∀ N R M s t : ℕ, 4 ≤ N → Even N → 0 < R → 0 < M → 0 < s → s < t →
      let B := (Finset.range (N+1)).filter (fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N = p+r*q ∧
          q^s < r^t ∧ R ≤ r ∧ r ∣ M)
      B.card ≤ M.primeFactors.card * (N/R)) := by
  classical
  intro N R M s t _ _ hR hM _ _ B
  let Q := Finset.Icc 1 (N/R)
  have sub : B ⊆ (M.primeFactors ×ˢ Q).image (fun z : ℕ × ℕ => N-z.1*z.2) := by
    intro p h
    obtain ⟨_,_,r,q,hr,hq,_,eq,_,lo,dv⟩ := Finset.mem_filter.mp h
    have bound : q*R ≤ N := calc
      q*R ≤ q*r := Nat.mul_le_mul_left q lo
      _ = r*q := Nat.mul_comm _ _
      _ ≤ N := by omega
    refine Finset.mem_image.mpr ⟨(r,q), Finset.mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,dv,hM.ne'⟩,Finset.mem_Icc.mpr
        ⟨hq.one_le,(Nat.le_div_iff_mul_le hR).mpr bound⟩⟩,by simpa using (show N-r*q=p by omega)⟩
  calc
    B.card ≤ _ := (Finset.card_le_card sub).trans Finset.card_image_le
    _ = _ := by simp [Q]
