import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS10 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (A : Finset (ZMod n)) (t : ZMod n), 0 ∈ A → (∀ x ∈ A, ∀ y ∈ A, x+y ∈ A) → (∀ x ∈ A, -x ∈ A) → ((Fintype.piFinset (fun _ : Fin 4 => A.image (fun x => x+t))).filter (fun f : Fin 4 → ZMod n => f 0+f 1=f 2+f 3)).card = A.card^3) := by
  classical
  intro n _ A t _ hadd hneg
  trans (A ×ˢ (A ×ˢ A)).card
  · symm
    let φ : (ZMod n × (ZMod n × ZMod n)) → (Fin 4 → ZMod n) := fun q j =>
      match j.1 with
      | 0 => q.1 + t
      | 1 => q.2.1 + t
      | 2 => q.2.2 + t
      | _ => (q.1 + q.2.1 + (-q.2.2)) + t
    refine Finset.card_bij (fun q _ => φ q) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨ha0, hq2⟩
      rcases Finset.mem_product.mp hq2 with ⟨ha1, ha2⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr ?_
        intro j
        rcases j with ⟨j, hj⟩
        match j with
        | 0 => exact Finset.mem_image.mpr ⟨q.1, ha0, rfl⟩
        | 1 => exact Finset.mem_image.mpr ⟨q.2.1, ha1, rfl⟩
        | 2 => exact Finset.mem_image.mpr ⟨q.2.2, ha2, rfl⟩
        | 3 => exact Finset.mem_image.mpr ⟨q.1 + q.2.1 + (-q.2.2), hadd _ (hadd _ ha0 _ ha1) _ (hneg _ ha2), rfl⟩
        | _ + 4 => omega
      · change (q.1 + t) + (q.2.1 + t) = (q.2.2 + t) + ((q.1 + q.2.1 + (-q.2.2)) + t)
        ring
    · intro q₁ _ q₂ _ hEq
      rcases q₁ with ⟨a0, a1, a2⟩
      rcases q₂ with ⟨b0, b1, b2⟩
      have h0 : a0 + t = b0 + t := congrFun hEq 0
      have h1 : a1 + t = b1 + t := congrFun hEq 1
      have h2 : a2 + t = b2 + t := congrFun hEq 2
      have ha0 : a0 = b0 := by
        calc
          a0 = a0 + t - t := by ring
          _ = b0 + t - t := by rw [h0]
          _ = b0 := by ring
      have ha1 : a1 = b1 := by
        calc
          a1 = a1 + t - t := by ring
          _ = b1 + t - t := by rw [h1]
          _ = b1 := by ring
      have ha2 : a2 = b2 := by
        calc
          a2 = a2 + t - t := by ring
          _ = b2 + t - t := by rw [h2]
          _ = b2 := by ring
      subst ha0
      subst ha1
      subst ha2
      rfl
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf_pi, hf_eq⟩
      have hpi := Fintype.mem_piFinset.mp hf_pi
      rcases Finset.mem_image.mp (hpi 0) with ⟨a0, ha0, hf0⟩
      rcases Finset.mem_image.mp (hpi 1) with ⟨a1, ha1, hf1⟩
      rcases Finset.mem_image.mp (hpi 2) with ⟨a2, ha2, hf2⟩
      refine ⟨(a0, (a1, a2)), Finset.mem_product.mpr ⟨ha0, Finset.mem_product.mpr ⟨ha1, ha2⟩⟩, ?_⟩
      funext j
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => exact hf0
      | 1 => exact hf1
      | 2 => exact hf2
      | 3 =>
        change (a0 + a1 + (-a2)) + t = f 3
        calc
          (a0 + a1 + (-a2)) + t = (a0 + t) + (a1 + t) - (a2 + t) := by ring
          _ = f 0 + f 1 - f 2 := by rw [hf0, hf1, hf2]
          _ = f 2 + f 3 - f 2 := by rw [hf_eq]
          _ = f 3 := by ring
      | _ + 4 => omega
  · rw [Finset.card_product, Finset.card_product]
    ring
