import Mathlib

set_option maxHeartbeats 10000000 in
theorem Conjectures.Erdos.Ms19MinimumFrame : (by
  classical
  exact
  ∀ d : ℕ, 2 ≤ d →
  ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  ∃ G : C, good G ∧ H = 1 + ht G ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))) := by
  classical
  intro d _ K _ _ C lift proj eval good act _h ht F hF f H
  let ok (A : C) := ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act A (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))
  let S := {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧ ok G}
  have hFmem : ht F ∈ S := by
    have hinv (x : Option K) : proj (lift x) = x := by
      cases x <;> simp [proj,lift]
    refine ⟨F,hF,rfl,1,by simp,fun x => ?_⟩
    rw [Matrix.one_mulVec,Matrix.one_mulVec,hinv,hinv]
  let T := {x : K | Height.logHeight₁ x ≤ Height.logHeight F}
  have hT : T.Finite := NumberField.finite_setOfPred_logHeight₁_le K _
  have _ : Finite T := hT.to_subtype
  let u (z : Fin 2 × Fin (d+1) → T) : ℝ := ht (fun i => (z i).val)
  have hfin : (S ∩ Set.Iic (ht F)).Finite := by
    refine (Set.finite_range u).subset ?_
    rintro t ⟨⟨G,hG,rfl,_⟩,hcap⟩
    have hz : ∃ i, G i ≠ 0 := by
      by_contra! he
      obtain ⟨i,hi⟩ := hG 1 0 (Or.inl one_ne_zero)
      simp [he] at hi
    obtain ⟨i,hi⟩ := hz
    have hn : 0 < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
    have hl : Height.logHeight G ≤ Height.logHeight F :=
      (div_le_div_iff_of_pos_right hn).mp (Set.mem_Iic.mp hcap)
    have hr (j : Fin 2 × Fin (d+1)) : G j / G i ∈ T := by
      change Height.logHeight₁ (G j / G i) ≤ _
      rw [Height.logHeight₁_div_eq_logHeight]
      have hh : ![G j,G i] = G ∘ ![j,i] := by
        funext k
        fin_cases k <;> rfl
      rw [hh]
      exact (Height.logHeight_comp_le _ _).trans hl
    refine ⟨fun j => ⟨G j / G i,hr j⟩,?_⟩
    have hs : (fun j => G j / G i) = (G i)⁻¹ • G := by
      funext j
      exact (div_eq_inv_mul _ _)
    change Height.logHeight (fun j => G j / G i) / _ = Height.logHeight G / _
    rw [hs, Height.logHeight_smul_eq_logHeight G (inv_ne_zero hi)]
  have hne : (S ∩ Set.Iic (ht F)).Nonempty := ⟨ht F,hFmem,Set.mem_Iic.mpr le_rfl⟩
  obtain ⟨t,htm,hmin⟩ := Set.exists_min_image (S ∩ Set.Iic (ht F)) id hfin hne
  have hleast : IsLeast S t := by
    refine ⟨htm.1,fun x hx => ?_⟩
    rcases le_total x (ht F) with h|h
    · exact hmin x ⟨hx,Set.mem_Iic.mpr h⟩
    · exact le_trans (Set.mem_Iic.mp htm.2) h
  obtain ⟨G,hG,hval,hM⟩ := htm.1
  refine ⟨G,hG,?_,hM⟩
  change 1 + sInf S = 1 + ht G
  rw [hval,hleast.csInf_eq]
