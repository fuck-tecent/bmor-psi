import Mathlib
import Conjectures.FiveFlow.JaegerBalancedValuation
import Conjectures.FiveFlow.CanonicalFlowPartitionSwitching

private lemma oddnessSix_adjH_symm {V E : Type} (t h : E → V) (c : E → Fin 4) {x y : V}
    (hxy : ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
      ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) :
    ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
      ((t e = y ∧ h e = x) ∨ (h e = y ∧ t e = x)) := by
  rcases hxy with ⟨e, hce, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, hce, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, hce, Or.inl ⟨rfl, rfl⟩⟩

private lemma oddnessSix_reachH_symm {V E : Type} (t h : E → V) (c : E → Fin 4) {x y : V}
    (hxy : Relation.ReflTransGen
      (fun u v => ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
        ((t e = u ∧ h e = v) ∨ (h e = u ∧ t e = v))) x y) :
    Relation.ReflTransGen
      (fun u v => ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
        ((t e = u ∧ h e = v) ∨ (h e = u ∧ t e = v))) y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (oddnessSix_adjH_symm t h c hstep) ih

private lemma oddnessSix_four_profile_arith (q k : ℤ) (d c1 c2 : ℕ)
    (hq0 : (0 : ℤ) ≤ q) (hq3 : q ≤ 3) (hk0 : (0 : ℤ) ≤ k)
    (hd6 : 6 ≤ d) (hc12 : c1 + c2 ≤ d)
    (hviol : (3 : ℤ) * (d : ℤ) < (5 : ℤ) * k)
    (hpar_d : (d : ℤ) % 2 = k % 2)
    (hk_c1 : k ≤ (c1 : ℤ)) (hpar_c1 : (c1 : ℤ) % 2 = k % 2)
    (hk_c2q : k ≤ (c2 : ℤ) + q) (hpar_c2q : ((c2 : ℤ) + q) % 2 = k % 2) :
    (q = (2 : ℤ) ∧ d = 6 ∧ c1 = 4 ∧ c2 = 2) ∨
    (q = (3 : ℤ) ∧ d = 6 ∧ c1 = 4 ∧ c2 = 1) ∨
    (q = (3 : ℤ) ∧ d = 7 ∧ c1 = 5 ∧ c2 = 2) ∨
    (q = (3 : ℤ) ∧ d = 11 ∧ c1 = 7 ∧ c2 = 4) := by
  omega

theorem Conjectures.FiveFlow.OddnessSixFourProfileScreen : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (t h : E → V) (c : E → Fin 4) (Z : Finset V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun S =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 g
    let CycConn : ℕ → Prop := fun k => ∀ S : Finset V, HasCycle S →
      HasCycle ((Finset.univ : Finset V) \ S) → k ≤ (Cut S).card
    let DegC : Fin 4 → V → ℕ := fun col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : V → V → Prop := fun x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : Prop :=
      (∀ v : V, DegC (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC (2 : Fin 4) v = 1 ∧ DegC (0 : Fin 4) v + DegC (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC (2 : Fin 4) z = 0 ∧ DegC (0 : Fin 4) z = 1 ∧ DegC (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen AdjF2 z₁ z₂ → z₁ = z₂)
    let FlowPart : Finset V → Prop := fun A =>
      ∀ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) → ¬ (t e ∈ A ↔ h e ∈ A)
    (∀ v : V, Deg v = 3) → CycConn 6 → CanonColor → Z.card ≤ 6 →
    (∀ A : Finset V, FlowPart A → ∀ S : Finset V,
      (3 : ℤ) * ((Cut S).card : ℤ) < (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| →
      let q : ℤ := |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)|
      let d : ℕ := (Cut S).card
      let c1 : ℕ := ((Cut S).filter (fun e : E => c e = (1 : Fin 4))).card
      let c2 : ℕ := ((Cut S).filter (fun e : E => c e = (2 : Fin 4))).card
      (q = (2 : ℤ) ∧ d = 6 ∧ c1 = 4 ∧ c2 = 2) ∨
      (q = (3 : ℤ) ∧ d = 6 ∧ c1 = 4 ∧ c2 = 1) ∨
      (q = (3 : ℤ) ∧ d = 7 ∧ c1 = 5 ∧ c2 = 2) ∨
      (q = (3 : ℤ) ∧ d = 11 ∧ c1 = 7 ∧ c2 = 4)) ∧
    (CycConn 12 → Full)) := by
  classical
  intro V E _ _ _ _ t h c Z K BI Full Cut Deg Circ2 HasCycle CycConn DegC AdjF2 CanonColor FlowPart
    hDeg hCyc6 hCanon hZ
  have hCFP := Conjectures.FiveFlow.CanonicalFlowPartitionSwitching V E t h c Z hDeg hCanon
  rcases hCFP with ⟨hExA, hAllA⟩
  have hScreen :
      ∀ A : Finset V, FlowPart A → ∀ S : Finset V,
        (3 : ℤ) * ((Cut S).card : ℤ) < (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| →
        let q : ℤ := |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)|
        let d : ℕ := (Cut S).card
        let c1 : ℕ := ((Cut S).filter (fun e : E => c e = (1 : Fin 4))).card
        let c2 : ℕ := ((Cut S).filter (fun e : E => c e = (2 : Fin 4))).card
        (q = (2 : ℤ) ∧ d = 6 ∧ c1 = 4 ∧ c2 = 2) ∨
        (q = (3 : ℤ) ∧ d = 6 ∧ c1 = 4 ∧ c2 = 1) ∨
        (q = (3 : ℤ) ∧ d = 7 ∧ c1 = 5 ∧ c2 = 2) ∨
        (q = (3 : ℤ) ∧ d = 11 ∧ c1 = 7 ∧ c2 = 4) := by
    intro A hA S hViol
    rcases hAllA A hA with ⟨_, hPair, _, hCutInfo⟩
    have hZ_eq : (Z ∩ A).card = (Z \ A).card := by
      let f : V → V := fun v =>
        if hv : v ∈ Z then Classical.choose (hPair v hv) else v
      have hle1 : (Z ∩ A).card ≤ (Z \ A).card := by
        apply Finset.card_le_card_of_injOn f
        · intro z hz
          have hz' : z ∈ Z ∩ A := hz
          have hzZ : z ∈ Z := (Finset.mem_inter.mp hz').1
          have hzA : z ∈ A := (Finset.mem_inter.mp hz').2
          have hspec := Classical.choose_spec (hPair z hzZ)
          change f z ∈ Z \ A
          rw [Finset.mem_sdiff]
          have hfz : f z = Classical.choose (hPair z hzZ) := by
            simp only [f, dite_eq_left_of_eq_true (eq_true hzZ)]
          rw [hfz]
          exact ⟨hspec.1, fun hmem => hspec.2.2.2.1 (iff_of_true hzA hmem)⟩
        · intro z₁ hz₁ z₂ hz₂ hfeq
          have hz₁' : z₁ ∈ Z ∩ A := hz₁
          have hz₂' : z₂ ∈ Z ∩ A := hz₂
          have hz₁Z : z₁ ∈ Z := (Finset.mem_inter.mp hz₁').1
          have hz₁A : z₁ ∈ A := (Finset.mem_inter.mp hz₁').2
          have hz₂Z : z₂ ∈ Z := (Finset.mem_inter.mp hz₂').1
          have hz₂A : z₂ ∈ A := (Finset.mem_inter.mp hz₂').2
          have hs₁ := Classical.choose_spec (hPair z₁ hz₁Z)
          have hs₂ := Classical.choose_spec (hPair z₂ hz₂Z)
          have hf1 : f z₁ = Classical.choose (hPair z₁ hz₁Z) := by
            simp only [f, dite_eq_left_of_eq_true (eq_true hz₁Z)]
          have hf2 : f z₂ = Classical.choose (hPair z₂ hz₂Z) := by
            simp only [f, dite_eq_left_of_eq_true (eq_true hz₂Z)]
          rw [hf1, hf2] at hfeq
          have hreach12 : Relation.ReflTransGen
              (fun x y => ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
                ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) z₁ z₂ := by
            apply Relation.ReflTransGen.trans hs₁.2.2.1
            rw [hfeq]
            exact oddnessSix_reachH_symm t h c hs₂.2.2.1
          rcases hs₁.2.2.2.2 z₂ hz₂Z hreach12 with rfl | hEq
          · rfl
          · exfalso
            have hnotA : Classical.choose (hPair z₁ hz₁Z) ∉ A :=
              fun hmem => hs₁.2.2.2.1 (iff_of_true hz₁A hmem)
            exact hnotA (hEq ▸ hz₂A)
      have hle2 : (Z \ A).card ≤ (Z ∩ A).card := by
        apply Finset.card_le_card_of_injOn f
        · intro z hz
          have hz' : z ∈ Z \ A := hz
          have hzZ : z ∈ Z := (Finset.mem_sdiff.mp hz').1
          have hzA : z ∉ A := (Finset.mem_sdiff.mp hz').2
          have hspec := Classical.choose_spec (hPair z hzZ)
          change f z ∈ Z ∩ A
          rw [Finset.mem_inter]
          have hfz : f z = Classical.choose (hPair z hzZ) := by
            simp only [f, dite_eq_left_of_eq_true (eq_true hzZ)]
          rw [hfz]
          refine ⟨hspec.1, ?_⟩
          by_contra hnotA
          exact hspec.2.2.2.1 (iff_of_false hzA hnotA)
        · intro z₁ hz₁ z₂ hz₂ hfeq
          have hz₁' : z₁ ∈ Z \ A := hz₁
          have hz₂' : z₂ ∈ Z \ A := hz₂
          have hz₁Z : z₁ ∈ Z := (Finset.mem_sdiff.mp hz₁').1
          have hz₁A : z₁ ∉ A := (Finset.mem_sdiff.mp hz₁').2
          have hz₂Z : z₂ ∈ Z := (Finset.mem_sdiff.mp hz₂').1
          have hz₂A : z₂ ∉ A := (Finset.mem_sdiff.mp hz₂').2
          have hs₁ := Classical.choose_spec (hPair z₁ hz₁Z)
          have hs₂ := Classical.choose_spec (hPair z₂ hz₂Z)
          have hf1 : f z₁ = Classical.choose (hPair z₁ hz₁Z) := by
            simp only [f, dite_eq_left_of_eq_true (eq_true hz₁Z)]
          have hf2 : f z₂ = Classical.choose (hPair z₂ hz₂Z) := by
            simp only [f, dite_eq_left_of_eq_true (eq_true hz₂Z)]
          rw [hf1, hf2] at hfeq
          have hreach12 : Relation.ReflTransGen
              (fun x y => ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
                ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) z₁ z₂ := by
            apply Relation.ReflTransGen.trans hs₁.2.2.1
            rw [hfeq]
            exact oddnessSix_reachH_symm t h c hs₂.2.2.1
          rcases hs₁.2.2.2.2 z₂ hz₂Z hreach12 with rfl | hEq
          · rfl
          · exfalso
            have hinA : Classical.choose (hPair z₁ hz₁Z) ∈ A := by
              by_contra hnotA
              exact hs₁.2.2.2.1 (iff_of_false hz₁A hnotA)
            exact hz₂A (hEq ▸ hinA)
      omega
    have hZ_sum : (Z ∩ A).card + (Z \ A).card = Z.card := Finset.card_inter_add_card_sdiff Z A
    have hSZA_le : ((S ∩ Z) ∩ A).card ≤ 3 := by
      have hsub : (S ∩ Z) ∩ A ⊆ Z ∩ A := by
        intro v hv
        simp only [Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.2, hv.2⟩
      have hcard := Finset.card_le_card hsub
      omega
    have hSZB_le : ((S ∩ Z) \ A).card ≤ 3 := by
      have hsub : (S ∩ Z) \ A ⊆ Z \ A := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.2, hv.2⟩
      have hcard := Finset.card_le_card hsub
      omega
    rcases hCutInfo S with ⟨hpar_d, hk_c1, hpar_c1, hk_c2q, hpar_c2q, hcyc_imp⟩
    have hcyc := hcyc_imp hViol
    have hd_ge6 : 6 ≤ (Cut S).card := hCyc6 S hcyc.1 hcyc.2
    have hc12_le : ((Cut S).filter (fun e : E => c e = (1 : Fin 4))).card +
        ((Cut S).filter (fun e : E => c e = (2 : Fin 4))).card ≤ (Cut S).card := by
      have hdisj : Disjoint
          ((Cut S).filter (fun e : E => c e = (1 : Fin 4)))
          ((Cut S).filter (fun e : E => c e = (2 : Fin 4))) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 := (Finset.mem_filter.mp he1).2
        have h2 := (Finset.mem_filter.mp he2).2
        rw [h1] at h2
        exact absurd h2 (by decide)
      have hsub : ((Cut S).filter (fun e : E => c e = (1 : Fin 4))) ∪
          ((Cut S).filter (fun e : E => c e = (2 : Fin 4))) ⊆ Cut S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hq_le3 : |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)| ≤ 3 := by
      rw [abs_le]
      omega
    exact oddnessSix_four_profile_arith
      |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)|
      |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)|
      (Cut S).card
      ((Cut S).filter (fun e : E => c e = (1 : Fin 4))).card
      ((Cut S).filter (fun e : E => c e = (2 : Fin 4))).card
      (abs_nonneg _) hq_le3 (abs_nonneg _)
      hd_ge6 hc12_le hViol hpar_d hk_c1 hpar_c1 hk_c2q hpar_c2q
  refine ⟨hScreen, ?_⟩
  intro hCyc12
  rcases hExA with ⟨A, hA⟩
  have hJ := Conjectures.FiveFlow.JaegerBalancedValuation V E t h hDeg
  apply hJ.mpr
  refine ⟨A, ?_⟩
  intro X
  by_contra hnotle
  have hlt : (3 : ℤ) * ((Cut X).card : ℤ) <
      (5 : ℤ) * |((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)| := lt_of_not_ge hnotle
  have hprof := hScreen A hA X hlt
  rcases hAllA A hA with ⟨_, _, _, hCutInfo⟩
  have hcyc := (hCutInfo X).2.2.2.2.2 hlt
  have hd_ge12 : 12 ≤ (Cut X).card := hCyc12 X hcyc.1 hcyc.2
  rcases hprof with ⟨_, hd, _, _⟩ | ⟨_, hd, _, _⟩ | ⟨_, hd, _, _⟩ | ⟨_, hd, _, _⟩ <;> omega
