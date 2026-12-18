import Conjectures.Erdos.P82.Part025

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Proof82FinSub {n : ℕ} {x y : Fin n} :
    ((x - y : Fin n) : ℤ) = (((n - (y : ℕ) : ℕ) : ℤ) + (x : ℤ)) % (n : ℤ) := rfl

section SourceMartonPureTheorem
section MartonFile39
open Filter Function MeasureTheory Measure ProbabilityTheory
variable {G : Type} [hG : MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Countable G]
section multiDistance_chainRule
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cor_multiDist_chainRule [Fintype G] {m : ℕ} {Ω : Type} (hΩ : MeasureSpace Ω)
    (X : Fin (m + 1) × Fin (m + 1) → Ω → G) (hmes : ∀ i, Measurable (X i)) (h_indep : iIndepFun X)
    [IsProbabilityMeasure (ℙ : Measure Ω)]:
    (ProbabilityTheory.condMutualInfo (fun ω ↦ (fun j ↦ ∑ i, X ⟨i, j⟩ ω)) (fun ω ↦ (fun i ↦ ∑ j, X ⟨i, j⟩ ω)) (∑ p, X p) (MeasureTheory.volume))
      ≤ ∑ j : Fin m, ((multiDist (fun _ ↦ hΩ) (fun i ↦ X ⟨i, j.castSucc⟩)) - (condMultiDist (fun _ ↦ hΩ) (fun i ↦ X ⟨i, j.castSucc⟩) (fun i ↦ ∑ k ∈ Finset.Ici j.castSucc, X ⟨i, k⟩))) +
          (multiDist (fun _ ↦ hΩ) (fun i ↦ X ⟨i, ⊤⟩))
         - (multiDist (fun _ ↦ hΩ) (fun i ↦ ∑ j, X ⟨i, j⟩)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst8 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst9 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  let G' : Fin (m + 2) → Type := fun i ↦ (Fin i → G)
  let φ₀ (i : Fin (m + 1)) (x : G' i.succ) (j: Fin i) : G := if j.val+1 = i then
          x ⟨i.val-1, by simp⟩ + x ⟨i.val, by simp⟩
        else
          x ⟨j, by have := j.isLt; simp only [Fin.val_succ] at this ⊢; omega⟩
  let φ (i : Fin (m + 1)) : G' i.succ →+ G' i.castSucc := {
      toFun x j := φ₀ i x j
      map_add' x y :=  by ext ⟨j, hj⟩; by_cases hj' : j + 1 = i <;> simp [hj', φ₀, G']; abel
      map_zero' := by ext; simp [G', φ₀]
    }
  let π₀ (d : Fin (m + 2)) (x : (Fin (m + 1) → G)) (i: Fin d) : G := if i.val+1 = d then
          (∑ j ∈ Finset.Ici ⟨d.val-1, by omega⟩, x j)
        else
          x ⟨i, by omega⟩
  let π (d : Fin (m + 2)) : (Fin (m + 1) → G) →+ G' d := {
      toFun x i := π₀ d x i
      map_add' x y := by
        ext i; by_cases hi : i.val + 1 = d <;> simp [hi, π₀, G']; simp [←Finset.sum_add_distrib]
      map_zero' := by ext; simp [G', π₀]
    }
  have hπ0: π 0 = 0 := by ext _ _ z; exact Fin.elim0 z
  have hcomp (i:Fin (m + 1)) : π i.castSucc = φ i ∘ π i.succ := by
    obtain ⟨i, hi⟩ := i; ext x ⟨j, hj⟩
    by_cases h: j + 1 = i <;> simp only [Fin.castSucc_mk, Fin.val_top, Nat.add_one_sub_one,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ↓reduceIte, Fin.succ_mk, Fin.val_succ,
      Fin.val_castSucc, Nat.add_right_cancel_iff, add_tsub_cancel_right, comp_apply,
      right_eq_ite_iff, π, π₀, φ, φ₀]
    · simp only [show ¬i - 1 = i by omega, ↓reduceIte]
      convert! (Finset.add_sum_erase _ x _).symm using 3
      · ext ⟨k, hk⟩; simp at h ⊢; omega
      simp
    intro h'
    convert! (Finset.sum_singleton x ⟨i,hi⟩).symm using 2
    · simp [h']
    ext ⟨k, hk⟩; simp at hj ⊢; omega
  let X' : Fin (m + 1) → Ω → (Fin (m + 1) → G) := fun i ω j ↦ X (i, j) ω
  have h_indep': iIndepFun X' := by
    let S : Fin (m + 1) → Finset (Fin (m + 1) × Fin (m + 1)) := fun i ↦ {p | p.1 = i}
    let φ : (j:Fin (m + 1)) → ((i: S j) → G) → (Fin (m + 1) → G) := fun j x k ↦ x ⟨(j, k), by simp [S]⟩
    apply h_indep.finsets_comp S _ hmes φ (by fun_prop)
    rw [Finset.pairwiseDisjoint_iff]
    rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
    simp [S] at hij
    omega
  have h1 : (multiDist (fun _ ↦ hΩ) X') ≥
      ∑ d : Fin (m + 1), (condMultiDist (fun _ ↦ hΩ) (fun i ↦ π d.succ ∘ X' i) (fun i ↦ π d.castSucc ∘ X' i))
      + (ProbabilityTheory.condMutualInfo (∑ i, X' i) (fun ω i ↦ π 1 (X' i ω)) (π 1 ∘ ∑ i, X' i) (MeasureTheory.volume)) :=
    iter_multiDist_chainRule' (G := G') (X := X') (π := π) (φ := φ)
      (Nat.succ_pos m) hπ0 hcomp (by fun_prop) h_indep'
  have hπ1 (x : Fin (m + 1) → G) (j : Fin (1 : Fin (m+2)).val) :
      π 1 x j = ∑ i, x i := by
    have hj : j.val = 0 := by
      have ht : j.val < 1 := by simpa using j.isLt
      omega
    have hi : Finset.Ici (0 : Fin (m+1)) = Finset.univ := by ext; simp
    simp only [π, π₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, Fin.coe_ofNat_eq_mod,
      zero_add, Nat.one_mod, ↓reduceIte, tsub_self, Fin.zero_eta, hi]
  have h2 :
      (multiDist (fun _ ↦ hΩ) X') = (multiDist (fun x ↦ hΩ) (fun i ↦ X (i, ⊤)))
        + ∑ j : Fin m, (multiDist (fun _ ↦ hΩ) (fun i ↦ X ⟨i, j.castSucc⟩)) := calc
    _ = ∑ j, (ProbabilityTheory.entropy (∑ i, X ⟨i, j⟩) (MeasureTheory.volume)) - (∑ i, ∑ j, (ProbabilityTheory.entropy (X ⟨i, j⟩) (MeasureTheory.volume))) / ↑(m + 1) := by
      rw [multiDist_indep _ (by fun_prop) h_indep']
      congr
      · convert iIndepFun.entropy_eq_add _ _ with i _ ω <;> try infer_instance
        · simp [X']
        · fun_prop
        simp only [Fin.val_top, Nat.add_one_sub_one, Finset.sum_apply, X']
        let S : Fin (m + 1) → Finset (Fin (m + 1) × Fin (m + 1)) := fun i ↦ {p | p.2 = i}
        let φ : (i:Fin (m + 1)) → ((_: S i) → G) → G := fun i x ↦ ∑ j, x ⟨(j,i), by simp [S]⟩
        apply h_indep.finsets_comp S _ hmes φ (by fun_prop)
        rw [Finset.pairwiseDisjoint_iff]
        rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
        simp [S] at hij
        omega
      ext i
      convert iIndepFun.entropy_eq_add _ _ <;> try infer_instance
      · fun_prop
      let S : Fin (m + 1) → Finset (Fin (m + 1) × Fin (m + 1)) := fun j ↦ {(i,j)}
      let φ : (j:Fin (m + 1)) → ((_: S j) → G) → G := fun j x ↦ x ⟨(i,j), by simp [S]⟩
      apply h_indep.finsets_comp S _ hmes φ (by fun_prop)
      rw [Finset.pairwiseDisjoint_iff]
      rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
      simp [S] at hij
      omega
    _ = ∑ j, ((ProbabilityTheory.entropy (∑ i, X ⟨i, j⟩) (MeasureTheory.volume)) - (∑ i, (ProbabilityTheory.entropy (X ⟨i, j⟩) (MeasureTheory.volume))) / ↑(m + 1)) := by
      rw [Finset.sum_sub_distrib, ←Finset.sum_div, Finset.sum_comm]
    _ = ∑ j, (multiDist (fun _ ↦ hΩ) (fun i ↦ X ⟨i, j⟩)) := by
      apply Finset.sum_congr rfl; intro j _
      symm; apply multiDist_indep <;> try fun_prop
      let S : Fin (m + 1) → Finset (Fin (m + 1) × Fin (m + 1)) := fun i ↦ {(i,j)}
      let φ : (i:Fin (m + 1)) → ((_: S i) → G) → G := fun i x ↦ x ⟨(i,j), by simp [S]⟩
      apply h_indep.finsets_comp S _ hmes φ (by fun_prop)
      rw [Finset.pairwiseDisjoint_iff]
      rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
      simp [S] at hij
      omega
    _ = (multiDist (fun x ↦ hΩ) (fun i ↦ X (i, ⊤))) +
        ∑ j ∈ .Iio (.last _), (multiDist (fun _ ↦ hΩ) (fun i ↦ X ⟨i, j⟩)) := by
      convert (Finset.add_sum_erase _ _ _).symm using 3
      · ext ⟨j, hj⟩; simp [Fin.last, Top.top]; omega
      · infer_instance
      simp
    _ = _ := by simp
  have h3 : ∑ j : Fin (m + 1), (condMultiDist (fun x ↦ hΩ) (fun i ↦ ⇑(π j.succ) ∘ X' i) (fun i ↦ ⇑(π j.castSucc) ∘ X' i)) = (multiDist (fun x ↦ hΩ) (fun i ↦ ∑ j, X ⟨i, j⟩)) +
      ∑ j : Fin m, (condMultiDist (fun x ↦ hΩ) (fun i ↦ X ⟨i, j.castSucc⟩) (fun i ↦
        ∑ k ∈ Finset.Ici j.castSucc, X ⟨i, k⟩)) := calc
    _ = (multiDist (fun x ↦ hΩ) (fun i ↦ ∑ j, X ⟨i, j⟩)) +
      ∑ j ∈ (Finset.univ.erase 0 : Finset (Fin (m + 1))),
        (condMultiDist (fun x ↦ hΩ) (fun i ↦ ⇑(π j.succ) ∘ X' i) (fun i ↦ ⇑(π j.castSucc) ∘ X' i)) := by
      convert (Finset.add_sum_erase _ _ _).symm using 2
      · trans (multiDist (fun x ↦ hΩ) (fun i ↦ ⇑(π (0:Fin (m + 1)).succ) ∘ X' i))
        · let ι' : G →+ G' (.succ 0) := {
             toFun x _ := x
             map_zero' := rfl
             map_add' x y := rfl
            }
          have : Function.Injective ι' := by
            intro x y hxy
            simp only [Fin.succ_zero_eq_one, Fin.coe_ofNat_eq_mod, AddMonoidHom.coe_mk,
              ZeroHom.coe_mk, ι'] at hxy
            exact congr($hxy ⟨0, by simp⟩)
          have he : (fun i ↦ ⇑(π (0:Fin (m + 1)).succ) ∘ X' i) =
              (fun i ω ↦ ι' ((∑ j, X (i,j)) ω)) := by
            funext i ω j
            exact (hπ1 (X' i ω) j).trans (by rw [Finset.sum_apply] <;> rfl)
          rw [he]
          exact (multiDist_of_hom this hΩ (X := fun i ↦ ∑ j, X (i,j)) (by fun_prop)).symm
        simp only [Fin.castSucc_zero, hπ0]
        exact (condMultiDist_of_const (fun _ : Fin (m + 1) ↦ (0 : G' 0))
          (hΩ := fun _ ↦ hΩ) (Ω := fun _ ↦ Ω)
          (fun i ↦ ⇑(π (0:Fin (m + 1)).succ) ∘ X' i)).symm
      simp
    _ = (multiDist (fun x ↦ hΩ) (fun i ↦ ∑ j, X ⟨i, j⟩)) + ∑ j : Fin m,
        (condMultiDist (fun x ↦ hΩ) (fun i ↦ π j.succ.succ ∘ X' i) (fun i ↦ π j.succ.castSucc ∘ X' i)) := by
      congr 1
      convert! Finset.sum_map _ (Fin.succEmb _) _
      ext ⟨j, hj⟩; simp
    _ = _ := by
      congr; ext j
      calc
        _ = (condMultiDist (fun x ↦ hΩ) (fun i ↦ X (i, j.castSucc)) (fun i ↦ π j.succ.castSucc ∘ X' i)) := by
          let ι' : G →+ G' j.succ.succ := {
            toFun x k := if k.val = j+1 then (-x) else if k.val = j then x else 0
            map_zero' := by
              ext k; by_cases h : k.val = j + 1 <;> by_cases h' : k.val = j <;> simp [h, h', G']
            map_add' x y := by
              ext k
              by_cases h : k.val = j + 1 <;> by_cases h' : k.val = j <;> simp [h, h', G'] <;> abel
          }
          have : Function.Injective ⇑ι' := by
            intro x y hxy; replace hxy := congrFun hxy ⟨j.val, by simp⟩
            simpa [ι'] using hxy
          let a (i : Fin (m + 1)) (x : G' j.succ.castSucc) : G' j.succ.succ := fun k ↦
            if h:k.val = j+1 then x (Fin.last _) else if h':k.val = j then 0 else
              x ⟨k, by obtain ⟨k, hk⟩ := k; simp at hk h h' ⊢; omega⟩
          convert condMultiDist_of_hom this hΩ _ _ a with i ω
          · ext k
            by_cases h:k.val = j+1 <;> by_cases h':k.val = j <;>
              simp only [Fin.val_top, Nat.add_one_sub_one, Fin.val_succ, Nat.add_right_cancel_iff,
                /- term -/ add_tsub_cancel_right, AddMonoidHom.coe_mk, ZeroHom.coe_mk, comp_apply, h, h',
                ↓reduceIte, Fin.castSucc_succ, Fin.val_castSucc, Fin.val_last, Pi.add_apply,
                ↓reduceDIte, G', π, π₀, X', ι', a, Nat.left_eq_add, one_ne_zero, add_zero,
                Fin.val_top, zero_add]
            · omega
            · rw [eq_neg_add_iff_add_eq, add_comm]
              convert! Finset.sum_erase_add (a := j.castSucc) _ _ _ using 3
              · ext ⟨l, hl⟩; obtain ⟨j, hj⟩ := j; simp
              obtain ⟨j, hj⟩ := j; simp
            congr
          all_goals intros; fun_prop
        _ = _ := by
          let S : Fin (m + 1) → Finset (Fin (m + 1) × Fin (m + 1)) := fun i ↦ {p | p.1 = i}
          have h_disjoint : Set.PairwiseDisjoint .univ S := by
            rw [Finset.pairwiseDisjoint_iff]
            rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
            simp [S] at hij
            grind
          rw [condMultiDist_eq, condMultiDist_eq] <;> try intros; fun_prop
          · congr 1
            · let f (x : Fin (m + 1) → G' j.succ.castSucc) :
                  ((Fin (m + 1) → G) × (Fin (m + 1) → Fin j.val → G)) :=
                ⟨fun i ↦ x i ⟨j, by simp⟩, fun i ⟨k, hk⟩ ↦ x i ⟨k, by simp; omega⟩⟩
              have hf : Function.Injective f := by
                intro x y hxy
                simp only [Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc, Prod.mk.injEq,
                  f] at hxy
                ext i ⟨k, hk⟩
                simp only [Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc] at hk
                by_cases hk' : k = j
                · convert! congrFun hxy.1 i
                exact congrFun (congrFun hxy.2 i) ⟨k, by omega⟩
              rw [←condEntropy_of_injective' _ _ _ _ hf _] <;> try fun_prop
              convert! cond_entropy_indep
                (Z := fun ω i (k:Fin j) ↦
                  X (i, ⟨k, by obtain ⟨j,hj⟩ := j; obtain ⟨k, hk⟩ := k; simp at hk ⊢; omega⟩) ω)
                _ _ _ _ with ω i k ω i <;> try infer_instance
              all_goals try fun_prop
              · obtain ⟨k, hk⟩ := k
                simp [f, π, X', π₀, (show ¬ k = j by omega)]
              · simp [f, π, X', π₀]; congr
              set T : Finset (Fin (m + 1) × Fin (m + 1)) := { p | p.2.val ≥ j }
              set T' : Finset (Fin (m + 1) × Fin (m + 1)) := { p | p.2.val < j }
              have h_disjoint : Disjoint T T' := by
                rw [Finset.disjoint_iff_ne]
                intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂
                by_contra! h
                simp only [ge_iff_le, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
                  T, T'] at h₁ h₂ h
                rw [h.2] at h₁
                order
              let φ (x : T → G) : G × (Fin (m + 1) → G) :=
                ⟨∑ i, x ⟨(i, j.castSucc), by simp [T]⟩, fun i ↦ ∑ k : Finset.Ici j.castSucc,
                  x ⟨⟨i, k⟩, by obtain ⟨k,hk⟩ := k; simpa [T, Fin.le_def] using hk⟩⟩
              let φ' (x : T' → G) (i : Fin (m + 1)) (k : Fin j) : G :=
                x ⟨(i, k.castLE (by obtain ⟨j, hj⟩ := j; simp; omega)), by
                  obtain ⟨k, hk⟩ := k; simpa [T'] using hk⟩
              convert! h_indep.finsets_comp' h_disjoint hmes (show Measurable φ by fun_prop)
                (show Measurable φ' by fun_prop) using 1
              ext ω i <;>
              simp only [Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_top,
                Nat.add_one_sub_one, Nat.add_right_cancel_iff, add_tsub_cancel_right,
                AddMonoidHom.coe_mk, ZeroHom.coe_mk, comp_apply, ↓reduceIte, Finset.univ_eq_attach,
                f, π, π₀, X', φ]
              exact (Finset.sum_attach _ _).symm
            congr 2; ext i
            let f (x : G' j.succ.castSucc) : G × (Fin j → G) :=
              ⟨x ⟨j, by simp⟩, fun ⟨k, hk⟩ ↦ x ⟨k, by simp; omega⟩⟩
            have hf : Function.Injective f := by
              intro x y hxy
              simp only [Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc, Prod.mk.injEq, f] at hxy
              ext ⟨k, hk⟩
              simp only [Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc] at hk
              by_cases hk' : k = j
              · convert! hxy.1
              exact congrFun hxy.2 ⟨k, by omega⟩
            rw [←condEntropy_of_injective' _ _ _ _ hf _] <;> try fun_prop
            convert! cond_entropy_indep
              (Z := fun ω (k:Fin j) ↦
                X (i, ⟨k, by obtain ⟨j,hj⟩ := j; obtain ⟨k, hk⟩ := k; simp at hk ⊢; omega⟩) ω)
              _ _ _ _ with ω k ω <;> try infer_instance
            all_goals try fun_prop
            · obtain ⟨k, hk⟩ := k
              simp [f, π, X', π₀, (show ¬ k = j by omega)]
            · simp [f, π, X', π₀]; congr
            let T : Finset (Fin (m + 1) × Fin (m + 1)) := {p | p.1 = i ∧ p.2.val ≥ j}
            let T' : Finset (Fin (m + 1) × Fin (m + 1)) := {p | p.1 = i ∧ p.2.val < j}
            have h_disjoint' : Disjoint T T' := by
              rw [Finset.disjoint_iff_ne]
              intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂
              by_contra! h
              simp only [ge_iff_le, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, T,
                T'] at h₁ h₂ h
              rw [h.2] at h₁
              replace h₁ := h₁.2; replace h₂ := h₂.2; order
            let φ (x : T → G) : G × G :=
            (x ⟨(i, j.castSucc), by simp [T]⟩,
                ∑ k : Finset.Ici j.castSucc, x ⟨⟨i, k⟩, by
                  obtain ⟨k, hk⟩ := k; simpa [T, Fin.le_def] using hk⟩)
            let φ' (x : T' → G) (k : Fin j.val) : G :=
              x ⟨⟨i, k.castLE (by obtain ⟨j, hj⟩ := j; simp; omega)⟩, by
                obtain ⟨k, hk⟩ := k; simpa [T'] using hk⟩
            convert! h_indep.finsets_comp' h_disjoint' hmes (show Measurable φ by fun_prop)
              (show Measurable φ' by fun_prop) using 1
            ext ω <;>
              simp only [Fin.castSucc_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_top,
                Nat.add_one_sub_one, Nat.add_right_cancel_iff, add_tsub_cancel_right,
                AddMonoidHom.coe_mk, ZeroHom.coe_mk, comp_apply, ↓reduceIte, Finset.univ_eq_attach,
                f, π, π₀, X', φ]
            exact (Finset.sum_attach _ _).symm
          · let φ (i : Fin (m + 1)) (x : S i → G) : G × G :=
              ⟨x ⟨(i, j.castSucc), by simp [S]⟩, ∑ k ∈ .Ici j.castSucc, x ⟨(i, k), by simp [S]⟩⟩
            convert h_indep.finsets_comp S h_disjoint hmes φ (by fun_prop) with i ω; simp
          · let φ (i : Fin (m + 1)) (x : S i → G) : G × (G' j.succ.castSucc) :=
              ⟨x ⟨(i,j.castSucc), by simp [S]⟩, π j.succ.castSucc fun k ↦ x ⟨(i, k), by simp [S]⟩⟩
            exact h_indep.finsets_comp S h_disjoint hmes φ (by fun_prop)
  have h4 :
      (ProbabilityTheory.condMutualInfo (∑ i, X' i) (fun ω i ↦ (π 1) (X' i ω)) (⇑(π 1) ∘ ∑ i, X' i) (MeasureTheory.volume))
        = (ProbabilityTheory.condMutualInfo (fun ω j ↦ ∑ i, X ⟨i, j⟩ ω) (fun ω i ↦ ∑ j, X ⟨i, j⟩ ω) (∑ p, X p) (MeasureTheory.volume)) := by
    let f : (Fin (m + 1) → G) → (Fin (m + 1) → G) := id
    have hf : Function.Injective f := Function.injective_id
    let g : (Fin (m + 1) → G) → (Fin (m + 1) → G' 1) := fun x i j ↦ x i
    have hg : Function.Injective g := by
      intro x y hxy
      ext i
      simp only [Fin.coe_ofNat_eq_mod, g] at hxy
      exact congr($hxy i ⟨0, by simp⟩)
    let h : G → G' 1 := fun x j ↦ x
    have hh : Function.Injective h := by
      intro x y hxy; simp only [Fin.coe_ofNat_eq_mod, h] at hxy; exact congr($hxy ⟨0, by simp⟩)
    let C : Ω → Fin (m + 1) → G := fun ω j ↦ ∑ i, X (i,j) ω
    let R : Ω → Fin (m + 1) → G := fun ω i ↦ ∑ j, X (i,j) ω
    let T : Ω → G := ∑ p, X p
    have ec : (∑ i, X' i) = f ∘ C := by
      funext ω i
      rw [Finset.sum_apply, Finset.sum_apply] <;> rfl
    have er : (fun ω i ↦ π 1 (X' i ω)) = g ∘ R := by
      funext ω i j
      exact hπ1 (X' i ω) j
    have et : ⇑(π 1) ∘ ∑ i, X' i = h ∘ T := by
      funext ω j
      change π 1 ((∑ i, X' i) ω) j = (∑ p, X p) ω
      rw [hπ1, Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type_right]
      simp only [Finset.sum_apply, X']
    rw [er, et, ec]
    exact condMutualInfo_of_inj' (X := C) (Y := R) (Z := T)
      (by fun_prop) (by fun_prop) (by fun_prop) _ hf hg hh
  rw [Finset.sum_sub_distrib]
  linarith
end multiDistance_chainRule
end MartonFile39
section MartonFile40
open MeasureTheory ProbabilityTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
class MeasurableFinGroup (G : Type)
extends AddCommGroup G, Fintype G,
          MeasurableSpace G, MeasurableSingletonClass G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure multiRefPackage (G Ω₀ : Type) [MeasurableFinGroup G] [MeasureSpace Ω₀] where
  m : ℕ
  hm : m ≥ 2
  htorsion : ∀ x : G, m • x = 0
  hprob : IsProbabilityMeasure (ℙ : Measure Ω₀)
  X₀ : Ω₀ → G
  hmeas : Measurable X₀
  η : ℝ
  hη : 0 < η
  hη' : η ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def multiTau {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀) (Ω : Fin p.m → Type) (hΩ : ∀ i, MeasureSpace (Ω i))
    (X : ∀ i, Ω i → G) : ℝ :=
  (multiDist hΩ X) + p.η * ∑ i, (rdist (X i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiTau_of_ident {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀)
    {Ω₁ Ω₂ : Fin p.m → Type} (hΩ₁ : ∀ i, MeasureSpace (Ω₁ i)) (hΩ₂ : ∀ i, MeasureSpace (Ω₂ i))
    {X₁ : ∀ i, Ω₁ i → G} {X₂ : ∀ i, Ω₂ i → G} (h_ident : ∀ i, IdentDistrib (X₁ i) (X₂ i)) :
    multiTau p Ω₁ hΩ₁ X₁ = multiTau p Ω₂ hΩ₂ X₂ := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  unfold multiTau
  refine congrArg₂ (fun a b : ℝ => a + p.η * b) ?_ ?_
  · exact multiDist_copy _ _ _ _ h_ident
  apply Finset.sum_congr rfl
  intro i _
  have := p.hmeas
  exact IdentDistrib.rdist_congr_left (by fun_prop) (h_ident i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def multiTauMinimizes {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀) (Ω : Fin p.m → Type) (hΩ : ∀ i, MeasureSpace (Ω i))
    (X : ∀ i, Ω i → G) : Prop :=
  ∀ (Ω' : Fin p.m → Type) (hΩ' : ∀ i, MeasureSpace (Ω' i))
    (_hP : ∀ i, IsProbabilityMeasure (volume : Measure (Ω' i)))(X' : ∀ i, Ω' i → G)
    (_hX' : ∀ i, Measurable (X' i)),
  multiTau p Ω hΩ X ≤ multiTau p Ω' hΩ' X'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiTauMinimizes_of_ident {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀) {Ω₁ Ω₂ : Fin p.m → Type}
    (hΩ₁ : ∀ i, MeasureSpace (Ω₁ i)) (hΩ₂ : ∀ i, MeasureSpace (Ω₂ i))
    {X₁ : ∀ i, Ω₁ i → G} {X₂ : ∀ i, Ω₂ i → G}
    (h_ident : ∀ i, IdentDistrib (X₁ i) (X₂ i)) (hmin : multiTauMinimizes p Ω₁ hΩ₁ X₁) :
    multiTauMinimizes p Ω₂ hΩ₂ X₂ := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  intro Ω' hΩ' hprob X' hX'
  convert hmin Ω' hΩ' hprob X' hX' using 1
  apply multiTau_of_ident _ _ _ (fun i ↦ (h_ident i).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiTau_continuous {G Ω₀ : Type} [MeasurableFinGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [BorelSpace G] [MeasureSpace Ω₀] (p : multiRefPackage G Ω₀) :
    Continuous (fun (μ : Fin p.m → ProbabilityMeasure G) ↦
      multiTau p (fun _ ↦ G) (fun i ↦ ⟨μ i⟩) (fun _ ↦ id)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst8 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  simp only [multiTau, multiDist, Measure.map_id]
  apply Continuous.add (Continuous.sub ?_ ?_) ?_
  · let f : (Fin p.m → G) → G := fun x ↦ ∑ i, x i
    have fcont : Continuous f := by fun_prop
    change Continuous fun (x : Fin p.m → ProbabilityMeasure G) ↦
      (ProbabilityTheory.measureEntropy ((ProbabilityMeasure.map (ProbabilityMeasure.pi x) f : Measure G)))
    apply continuous_measureEntropy_probabilityMeasure.comp
    exact (ProbabilityMeasure.continuous_map fcont).comp
      (ProbabilityMeasure.continuous_pi (α := fun _ : Fin p.m ↦ G))
  · apply Continuous.mul continuous_const
    refine continuous_finsetSum (Finset.univ : Finset (Fin p.m)) ?_
    intro i hi
    apply continuous_entropy_restrict_probabilityMeasure.comp
    fun_prop
  · apply Continuous.mul continuous_const
    refine continuous_finsetSum (Finset.univ : Finset (Fin p.m)) ?_
    intro i hi
    have := p.hprob
    apply (continuous_rdist_restrict_probabilityMeasure₁_left p.X₀ volume p.hmeas).comp
    fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiTau_min_exists_measure {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀) :
    ∃ (μ : Fin p.m → Measure G), (∀ i, IsProbabilityMeasure (μ i)) ∧
    ∀ (ν : Fin p.m → Measure G) [∀ i, IsProbabilityMeasure (ν i)],
    multiTau p (fun _ ↦ G) (fun i ↦ ⟨μ i⟩) (fun _ ↦ id) ≤
      multiTau p (fun _ ↦ G) (fun i ↦ ⟨ν i⟩) (fun _ ↦ id) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  let : TopologicalSpace G := (⊥ : TopologicalSpace G)
  have : DiscreteTopology G := ⟨rfl⟩
  let T : (Π (i : Fin p.m), ProbabilityMeasure G) → ℝ :=
    fun μ ↦ multiTau p (fun _ ↦ G) (fun i ↦ ⟨μ i⟩) (fun _ ↦ id)
  have T_cont : Continuous T := multiTau_continuous p
  have : Inhabited G := ⟨0⟩
  obtain ⟨μ, _, hμ⟩ := IsCompact.exists_isMinOn isCompact_univ (by simp) T_cont.continuousOn
  refine ⟨fun i ↦ μ i, fun i ↦ by infer_instance, fun ν hν ↦ ?_⟩
  rw [isMinOn_univ_iff] at hμ
  let ν' : Fin p.m → ProbabilityMeasure G := fun i ↦ ⟨ν i, hν i⟩
  exact hμ ν'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiTau_min_exists {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀) :
    ∃ (Ω : Fin p.m → Type) (hΩ : ∀ i, MeasureSpace (Ω i)) (X : ∀ i, Ω i → G),
    (∀ i, Measurable (X i)) ∧ (∀ i, IsProbabilityMeasure (hΩ i).volume)
    ∧ multiTauMinimizes p Ω hΩ X := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  let μ := (multiTau_min_exists_measure p).choose
  refine ⟨fun i ↦ G, fun i ↦ ⟨μ i⟩, fun i ↦ id, fun i ↦ measurable_id,
    (multiTau_min_exists_measure p).choose_spec.1, ?_⟩
  intro Ω' ν hν X hX
  have : multiTau p (fun i ↦ G) (fun i ↦ ⟨(volume : Measure (Ω' i)).map (X i)⟩) (fun i ↦ id) =
      multiTau p Ω' ν X := by
    apply multiTau_of_ident _ _ _ (fun i ↦ ?_)
    apply identDistrib_map (hX i) measurable_id
  rw [← this]
  exact (multiTau_min_exists_measure p).choose_spec.2 _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiTau_min_sum_le {G Ω₀ : Type} [hG : MeasurableFinGroup G] [hΩ₀ : MeasureSpace Ω₀]
    (p : multiRefPackage G Ω₀) (Ω : Fin p.m → Type) (hΩ : ∀ i, MeasureSpace (Ω i))
    (hprobΩ : ∀ i, IsProbabilityMeasure (ℙ : Measure (Ω i))) (X : ∀ i, Ω i → G)
    (hX : ∀ i, Measurable (X i)) (h_min : multiTauMinimizes p Ω hΩ X) :
  ∑ i, (rdist (X i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 2 * p.m * p.η⁻¹ * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hη : p.η > 0 := p.hη
  have hm : p.m > 0 := by linarith [p.hm]
  have hprob := p.hprob
  calc
    _ = p.η⁻¹ * (0 + p.η * ∑ i, (rdist (X i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume))) := by simp; field_simp
    _ ≤ p.η⁻¹ * ((multiDist hΩ X) + p.η * ∑ i, (rdist (X i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume))) := by
      gcongr
      exact multiDist_nonneg hΩ hprobΩ X hX
    _ ≤ p.η⁻¹ * ((multiDist (fun _ ↦ hΩ₀) (fun _ ↦ p.X₀)) + p.η * (p.m * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)))) := by
      apply mul_le_mul_of_nonneg_left
      · have ineq := h_min (fun _ ↦ Ω₀) (fun _ ↦ hΩ₀) (fun _ ↦ hprob) (fun _ ↦ p.X₀)
          (fun _ ↦ p.hmeas)
        simp only [multiTau, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at ineq
        exact ineq
      exact inv_nonneg_of_nonneg (le_of_lt hη)
    _ ≤ p.η⁻¹ * (p.m * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) + 1 * (p.m * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)))) := by
      gcongr
      · have : NeZero p.m := ⟨hm.ne'⟩
        apply multidist_ruzsa_III p.hm (fun _ ↦ hΩ₀) (fun _ ↦ p.X₀) _ (fun _ ↦ p.hmeas)
          (fun _ ↦ p.hprob) _ 0
        · intro _ _
          simpa using .refl p.hmeas.aemeasurable
        intro _; infer_instance
      · have : 0 ≤ (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := rdist_nonneg p.hmeas p.hmeas
        positivity
      exact p.hη'
    _ = _ := by
      field_simp
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_multiDistance_le {G Ω₀ : Type} [MeasurableFinGroup G] [hΩ₀ : MeasureSpace Ω₀]
    {p : multiRefPackage G Ω₀} {Ω : Fin p.m → Type} {hΩ : ∀ i, MeasureSpace (Ω i)}
    (hΩprob : ∀ i, IsProbabilityMeasure (hΩ i).volume) {X : ∀ i, Ω i → G}
    (hmeasX : ∀ i, Measurable (X i)) (h_min : multiTauMinimizes p Ω hΩ X)
    {Ω' : Fin p.m → Type} {hΩ' : ∀ i, MeasureSpace (Ω' i)}
    (hΩprob' : ∀ i, IsProbabilityMeasure (hΩ' i).volume)
    {X' : ∀ i, Ω' i → G} (hmeasX' : ∀ i, Measurable (X' i)) :
    (multiDist hΩ X) - (multiDist hΩ' X') ≤ p.η * ∑ i, (rdist (X i) (X' i) ((hΩ i).volume) ((hΩ' i).volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst4 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  suffices (multiDist hΩ X) + p.η * ∑ i, (rdist (X i) (p.X₀) ((hΩ i).volume) (hΩ₀.volume))
      ≤ (multiDist hΩ' X') + (p.η * ∑ i, (rdist (X i) (p.X₀) ((hΩ i).volume) (hΩ₀.volume))
        + p.η * ∑ i, (rdist (X i) (X' i) ((hΩ i).volume) ((hΩ' i).volume))) by linarith
  calc
    _ ≤ (multiDist hΩ' X') + p.η * ∑ i, (rdist (X' i) (p.X₀) ((hΩ' i).volume) (hΩ₀.volume)) :=
      h_min Ω' hΩ' hΩprob' X' hmeasX'
    _ ≤ _ := by
      have hη : p.η > 0 := p.hη
      have hprob := p.hprob
      rw [←  mul_add, ← Finset.sum_add_distrib]
      gcongr with i _
      rw [add_comm, rdist_symm (Y := X' i)]
      apply rdist_triangle (hmeasX' i) (hmeasX i) p.hmeas
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_multiDistance_le' {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    {p : multiRefPackage G Ω₀} {Ω : Fin p.m → Type} {hΩ : ∀ i, MeasureSpace (Ω i)}
    (hΩprob : ∀ i, IsProbabilityMeasure (hΩ i).volume)
    {X : ∀ i, Ω i → G} (hmeasX : ∀ i, Measurable (X i)) (h_min : multiTauMinimizes p Ω hΩ X)
    {Ω' : Fin p.m → Type} {hΩ' : ∀ i, MeasureSpace (Ω' i)}
    (hΩ'prob : ∀ i, IsProbabilityMeasure (hΩ' i).volume) {X' : ∀ i, Ω' i → G}
    (hmeasX' : ∀ i, Measurable (X' i)) (φ : Equiv.Perm (Fin p.m)) :
    (multiDist hΩ X) - (multiDist hΩ' X') ≤
      p.η * ∑ i, (rdist (X (φ i)) (X' i) ((hΩ (φ i)).volume) ((hΩ' i).volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst4 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  let Xφ := fun i => X (φ i)
  let Ωφ := fun i => Ω (φ i)
  let hΩφ := fun i => hΩ (φ i)
  let hΩφprob := fun i => hΩprob (φ i)
  let hmeasXφ := fun i => hmeasX (φ i)
  calc
    _ = (multiDist hΩφ Xφ) - (multiDist hΩ' X') := by
      exact congrArg (fun r : ℝ => r - (multiDist hΩ' X'))
        (multiDist_of_perm hΩ hΩprob X φ).symm
    _ ≤ _ := by
      apply sub_multiDistance_le hΩφprob hmeasXφ _ hΩ'prob hmeasX'
      intro Ω'' hΩ'' hprob X'' hX''
      calc
      _ = multiTau p Ω hΩ X := by
        dsimp [multiTau]
        refine congrArg₂ (fun a b : ℝ => a + p.η * b) ?_ ?_
        · exact multiDist_of_perm hΩ hΩprob X φ
        exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      _ ≤ multiTau p Ω'' hΩ'' X'' := h_min Ω'' hΩ'' hprob X'' hX''
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_condMultiDistance_le {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    {p : multiRefPackage G Ω₀} {Ω : Fin p.m → Type} {hΩ : ∀ i, MeasureSpace (Ω i)}
    (hΩprob : ∀ i, IsProbabilityMeasure (hΩ i).volume) {X : ∀ i, Ω i → G}
    (hmeasX : ∀ i, Measurable (X i)) (h_min : multiTauMinimizes p Ω hΩ X)
    {Ω' : Fin p.m → Type} {hΩ' : ∀ i, MeasureSpace (Ω' i)}
    (hΩ'prob : ∀ i, IsProbabilityMeasure (hΩ' i).volume)
    {X' : ∀ i, Ω' i → G} (hmeasX' : ∀ i, Measurable (X' i))
    {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Y : ∀ i, Ω' i → S} (hY : ∀ i, Measurable (Y i)) :
    (multiDist hΩ X) - (condMultiDist hΩ' X' Y) ≤ p.η * ∑ i, (condRuzsaDist' (X i) (X' i) (Y i) ((hΩ i).volume) ((hΩ' i).volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst6 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  set μ := fun ω : Fin p.m → S ↦ ∏ i : Fin p.m, Measure.real ℙ (Y i ⁻¹' {ω i})
  have probmes (i : Fin p.m) : ∑ ωi : S, (Measure.real ℙ (Y i ⁻¹' {ωi})) = 1 := by
    convert sum_measureReal_singleton (s := Finset.univ) (μ := .map (Y i) ℙ) with ω _ i _
    · exact (map_measureReal_apply (hY i) ( .singleton ω)).symm
    replace hΩ'prob := hΩ'prob i
    rw [map_measureReal_apply (hY i) (Finset.measurableSet _), Finset.coe_univ, Set.preimage_univ,
      probReal_univ]
  have total : ∑ ω, μ ω = 1 := calc
    _ = ∏ i, ∑ ωi, Measure.real ℙ (Y i ⁻¹' {ωi}) := by
      convert! Finset.sum_prod_piFinset Finset.univ _ with ω _ i _
      rfl
    _ = ∏ i, 1 := by congr with i; exact probmes i
    _ = 1 := by
      simp only [Finset.prod_const_one]
  calc
    _ = ∑ ω, μ ω * (multiDist hΩ X) -
        ∑ ω, μ ω * (multiDist (fun i ↦ MeasureSpace.mk ℙ[|Y i ⁻¹' {ω i}]) X') := by
      congr
      rw [← Finset.sum_mul, total, one_mul]
    _ = ∑ ω, μ ω * ((multiDist hΩ X) - (multiDist (fun i ↦ MeasureSpace.mk ℙ[|Y i ⁻¹' {ω i}]) X')) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro _ _
      exact (mul_sub_left_distrib _ _ _).symm
    _ ≤ ∑ ω, μ ω * (p.η * ∑ i, (rdist (X i) (X' i) ((hΩ i).volume) (ℙ[|Y i ⁻¹' {ω i}]))) := by
      apply Finset.sum_le_sum
      intro ω _
      rcases eq_or_ne (μ ω) 0 with hω | hω
      · simp [hω]
      gcongr
      let hΩ'_cond i := MeasureSpace.mk ℙ[|Y i ⁻¹' {ω i}]
      have hΩ'prob_cond i : IsProbabilityMeasure (hΩ'_cond i).volume := by
        refine cond_isProbabilityMeasure ?_
        contrapose! hω
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [measureReal_def, hω, ENNReal.toReal_zero]
      exact sub_multiDistance_le hΩprob hmeasX h_min hΩ'prob_cond hmeasX'
    _ = p.η * ∑ i, ∑ ω, μ ω * (rdist (X i) (X' i) ((hΩ i).volume) (ℙ[|Y i ⁻¹' {ω i}])) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      congr with ω
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr with i
      ring
    _ = _ := by
      congr with i
      let f := fun j ↦ (fun ωj ↦ (Measure.real ℙ (Y j ⁻¹' {ωj})) *
        (if i=j then (rdist (X i) (X' i) ℙ (ℙ[|Y i ⁻¹' {ωj}])) else 1))
      calc
        _ = ∑ ω : Fin p.m → S, ∏ j, f j (ω j) := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [Finset.prod_mul_distrib]
          congr
          simp only [Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∏ j, ∑ ωj, f j ωj := Finset.sum_prod_piFinset Finset.univ f
        _ = ∏ j, if i = j then (condRuzsaDist' (X i) (X' i) (Y i) (MeasureTheory.volume) (MeasureTheory.volume)) else 1 := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases hij : i = j
          · simp only [hij, mul_ite, mul_one, ↓reduceIte, f]
            rw [condRuzsaDist'_eq_sum' (hmeasX' i) (hY i), ← hij]
          simp only [mul_ite, mul_one, hij, ↓reduceIte, f]
          exact probmes j
        _ = _ := by
          simp only [Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_condMultiDistance_le' {G Ω₀ : Type} [MeasurableFinGroup G] [MeasureSpace Ω₀]
    {p : multiRefPackage G Ω₀} {Ω : Fin p.m → Type} {hΩ : ∀ i, MeasureSpace (Ω i)}
    (hΩprob : ∀ i, IsProbabilityMeasure (hΩ i).volume)
    {X : ∀ i, Ω i → G} (hmeasX : ∀ i, Measurable (X i)) (h_min : multiTauMinimizes p Ω hΩ X)
    {Ω' : Fin p.m → Type} {hΩ' : ∀ i, MeasureSpace (Ω' i)}
    (hΩ'prob : ∀ i, IsProbabilityMeasure (hΩ' i).volume) {X' : ∀ i, Ω' i → G}
    (hmeasX' : ∀ i, Measurable (X' i))
    {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Y : ∀ i, Ω' i → S} (hY : ∀ i, Measurable (Y i)) (φ : Equiv.Perm (Fin p.m)) :
    (multiDist hΩ X) - (condMultiDist hΩ' X' Y) ≤
      p.η * ∑ i, (condRuzsaDist' (X (φ i)) (X' i) (Y i) ((hΩ (φ i)).volume) ((hΩ' i).volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst4 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  let Xφ := fun i => X (φ i)
  let Ωφ := fun i => Ω (φ i)
  let hΩφ := fun i => hΩ (φ i)
  let hΩφprob := fun i => hΩprob (φ i)
  let hmeasXφ := fun i => hmeasX (φ i)
  calc
    _ = (multiDist hΩφ Xφ) - (condMultiDist hΩ' X' Y) := by
      exact congrArg (fun r : ℝ => r - (condMultiDist hΩ' X' Y))
        (multiDist_of_perm hΩ hΩprob X φ).symm
    _ ≤ _ := by
      apply sub_condMultiDistance_le hΩφprob hmeasXφ _ hΩ'prob hmeasX' hY
      intro Ω'' hΩ'' hprob X'' hX''
      calc
      _ = multiTau p Ω hΩ X := by
        dsimp [multiTau]
        refine congrArg₂ (fun a b : ℝ => a + p.η * b) ?_ ?_
        · exact multiDist_of_perm hΩ hΩprob X φ
        exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl
      _ ≤ multiTau p Ω'' hΩ'' X'' := h_min Ω'' hΩ'' hprob X'' hX''
end MartonFile40
section MartonFile41
open MeasureTheory ProbabilityTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_of_cast {m m' : ℕ} (h : m' = m) {Ω : Fin m → Type}
    (hΩ : ∀ i, MeasureSpace (Ω i)) (hΩfin : ∀ i, IsFiniteMeasure (hΩ i).volume)
    {G : Type} [MeasurableFinGroup G] (X : ∀ i, Ω i → G) :
    (multiDist (fun i ↦ hΩ (i.cast h)) (fun i ↦ X (i.cast h))) = (multiDist hΩ X) := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
    have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
    unfold multiDist
    congr 1
    · apply IdentDistrib.entropy_congr
      refine {
        aemeasurable_fst := by fun_prop
        aemeasurable_snd := by fun_prop
        map_eq := ?_
       }
      have : (fun (x: Fin m' → G) ↦ ∑ i, x i) =
          (fun (x: Fin m → G) ↦ ∑ i, x i) ∘ (fun (x: Fin m' → G) ↦ x ∘ (Fin.cast h.symm)) := by
        ext x; dsimp; symm; apply Function.Bijective.sum_comp (Fin.cast_bijective h.symm)
      rw [this, ← Measure.map_map] <;> try fun_prop
      congr
      exact Measure.pi_map_piCongrLeft (finCongr h) (fun i ↦ Measure.map (X i) ℙ)
    congr 1
    · rw [h]
    convert Finset.sum_bijective _ (Fin.cast_bijective h) ?_ ?_ using 1 <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.iIndepFun.sum_elim {Ω I J G : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    (μ : Measure Ω) {f : I → Ω → G} {g : J → Ω → G} (hf_indep : iIndepFun f μ)
    (hg_indep : iIndepFun g μ) (hindep : IndepFun (fun ω x ↦ f x ω) (fun ω y ↦ g y ω) μ) :
    iIndepFun (Sum.elim f g) μ := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [iIndepFun_iff] at hf_indep hg_indep ⊢
  intro s E hE
  have : s.toLeft.disjSum s.toRight = s := Finset.toLeft_disjSum_toRight
  rw [←this, Finset.prod_disjSum,←hf_indep,←hg_indep]
  · simp_rw [MeasurableSpace.measurableSet_comap] at hE
    choose F hF using hE
    let S := ⋂ (i :s.toLeft), {x: I → G | x i ∈ F (Sum.inl i) (Finset.mem_toLeft.mp i.property)}
    let T := ⋂ (j:s.toRight), {y: J → G | y j ∈ F (Sum.inr j) (Finset.mem_toRight.mp j.property)}
    convert hindep.measure_inter_preimage_eq_mul S T _ _
    · ext ω
      simp only [Set.mem_iInter, Sum.forall, Finset.inl_mem_disjSum, Finset.mem_toLeft,
        Finset.inr_mem_disjSum, Finset.mem_toRight, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Subtype.forall, S, T]
      congr! with i hi i hi <;> simp [← (hF _ hi).2]
    · ext ω
      simp only [Finset.mem_toLeft, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
        Subtype.forall, S]
      congr! with i hi
      simp [← (hF _ hi).2]
    · ext ω
      simp only [Finset.mem_toRight, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
        Subtype.forall, T]
      congr! with i hi
      simp [← (hF _ hi).2]
    all_goals {
      apply MeasurableSet.iInter; intro ⟨i, hi⟩
      simp only
      convert! measurableSet_preimage (measurable_pi_apply i) _
      apply (hF _ _).1
    }
  · intro i hi; apply hE; exact Finset.mem_toRight.mp hi
  intro j hj; apply hE; exact Finset.mem_toLeft.mp hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMultiDist_of_cast {m m' : ℕ} (h : m' = m) {Ω : Fin m → Type}
    (hΩ : ∀ i, MeasureSpace (Ω i))
    {G S : Type} [MeasurableFinGroup G] [Fintype S] (X : ∀ i, Ω i → G) (Y : ∀ i, Ω i → S) :
    (condMultiDist (fun i ↦ hΩ (i.cast h)) (fun i ↦ X (i.cast h)) (fun i ↦ Y (i.cast h))) =
    (condMultiDist hΩ X Y) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst6 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  unfold condMultiDist
  let ι : (Fin m' → S) → (Fin m → S) := fun x i ↦ x (i.cast h.symm)
  have hι : Function.Bijective ι := by
    constructor
    · intro f g h'; ext i; replace h' := congrFun h' (i.cast h); simpa [ι] using h'
    intro f; use f ∘ (Fin.cast h); ext i; simp [ι]
  convert Function.Bijective.sum_comp hι _ with y _
  congr 1
  · convert Function.Bijective.prod_comp (Fin.cast_bijective h) _ with i _
    rfl
  convert multiDist_of_cast h _ _ X with i hmes i
  · simp; congr
  intros; simp; infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_information_le {G Ωₒ : Type} [MeasurableFinGroup G] [MeasureSpace Ωₒ]
    {p : multiRefPackage G Ωₒ} {Ω : Type} [hΩ : MeasureSpace Ω] [IsProbabilityMeasure hΩ.volume]
    {X : Fin p.m → Ω → G} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X)
    (h_min : multiTauMinimizes p (fun _ ↦ Ω) (fun _ ↦ hΩ) X) {Ω' : Type} [hΩ' : MeasureSpace Ω']
    [IsProbabilityMeasure hΩ'.volume]
    {X' : Fin p.m × Fin p.m → Ω' → G} (hX' : ∀ i j, Measurable (X' (i, j)))
    (h_indep' : iIndepFun X')
    (hperm : ∀ j, ∃ e : Fin p.m ≃ Fin p.m, IdentDistrib (fun ω ↦ (fun i ↦ X' (i, j) ω))
      (fun ω ↦ (fun i ↦ X (e i) ω))) :
    (ProbabilityTheory.condMutualInfo (fun ω ↦ ( fun j ↦ ∑ i, X' (i, j) ω)) (fun ω ↦ ( fun i ↦ ∑ j, X' (i, j) ω)) (fun ω ↦ ∑ i, ∑ j, X' (i, j) ω) (MeasureTheory.volume)) ≤ p.m * (4*p.m+1) * p.η * (multiDist ((fun _ ↦ hΩ)) X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst8 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  have _ : NeZero p.m := by rw [neZero_iff]; omega
  have hη := p.hη
  set I₀ := (ProbabilityTheory.condMutualInfo (fun ω ↦ ( fun j ↦ ∑ i, X' (i, j) ω)) (fun ω ↦ ( fun i ↦ ∑ j, X' (i, j) ω)) (fun ω ↦ ∑ i, ∑ j, X' (i, j) ω) (MeasureTheory.volume))
  set k := (multiDist (fun x ↦ hΩ) X)
  set one : Fin p.m := ⟨1, by omega⟩
  set last : Fin p.m := ⟨p.m-1, by omega⟩
  set column : Fin p.m → Fin p.m → Ω' → G := fun j i ω ↦ X' (i, j) ω
  set V : Fin p.m → Ω' → G := fun i ω ↦ ∑ j, X' (i, j) ω
  set S : Fin p.m → Fin p.m → Ω' → G := fun i j ↦ ∑ k ∈ .Ici j, X' (i, k)
  set A : Fin p.m → ℝ := fun j ↦ (multiDist (fun _ ↦ hΩ') (column j))
    - (condMultiDist (fun _ ↦ hΩ') (column j) (fun i ↦ S i j))
  set B : ℝ := (multiDist (fun _ ↦ hΩ') (column last)) - (multiDist (fun _ ↦ hΩ') (fun i ω ↦ ∑ j, X' (i, j) ω))
  have h1 : I₀ ≤ ∑ j ∈ .Iio last, A j + B := by
    set m := p.m - 1
    have hm' : m+1 = p.m := by omega
    let X'' : Fin (m+1) × Fin (m+1) → Ω' → G := fun (i, j) ↦ X' (i.cast hm', j.cast hm')
    convert cor_multiDist_chainRule _ X'' (by fun_prop) _ using 1 <;> try infer_instance
    · let ι : (Fin (m+1) → G) → (Fin p.m → G) := fun f ↦ f ∘ (Fin.cast hm'.symm)
      have hι : Function.Injective ι := by
        intro f g h; ext i; replace h := congrFun h (i.cast hm'); simpa [ι] using h
      observe hid : Function.Injective (id: G → G)
      have hA : ι ∘ (fun ω ↦ (fun j ↦ ∑ i, X'' (i, j) ω)) = fun ω ↦ (fun j ↦ ∑ i, X' (i, j) ω) := by
        ext ω j
        simp only [Function.comp_apply]
        apply Function.Bijective.sum_comp (Fin.cast_bijective hm') (fun i ↦ X' (i, j) ω)
      have hB : ι ∘ (fun ω ↦ (fun i ↦ ∑ j, X'' (i, j) ω)) = fun ω ↦ (fun i ↦ ∑ j, X' (i, j) ω) := by
        ext ω i
        simp only [Function.comp_apply]
        apply Function.Bijective.sum_comp (Fin.cast_bijective hm') (fun j ↦ X' (i, j) ω)
      have hC : (id : G → G) ∘ (∑ p, X'' p) = fun ω ↦ ∑ i, ∑ j, X' (i, j) ω := by
        ext ω
        simp only [Function.comp_apply, Finset.sum_apply, ← Finset.sum_product']
        apply Function.Bijective.sum_comp ⟨_, _⟩ (fun x ↦ X' x ω)
        · intro ⟨_, _⟩ ⟨_, _⟩ h
          simpa using h
        intro ⟨i, j⟩
        use ⟨i.cast hm'.symm, j.cast hm'.symm⟩
        simp
      rw [← condMutualInfo_of_inj' ?_ ?_ ?_ _ hι hι hid, hA, hB, hC] <;> fun_prop
    · rw [add_sub_assoc]; congr 1
      · convert Finset.sum_image (g := fun j:Fin m ↦ j.castSucc.cast hm')
          (f := A) (s := Finset.univ) _ using 2 with _ _ n _
        · ext ⟨n, hn⟩
          simp only [Finset.mem_Iio, Fin.mk_lt_mk, Finset.mem_image, Finset.mem_univ, true_and,
            last]
          constructor
          · intro h; use ⟨n, by omega⟩; simp
          rintro ⟨⟨n', hn'⟩, h⟩; simp at h; omega
        · simp only [X'', A, column, S]
          congr 1
          · convert multiDist_of_cast hm' (fun _ ↦ hΩ') inferInstance _ with i
            rfl
          convert condMultiDist_of_cast hm' (fun _ ↦ hΩ') (fun i ↦ X' (i, Fin.cast hm' n.castSucc))
            (fun i ↦ ∑ k ∈ Finset.Ici (Fin.cast hm' n.castSucc), X' (i, k)) using 2
          ext i ω
          simp only [Finset.sum_apply]
          convert! Finset.sum_map _ (finCongr hm'.symm).toEmbedding _
          ext i; simp
        simpa [Function.comp_def] using (Fin.cast_injective _).comp (Fin.castSucc_injective _)
      simp only [Fin.cast_top, B, column, X'']; congr 1
      · symm; convert multiDist_of_cast hm' (fun _ ↦ hΩ') inferInstance _ with i
        rfl
      symm; convert multiDist_of_cast hm' (fun _ ↦ hΩ') inferInstance _ with i
      ext ω
      simp only [Finset.sum_apply]
      apply Function.Bijective.sum_comp (Fin.cast_bijective hm') (fun j ↦ X' (Fin.cast hm' i, j) ω)
    apply ProbabilityTheory.iIndepFun.precomp _ h_indep'
    intro ⟨i, j⟩ ⟨i', j'⟩ h; simpa using h
  have hD (j: Fin p.m) : (multiDist (fun x ↦ hΩ') (column j)) = k := by
    obtain ⟨e, he⟩ := hperm j
    calc
      _ = (multiDist (fun x ↦ hΩ) (fun i ω ↦ X (e i) ω)) := by
        apply multiDist_copy _ _ _ _ _
        intro i; exact IdentDistrib.comp (u := fun x ↦ x i) he (by fun_prop)
      _ = _ := by convert multiDist_of_perm (fun _ ↦ hΩ) _ _ e <;> try infer_instance
  have h2 {j : Fin p.m} (hj: j ∈ Finset.Iio last)
  : A j ≤ p.η * ∑ i, (condRuzsaDist' (X' (i, j)) (X' (i, j)) (S i j) (MeasureTheory.volume) (MeasureTheory.volume)) := by
    obtain ⟨e, he⟩ := hperm j
    simp only [A, hD]
    convert sub_condMultiDistance_le' inferInstance hX h_min inferInstance (X' := fun i ↦ X' (i, j))
      _ _ e using 3 with i _ <;> try infer_instance
    all_goals try fun_prop
    apply condRuzsaDist'_of_copy <;> try fun_prop
    · exact IdentDistrib.comp (u := fun x ↦ x i) he (by fun_prop)
    apply IdentDistrib.refl; fun_prop
  have h3 : B ≤ p.η * ∑ i, (rdist (X' (i, last)) (V i) (MeasureTheory.volume) (MeasureTheory.volume)) := by
    obtain ⟨e, he⟩ := hperm last
    simp only [B, hD, V]
    convert sub_multiDistance_le' inferInstance hX h_min inferInstance (X' := fun i ↦ V i)
      (by fun_prop) e using 3 with i _
    apply IdentDistrib.rdist_congr_left (by fun_prop); exact IdentDistrib.comp (u := fun x ↦ x i)
      he (by fun_prop)
  have h4 (i : Fin p.m) {j : Fin p.m} (hj: j ∈ Finset.Iio last) :
    (condRuzsaDist' (X' (i, j)) (X' (i, j)) (S i j) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume))
      + ((ProbabilityTheory.entropy (S i j) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (S i (j+one)) (MeasureTheory.volume))) / 2 := calc
    _ ≤ (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo (X' (i, j)) (S i j) (MeasureTheory.volume)) / 2 := by
      apply condRuzsaDist_le' <;> fun_prop
    _ = (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) + ((ProbabilityTheory.entropy (S i j) (MeasureTheory.volume)) - (ProbabilityTheory.condEntropy (S i (j+one)) (X' (i, j)) (MeasureTheory.volume))) / 2 := by
      congr
      rw [mutualInfo_comm]
      convert mutualInfo_eq_entropy_sub_condEntropy .. using 2 <;> try infer_instance
      all_goals try fun_prop
      rw [←condEntropy_add_left] <;> try fun_prop
      congr
      convert Finset.add_sum_erase (a := j) .. using 3
      · rfl
      · obtain ⟨j, hj'⟩ := j; ext ⟨k, hk⟩
        simp [last, one] at hj ⊢
        have : (j+1) % p.m = j+1 := Nat.mod_eq_of_lt (by omega)
        simp [← Fin.val_fin_le, Fin.val_add, this]
      simp
    _ = _ := by
      congr; apply ProbabilityTheory.IndepFun.condEntropy_eq_entropy <;> try fun_prop
      let T : Finset (Fin p.m × Fin p.m) := {q|q.2>j}
      let T' : Finset (Fin p.m × Fin p.m) := {q|q.2=j}
      let φ : (T → G) → G := fun f ↦ ∑ k : Finset.Ici (j + one), f ⟨(i, k), by
        obtain ⟨⟨k, hk⟩, hk'⟩ := k; obtain ⟨j, hj'⟩ := j; simp [last] at hj ⊢
        have : (j+1) % p.m = j+1 := Nat.mod_eq_of_lt (by omega)
        simp [T,←Fin.val_fin_le, Fin.val_add, this, one] at hj ⊢ hk'; omega⟩
      let φ' : (T' → G) → G := fun f ↦ f ⟨(i, j), by simp [T']⟩
      convert iIndepFun.finsets_comp' _ h_indep' (by fun_prop) (φ := φ)
        (show Measurable φ by fun_prop) (show Measurable φ' by fun_prop) with ω ω <;> try simp [φ]
      · simp [S, ← Finset.sum_attach (.Ici _)]
      rw [Finset.disjoint_left]; rintro ⟨_, _⟩ h h'
      simp [T,T'] at h h'; order
  have h4a (i : Fin p.m) :
      ∑ j ∈ .Iio last, ((ProbabilityTheory.entropy (S i j) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (S i (j + one)) (MeasureTheory.volume))) = (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume)) := by
    convert Finset.sum_range_sub' (fun k ↦ (ProbabilityTheory.entropy (∑ j ∈ {j|j.val ≥ k}, X' (i, j)) (MeasureTheory.volume))) (p.m-1)
    · have (k:Fin p.m): S i k = ∑ j ∈ {j|j.val ≥ k.val}, X' (i, j) := by
        unfold S; congr
        ext ⟨j, hj⟩; obtain ⟨k, hk⟩ := k; simp
      simp_rw [this]
      convert Finset.sum_nbij (fun i ↦ i.val) (s := Finset.Iio last) ..
      · intro ⟨_, _⟩; simp [last]
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _; simp
      · intro _ hi; simpa [last] using hi
      intro ⟨j, hj⟩ hj'
      simp only [Finset.mem_Iio, Fin.mk_lt_mk, ge_iff_le, Fin.val_fin_le, sub_right_inj, last,
        one] at hj' ⊢
      rcongr ⟨k, hk⟩
      have : (j+1) % p.m = j+1 := Nat.mod_eq_of_lt (by omega)
      simp [←Fin.val_fin_le, Fin.val_add, this]
    · ext ω; simp [V]
    ext ω
    simp only [ge_iff_le, tsub_le_iff_right, Finset.sum_apply]
    symm
    convert Finset.sum_singleton _ last
    ext ⟨j, hk⟩
    simp [last]
    omega
  have h5 (i : Fin p.m) :
    ∑ j ∈ .Iio last, (condRuzsaDist' (X' (i, j)) (X' (i, j)) (S i j) (MeasureTheory.volume) (MeasureTheory.volume))
      ≤ ∑ j ∈ .Iio last, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) + ((ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume))) / 2 := calc
      _ ≤ ∑ j ∈ .Iio last, ((rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) + ((ProbabilityTheory.entropy (S i j) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (S i (j+one)) (MeasureTheory.volume))) / 2) := by
        apply Finset.sum_le_sum; intro j hj; exact h4 i hj
      _ = _ := by
        rw [Finset.sum_add_distrib, ←Finset.sum_div]; congr
        exact h4a i
  have h6 (i : Fin p.m) :
    (rdist (X' (i, last)) (V i) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (rdist (X' (i, last)) (X' (i, last)) (MeasureTheory.volume) (MeasureTheory.volume))
      + ((ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume))) / 2 := by
      have : V i = X' (i, last) + ∑ j ∈ .Iio last, X' (i, j) := by
        symm
        ext ω
        simp only [Pi.add_apply, Finset.sum_apply, V]
        convert Finset.add_sum_erase (a := last) .. using 3
        · rfl
        · ext ⟨j, hj⟩; simp [last]; omega
        simp
      simp only [this, ← inv_mul_eq_div, ge_iff_le]
      apply kvm_ineq_III_aux' <;> try fun_prop
      let T : Finset (Fin p.m × Fin p.m) := {q|q.2=last}
      let T' : Finset (Fin p.m × Fin p.m) := {q|q.2<last}
      let φ : (T → G) → G := fun f ↦ f ⟨(i, last), by simp [T]⟩
      let φ' (f : T' → G) : G :=
        ∑ j : Finset.Iio last, f ⟨(i, j), by obtain ⟨j, hj⟩ := j; simpa [T'] using hj⟩
      convert iIndepFun.finsets_comp' _ h_indep' (by fun_prop) (φ := φ)
        (show Measurable φ by fun_prop) (show Measurable φ' by fun_prop) with ω ω
      · simp only [Finset.sum_apply, Finset.univ_eq_attach, φ']
        symm; convert Finset.sum_attach _ _; rfl
      rw [Finset.disjoint_left]; rintro ⟨_, _⟩ h h'
      simp [T,T'] at h h'; order
  have h7 : I₀/p.η ≤ p.m * ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + ∑ i, (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) := by
    rw [div_le_iff₀' hη]
    apply h1.trans
    calc
      _ ≤ ∑ j ∈ .Iio last, (p.η * (∑ i, (condRuzsaDist' (X' (i, j)) (X' (i, j)) (S i j) (MeasureTheory.volume) (MeasureTheory.volume)))) +
        p.η * ∑ i, (rdist (X' (i, last)) (V i) (MeasureTheory.volume) (MeasureTheory.volume)) := by gcongr with j hj; exact h2 hj
      _ ≤ p.η * (∑ i, (∑ j ∈ .Iio last, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) +
        ((ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume))) / 2)) +
          p.η * ∑ i, ((rdist (X' (i, last)) (X' (i, last)) (MeasureTheory.volume) (MeasureTheory.volume)) + ((ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume))) / 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        gcongr
        · rw [←Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i _; exact h5 i
        rw [←Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i _; exact h6 i
      _ = p.η * (∑ i, (∑ j ∈ .Iio last, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) + (rdist (X' (i, last)) (X' (i, last)) (MeasureTheory.volume) (MeasureTheory.volume)))
        + ∑ i, (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - ∑ i, (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume))) := by
        simp_rw [Finset.sum_add_distrib, ←Finset.sum_div, Finset.sum_sub_distrib]; ring
      _ = p.η * (∑ j, (∑ i, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume))) + ∑ i, (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - ∑ i, (ProbabilityTheory.entropy (X' (i, last)) (MeasureTheory.volume))) := by
        rw [Finset.sum_comm]
        rcongr i
        convert Finset.sum_erase_add _ _ _ using 3
        · ext ⟨j, hj⟩; simp [last]; omega
        · infer_instance
        simp
      _ = p.η * ((∑ j:Fin p.m, (∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)))) + ∑ i, (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) - ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) := by
        refine congrArg₂
          (fun a c : ℝ => p.η * (a + (∑ i, ProbabilityTheory.entropy (V i) MeasureTheory.volume) - c))
          ?_ ?_
        · apply Finset.sum_congr rfl
          intro j _
          obtain ⟨e, he⟩ := hperm j
          convert Equiv.sum_comp e _ with i _
          apply IdentDistrib.rdist_congr <;> exact he.comp (u := fun x ↦ x i) (by fun_prop)
        obtain ⟨e, he⟩ := hperm last
        convert Equiv.sum_comp e _ with i _
        apply IdentDistrib.entropy_congr; exact he.comp (u := fun x ↦ x i) (by fun_prop)
      _ ≤ _ := by simp
  have h8 (i : Fin p.m) : (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) ≤ (ProbabilityTheory.entropy (∑ j, X j) (MeasureTheory.volume)) + ∑ j, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) := by
    obtain ⟨ν, XX, XX', hν, hXX, hXX', h_indep_XX_XX', hident_X, hident_X', hfin_XX, hfin_XX'⟩ :=
      independent_copies_finiteRange (X := fun ω i ↦ X i ω) (Y := fun ω q ↦ X' q ω)
      (by fun_prop) (by fun_prop) ℙ ℙ
    let Ω'' := (Fin p.m → G) × (Fin p.m × Fin p.m → G)
    let : MeasureSpace (Ω'') := ⟨ν⟩
    let Z : Fin p.m → Ω'' → G := fun i ω ↦ XX ω i
    let Z' : Fin p.m × Fin p.m → Ω'' → G := fun i ω ↦ XX' ω i
    have hindep_Z : iIndepFun Z ℙ := by
      rw [iIndepFun_iff_map_fun_eq_pi_map] at h_indep ⊢ <;> try fun_prop
      convert h_indep with i
      · exact IdentDistrib.map_eq hident_X
      apply IdentDistrib.map_eq
      exact hident_X.comp (u := fun x ↦ x i) (by fun_prop)
    have hindep_Z' : iIndepFun Z' ℙ := by
      rw [iIndepFun_iff_map_fun_eq_pi_map] at h_indep' ⊢ <;> try fun_prop
      convert h_indep' with i
      · exact IdentDistrib.map_eq hident_X'
      apply IdentDistrib.map_eq
      exact hident_X'.comp (u := fun x ↦ x i) (by fun_prop)
    have hindep_all : iIndepFun (Sum.elim Z Z') ℙ := hindep_Z.sum_elim ℙ hindep_Z' h_indep_XX_XX'
    let s : Finset (Fin p.m ⊕ (Fin p.m × Fin p.m)) := Finset.image Sum.inl Finset.univ
    let t : Finset (Fin p.m ⊕ (Fin p.m × Fin p.m)) := Finset.image Sum.inr {q|q.1=i}
    have hdisj : Disjoint s t := by rw [Finset.disjoint_left]; simp [s,t]
    have ht: t.Nonempty := by use Sum.inr (i,one); simp [t]
    choose e he using hperm
    let f : Fin p.m ⊕ (Fin p.m × Fin p.m) → Fin p.m ⊕ (Fin p.m × Fin p.m) := fun x ↦ match x with
    | Sum.inl i => Sum.inl i
    | Sum.inr (i, j) => Sum.inl ((e j) i)
    convert ent_of_sum_le_ent_of_sum hdisj _ _ hindep_all f _
    · apply IdentDistrib.entropy_congr
      convert! hident_X'.symm.comp (u := fun x ↦ ∑ j:Fin p.m, x (i, j)) _ <;> try fun_prop
      ext ω
      simp only [Finset.sum_apply, Finset.coe_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        implies_true, Set.injOn_of_eq_iff_eq, Finset.sum_image, Sum.elim_inr, Function.comp_apply,
        t, Z, Z']
      apply Finset.sum_nbij' (Prod.snd) (fun j ↦ (i, j))
      on_goal 5 =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]; rintro a b rfl; rfl
      all_goals simp
    · apply IdentDistrib.entropy_congr
      convert! hident_X.symm.comp (u := fun x ↦ ∑ j, x j) _ <;> try fun_prop
      all_goals ext ω; simp [Z, Z', s]
      simp [Finset.sum_image Sum.inl_injective.injOn]
    · let g : Fin p.m ⊕ (Fin p.m × Fin p.m) → Fin p.m := fun x ↦ match x with
      | Sum.inl i => i
      | Sum.inr (i, j) => j
      apply Finset.sum_nbij' (fun j ↦ Sum.inr (i, j)) g (by simp [t]) (by simp [t, g])
        (by simp [g]) (by simp [t, g])
      simp only [Finset.mem_univ, Sum.elim_inr, Sum.elim_inl, forall_const, f]
      intro j
      have hident_1 : IdentDistrib (X' (i, j)) (Z' (i, j)) ℙ ℙ := by
        exact hident_X'.symm.comp (u := fun x ↦ x (i, j)) (by fun_prop)
      have hident_2 : IdentDistrib (Z' (i, j)) (Z ((e j) i)) ℙ ℙ := by
        apply hident_1.symm.trans
        have h1 : IdentDistrib (X ((e j) i)) (Z ((e j) i)) ℙ ℙ := by
          exact hident_X.symm.comp (u := fun x ↦ x ((e j) i)) (by fun_prop)
        have h2 : IdentDistrib (X' (i, j)) (X ((e j) i)) ℙ ℙ := by
          exact (he j).comp (u := fun x ↦ x i) (by fun_prop)
        exact h2.trans h1
      calc
        _ = (rdist (Z' (i, j)) (Z ((e j) i)) (MeasureTheory.volume) (MeasureTheory.volume)) :=
          IdentDistrib.rdist_congr hident_1 (hident_1.trans hident_2)
        _ = (ProbabilityTheory.entropy (Z' (i, j) - Z ((e j) i)) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (Z' (i, j)) (MeasureTheory.volume))/2 - (ProbabilityTheory.entropy (Z ((e j) i)) (MeasureTheory.volume))/2 := by
          apply IndepFun.rdist_eq <;> try fun_prop
          symm
          apply h_indep_XX_XX'.comp (φ := fun x ↦ x (e j i)) (ψ := fun x ↦ x (i, j)) <;> fun_prop
        _ = (ProbabilityTheory.entropy (Z' (i, j) - Z ((e j) i)) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (Z ((e j) i)) (MeasureTheory.volume))/2 - (ProbabilityTheory.entropy (Z ((e j) i)) (MeasureTheory.volume))/2 := by
          rw [IdentDistrib.entropy_congr hident_2]
        _ = _ := by ring
    · fun_prop
    intro x; simp [f,t,s]; aesop
  have h9 : ∑ i, (ProbabilityTheory.entropy (V i) (MeasureTheory.volume)) ≤ p.m * ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) + p.m * k := calc
    _ ≤ ∑ i, ((ProbabilityTheory.entropy (∑ j, X j) (MeasureTheory.volume)) + ∑ j, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume))) := by
      apply Finset.sum_le_sum; intro i _; exact h8 i
    _ ≤ p.m * (ProbabilityTheory.entropy (∑ j, X j) (MeasureTheory.volume)) + ∑ j, ∑ i, (rdist (X' (i, j)) (X' (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]; simp
    _ = (∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) + p.m * k) + ∑ j:Fin p.m, ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      congr
      · have : k = (multiDist (fun _ ↦ hΩ) X) := rfl
        rw [this, multiDist_indep _ _ h_indep]
        · field_simp; ring
        fun_prop
      ext j
      obtain ⟨e, he⟩ := hperm j
      convert Equiv.sum_comp e _ with i _
      apply IdentDistrib.rdist_congr <;> exact .comp (u := fun x ↦ x i) he (by fun_prop)
    _ = _ := by simp; abel
  have h10 : I₀/p.η ≤ 2 * p.m * ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + p.m * k := by linarith
  have h11 : ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 2 * p.m * k := by
    convert multidist_ruzsa_II hm _ _ _ hX _ <;> try infer_instance
  calc
    _ ≤ p.η * (2 * p.m * ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + p.m * k) := by rwa [←div_le_iff₀' (by positivity)]
    _ ≤ p.η * (2 * p.m * (2 * p.m * k) + p.m * k) := by gcongr
    _ = _ := by ring
end MartonFile41
section MartonFile42
open MeasureTheory ProbabilityTheory Set
open scoped Pointwise
section AnalyzeMinimizer
variable {G Ωₒ : Type} [MeasurableFinGroup G] [hΩ₀ : MeasureSpace Ωₒ] {p : multiRefPackage G Ωₒ}
  {Ω : Fin p.m → Type}
  (hΩ : ∀ i, MeasureSpace (Ω i)) {X : ∀ i, Ω i → G} (h_min : multiTauMinimizes p Ω hΩ X)
  (hΩ_prob : ∀ i, IsProbabilityMeasure (hΩ i).volume) (hX_mes : ∀ i, Measurable (X i))
variable {Ω' : Type} {Y : Fin p.m × Fin p.m → Ω' → G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q_eq (j : Fin p.m) : (fun j ↦ ∑ i, Y (i, j)) j = ∑ i, Y (i, j) := by rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_of_z_eq_zero :(∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) + (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) + (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) = 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← add_zsmul, ← add_zsmul]
  convert zero_zsmul ?_
  simp
variable [hΩ' : MeasureSpace Ω'] [hΩ'_prob : IsProbabilityMeasure hΩ'.volume]
  (h_mes : ∀ i j, Measurable (Y (i, j))) (h_indep : iIndepFun Y)
  (hident : ∀ i j, IdentDistrib (Y (i, j)) (X i))
include h_mes h_indep in
omit hΩ'_prob in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma indep_yj (j : Fin p.m) : iIndepFun (fun i ↦ Y (i, j)) := by
  let S : Fin p.m → Finset (Fin p.m × Fin p.m) := fun i ↦ {(i,j)}
  let φ : (i:Fin p.m) → ((_: S i) → G) → G := fun i x ↦ x ⟨(i,j), by simp [S]⟩
  convert iIndepFun.finsets_comp S _ h_indep (by fun_prop) φ (by fun_prop) with i ω
  rw [Finset.pairwiseDisjoint_iff]; rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
  simp [S] at hij; omega
include h_mes h_indep hident h_min in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_information_le_t_12 : (ProbabilityTheory.condMutualInfo (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (∑ i, ∑ j, Y (i, j)) (MeasureTheory.volume)) ≤ p.m * (4*p.m+1) * p.η * ((multiDist hΩ X)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  let zero : Fin p.m := ⟨0, by linarith [hm]⟩
  have hindep_j (j: Fin p.m) : iIndepFun (fun i ↦ Y (i, j)) := indep_yj h_mes h_indep j
  have := mutual_information_le (by fun_prop) (hindep_j zero) ?_ h_mes h_indep ?_
  · have k_eq : ((multiDist hΩ X)) = (multiDist (fun x ↦ hΩ') (fun i ω ↦ Y (i, zero) ω)) := by
      apply multiDist_copy; intro i; exact (hident i zero).symm
    rw [←k_eq, condMutualInfo_comm] at this
    · refine .trans ?_ this
      convert! condMutual_comp_comp_le _ _ _ _ (fun (x: Fin p.m → G) ↦ ∑ i, i.val • x i)
        (fun (x: Fin p.m → G) ↦ ∑ i, i.val • x i) _
      with ω <;> try infer_instance
      all_goals try fun_prop
      · ext ω; simp [Finset.smul_sum]
      · ext ω
        simp only [natCast_zsmul, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
          Finset.smul_sum]
        rw [Finset.sum_comm]
      simp
    all_goals try fun_prop
  · apply multiTauMinimizes_of_ident p _ _ _ h_min
    intro i; exact (hident i zero).symm
  intro j; use Equiv.refl _
  apply IdentDistrib.iprodMk _ hΩ'_prob hΩ'_prob (hindep_j j) (hindep_j zero)
  intro i
  exact (hident i j).trans (hident i zero).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma torsion_mul_eq {i j : ℤ} (x : G) (h : i ≡ j [ZMOD p.m]) : i • x = j • x := by
  rw [Int.modEq_iff_add_fac] at h
  obtain ⟨t, rfl⟩ := h
  simp [add_smul, mul_comm, mul_zsmul, p.htorsion]
include h_mes h_indep hident h_min in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_information_le_t_23 : (ProbabilityTheory.condMutualInfo (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) (∑ i, ∑ j, Y (i, j)) (MeasureTheory.volume)) ≤ p.m * (4*p.m+1) * p.η * ((multiDist hΩ X)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst8 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  have _ : NeZero p.m := by rw [neZero_iff]; linarith
  let zero : Fin p.m := ⟨0, by linarith [hm]⟩
  let X' : Fin p.m × Fin p.m → Ω' → G := fun (i, j) ω ↦ Y (i-j, j) ω
  have hX'_indep : iIndepFun X' := by
    let S : Fin p.m × Fin p.m → Finset (Fin p.m × Fin p.m) := fun (i,j) ↦ {(i-j,j)}
    let φ : (q:Fin p.m × Fin p.m) → ((_: S q) → G) → G := fun q x ↦ x ⟨(q.1-q.2,q.2), by simp [S]⟩
    convert iIndepFun.finsets_comp S _ h_indep (by fun_prop) φ (by fun_prop) with i ω
    rw [Finset.pairwiseDisjoint_iff]; rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ ⟨⟨i₀, j₀⟩, hij⟩
    simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq, S] at hij
    obtain ⟨⟨rfl, rfl⟩, h1, rfl⟩ := hij
    simpa using h1
  have hindep_j (j: Fin p.m) : iIndepFun (fun i ↦ X' (i, j)) := by
    let S : Fin p.m → Finset (Fin p.m × Fin p.m) := fun i ↦ {(i,j)}
    let φ : (i:Fin p.m) → ((_: S i) → G) → G := fun i x ↦ x ⟨(i,j), by simp [S]⟩
    convert iIndepFun.finsets_comp S _ hX'_indep (by fun_prop) φ (by fun_prop) with i ω
    rw [Finset.pairwiseDisjoint_iff]; rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
    simp [S] at hij; omega
  have := mutual_information_le (by fun_prop) (indep_yj h_mes h_indep zero) ?_ (by fun_prop)
    hX'_indep ?_
  · have k_eq : ((multiDist hΩ X)) = (multiDist (fun x ↦ hΩ') (fun i ω ↦ Y (i, zero) ω)) := by
      apply multiDist_copy; intro i; exact (hident i zero).symm
    rw [←k_eq] at this
    apply LE.le.trans _ this
    convert! condMutual_comp_comp_le _ _ _ _ (fun (x: Fin p.m → G) ↦ ∑ i, i.val • x i)
      (fun (x: Fin p.m → G) ↦ -∑ i, i.val • x i) _
      with ω <;> try infer_instance
    all_goals try fun_prop
    · ext ω
      simp only [natCast_zsmul, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
        Finset.smul_sum, X']
      nth_rewrite 1 [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      symm; convert Equiv.sum_comp (Equiv.subRight j) _ with i _
      simp
    · ext ω
      simp only [Finset.sum_apply, Pi.smul_apply, ← Finset.sum_neg_distrib, Function.comp_apply,
        Finset.smul_sum, X']
      nth_rewrite 1 [Finset.sum_comm]; nth_rewrite 2 [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      symm; convert Equiv.sum_comp (Equiv.subRight j) _ with i _
      simp only [← natCast_zsmul, Equiv.subRight_apply]
      rw [← neg_zsmul]
      apply torsion_mul_eq (p := p)
      simp only [Proof82FinSub, Fin.is_le', Nat.cast_sub, Int.emod_def, neg_sub,
        Int.modEq_iff_add_fac]
      use ((↑p.m - ↑↑j + ↑↑i) / ↑p.m) - 1
      ring
    simp only [Finset.sum_apply, X']
    nth_rewrite 1 [Finset.sum_comm]
    nth_rewrite 2 [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    convert Equiv.sum_comp (Equiv.subRight i) _ with j _
    simp
  · apply multiTauMinimizes_of_ident p _ _ _ h_min
    intro i; exact (hident i zero).symm
  intro j; use Equiv.subRight j
  apply IdentDistrib.iprodMk _ hΩ'_prob hΩ'_prob (hindep_j j)
  · exact iIndepFun.precomp (Equiv.injective (Equiv.subRight j)) (indep_yj h_mes h_indep zero)
  intro i
  exact (hident (i-j) j).trans (hident (i-j) zero).symm
include h_mes h_indep hident h_min in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_information_le_t_13 : (ProbabilityTheory.condMutualInfo (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) (∑ i, ∑ j, Y (i, j)) (MeasureTheory.volume)) ≤ p.m * (4*p.m+1) * p.η * ((multiDist hΩ X)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst8 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  have _ : NeZero p.m := by rw [neZero_iff]; linarith
  let zero : Fin p.m := ⟨0, by linarith [hm]⟩
  let X' : Fin p.m × Fin p.m → Ω' → G := fun (i, j) ω ↦ Y (i, j-i) ω
  have hX'_indep : iIndepFun X' := by
    let S : Fin p.m × Fin p.m → Finset (Fin p.m × Fin p.m) := fun (i,j) ↦ {(i,j-i)}
    let φ : (q:Fin p.m × Fin p.m) → ((_: S q) → G) → G := fun q x ↦ x ⟨(q.1,q.2-q.1), by simp [S]⟩
    convert iIndepFun.finsets_comp S _ h_indep (by fun_prop) φ (by fun_prop) with i ω
    rw [Finset.pairwiseDisjoint_iff]; rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ ⟨⟨i₀, j₀⟩, hij⟩
    simp only [Finset.mem_inter, Finset.mem_singleton, Prod.mk.injEq, S] at hij
    obtain ⟨⟨rfl, rfl⟩, rfl, h2⟩ := hij
    simpa using h2
  have hindep_j (j: Fin p.m) : iIndepFun (fun i ↦ X' (i, j)) := by
    let S : Fin p.m → Finset (Fin p.m × Fin p.m) := fun i ↦ {(i,j)}
    let φ : (i:Fin p.m) → ((_: S i) → G) → G := fun i x ↦ x ⟨(i,j), by simp [S]⟩
    convert iIndepFun.finsets_comp S _ hX'_indep (by fun_prop) φ (by fun_prop) with i ω
    rw [Finset.pairwiseDisjoint_iff]; rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
    simp [S] at hij; omega
  have hindep_yj (j: Fin p.m) : iIndepFun (fun i ↦ Y (i, j)) := indep_yj h_mes h_indep j
  have := mutual_information_le (by fun_prop) (hindep_yj zero) ?_ (by fun_prop) hX'_indep ?_
  · have k_eq : ((multiDist hΩ X)) = (multiDist (fun x ↦ hΩ') (fun i ω ↦ Y (i, zero) ω)) := by
      apply multiDist_copy; intro i; exact (hident i zero).symm
    rw [←k_eq,condMutualInfo_comm (by fun_prop) (by fun_prop)] at this
    refine .trans ?_ this
    convert! condMutual_comp_comp_le _ _ _ _ (fun (x: Fin p.m → G) ↦ ∑ i, i.val • x i)
      (fun (x: Fin p.m → G) ↦ -∑ i, i.val • x i) _ with ω <;> try infer_instance
    all_goals try fun_prop
    · ext ω
      simp only [natCast_zsmul, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
        Finset.smul_sum, X']
      congr! 1 with j
      symm; convert Equiv.sum_comp (Equiv.subRight j) _ with i _
      simp
    · ext ω
      simp only [Finset.sum_apply, Pi.smul_apply, ← Finset.sum_neg_distrib, Function.comp_apply,
        Finset.smul_sum, X']
      nth_rewrite 2 [Finset.sum_comm]
      congr! 1 with j _
      symm; convert Equiv.sum_comp (Equiv.subRight j) _ with i _
      simp only [← natCast_zsmul, Equiv.subRight_apply]
      rw [←neg_zsmul]
      apply torsion_mul_eq (p := p)
      simp only [Proof82FinSub, Fin.is_le', Nat.cast_sub, Int.emod_def,
        Int.modEq_iff_add_fac]
      use ((↑p.m - ↑↑j + ↑↑i) / ↑p.m) - 1
      ring
    simp only [Finset.sum_apply, X']
    apply Finset.sum_congr rfl; intro i _
    convert Equiv.sum_comp (Equiv.subRight i) _ with j _
    simp
  · apply multiTauMinimizes_of_ident p _ _ _ h_min
    intro i; exact (hident i zero).symm
  intro j; use Equiv.refl _
  apply IdentDistrib.iprodMk _ hΩ'_prob hΩ'_prob (hindep_j j) (hindep_yj zero)
  intro i
  exact (hident i (j-i)).trans (hident i zero).symm
include h_mes h_indep hident in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q_ident (j j' : Fin p.m) : IdentDistrib ((fun j ↦ ∑ i, Y (i, j)) j) ((fun j ↦ ∑ i, Y (i, j)) j') ℙ ℙ := by
  let f : (Fin p.m → G) → G := fun x ↦ ∑ i, x i
  convert_to IdentDistrib (f ∘ (fun ω i ↦ Y (i,j) ω)) (f ∘ (fun ω i ↦ Y (i,j') ω)) ℙ ℙ
  · ext ω; simp [f]
  · ext ω; simp [f]
  apply IdentDistrib.comp _ (by fun_prop)
  exact {
    aemeasurable_fst := by fun_prop
    aemeasurable_snd := by fun_prop
    map_eq := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)).mp,
        (iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)).mp]
      · congr 1; ext1 i
        exact ((hident i j).trans (hident i j').symm).map_eq
      · exact indep_yj h_mes h_indep j'
      exact indep_yj h_mes h_indep j
      }
include h_mes in
omit hΩ'_prob in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q_mes (j : Fin p.m) : Measurable (-((fun j ↦ ∑ i, Y (i, j)) j)) := by
  apply Measurable.neg; fun_prop
include h_mes h_indep hident in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q_dist (j j' : Fin p.m) : (rdist ((fun j ↦ ∑ i, Y (i, j)) j) (-((fun j ↦ ∑ i, Y (i, j)) j')) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 2 * ((multiDist hΩ X)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst3 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have : IdentDistrib ((fun j ↦ ∑ i, Y (i, j)) j) ((fun j ↦ ∑ i, Y (i, j)) j') ℙ ℙ := Q_ident _ h_mes h_indep hident _ _
  have hQj_mes : Measurable (-((fun j ↦ ∑ i, Y (i, j)) j')) := Q_mes h_mes _
  calc
    _ = (rdist ((fun j ↦ ∑ i, Y (i, j)) j') (-((fun j ↦ ∑ i, Y (i, j)) j')) (MeasureTheory.volume) (MeasureTheory.volume)) := IdentDistrib.rdist_congr_left (by fun_prop) this
    _ ≤ _ := by
      convert multidist_ruzsa_IV p.hm (fun i ω ↦ Y (i, j') ω) _ (by fun_prop) (inferInstance)
        using 2
      · apply multiDist_copy; intro i; convert (hident i j').symm
      exact indep_yj h_mes h_indep j'
include h_mes h_indep hident in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q_ent (j : Fin p.m) : (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) j) (MeasureTheory.volume)) = ((multiDist hΩ X)) + (↑p.m)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst3 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  rw [Q_eq, inv_mul_eq_div]
  have h1 := multiDist_indep hΩ' (fun i:Fin p.m ↦ h_mes i j) ?_
  · have h2 : (multiDist (fun x ↦ hΩ') (fun i ↦ Y (i, j))) = ((multiDist hΩ X)) := by
      apply multiDist_copy; intros; solve_by_elim
    have h3 (i:Fin p.m) : (ProbabilityTheory.entropy (Y (i, j)) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) := by
      apply IdentDistrib.entropy_congr; solve_by_elim
    simp [h2, h3] at h1
    linarith
  exact indep_yj h_mes h_indep j
include h_mes h_indep in
omit hΩ'_prob in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Q_indep {j j' : Fin p.m} (h : j ≠ j') : IndepFun ((fun j ↦ ∑ i, Y (i, j)) j) (-(fun j ↦ ∑ i, Y (i, j)) j') ℙ := by
  let T : Finset (Fin p.m × Fin p.m) := {q|q.2=j}
  let T' : Finset (Fin p.m × Fin p.m) := {q|q.2=j'}
  let φ : (T → G) → G := fun f ↦ ∑ i, f ⟨(i,j), by simp [T]⟩
  let φ' : (T' → G) → G := fun f ↦ -∑ i, f ⟨(i,j'), by simp [T']⟩
  convert iIndepFun.finsets_comp' _ h_indep (by fun_prop) (show Measurable φ by fun_prop)
    (show Measurable φ' by fun_prop) with ω ω <;> try simp [φ,φ']
  rw [Finset.disjoint_left]; rintro ⟨_, _⟩ h h'
  simp [T,T'] at h h'; order
include h_mes h_indep hident in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_of_W_le : (ProbabilityTheory.entropy (∑ i, ∑ j, Y (i, j)) (MeasureTheory.volume)) ≤ (2*p.m - 1) * ((multiDist hΩ X)) + (p.m:ℝ)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst6 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  have : NeZero p.m := ⟨by lia⟩
  calc
    _ = (ProbabilityTheory.entropy (∑ i, (fun j ↦ ∑ i, Y (i, j)) i) (MeasureTheory.volume)) := by rw [Finset.sum_comm]
    _ = (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) 0 + ∑ i ∈ .Ioi 0, (fun j ↦ ∑ i, Y (i, j)) i) (MeasureTheory.volume)) := by simp [Finset.add_sum_Ioi_eq_sum_Ici (f := (fun j ↦ ∑ i, Y (i, j)))]
    _ ≤ (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) 0) (MeasureTheory.volume)) + ∑ i ∈ .Ioi 0, ((ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) 0 + (fun j ↦ ∑ i, Y (i, j)) i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) 0) (MeasureTheory.volume))) := by
      grw [← sub_le_iff_le_add', kvm_ineq_I (Y := (fun j ↦ ∑ i, Y (i, j)))]
      · simp
      · fun_prop
      let S : Fin p.m → Finset (Fin p.m × Fin p.m) := fun j ↦ {p|p.2=j}
      let φ : (j:Fin p.m) → ((_: S j) → G) → G := fun j x ↦ ∑ i, x ⟨(i,j), by simp [S]⟩
      convert iIndepFun.finsets_comp S _ h_indep (by fun_prop) φ (by fun_prop) with i ω
      · simp [φ]
      rw [Finset.pairwiseDisjoint_iff]; rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
      simp [S] at hij; omega
    _ ≤ ((multiDist hΩ X)) + (p.m:ℝ)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) + ∑ i ∈ .Ioi (0 : Fin p.m), 2 * ((multiDist hΩ X)) := by
      gcongr with j hj
      · exact le_of_eq (Q_ent _ h_mes h_indep hident _)
      simp at hj
      have : IdentDistrib ((fun j ↦ ∑ i, Y (i, j)) 0) ((fun j ↦ ∑ i, Y (i, j)) j) ℙ ℙ := Q_ident _ h_mes h_indep hident _ _
      have hQj_mes : Measurable (-((fun j ↦ ∑ i, Y (i, j)) j)) := Q_mes h_mes _
      calc
        _ = (rdist ((fun j ↦ ∑ i, Y (i, j)) 0) (-((fun j ↦ ∑ i, Y (i, j)) j)) (MeasureTheory.volume) (MeasureTheory.volume)) := by
          rw [IndepFun.rdist_eq _ (by fun_prop) hQj_mes, entropy_neg (by fun_prop),
            ← this.entropy_congr, sub_neg_eq_add]
          · linarith
          exact Q_indep h_mes h_indep (by order)
        _ ≤ _ := Q_dist _ h_mes h_indep hident _ _
    _ = _ := by
      have : (p.m-1:ℕ) = (p.m:ℝ)-(1:ℝ) := by norm_cast; grind
      simp [this]; ring
omit hΩ'_prob hΩ' in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Z2_eq : (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) = ∑ j ∈ Finset.univ.erase ⟨0, by linarith [p.hm]⟩, j.val • (fun j ↦ ∑ i, Y (i, j)) j := calc
  _ = ∑ j, j.val • (fun j ↦ ∑ i, Y (i, j)) j := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; simp [← Finset.smul_sum]
  _ = ∑ j ∈ Finset.univ.erase ⟨0, by linarith [p.hm]⟩, j.val • (fun j ↦ ∑ i, Y (i, j)) j := by
    symm; apply Finset.sum_erase; simp
include h_mes h_indep hident in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_of_Z_two_le : (ProbabilityTheory.entropy (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) ≤ (8 * p.m^2 - 16 * p.m + 1) * ((multiDist hΩ X)) + (p.m:ℝ)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  let zero : Fin p.m := ⟨0, by linarith [hm]⟩
  let one : Fin p.m := ⟨1, by linarith [hm]⟩
  let Y' : Fin p.m → Ω' → G := fun i ω ↦ i.val • (fun j ↦ ∑ i, Y (i, j)) i ω
  have : Y' one = (fun j ↦ ∑ i, Y (i, j)) one := by ext; simp [one, Y']
  calc
    _ = (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one + ∑ i ∈ .Ioi one, i.val • ((fun j ↦ ∑ i, Y (i, j)) i)) (MeasureTheory.volume)) := by
      congr
      calc
        _ = ∑ j ∈ Finset.univ.erase zero, j.val • (fun j ↦ ∑ i, Y (i, j)) j  := Z2_eq
        _ = _ := by
          symm; rw [add_comm, ←this]
          convert! Finset.sum_erase_add _ _ _ using 3 <;> try infer_instance
          · ext ⟨_, _⟩; simp [zero, one]; omega
          simp [one, zero]
    _ ≤ (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one) (MeasureTheory.volume)) + ∑ i ∈ .Ioi one, ((ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one + i.val • ((fun j ↦ ∑ i, Y (i, j)) i)) (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one) (MeasureTheory.volume))) := by
      rw [←sub_le_iff_le_add']
      simp_rw [←this]
      convert! kvm_ineq_I (s := .Ioi one) _ _ _ using 1 <;> try infer_instance
      · simp
      · fun_prop
      let S : Fin p.m → Finset (Fin p.m × Fin p.m) := fun j ↦ {p|p.2=j}
      let φ : (j:Fin p.m) → ((_: S j) → G) → G := fun j x ↦ j.val • ∑ i, x ⟨(i,j), by simp [S]⟩
      convert iIndepFun.finsets_comp S _ h_indep (by fun_prop) φ (by fun_prop) with i ω
      · simp [φ, Y']
      rw [Finset.pairwiseDisjoint_iff]; rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
      simp [S] at hij; omega
    _ ≤ (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one) (MeasureTheory.volume)) + ∑ i ∈ .Ioi one, 4 * p.m * (2 * ((multiDist hΩ X))) := by
      gcongr with i hi
      have hQi_mes : Measurable (-((fun j ↦ ∑ i, Y (i, j)) i)) := Q_mes h_mes _
      calc
        _ = (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one - (i.val:ℤ) • -((fun j ↦ ∑ i, Y (i, j)) i)) (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) one) (MeasureTheory.volume)):= by simp
        _ ≤ 4 * |(i.val:ℤ)| * (rdist ((fun j ↦ ∑ i, Y (i, j)) one) (-((fun j ↦ ∑ i, Y (i, j)) i)) (MeasureTheory.volume) (MeasureTheory.volume)) := by
          convert ent_sub_zsmul_sub_ent_le _ _ _ <;> try infer_instance
          all_goals try fun_prop
          simp at hi; exact Q_indep h_mes h_indep (by order)
        _ ≤ _ := by
          gcongr
          · exact rdist_nonneg (by fun_prop) (by fun_prop)
          · simp
          exact Q_dist _ h_mes h_indep hident _ _
    _ ≤ ((multiDist hΩ X)) + (p.m:ℝ)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) + ∑ i ∈ .Ioi one, 4 * p.m * (2 * ((multiDist hΩ X))) := by
      gcongr; exact le_of_eq (Q_ent _ h_mes h_indep hident _)
    _ = _ := by
      have : ↑(p.m - 1 - 1) = (p.m - 1 - 1 : ℝ) := by
        norm_cast; rw [Int.subNatNat_of_le (by omega)]; omega
      simp [one, this]; ring
include h_mes h_indep hident in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_of_W_Z_two_le : (ProbabilityTheory.mutualInfo (∑ i, ∑ j, Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) ≤ 2 * (p.m-1) * ((multiDist hΩ X)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst7 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  rw [mutualInfo_eq_entropy_sub_condEntropy (by fun_prop) (by fun_prop)]
  have hm := p.hm
  let zero : Fin p.m := ⟨0, by linarith [hm]⟩
  have h1 := entropy_of_W_le _ h_mes h_indep hident
  have h2 : (ProbabilityTheory.condEntropy (∑ i, ∑ j, Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) ≥ (ProbabilityTheory.entropy ((fun j ↦ ∑ i, Y (i, j)) zero) (MeasureTheory.volume)) := calc
    _ ≥ (ProbabilityTheory.condEntropy (∑ i, ∑ j, Y (i, j)) (fun ω (i : Finset.univ.erase zero) ↦ (fun j ↦ ∑ i, Y (i, j)) (i.val) ω) (MeasureTheory.volume)) := by
      let f : (Finset.univ.erase zero → G) → G := fun x ↦ ∑ j, j.val.val • (x j)
      convert condEntropy_comp_ge _ _ _ f <;> try infer_instance
      · ext ω; simp only [Z2_eq, f]
        simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply]
        convert Finset.sum_subtype _ _ _
        simp [zero]
      all_goals fun_prop
    _ = (ProbabilityTheory.condEntropy ((fun j ↦ ∑ i, Y (i, j)) zero) (fun ω (i : Finset.univ.erase zero) ↦ (fun j ↦ ∑ i, Y (i, j)) (i.val) ω) (MeasureTheory.volume)) := by
      let f : (Finset.univ.erase zero → G) → G → G := fun x y ↦ y + ∑ j, x j
      convert condEntropy_of_injective _ _ _ f _ with ω <;> try infer_instance
      all_goals try fun_prop
      · simp only [Finset.sum_apply, Finset.univ_eq_attach, f]
        rw [Finset.sum_comm]
        symm
        convert Finset.add_sum_erase (a := zero) _ _ _
        · rfl
        · convert Finset.sum_attach _ _; rfl
        simp
      intro _ _ _ h; simpa [f] using h
    _ = _ := by
      apply IndepFun.condEntropy_eq_entropy _ (by fun_prop) (by fun_prop)
      let T : Finset (Fin p.m × Fin p.m) := {q|q.2=zero}
      let T' : Finset (Fin p.m × Fin p.m) := Tᶜ
      let φ : (T → G) → G := fun f ↦ ∑ i, f ⟨(i,zero), by simp [T]⟩
      let φ' (f : T' → G) (j : Finset.univ.erase zero) : G :=
        ∑ i, f ⟨(i, j), by obtain ⟨j, hj⟩ := j;  simpa [T, T'] using hj⟩
      convert iIndepFun.finsets_comp' _ h_indep (by fun_prop) (show Measurable φ by fun_prop)
        (show Measurable φ' by fun_prop) with ω ω <;> try simp [φ,φ']
      simp [T', disjoint_compl_right]
  have h3 := Q_ent _ h_mes h_indep hident zero
  linarith
include h_mes h_indep hident hΩ_prob hX_mes in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_of_conditional_distance_le : ∑ i, (condRuzsaDist' (X i) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (∑ i, ∑ j, Y (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 4 * (p.m^3 - p.m^2)*((multiDist hΩ X)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have hm := p.hm
  let zero : Fin p.m := ⟨0, by linarith [hm]⟩
  let one : Fin p.m := ⟨1, by linarith [hm]⟩
  have hm_2 : (p.m:ℝ) ≥ 2 := by norm_cast
  have hm_pos' : 2*(p.m:ℝ)-1 > 0 := by linarith
  have hk : ((multiDist hΩ X)) ≥ 0 := multiDist_nonneg _ hΩ_prob _ hX_mes
  calc
    _ ≤ ∑ i, ((rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + ((ProbabilityTheory.entropy (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)))/ 2 + (p.m-1) * ((multiDist hΩ X))) := by
      apply Finset.sum_le_sum; intro i _; calc
        _ ≤ (rdist (X i) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume) (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo (∑ i, ∑ j, Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) / 2 := by
          rw [mutualInfo_comm]
          convert condRuzsaDist_le' _ _ _ _ _ <;> try infer_instance
          all_goals fun_prop
        _ ≤ ((rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + ((ProbabilityTheory.entropy (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) / 2) + (2*(p.m-1) * ((multiDist hΩ X)))/2 := by
          gcongr
          · rw [div_eq_inv_mul]
            let i₀ : Fin p.m × Fin p.m := (i, zero)
            let i₁ : Fin p.m × Fin p.m := (i, one)
            let Y' : Fin p.m × Fin p.m → Ω' → G := fun q ↦ if q = i₀ then Y q else q.2.val • Y q
            have h_mes_Y' (q: Fin p.m × Fin p.m) : Measurable (Y' q) := by
              by_cases h : q = i₀ <;> simp [Y', h] <;> fun_prop
            let s : Finset (Fin p.m × Fin p.m) := Finset.erase {q | q.2 ≠ zero} i₁
            have hs₀: i₀ ∉ s := by simp [s, i₀]
            have hs₁: i₁ ∉ s := by simp [s, i₁]
            have h01: i₀ ≠ i₁ := by simp [i₀, i₁,zero,one]
            have : (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) = Y' i₁ + ∑ p ∈ s, Y' p := by
              simp_rw [Z2_eq, Finset.smul_sum]; rw [Finset.sum_comm]
              calc
                _ = ∑ q ∈ Finset.univ ×ˢ (Finset.univ.erase zero), q.2.val • Y q := by
                  symm; convert Finset.sum_product _ _ _
                _ = ∑ q ∈ Finset.univ ×ˢ (Finset.univ.erase zero), Y' q := by
                  apply Finset.sum_congr rfl; intro ⟨i, j⟩ hq
                  simp [Y',i₀] at hq ⊢; tauto
                _ = _ := by
                  symm; convert Finset.add_sum_erase _ _ _
                  · ext ⟨i,j⟩; simp
                  simp [i₁, zero, one]
            rw [this]
            have hident₀ : IdentDistrib (Y' i₀) (X i) ℙ ℙ := by
              convert hident i zero using 1
              simp [Y', i₀]
            have hident₁ : IdentDistrib (Y' i₁) (X i) ℙ ℙ := by
              convert hident i one using 1
              simp [Y', i₁,i₀,one,zero]
            rw [← hident₁.entropy_congr, ← hident₀.rdist_congr hident₁,
              ← hident₀.rdist_congr (.refl (by fun_prop))]
            convert kvm_ineq_III hs₀ hs₁ h01 Y' h_mes_Y' _
            let S : Fin p.m × Fin p.m → Finset (Fin p.m × Fin p.m) := fun q ↦ {q}
            let φ : (q:Fin p.m × Fin p.m) → ((_: S q) → G) → G :=
              fun q x ↦ if q = i₀ then x ⟨q, by simp [S]⟩ else q.2.val • x ⟨q, by simp [S]⟩
            convert iIndepFun.finsets_comp S _ h_indep (by fun_prop) φ (by fun_prop) with q ω
            · by_cases h : q = i₀ <;> simp [φ,Y',h]
            rw [Finset.pairwiseDisjoint_iff]; rintro _ _ _ _ ⟨⟨_, _⟩, hij⟩
            simp [S] at hij; grind
          exact mutual_of_W_Z_two_le _ h_mes h_indep hident
        _ = _ := by ring
    _ = ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + p.m * (ProbabilityTheory.entropy (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (MeasureTheory.volume)) / 2 - (∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) / 2 + p.m * (p.m -1) * ((multiDist hΩ X)) := by
      simp [Finset.sum_add_distrib, ←Finset.sum_div, Finset.sum_sub_distrib, sub_div]; ring
    _ ≤ ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + p.m * ((8 * p.m^2 - 16 * p.m + 1) * ((multiDist hΩ X)) + (p.m:ℝ)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)))/2
          - (∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) / 2  + p.m * (p.m -1) * ((multiDist hΩ X)) := by
      gcongr; exact entropy_of_Z_two_le _ h_mes h_indep hident
    _ = ∑ i, (rdist (X i) (X i) (MeasureTheory.volume) (MeasureTheory.volume)) + p.m * (8 * p.m^2 - 16 * p.m + 1) * ((multiDist hΩ X)) / 2 + p.m * (p.m -1) * ((multiDist hΩ X)):= by
      field_simp; ring
    _ ≤ 2*p.m*((multiDist hΩ X)) + p.m * (8 * p.m^2 - 16 * p.m + 1) * ((multiDist hΩ X)) / 2 + p.m * (p.m -1) * ((multiDist hΩ X)) := by
      gcongr
      exact multidist_ruzsa_II p.hm _ hΩ_prob _ hX_mes (inferInstance)
    _ = 4 * (p.m^3 - p.m^2) * ((multiDist hΩ X)) - 3 * p.m * (2*p.m - 1) * ((multiDist hΩ X)) /2 := by ring
    _ ≤ _ := by simp; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pigeonhole {G : Type} [MeasureSpace G] [IsProbabilityMeasure (ℙ : Measure G)] [Finite G]
    [MeasurableSingletonClass G] (f : G → ℝ) : ∃ x, f x ≤ ∫ (z : G), f z ∧ ℙ {x} ≠ 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  cases nonempty_fintype G
  set I := ∫ (z : G), f z with hI
  simp only [Integrable.of_finite, integral_fintype, smul_eq_mul] at hI
  by_contra!
  have hI': ∑ x, (ℙ:Measure G).real {x} * f x > ∑ x, (ℙ:Measure G).real {x} * I := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : I ≤ f i
      · gcongr
      specialize this i (by order)
      rw [←measureReal_eq_zero_iff] at this
      simp [this]
    have : ∑ x, (ℙ:Measure G).real {x} = 1 := by simp
    replace : ∃ x, (ℙ:Measure G).real {x} ≠ 0 := by contrapose! this; simp [this]
    obtain ⟨x, hx⟩ := this
    use x, by simp
    gcongr; contrapose! hx
    specialize this x hx; simpa [measureReal_eq_zero_iff] using this
  simp [←Finset.sum_mul, sum_measureReal_singleton] at hI'
  order
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_of_U_add_le {G : Type} [MeasurableFinGroup G] {Ω : Type} [hΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {T₁ T₂ T₃ : Ω → G} (hsum : T₁ + T₂ + T₃ = 0)
    (hmes₁ : Measurable T₁) (hmes₂ : Measurable T₂) (hmes₃ : Measurable T₃) {n : ℕ}
    {Ω' : Fin n → Type} (hΩ' : ∀ i, MeasureSpace (Ω' i)) [∀ i, IsProbabilityMeasure (hΩ' i).volume]
    {Y : ∀ i, (Ω' i) → G} (hY : ∀ i, Measurable (Y i)) {α : ℝ} (hα : α > 0) :
    ∃ (Ω'' : Type) (hΩ'': MeasureSpace Ω'') (U: Ω'' → G),
      IsProbabilityMeasure hΩ''.volume ∧ Measurable U ∧
        (rdist U U (MeasureTheory.volume) (MeasureTheory.volume)) + α * ∑ i, (rdist (Y i) U (MeasureTheory.volume) (MeasureTheory.volume)) ≤
          (2 + α * n / 2) * ((ProbabilityTheory.mutualInfo T₁ T₂ (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo T₁ T₃ (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo T₂ T₃ (MeasureTheory.volume))) + α * ∑ i, (rdist (Y i) T₂ (MeasureTheory.volume) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  let δ := (ProbabilityTheory.mutualInfo T₁ T₂ (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo T₁ T₃ (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo T₂ T₃ (MeasureTheory.volume))
  have h1 := ent_bsg (μ := ℙ) hmes₁ hmes₂
  have h₁₂ : (ProbabilityTheory.mutualInfo T₁ T₂ (MeasureTheory.volume)) = (ProbabilityTheory.entropy T₁ (MeasureTheory.volume)) + (ProbabilityTheory.entropy T₂ (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((Proof82Pair (T₁) (T₂))) (MeasureTheory.volume)) := mutualInfo_def _ _ _
  have h₁₃ : (ProbabilityTheory.mutualInfo T₁ T₃ (MeasureTheory.volume)) = (ProbabilityTheory.entropy T₁ (MeasureTheory.volume)) + (ProbabilityTheory.entropy T₃ (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((Proof82Pair (T₁) (T₃))) (MeasureTheory.volume)) := mutualInfo_def _ _ _
  have h₂₃ : (ProbabilityTheory.mutualInfo T₂ T₃ (MeasureTheory.volume)) = (ProbabilityTheory.entropy T₂ (MeasureTheory.volume)) + (ProbabilityTheory.entropy T₃ (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((Proof82Pair (T₂) (T₃))) (MeasureTheory.volume)) := mutualInfo_def _ _ _
  have h₃_neg : (ProbabilityTheory.entropy (T₁+T₂) (MeasureTheory.volume)) = (ProbabilityTheory.entropy T₃ (MeasureTheory.volume)) := by
    rw [← entropy_neg (by fun_prop)]; congr; rwa [← add_eq_zero_iff_neg_eq]
  have h₁₃_eq : (ProbabilityTheory.entropy ((Proof82Pair (T₁) (T₃))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair (T₁) (T₂))) (MeasureTheory.volume)) := by
    rw [←entropy_add_right', ←entropy_neg_right] <;> try fun_prop
    congr!; rw [←add_eq_zero_iff_neg_eq, ←hsum]; abel
  have h₂₃_eq : (ProbabilityTheory.entropy ((Proof82Pair (T₁) (T₃))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair (T₂) (T₃))) (MeasureTheory.volume)) := by
    rw [←entropy_add_left', ←entropy_neg_left] <;> try fun_prop
    congr!; rw [←add_eq_zero_iff_neg_eq, ←hsum]; abel
  let _hG : MeasureSpace G := ⟨Measure.map (T₁ + T₂) ℙ⟩
  have : IsProbabilityMeasure (ℙ : Measure G) :=
    (inferInstance : IsProbabilityMeasure (Measure.map (T₁ + T₂) (ℙ : Measure Ω)))
  change
    ∫ x, (fun z ↦ (rdist T₁ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}]))) x ≤
      3 * (ProbabilityTheory.mutualInfo T₁ T₂ (MeasureTheory.volume)) + 2 * (ProbabilityTheory.entropy (T₁ + T₂) (MeasureTheory.volume)) - (ProbabilityTheory.entropy T₁ (MeasureTheory.volume)) - (ProbabilityTheory.entropy T₂ (MeasureTheory.volume)) at h1
  replace h1 : ∫ z, 2 * (rdist T₁ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) ≤ 2 * δ := by
    rw [MeasureTheory.integral_const_mul]
    dsimp [δ]
    linarith only [h1, h₁₂, h₁₃, h₂₃, h₃_neg, h₁₃_eq, h₂₃_eq]
  replace h1 : ∫ (z : G), (rdist T₂ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) ≤ 2 * δ := by
    apply LE.le.trans _ h1
    apply integral_mono <;> try apply MeasureTheory.Integrable.of_finite
    intro z
    by_cases h : ℙ ( (T₁+T₂) ⁻¹' {z} ) = 0
    · simp [cond_eq_zero_of_meas_eq_zero h, rdist_def, entropy_zero_measure]
    have : IsProbabilityMeasure ℙ[|(T₁ + T₂) ⁻¹' {z}] := cond_isProbabilityMeasure h
    calc
      _ ≤ (rdist T₂ T₁ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) +
           (rdist T₁ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) :=
        rdist_triangle (by fun_prop) (by fun_prop) (by fun_prop)
      _ ≤ (rdist T₁ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) +
            (rdist T₁ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁+ T₂) ⁻¹' {z}])) := by rw [rdist_symm]
      _ = _ := by ring
  have h2 (i:Fin n): ∫ (z : G), (rdist (Y i) T₂ ℙ (ℙ[|(T₁ + T₂) ⁻¹' {z}])) ≤ (rdist (Y i) T₂ (MeasureTheory.volume) (MeasureTheory.volume)) + δ/2 := calc
    _ = (condRuzsaDist' (Y i) T₂ T₃ (MeasureTheory.volume) (MeasureTheory.volume)) := by
      rw [condRuzsaDist'_eq_sum', integral_fintype .of_finite] <;> try fun_prop
      classical
      trans ∑ x ∈ -Finset.univ, (ℙ:Measure G).real {x} • (rdist (Y i) T₂ ℙ (ℙ[|(T₁ + T₂) ⁻¹' {x}]))
      · simp
      rw [Finset.sum_neg_index]
      apply Finset.sum_congr rfl; intro x
      have : (T₁ + T₂) ⁻¹' {-x} = T₃ ⁻¹' {x} := by
        rw [add_eq_zero_iff_eq_neg] at hsum; rw [hsum]
        ext ω; simp
      unfold _hG
      simp only [Finset.mem_univ, smul_eq_mul, forall_const]
      rw [map_measureReal_apply, this]
      · fun_prop
      measurability
    _ ≤ (rdist (Y i) T₂ (MeasureTheory.volume) (MeasureTheory.volume)) + (ProbabilityTheory.mutualInfo T₂ T₃ (MeasureTheory.volume))/2 := by
      convert condRuzsaDist_le' _ _ _ _ _ <;> try infer_instance
      all_goals fun_prop
    _ ≤ (rdist (Y i) T₂ (MeasureTheory.volume) (MeasureTheory.volume)) + δ / 2 := by
      gcongr
      have : (ProbabilityTheory.mutualInfo T₁ T₂ (MeasureTheory.volume)) ≥ 0 := by apply mutualInfo_nonneg <;> try fun_prop
      have : (ProbabilityTheory.mutualInfo T₁ T₃ (MeasureTheory.volume)) ≥ 0 := by apply mutualInfo_nonneg <;> try fun_prop
      linarith
  set F : G → ℝ := fun z ↦ (rdist T₂ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) +
      α * ∑ i, (rdist (Y i) T₂ ℙ (ℙ[|(T₁ + T₂) ⁻¹' {z}]))
  have h3 : ∫ (z : G), F z ≤ 2 * δ + α * ∑ i, (rdist (Y i) T₂ (MeasureTheory.volume) (MeasureTheory.volume)) + α * n * δ / 2:= calc
    _ = ∫ (z : G), (rdist T₂ T₂ (ℙ[|(T₁ + T₂) ⁻¹' {z}]) (ℙ[|(T₁ + T₂) ⁻¹' {z}])) ∂ℙ +
        α * ∑ i, ∫ (z : G), (rdist (Y i) T₂ ℙ (ℙ[|(T₁ + T₂) ⁻¹' {z}])) := by
      rw [integral_add, integral_const_mul,integral_finsetSum] <;> try intros
      all_goals apply MeasureTheory.Integrable.of_finite
    _ ≤ _ := by
      rw [add_assoc]; gcongr; calc
        _ ≤ α * ∑ i, ((rdist (Y i) T₂ (MeasureTheory.volume) (MeasureTheory.volume)) + δ/2) := by
          gcongr with i; exact h2 i
        _ = _ := by
          simp [Finset.sum_add_distrib]; ring
  obtain ⟨z, hz, hpos⟩ := pigeonhole F
  replace h3 := hz.trans h3
  use Ω, ⟨ℙ[|(T₁ + T₂) ⁻¹' {z}]⟩, T₂
  refine ⟨?_, ?_, ?_⟩
  · apply cond_isProbabilityMeasure
    convert hpos
    unfold _hG
    dsimp
    rw [Measure.map_apply (by fun_prop) (by measurability)]
  · fun_prop
  convert! h3 using 1
  ring
include h_mes h_indep hident h_min hΩ hΩ_prob hX_mes in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma k_eq_zero (hη_eq : p.η = 1 / (32 * p.m ^ 3)) : ((multiDist hΩ X)) = 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst7 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  let hm := p.hm
  let hη := p.hη
  let zero : Fin p.m := ⟨0, by linarith only [hm]⟩
  let δ (w : G) : ℝ :=
    (ProbabilityTheory.mutualInfo (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}])) + (ProbabilityTheory.mutualInfo (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) (ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}])) + (ProbabilityTheory.mutualInfo (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) (ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}]))
  have hδ_int : ∫ w, δ w ∂(Measure.map (∑ i, ∑ j, Y (i, j)) ℙ) ≤ 3*p.m*(4*p.m+1)*p.η*((multiDist hΩ X)) := by
    unfold δ
    rw [integral_add, integral_add] <;> try apply Integrable.of_finite
    simp_rw [←condMutualInfo_eq_integral_mutualInfo]
    calc
      _ ≤ p.m * (4*p.m+1) * p.η * ((multiDist hΩ X)) + p.m * (4*p.m+1) * p.η * ((multiDist hΩ X)) + p.m * (4*p.m+1) * p.η * ((multiDist hΩ X)) := by
        gcongr
        · exact mutual_information_le_t_12 hΩ h_min h_mes h_indep hident
        · exact mutual_information_le_t_13 hΩ h_min h_mes h_indep hident
        exact mutual_information_le_t_23 hΩ h_min h_mes h_indep hident
      _ = _ := by ring
  let : MeasureSpace G := ⟨Measure.map (∑ i, ∑ j, Y (i, j)) ℙ⟩
  have _ : IsProbabilityMeasure (ℙ: Measure G) :=
    (inferInstance : IsProbabilityMeasure (Measure.map (∑ i, ∑ j, Y (i, j)) (ℙ : Measure Ω')))
  let δ' : G → ℝ := fun w ↦ p.m * (2 + p.η / 2) * (δ w) + p.η * ∑ i, (rdist (X i) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) ℙ (ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}]))
  have main_est {w:G} (hw: ℙ {w} ≠ 0) : ((multiDist hΩ X)) ≤ δ' w := by
    let μ : Measure Ω' := ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}]
    have hμ_prob : IsProbabilityMeasure μ := by
      apply cond_isProbabilityMeasure; convert hw
      symm; apply MeasureTheory.Measure.map_apply (by fun_prop) (MeasurableSet.singleton _)
    obtain ⟨Ω'', hΩ'', U, hΩ''_prob, hU_mes, h_ineq⟩ :=
      @dist_of_U_add_le G inferInstance Ω' ⟨μ⟩ hμ_prob (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) sum_of_z_eq_zero
      (by fun_prop) (by fun_prop) (by fun_prop) p.m Ω hΩ hΩ_prob X hX_mes (p.η/p.m) (by positivity)
    have h1 : (multiDist (fun _ ↦ hΩ'') (fun i:Fin p.m ↦ U)) ≤ p.m * (rdist U U (MeasureTheory.volume) (MeasureTheory.volume)) := by
      apply multidist_ruzsa_III hm (i₀ := zero) <;> try infer_instance
      · intros; apply IdentDistrib.refl; fun_prop
      fun_prop
    have h2 : ((multiDist hΩ X)) - (multiDist (fun _ ↦ hΩ'') (fun i:Fin p.m ↦ U)) ≤ p.η * ∑ i, (rdist (X i) U (MeasureTheory.volume) (MeasureTheory.volume)) := by
      convert sub_multiDistance_le _ _ h_min _ _ <;> try infer_instance
      all_goals fun_prop
    have h3 : p.m * (rdist U U (MeasureTheory.volume) (MeasureTheory.volume)) + p.η * ∑ i, (rdist (X i) U (MeasureTheory.volume) (MeasureTheory.volume)) ≤
      p.m * (2 + p.η / 2) * (δ w) + p.η * ∑ i, (rdist (X i) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) ℙ (ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}])) := calc
        _ = p.m * ((rdist U U (MeasureTheory.volume) (MeasureTheory.volume)) + p.η / p.m * ∑ i, (rdist (X i) U (MeasureTheory.volume) (MeasureTheory.volume))) := by field_simp
        _ ≤ p.m * ((2 + p.η / ↑p.m * ↑p.m / 2) * ((ProbabilityTheory.mutualInfo (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) μ) + (ProbabilityTheory.mutualInfo (∑ i: Fin p.m, ∑ j, (i:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) μ) + (ProbabilityTheory.mutualInfo (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) (∑ i: Fin p.m, ∑ j: Fin p.m, (-i-j:ℤ) • Y (i, j)) μ)) +
              p.η / ↑p.m * ∑ i, (rdist (X i) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) ℙ μ)) := by gcongr _ * ?_; exact h_ineq
        _ = p.m * ((2 + p.η / p.m * p.m / 2) *
              δ w + p.η / p.m * ∑ i, (rdist (X i) (∑ i, ∑ j: Fin p.m, (j:ℤ) • Y (i, j)) ℙ (ℙ[|(∑ i, ∑ j, Y (i, j)) ⁻¹' {w}]))) := rfl
        _ = _ := by field_simp
    unfold δ'
    linarith only [h1, h2, h3]
  replace main_est : ((multiDist hΩ X)) ≤ ∫ w, δ' w := by
    obtain ⟨w, hwδ, hw⟩ := pigeonhole δ'
    specialize main_est hw; order
  have integ_eq :
      ∫ w, δ' w ≤
        p.m * (2 + p.η / 2) * (3*p.m*(4*p.m+1)*p.η*((multiDist hΩ X))) + p.η * (4 * (p.m^3 - p.m^2)*((multiDist hΩ X))) := by
    unfold δ'
    rw [integral_add, integral_const_mul, integral_const_mul, MeasureTheory.integral_finsetSum] <;>
      try intros; apply Integrable.of_finite
    gcongr
    · exact hδ_int
    convert! sum_of_conditional_distance_le hΩ hΩ_prob hX_mes h_mes h_indep hident with i _
    symm
    exact condRuzsaDist'_eq_integral _ (by fun_prop) (by fun_prop) _ _
  by_contra!
  replace this : ((multiDist hΩ X)) > 0 := by have : ((multiDist hΩ X)) ≥ 0 := multiDist_nonneg _ hΩ_prob _ hX_mes; order
  have h4 :
      1 ≤ p.m * (2 + p.η / 2) * (3 * p.m * (4 * p.m + 1) * p.η) + p.η * (4 * (p.m^3 - p.m^2)) := by
    rw [← mul_le_mul_iff_of_pos_right  this]
    calc
      _ ≤ p.m * (2 + p.η / 2) * (3 * p.m * (4 * p.m + 1) * p.η * ((multiDist hΩ X)))
          + p.η * (4 * (p.m^3 - p.m^2)*((multiDist hΩ X))) := by linarith only [main_est, integ_eq]
      _ = _ := by ring
  have h5 :
      p.m * (2 + p.η / 2) * (3 * p.m * (4 * p.m + 1) * p.η) + p.η * (4 * (p.m^3 - p.m^2)) < 1 := by
    calc
      _ ≤ p.m * (2 + (1/32) / 2) * (3 * p.m * (4 * p.m + p.m/2) * p.η) + p.η * (4 * p.m^3) := by
        rw [hη_eq]; gcongr
        · norm_cast; simp; linarith only [Nat.pow_le_pow_left hm 3]
        · norm_cast; linarith only [show p.m ≥ (2:ℝ) by simpa]
        simp
      _ < _ := by
        rw [hη_eq]
        field_simp
        ring_nf
        norm_num
  order
end AnalyzeMinimizer
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_of_X_U_H_le {G : Type} [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : ℕ} (hm : m ≥ 2) (htorsion : ∀ x:G, m • x = 0) {Ω : Type}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ:Measure Ω)] {X: Ω → G} (hX: Measurable X) :
    ∃ H : AddSubgroup G, ∃ Ω' : Type, ∃ mΩ : MeasureSpace Ω', IsProbabilityMeasure mΩ.volume ∧
      ∃ U : Ω' → G, IsUniform H U ∧ Measurable U ∧ (rdist X U (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 64 * m^3 * (rdist X X (MeasureTheory.volume) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  cases nonempty_fintype G
  let : MeasurableFinGroup G := {
  }
  let p : multiRefPackage G Ω := {
    m := m
    hm := hm
    htorsion := htorsion
    hprob := inferInstance
    X₀ := X
    hmeas := hX
    η := 1 / (32 * m^3)
    hη := by positivity
    hη' := by
      rw [one_div, inv_le_one₀ (by positivity)]; norm_cast; linarith [Nat.pow_le_pow_left hm 3]
  }
  obtain ⟨Ω', mΩ', X', hX'_mes, hΩ'_prob, htau_min⟩ := multiTau_min_exists p
  have hdist : (multiDist mΩ' X') = 0 := by
    let X'' : (q: Fin p.m × Fin p.m) → Ω' q.1 → G := fun q ω ↦ X' q.1 ω
    have := independent_copies'_finiteRange X'' (by fun_prop) (fun q ↦ (mΩ' q.1).volume)
    obtain ⟨Ω'', hΩ'', μ'', Y, hY_prob, hY_indep, hYi⟩ := this
    let : MeasureSpace Ω'' := ⟨μ''⟩
    have hY_mes : ∀ i, Measurable (Y i) := by intro i; specialize hYi i; tauto
    have hY_ident : ∀ i, IdentDistrib (Y i) (X'' i) μ'' ℙ := by intro i; specialize hYi i; tauto
    convert k_eq_zero mΩ' htau_min hΩ'_prob hX'_mes (by fun_prop) hY_indep _ (by rfl)
    intro i j; specialize hY_ident (i,j); simpa
  have hclose : ∃ i, (rdist (X' i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (2/p.η) * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := by
    by_contra!
    replace : ∑ i:Fin p.m, 2 / p.η * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) < ∑ i, (rdist (X' i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · use ⟨0, by linarith⟩; simp
      simp [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h' := multiTau_min_sum_le p _ mΩ' hΩ'_prob _ hX'_mes htau_min
    have h'' : ↑p.m * (2 / p.η * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume))) =  2 * ↑p.m * p.η⁻¹ * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      field_simp
    order
  obtain ⟨i, hclose⟩ := hclose
  obtain ⟨H, U, hU_mes, hU_unif, hdist⟩ :=
    multidist_eq_zero hm mΩ' hΩ'_prob _ hdist hX'_mes (inferInstance) i
  replace hclose : (rdist (p.X₀) U (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (2/p.η) * (rdist (p.X₀) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := calc
    _ ≤ (rdist (p.X₀) (X' i) (MeasureTheory.volume) (MeasureTheory.volume)) + (rdist (X' i) U (MeasureTheory.volume) (MeasureTheory.volume)) := rdist_triangle hX (by fun_prop) (by fun_prop)
    _ = (rdist (X' i) (p.X₀) (MeasureTheory.volume) (MeasureTheory.volume)) := by simpa [hdist] using rdist_symm
    _ ≤ _ := hclose
  refine ⟨H, Ω' i, mΩ' i, hΩ'_prob i, U, hU_unif, hU_mes, ?_⟩
  convert hclose using 2
  simp [p]; field_simp; ring
end MartonFile42
namespace Bounty.Regular82.Marton
noncomputable section
open Ent MeasureTheory ProbabilityTheory
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropic_bounded {m : ℕ} (hm : 2 ≤ m) : Entropic m (64 * (m:ℝ)^3) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  intro G _ _ ht p hp
  letI : MeasurableSpace G := ⊤
  haveI : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let μ : Measure G := (pmf hp).toMeasure
  letI : MeasureSpace G := ⟨μ⟩
  haveI : IsProbabilityMeasure (volume : Measure G) := by
    change IsProbabilityMeasure (pmf hp).toMeasure
    infer_instance
  obtain ⟨V, Ω, mΩ, hν, U, hu, hU, h⟩ := dist_of_X_U_H_le hm ht (X := id) measurable_id
  refine ⟨V,?_⟩
  rw [rdist_real, rdist_real] at h
  have hμ : ∀ x : G, ((volume : Measure G).map id).real {x} = p x := by
    intro x
    rw [Measure.map_id]
    exact real_pmf hp x
  simpa only [hμ, real_uniform _ hu hU] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ggmt {m : ℕ} (hm : 2 ≤ m) : GGMT m (64 * (m:ℝ)^3) :=
  gGMT_of_entropic (entropic_bounded hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ggmt {m : ℕ} (hm : 2 ≤ m) : ∃ C : ℝ, 1 ≤ C ∧ GGMT m C := by
  refine ⟨_,?_,ggmt hm⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    (1:ℝ) ≤ 64 * 2 ^ 3 := by norm_num
    _ ≤ _ := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ggmt_pos {m : ℕ} (hm : 0 < m) : ∃ C : ℝ, 1 ≤ C ∧ GGMT m C := by
  obtain ⟨C,hC,h⟩ := exists_ggmt (m := 2*m) (by omega)
  refine ⟨C,hC,?_⟩
  intro G _ _ ht
  exact h G (fun x => by rw [mul_smul, ht, smul_zero])
end
end Bounty.Regular82.Marton
end SourceMartonPureTheorem
