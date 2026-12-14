import Mathlib
import Conjectures.CaccettaHaggkvist.DenseColumnSeparation
import Conjectures.CaccettaHaggkvist.SelectiveFiberAccounting
import Conjectures.CaccettaHaggkvist.CloneWalkProjection

theorem Conjectures.CaccettaHaggkvist.BoundaryCloneBudget : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Cover : Table → Prop := fun C => ∀ i j, 0 < C i j
    let Limit : Rel → Table → Prop := fun A C => ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ (q * C j j = C j i → Fintype.card V ≤ (Pos (fun v => C v i - q * C v j)).card + k * (Pos (fun v => C v i - q * C v j) \ {i}).card)
    (2 ≤ k → ∀ A C, Avoid A → Inverse A C → Cover C → (let n := Fintype.card V
      (∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (∀ D, Bad D → n ≤ Fintype.card V))) → Limit A C)) := by
  classical
  intro k V _ _
  dsimp only
  intro hk A C hAv hInv hCov hMin i j hij
  obtain ⟨q, hq, hle, heq, hlt, hAct⟩ :=
    Conjectures.CaccettaHaggkvist.DenseColumnSeparation k V A C hInv hCov i j hij
  refine ⟨q, hq, hle, heq, hlt, ?_⟩
  intro hj0
  let z : V → ℚ := fun u => C u i - q * C u j
  have hz_nn : ∀ u, 0 ≤ z u := fun u => sub_nonneg.mpr (hle u)
  have hzj : z j = 0 := sub_eq_zero.mpr hj0.symm
  let U : Finset V := {i}
  let F : Finset (V × Fin (k + 1)) :=
    Finset.univ.filter (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
  let Share : V × Fin (k + 1) → ℚ := fun p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ) + 1)
  let Lex : V × Fin (k + 1) → V × Fin (k + 1) → Prop :=
    fun p r => A p.1 r.1 ∨ (p.1 = r.1 ∧ r.2.val = (p.2.val + 1) % (k + 1))
  have hAcc := Conjectures.CaccettaHaggkvist.SelectiveFiberAccounting k V z hz_nn U
  have hFcard : F.card =
      (Finset.univ.filter (fun v => 0 < z v)).card +
      k * ((Finset.univ.filter (fun v => 0 < z v)) \ {i}).card := hAcc.1
  have hFmass : ∀ S : Finset V, (∑ p ∈ F.filter (fun p => p.1 ∈ S), Share p) = ∑ u ∈ S, z u := hAcc.2
  obtain ⟨v₀, hv₀⟩ := hlt
  have hv₀_mem : (v₀, ⟨0, Nat.succ_pos k⟩) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mpr hv₀, fun _ => rfl⟩
  let W := {p : V × Fin (k + 1) // p ∈ F}
  have hWne : Nonempty W := ⟨⟨(v₀, ⟨0, Nat.succ_pos k⟩), hv₀_mem⟩⟩
  let D : W → W → Prop := fun p r => Lex p.1 r.1
  have hAvD : ∀ (v : W) (m : ℕ), 0 < m → m ≤ k →
      ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧ ∀ r < m, D (f r) (f (r + 1)) := by
    rintro v m hm1 hmk ⟨f, hf0, hfm, hfstep⟩
    have hproj := Conjectures.CaccettaHaggkvist.CloneWalkProjection k V A m v.1 v.1
      ⟨fun r => (f r).1, by simp [hf0], by simp [hfm], fun r hr => hfstep r hr⟩
    rcases hproj with ⟨_, hmod⟩ | ⟨l, hl1, hlm, hwalk⟩
    · have hlt_k : v.1.2.val < k + 1 := v.1.2.isLt
      by_cases hsum : v.1.2.val + m < k + 1
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · have hsub : (v.1.2.val + m) % (k + 1) = v.1.2.val + m - (k + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod; omega
    · exact hAv v.1.1 l hl1 (hlm.trans hmk) hwalk
  have hShare_pos : ∀ p ∈ F, 0 < Share p := by
    intro p hp
    have hzp : 0 < z p.1 := (Finset.mem_filter.mp hp).2.1
    dsimp only [Share]
    split_ifs
    · exact hzp
    · exact div_pos hzp (by positivity)
  have hIrr : ∀ u, ¬ A u u := by
    intro u hau
    exact hAv u 1 Nat.one_pos (by omega) ⟨fun _ => u, rfl, rfl, fun _ _ => hau⟩
  have hTotD : (∑ r : W, Share r.1) = ∑ u : V, z u := by
    calc
      (∑ r : W, Share r.1) = ∑ p ∈ F, Share p := Finset.sum_coe_sort F Share
      _ = ∑ p ∈ F.filter (fun p => p.1 ∈ (Finset.univ : Finset V)), Share p := by simp
      _ = ∑ u ∈ (Finset.univ : Finset V), z u := hFmass Finset.univ
  have hStrictD : (∀ p : W, 0 < Share p.1) ∧
      ∀ p : W, 0 < (k : ℚ) * (∑ r ∈ Finset.univ.filter (D p), Share r.1) - ∑ r : W, Share r.1 := by
    refine ⟨fun p => hShare_pos p.1 p.2, fun p => ?_⟩
    rw [hTotD]
    have hHitD : (∑ r ∈ Finset.univ.filter (D p), Share r.1) = ∑ r ∈ F.filter (Lex p.1), Share r := by
      refine Finset.sum_nbij (fun r : W => r.1) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h; exact Subtype.ext h
      · intro r hr
        refine ⟨⟨r, (Finset.mem_filter.mp hr).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, rfl⟩
      · intro _ _; rfl
    rw [hHitD]
    have hsub : F.filter (fun r => r.1 ∈ Finset.univ.filter (A p.1.1)) ⊆ F.filter (Lex p.1) := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, Or.inl ?_⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2
    have hBaseMass : (∑ r ∈ F.filter (fun r => r.1 ∈ Finset.univ.filter (A p.1.1)), Share r) =
        ∑ u ∈ Finset.univ.filter (A p.1.1), z u := hFmass (Finset.univ.filter (A p.1.1))
    have hp_pos : 0 < z p.1.1 := (Finset.mem_filter.mp p.2).2.1
    have hp_nej : p.1.1 ≠ j := by
      intro hpej
      rw [hpej, hzj] at hp_pos
      exact lt_irrefl 0 hp_pos
    by_cases hpi : p.1.1 = i
    · have hsum_le : (∑ u ∈ Finset.univ.filter (A p.1.1), z u) ≤ ∑ r ∈ F.filter (Lex p.1), Share r := by
        rw [← hBaseMass]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => (hShare_pos r (Finset.mem_filter.mp hr).1).le)
      have hact_p : (k : ℚ) * (∑ u ∈ Finset.univ.filter (A p.1.1), z u) - ∑ u, z u = 1 := by
        have ha := hAct p.1.1
        dsimp only at ha
        simpa only [z, hpi, ite_true, ite_eq_right hij, sub_zero] using ha
      have hmul := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg k : (0 : ℚ) ≤ k)
      linarith
    · let next : V × Fin (k + 1) := (p.1.1, ⟨(p.1.2.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
      have hnext_F : next ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_pos, fun hU => ?_⟩
        exact (hpi (Finset.mem_singleton.mp hU)).elim
      have hnext_lex : next ∈ F.filter (Lex p.1) :=
        Finset.mem_filter.mpr ⟨hnext_F, Or.inr ⟨rfl, rfl⟩⟩
      have hnext_not : next ∉ F.filter (fun r => r.1 ∈ Finset.univ.filter (A p.1.1)) := by
        intro hmem
        exact hIrr p.1.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
      have hsub_ins : insert next (F.filter (fun r => r.1 ∈ Finset.univ.filter (A p.1.1))) ⊆ F.filter (Lex p.1) :=
        Finset.insert_subset_iff.mpr ⟨hnext_lex, hsub⟩
      have hsum_ins : Share next + (∑ u ∈ Finset.univ.filter (A p.1.1), z u) ≤ ∑ r ∈ F.filter (Lex p.1), Share r := by
        rw [← hBaseMass, ← Finset.sum_insert hnext_not]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ins (fun r hr _ => (hShare_pos r (Finset.mem_filter.mp hr).1).le)
      have hact_p : (k : ℚ) * (∑ u ∈ Finset.univ.filter (A p.1.1), z u) - ∑ u, z u = 0 := by
        have ha := hAct p.1.1
        dsimp only at ha
        simpa only [z, ite_eq_right hpi, ite_eq_right hp_nej, sub_self] using ha
      have hnext_pos : 0 < Share next := hShare_pos next hnext_F
      have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
      have hmul := mul_le_mul_of_nonneg_left hsum_ins hk_pos.le
      have hkx : 0 < (k : ℚ) * Share next := mul_pos hk_pos hnext_pos
      linarith
  have hle_min : Fintype.card V ≤ Fintype.card W := by
    apply hMin W D
    refine ⟨hAvD, fun r : W => Share r.1, hStrictD.1, fun p => ?_⟩
    convert hStrictD.2 p
  rw [Fintype.card_coe, hFcard] at hle_min
  exact hle_min
