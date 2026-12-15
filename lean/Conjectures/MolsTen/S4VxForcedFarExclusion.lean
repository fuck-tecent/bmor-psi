import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

theorem Conjectures.MolsTen.S4VxForcedFarExclusion : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let kleinVxBlock : Fin 16 → Point := ![(4,0),(0,6),(1,2),(2,1),(1,3),(2,4),(5,0),(0,7),(3,1),(6,5),(0,8),(7,2),(0,9),(8,3),(3,4),(9,5)]
  exact ((∀ (L : Levels) (b₁ b₂ b₃ cₐ c_b c_s : Label),
    IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (6, 3, 0, 1) → ProfOf (tC L) = (4, 6, 0, 0) →
    tB L b₁ = 2 → tB L b₂ = 2 → tB L b₃ = 2 → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    tC L cₐ = 2 → tC L c_b = 2 → tC L c_s = 2 → cₐ ≠ c_b → c_s ≠ cₐ → c_s ≠ c_b →
    (b₂, cₐ) ∈ Blk L → (b₃, cₐ) ∈ Blk L → (b₂, c_b) ∈ Blk L → (b₃, c_b) ∈ Blk L →
    (b₁, c_s) ∉ Blk L →
    (∀ (a : Axis) (v : Label), v.val < 4 → (∀ p ∈ Blk L, p.1 = b₁ → L a p ≠ v) →
      ∃ q ∈ Blk L, q.2 = c_s ∧ L a q = v) → False) ∧
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (kleinVxBlock x) = kleinVal x a))) := by
  classical
  dsimp only
  have hMain :
      ∀ (L : Fin 3 → (Fin 10 × Fin 10) → Fin 10) (b₁ b₂ b₃ cₐ c_b c_s : Fin 10),
        ((∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
         (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
         (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p)))) →
        (∀ p : Fin 10 × Fin 10,
          ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
           (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
           (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))) →
        (Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).card = 16 →
        ((Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.1 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.1 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.1 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.1 = x)).card = 4)).card) = (6, 3, 0, 1) →
        ((Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.2 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.2 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.2 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 =>
            ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
              (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
              (fun p => p.2 = x)).card = 4)).card) = (4, 6, 0, 0) →
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b₁)).card = 2 →
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b₂)).card = 2 →
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.1 = b₃)).card = 2 →
        b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = cₐ)).card = 2 →
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c_b)).card = 2 →
        ((Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter (fun p => p.2 = c_s)).card = 2 →
        cₐ ≠ c_b → c_s ≠ cₐ → c_s ≠ c_b →
        (b₂, cₐ) ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
        (b₃, cₐ) ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
        (b₂, c_b) ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
        (b₃, c_b) ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
        (b₁, c_s) ∉ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
          (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) →
        (∀ (a : Fin 3) (v : Fin 10), v.val < 4 →
          (∀ p ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4), p.1 = b₁ → L a p ≠ v) →
          ∃ q ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4), q.2 = c_s ∧ L a q = v) →
        False := by
    intro L b₁ b₂ b₃ cₐ c_b c_s hArray hBlock _ hProfB hProfC
      hb₁ hb₂ hb₃ hb12 hb13 hb23 hcₐ hc_b hc_s hcab hcsa hcsb
      hb2ca hb3ca hb2cb hb3cb hb1cs hCover
    let BlockPoint (p : Fin 10 × Fin 10) :=
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4
    let FarPoint (p : Fin 10 × Fin 10) :=
      4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val
    have fibre (index : Fin 10 × Fin 10 → Fin 10)
        (hIndex : ∀ a : Fin 3, Function.Bijective (fun p => (index p, L a p)))
        (i : Fin 10) :
        1 ≤ ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ∧
        ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ≤ 4 ∧
        ((Finset.univ.filter FarPoint).filter (fun p => index p = i)).card =
          2 * (((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card - 1) := by
      let S := Finset.univ.filter (fun p => index p = i)
      have memS (p) : p ∈ S ↔ index p = i := by simp [S]
      have cardOn (a : Fin 3) (T : Finset (Fin 10)) :
          (S.filter (fun p => L a p ∈ T)).card = T.card := by
        refine Finset.card_bij (fun p _ => L a p) ?_ ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp hp).2
        · intro p hp q hq he
          have hp' := (memS p).mp (Finset.mem_filter.mp hp).1
          have hq' := (memS q).mp (Finset.mem_filter.mp hq).1
          exact (hIndex a).1 (Prod.ext (hp'.trans hq'.symm) he)
        · intro v hv
          obtain ⟨p, hp⟩ := (hIndex a).2 (i, v)
          have hpi : index p = i := congrArg Prod.fst hp
          have hpv : L a p = v := congrArg Prod.snd hp
          exact ⟨p, Finset.mem_filter.mpr ⟨(memS p).mpr hpi, hpv ▸ hv⟩, hpv⟩
      have size : S.card = 10 := by
        simpa using cardOn 0 Finset.univ
      have markedSize (a : Fin 3) : (S.filter (fun p => (L a p).val < 4)).card = 4 := by
        simpa [Finset.mem_Iio, Fin.lt_def] using cardOn a (Finset.Iio (4 : Fin 10))
      have pointCount (p : Fin 10 × Fin 10) :
          (if FarPoint p then 1 else 0) +
            (if (L 0 p).val < 4 then 1 else 0) +
            (if (L 1 p).val < 4 then 1 else 0) +
            (if (L 2 p).val < 4 then 1 else 0) =
            1 + 2 * (if BlockPoint p then 1 else 0 : ℕ) := by
        have saturated := hBlock p
        simp only [FarPoint, BlockPoint, ← Nat.not_lt]
        by_cases h0 : (L 0 p).val < 4 <;>
          by_cases h1 : (L 1 p).val < 4 <;>
          by_cases h2 : (L 2 p).val < 4 <;>
          simp [h0, h1, h2] at saturated ⊢
      have summed :=
        Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
      have count :
          (S.filter FarPoint).card + (S.filter (fun p => (L 0 p).val < 4)).card +
            (S.filter (fun p => (L 1 p).val < 4)).card +
            (S.filter (fun p => (L 2 p).val < 4)).card =
          S.card + 2 * (S.filter BlockPoint).card := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
          Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
      have upper : (S.filter BlockPoint).card ≤ 4 := by
        calc
          (S.filter BlockPoint).card ≤ (S.filter (fun p => (L 0 p).val < 4)).card :=
            Finset.card_le_card (fun p hp =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
          _ = 4 := markedSize 0
      rw [size, markedSize 0, markedSize 1, markedSize 2] at count
      rw [Finset.filter_comm Finset.univ (p := BlockPoint) (q := fun p => index p = i),
        Finset.filter_comm Finset.univ (p := FarPoint) (q := fun p => index p = i)]
      change 1 ≤ (S.filter BlockPoint).card ∧ (S.filter BlockPoint).card ≤ 4 ∧
        (S.filter FarPoint).card = 2 * ((S.filter BlockPoint).card - 1)
      omega
    let B := Finset.univ.filter BlockPoint
    let F := Finset.univ.filter FarPoint
    let tB (b : Fin 10) := (B.filter (fun p => p.1 = b)).card
    let tC (c : Fin 10) := (B.filter (fun p => p.2 = c)).card
    have degreeB := fibre Prod.fst hArray.1
    have degreeC := fibre Prod.snd hArray.2.1
    have hB2_three : (Finset.univ.filter (fun x : Fin 10 => tB x = 2)).card = 3 :=
      congrArg (fun p => p.2.1) hProfB
    have hB3_zero : (Finset.univ.filter (fun x : Fin 10 => tB x = 3)).card = 0 :=
      congrArg (fun p => p.2.2.1) hProfB
    have hB4_one : (Finset.univ.filter (fun x : Fin 10 => tB x = 4)).card = 1 :=
      congrArg (fun p => p.2.2.2) hProfB
    have hC2_six : (Finset.univ.filter (fun x : Fin 10 => tC x = 2)).card = 6 :=
      congrArg (fun p => p.2.1) hProfC
    have hC3_zero : (Finset.univ.filter (fun x : Fin 10 => tC x = 3)).card = 0 :=
      congrArg (fun p => p.2.2.1) hProfC
    have hC4_zero : (Finset.univ.filter (fun x : Fin 10 => tC x = 4)).card = 0 :=
      congrArg (fun p => p.2.2.2) hProfC
    obtain ⟨b₀, hb₀_mem⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun x : Fin 10 => tB x = 4)).card by omega)
    have hb₀ : tB b₀ = 4 := (Finset.mem_filter.mp hb₀_mem).2
    have valuesB (b : Fin 10) : tB b = 1 ∨ tB b = 2 ∨ tB b = 4 := by
      have hb := degreeB b
      have hne3 : tB b ≠ 3 := by
        intro h
        have hpos : 0 < (Finset.univ.filter (fun x : Fin 10 => tB x = 3)).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩⟩
        omega
      change 1 ≤ tB b ∧ tB b ≤ 4 ∧ _ at hb
      omega
    have uniqueB4 (b : Fin 10) (hb : tB b = 4) : b = b₀ := by
      have hle : (Finset.univ.filter (fun x : Fin 10 => tB x = 4)).card ≤ 1 := hB4_one.le
      exact Finset.card_le_one.mp hle
        b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
        b₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩)
    have hB2_set : Finset.univ.filter (fun x : Fin 10 => tB x = 2) = {b₁, b₂, b₃} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₃⟩
      · have hcard3 : ({b₁, b₂, b₃} : Finset (Fin 10)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hb23]
          · simp [hb12, hb13]
        omega
    have valuesC (c : Fin 10) : tC c = 1 ∨ tC c = 2 := by
      have hc := degreeC c
      have hne3 : tC c ≠ 3 := by
        intro h
        have hpos : 0 < (Finset.univ.filter (fun x : Fin 10 => tC x = 3)).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩⟩
        omega
      have hne4 : tC c ≠ 4 := by
        intro h
        have hpos : 0 < (Finset.univ.filter (fun x : Fin 10 => tC x = 4)).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩⟩
        omega
      change 1 ≤ tC c ∧ tC c ≤ 4 ∧ _ at hc
      omega
    have farMultiB (p : Fin 10 × Fin 10) (hp : p ∈ F) : 2 ≤ tB p.1 := by
      have hpos : 0 < (F.filter (fun q => q.1 = p.1)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hdeg := (degreeB p.1).2.2
      change (F.filter (fun q => q.1 = p.1)).card = 2 * (tB p.1 - 1) at hdeg
      omega
    have farTwoC (p : Fin 10 × Fin 10) (hp : p ∈ F) : tC p.2 = 2 := by
      have hpos : 0 < (F.filter (fun q => q.2 = p.2)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hdeg := (degreeC p.2).2.2
      change (F.filter (fun q => q.2 = p.2)).card = 2 * (tC p.2 - 1) at hdeg
      rcases valuesC p.2 with hc | hc <;> omega
    have hFarB0 : ∀ c : Fin 10, tC c = 2 → (b₀, c) ∈ F := by
      let S := F.filter (fun p => p.1 = b₀)
      have hinj : Set.InjOn Prod.snd (S : Set (Fin 10 × Fin 10)) := by
        intro p hp q hq he
        exact Prod.ext
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
      have hS_card : S.card = 6 := by
        have hdeg := (degreeB b₀).2.2
        change S.card = 2 * (tB b₀ - 1) at hdeg
        omega
      have himg : S.image Prod.snd = Finset.univ.filter (fun x : Fin 10 => tC x = 2) := by
        apply Finset.eq_of_subset_of_card_le
        · intro c hc
          obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, farTwoC p (Finset.mem_filter.mp hpS).1⟩
        · rw [Finset.card_image_of_injOn hinj, hS_card, hC2_six]
      intro c hc
      have hmem : c ∈ S.image Prod.snd := by
        rw [himg]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      obtain ⟨p, hpS, hpc⟩ := Finset.mem_image.mp hmem
      obtain ⟨hpF, hpb⟩ := Finset.mem_filter.mp hpS
      have heq : p = (b₀, c) := Prod.ext hpb hpc
      exact heq ▸ hpF
    have hFarResid : ∀ c : Fin 10, tC c = 2 →
        ∃ b : Fin 10, tB b = 2 ∧ (b, c) ∈ F := by
      intro c hc
      let Fc := F.filter (fun p => p.2 = c)
      have hFc_card : Fc.card = 2 := by
        have hdeg := (degreeC c).2.2
        change Fc.card = 2 * (tC c - 1) at hdeg
        omega
      have hmem : (b₀, c) ∈ Fc := Finset.mem_filter.mpr ⟨hFarB0 c hc, rfl⟩
      have hpos : 0 < (Fc.erase (b₀, c)).card := by
        rw [Finset.card_erase_of_mem hmem, hFc_card]
        decide
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      obtain ⟨hne, hpFc⟩ := Finset.mem_erase.mp hp
      obtain ⟨hpF, hpc⟩ := Finset.mem_filter.mp hpFc
      have hge := farMultiB p hpF
      have htb2 : tB p.1 = 2 := by
        rcases valuesB p.1 with h | h | h
        · omega
        · exact h
        · exact absurd (Prod.ext (uniqueB4 p.1 h) hpc) hne
      exact ⟨p.1, htb2, hpc ▸ hpF⟩
    have blockNotFar : ∀ p : Fin 10 × Fin 10, p ∈ B → p ∉ F := by
      intro p hpB hpF
      have h1 := (Finset.mem_filter.mp hpB).2.1
      have h2 := (Finset.mem_filter.mp hpF).2.1
      omega
    have forcedFar : ∀ c : Fin 10, tC c = 2 → (b₂, c) ∈ B → (b₃, c) ∈ B → (b₁, c) ∈ F := by
      intro c hc hb2c hb3c
      obtain ⟨b, hb2', hbcF⟩ := hFarResid c hc
      have hbmem : b ∈ ({b₁, b₂, b₃} : Finset (Fin 10)) := by
        rw [← hB2_set]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb2'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
      rcases hbmem with rfl | rfl | rfl
      · exact hbcF
      · exact absurd hbcF (blockNotFar _ hb2c)
      · exact absurd hbcF (blockNotFar _ hb3c)
    have hFarA : (b₁, cₐ) ∈ F := forcedFar cₐ hcₐ hb2ca hb3ca
    have hFarB : (b₁, c_b) ∈ F := forcedFar c_b hc_b hb2cb hb3cb
    -- Generalized missing-pair argument on row b₁
    let R₁ := B.filter (fun p => p.1 = b₁)
    let D : Finset (Fin 3 × Fin 10) :=
      Finset.univ.filter (fun d => d.2.val < 4 ∧ ∀ p ∈ B, p.1 = b₁ → L d.1 p ≠ d.2)
    have hD_card : D.card = 6 := by
      have hAx (a : Fin 3) :
          (Finset.univ.filter (fun v : Fin 10 =>
            v.val < 4 ∧ ∀ p ∈ B, p.1 = b₁ → L a p ≠ v)).card = 2 := by
        let M4 : Finset (Fin 10) := Finset.Iio (4 : Fin 10)
        let Hit : Finset (Fin 10) := R₁.image (L a)
        have hHit_sub : Hit ⊆ M4 := by
          intro v hv
          obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp hv
          have hpB : BlockPoint p := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
          rw [Finset.mem_Iio, Fin.lt_def]
          fin_cases a
          · exact hpB.1
          · exact hpB.2.1
          · exact hpB.2.2
        have hHit_inj : Set.InjOn (L a) (R₁ : Set (Fin 10 × Fin 10)) := by
          intro p hp q hq he
          have hp1 : p.1 = b₁ := (Finset.mem_filter.mp hp).2
          have hq1 : q.1 = b₁ := (Finset.mem_filter.mp hq).2
          exact (hArray.1 a).1 (Prod.ext (hp1.trans hq1.symm) he)
        have hHit_card : Hit.card = 2 := by
          rw [Finset.card_image_of_injOn hHit_inj]
          exact hb₁
        have hEq : Finset.univ.filter (fun v : Fin 10 =>
            v.val < 4 ∧ ∀ p ∈ B, p.1 = b₁ → L a p ≠ v) = M4 \ Hit := by
          ext v
          simp only [M4, Hit, R₁, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_Iio, Fin.lt_def, Finset.mem_image]
          constructor
          · rintro ⟨hv4, hmiss⟩
            refine ⟨hv4, ?_⟩
            rintro ⟨p, ⟨hpB, hp1⟩, hLap⟩
            exact hmiss p hpB hp1 hLap
          · rintro ⟨hv4, hnot⟩
            refine ⟨hv4, ?_⟩
            intro p hpB hp1 hLap
            exact hnot ⟨p, ⟨hpB, hp1⟩, hLap⟩
        rw [hEq, Finset.card_sdiff_of_subset hHit_sub, hHit_card]
        have hM4 : M4.card = 4 := by decide
        omega
      have hsum : D.card = ∑ a : Fin 3,
          (D.filter (fun d => d.1 = a)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hsum]
      have hfiber (a : Fin 3) :
          (D.filter (fun d => d.1 = a)).card =
          (Finset.univ.filter (fun v : Fin 10 =>
            v.val < 4 ∧ ∀ p ∈ B, p.1 = b₁ → L a p ≠ v)).card := by
        refine Finset.card_bij (fun d _ => d.2) ?_ ?_ ?_
        · intro d hd
          obtain ⟨hdD, hda⟩ := Finset.mem_filter.mp hd
          obtain ⟨_, hv4, hmiss⟩ := Finset.mem_filter.mp hdD
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4, hda ▸ hmiss⟩
        · intro d hd e he hde
          exact Prod.ext ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp he).2.symm) hde
        · intro v hv
          obtain ⟨_, hv4, hmiss⟩ := Finset.mem_filter.mp hv
          exact ⟨(a, v), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4, hmiss⟩, rfl⟩, rfl⟩
      calc
        ∑ a : Fin 3, (D.filter (fun d => d.1 = a)).card
          = ∑ a : Fin 3, (2 : ℕ) :=
            Finset.sum_congr rfl (fun a _ => (hfiber a).trans (hAx a))
        _ = 6 := by decide
    let B₁ : Finset (Fin 10) := R₁.image Prod.snd
    let S : Finset (Fin 10) := B₁ ∪ {cₐ, c_b}
    let K : Finset (Fin 10) := {c_s}
    have hB₁_card : B₁.card = 2 := by
      have hinj : Set.InjOn Prod.snd (R₁ : Set (Fin 10 × Fin 10)) := by
        intro p hp q hq he
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
      rw [Finset.card_image_of_injOn hinj]
      exact hb₁
    have hB₁_mem (c : Fin 10) : c ∈ B₁ ↔ (b₁, c) ∈ B := by
      simp only [B₁, R₁, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hpB, hp1⟩, rfl⟩
        have heq : (b₁, p.2) = p := Prod.ext hp1.symm rfl
        exact heq ▸ hpB
      · intro h
        exact ⟨(b₁, c), ⟨h, rfl⟩, rfl⟩
    have hca_not_B₁ : cₐ ∉ B₁ := fun h => blockNotFar (b₁, cₐ) ((hB₁_mem cₐ).mp h) hFarA
    have hcb_not_B₁ : c_b ∉ B₁ := fun h => blockNotFar (b₁, c_b) ((hB₁_mem c_b).mp h) hFarB
    have hcs_not_B₁ : c_s ∉ B₁ := fun h => hb1cs ((hB₁_mem c_s).mp h)
    have hSK_card : (S ∪ K).card = 5 := by
      have hdisj1 : Disjoint B₁ ({cₐ, c_b} : Finset (Fin 10)) := by
        rw [Finset.disjoint_right]
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hca_not_B₁
        · exact hcb_not_B₁
      have hS_card : S.card = 4 := by
        rw [Finset.card_union_of_disjoint hdisj1, hB₁_card,
          Finset.card_insert_of_notMem (by simp [hcab]), Finset.card_singleton]
      have hcs_not_S : c_s ∉ S := by
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h)
        · exact hcs_not_B₁ h
        · exact hcsa h
        · exact hcsb h
      have hdisj2 : Disjoint S K := by
        rw [Finset.disjoint_right]
        intro c hc
        rw [Finset.mem_singleton.mp hc]
        exact hcs_not_S
      rw [Finset.card_union_of_disjoint hdisj2, hS_card, Finset.card_singleton]
    have hS_avoid : ∀ c ∈ S, ∀ d ∈ D, L d.1 (b₁, c) ≠ d.2 := by
      intro c hcS d hdD
      obtain ⟨_, hv4, hmiss⟩ := Finset.mem_filter.mp hdD
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcS
      rcases hcS with hB1 | rfl | rfl
      · exact hmiss (b₁, c) ((hB₁_mem c).mp hB1) rfl
      · have hfar : FarPoint (b₁, c) := (Finset.mem_filter.mp hFarA).2
        intro hEq
        have hval : (L d.1 (b₁, c)).val = d.2.val := congrArg Fin.val hEq
        rcases d with ⟨a, v⟩
        dsimp at hval hv4
        have hge4 : 4 ≤ (L a (b₁, c)).val := by
          fin_cases a
          · exact hfar.1
          · exact hfar.2.1
          · exact hfar.2.2
        omega
      · have hfar : FarPoint (b₁, c) := (Finset.mem_filter.mp hFarB).2
        intro hEq
        have hval : (L d.1 (b₁, c)).val = d.2.val := congrArg Fin.val hEq
        rcases d with ⟨a, v⟩
        dsimp at hval hv4
        have hge4 : 4 ≤ (L a (b₁, c)).val := by
          fin_cases a
          · exact hfar.1
          · exact hfar.2.1
          · exact hfar.2.2
        omega
    have hK_block : ∀ c ∈ K, ∀ d ∈ D, ∃ y : Fin 10, y ≠ b₁ ∧ L d.1 (y, c) = d.2 := by
      intro c hcK d hdD
      rw [Finset.mem_singleton.mp hcK]
      obtain ⟨_, hv4, hmiss⟩ := Finset.mem_filter.mp hdD
      obtain ⟨q, hqB, hqc, hqL⟩ := hCover d.1 d.2 hv4 hmiss
      refine ⟨q.1, ?_, ?_⟩
      · intro hq1
        have heq : (b₁, c_s) = q := Prod.ext hq1.symm hqc.symm
        exact hb1cs (heq ▸ hqB)
      · have heq : (q.1, c_s) = q := Prod.ext rfl hqc.symm
        exact heq ▸ hqL
    have hCo : ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 →
        ∃ p : Fin 10 × Fin 10, p.1 ≠ b₁ ∧ L d.1 p = d.2 ∧ L e.1 p = e.2 := by
      intro d hdD e heD hne
      obtain ⟨_, hdv4, hdmiss⟩ := Finset.mem_filter.mp hdD
      obtain ⟨_, hev4, _⟩ := Finset.mem_filter.mp heD
      obtain ⟨p, hp⟩ := (hArray.2.2 d.1 e.1 hne).2 (d.2, e.2)
      have hpd : L d.1 p = d.2 := congrArg Prod.fst hp
      have hpe : L e.1 p = e.2 := congrArg Prod.snd hp
      have hpB : p ∈ B := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ p, ?_⟩
        have hsat := hBlock p
        have hdlt : (L d.1 p).val < 4 := hpd ▸ hdv4
        have helt : (L e.1 p).val < 4 := hpe ▸ hev4
        rcases d with ⟨a1, v1⟩
        rcases e with ⟨a2, v2⟩
        dsimp at hne hdlt helt
        change (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4
        fin_cases a1 <;> fin_cases a2
        · exact absurd rfl hne
        · exact ⟨hdlt, helt, hsat.1 ⟨hdlt, helt⟩⟩
        · exact ⟨hdlt, hsat.2.1 ⟨hdlt, helt⟩, helt⟩
        · exact ⟨helt, hdlt, hsat.1 ⟨helt, hdlt⟩⟩
        · exact absurd rfl hne
        · exact ⟨hsat.2.2 ⟨hdlt, helt⟩, hdlt, helt⟩
        · exact ⟨helt, hsat.2.1 ⟨helt, hdlt⟩, hdlt⟩
        · exact ⟨hsat.2.2 ⟨helt, hdlt⟩, helt, hdlt⟩
        · exact absurd rfl hne
      refine ⟨p, ?_, hpd, hpe⟩
      intro hp1
      exact hdmiss p hpB hp1 hpd
    -- Inject D into Finset.univ \ (S ∪ K)
    have hex : ∀ d : Fin 3 × Fin 10, ∃ c : Fin 10, L d.1 (b₁, c) = d.2 := by
      intro d
      obtain ⟨⟨x, c⟩, hx⟩ := (hArray.1 d.1).2 (b₁, d.2)
      have hxb : x = b₁ := congrArg Prod.fst hx
      subst hxb
      exact ⟨c, congrArg Prod.snd hx⟩
    let f : Fin 3 × Fin 10 → Fin 10 := fun d => Classical.choose (hex d)
    have hf_eq : ∀ d, L d.1 (b₁, f d) = d.2 := fun d => Classical.choose_spec (hex d)
    have hf_not_mem : ∀ d ∈ D, f d ∈ (Finset.univ \ (S ∪ K)) := by
      intro d hd
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (hcS | hcK)
      · exact hS_avoid (f d) hcS d hd (hf_eq d)
      · obtain ⟨y, hyb, hyL⟩ := hK_block (f d) hcK d hd
        have hpair : ((y, f d).2, L d.1 (y, f d)) = ((b₁, f d).2, L d.1 (b₁, f d)) :=
          Prod.ext rfl (hyL.trans (hf_eq d).symm)
        have hpt : (y, f d) = (b₁, f d) := (hArray.2.1 d.1).1 hpair
        exact hyb (congrArg Prod.fst hpt)
    have hf_inj : Set.InjOn f (D : Set (Fin 3 × Fin 10)) := by
      intro d hd e he hfe
      by_cases hax : d.1 = e.1
      · refine Prod.ext hax ?_
        calc
          d.2 = L d.1 (b₁, f d) := (hf_eq d).symm
          _ = L e.1 (b₁, f e) := by rw [hax, hfe]
          _ = e.2 := hf_eq e
      · obtain ⟨p, hpb, hpd, hpe⟩ := hCo d hd e he hax
        have hpair : (L d.1 p, L e.1 p) = (L d.1 (b₁, f d), L e.1 (b₁, f d)) :=
          Prod.ext (hpd.trans (hf_eq d).symm) (hpe.trans (by rw [hfe, hf_eq e]))
        have hpt : p = (b₁, f d) := (hArray.2.2 d.1 e.1 hax).1 hpair
        exact absurd (congrArg Prod.fst hpt) hpb
    have hle1 : D.card ≤ (D.image f).card := (Finset.card_image_of_injOn hf_inj).ge
    have hle2 : (D.image f).card ≤ (Finset.univ \ (S ∪ K)).card := by
      apply Finset.card_le_card
      intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      exact hf_not_mem d hd
    have hsdiff : (Finset.univ \ (S ∪ K)).card + (S ∪ K).card = 10 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ K))
      simpa using h
    omega
  constructor
  · exact hMain
  · rintro ⟨L, hArray, hL⟩
    let kleinVal : Fin 16 → Fin 3 → Fin 10 := fun x =>
      ![⟨x.val / 4, by omega⟩, ⟨Nat.mod x.val 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩,
        ⟨Nat.mod ((x.val / 4) ^^^ (Nat.mod x.val 4)) 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
    let kleinVxBlock : Fin 16 → Fin 10 × Fin 10 :=
      ![(4,0),(0,6),(1,2),(2,1),(1,3),(2,4),(5,0),(0,7),(3,1),(6,5),(0,8),(7,2),(0,9),(8,3),(3,4),(9,5)]
    have hL' : ∀ (x : Fin 16) (a : Fin 3), L a (kleinVxBlock x) = kleinVal x a := hL
    have hPairSurj : ∀ (a e : Fin 3), a ≠ e → ∀ (u v : Fin 10), u.val < 4 → v.val < 4 →
        ∃ x : Fin 16, kleinVal x a = u ∧ kleinVal x e = v := by
      decide
    have hValLt : ∀ (x : Fin 16) (a : Fin 3), (kleinVal x a).val < 4 := by
      decide
    have hTwoForce : ∀ (a e : Fin 3), a ≠ e → ∀ p : Fin 10 × Fin 10,
        (L a p).val < 4 → (L e p).val < 4 → ∃ x : Fin 16, p = kleinVxBlock x := by
      intro a e hne p ha he
      obtain ⟨x, hxa, hxe⟩ := hPairSurj a e hne (L a p) (L e p) ha he
      have hpair : (L a p, L e p) = (L a (kleinVxBlock x), L e (kleinVxBlock x)) := by
        rw [hL' x a, hL' x e, hxa, hxe]
      exact ⟨x, (hArray.2.2 a e hne).1 hpair⟩
    have hBlock : ∀ p : Fin 10 × Fin 10,
        ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
         (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
         (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4)) := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h0, h1⟩
        obtain ⟨x, rfl⟩ := hTwoForce 0 1 (by decide) p h0 h1
        rw [hL' x 2]; exact hValLt x 2
      · rintro ⟨h0, h2⟩
        obtain ⟨x, rfl⟩ := hTwoForce 0 2 (by decide) p h0 h2
        rw [hL' x 1]; exact hValLt x 1
      · rintro ⟨h1, h2⟩
        obtain ⟨x, rfl⟩ := hTwoForce 1 2 (by decide) p h1 h2
        rw [hL' x 0]; exact hValLt x 0
    let KBlk : Finset (Fin 10 × Fin 10) := Finset.univ.image kleinVxBlock
    have hBlkEq : Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) = KBlk := by
      ext p
      simp only [KBlk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h0, h1, _⟩
        obtain ⟨x, rfl⟩ := hTwoForce 0 1 (by decide) p h0 h1
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        rw [hL' x 0, hL' x 1, hL' x 2]
        exact ⟨hValLt x 0, hValLt x 1, hValLt x 2⟩
    have hCard : KBlk.card = 16 := by decide
    have hProfB : ((Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.1 = x)).card = 1)).card,
        (Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.1 = x)).card = 2)).card,
        (Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.1 = x)).card = 3)).card,
        (Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.1 = x)).card = 4)).card) = (6, 3, 0, 1) := by
      decide
    have hProfC : ((Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.2 = x)).card = 1)).card,
        (Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.2 = x)).card = 2)).card,
        (Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.2 = x)).card = 3)).card,
        (Finset.univ.filter (fun x : Fin 10 => (KBlk.filter (fun p => p.2 = x)).card = 4)).card) = (4, 6, 0, 0) := by
      decide
    have hCoverK : ∀ (a : Fin 3) (v : Fin 10), v.val < 4 →
        (∀ x : Fin 16, (kleinVxBlock x).1 = 1 → kleinVal x a ≠ v) →
        ∃ y : Fin 16, (kleinVxBlock y).2 = 5 ∧ kleinVal y a = v := by
      decide
    apply hMain L 1 2 3 1 4 5 hArray hBlock
    · rw [hBlkEq]; exact hCard
    · simp only [hBlkEq]; exact hProfB
    · simp only [hBlkEq]; exact hProfC
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · decide
    · decide
    · decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · decide
    · decide
    · decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · rw [hBlkEq]; decide
    · intro a v hv hmiss
      have hmiss' : ∀ x : Fin 16, (kleinVxBlock x).1 = 1 → kleinVal x a ≠ v := by
        intro x hx1
        have hpB : kleinVxBlock x ∈ Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
            (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) := by
          rw [hBlkEq]
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
        rw [← hL' x a]
        exact hmiss (kleinVxBlock x) hpB hx1
      obtain ⟨y, hy2, hyval⟩ := hCoverK a v hv hmiss'
      refine ⟨kleinVxBlock y, ?_, hy2, ?_⟩
      · rw [hBlkEq]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
      · rw [hL' y a]; exact hyval
