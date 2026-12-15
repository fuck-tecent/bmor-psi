import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin

theorem Conjectures.MolsTen.S4VxForcedSingletonSupport : (by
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
  let Far : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (6, 3, 0, 1) → ProfOf (tC L) = (4, 6, 0, 0) →
    ∀ b₀ : Label, tB L b₀ = 4 →
      (∀ c : Label, tC L c = 2 → (b₀, c) ∈ Far L) ∧
      (∀ p ∈ Blk L, ((p.1 = b₀) ↔ (tC L p.2 = 1))) ∧
      (∀ c : Label, tC L c = 2 → ((Far L).filter (fun p : Point => p.2 = c ∧ tB L p.1 = 2)).card = 1))) := by
  classical
  dsimp only
  intro L hArray hBlock _ hProfB hProfC b₀ hb₀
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
  have hB3_zero : (Finset.univ.filter (fun x : Fin 10 => tB x = 3)).card = 0 :=
    congrArg (fun p => p.2.2.1) hProfB
  have hB4_one : (Finset.univ.filter (fun x : Fin 10 => tB x = 4)).card = 1 :=
    congrArg (fun p => p.2.2.2) hProfB
  have hC1_four : (Finset.univ.filter (fun x : Fin 10 => tC x = 1)).card = 4 :=
    congrArg Prod.fst hProfC
  have hC2_six : (Finset.univ.filter (fun x : Fin 10 => tC x = 2)).card = 6 :=
    congrArg (fun p => p.2.1) hProfC
  have hC3_zero : (Finset.univ.filter (fun x : Fin 10 => tC x = 3)).card = 0 :=
    congrArg (fun p => p.2.2.1) hProfC
  have hC4_zero : (Finset.univ.filter (fun x : Fin 10 => tC x = 4)).card = 0 :=
    congrArg (fun p => p.2.2.2) hProfC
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
      have hb0' : tB b₀ = 4 := hb₀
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
  have hBlkB0 : ∀ p ∈ B, (p.1 = b₀ → tC p.2 = 1) := by
    intro p hpB hpb
    rcases valuesC p.2 with hc | hc
    · exact hc
    · have hpF : p ∈ F := by
        have h := hFarB0 p.2 hc
        have heq : (b₀, p.2) = p := Prod.ext hpb.symm rfl
        exact heq ▸ h
      have hFar : FarPoint p := (Finset.mem_filter.mp hpF).2
      have hBlk : BlockPoint p := (Finset.mem_filter.mp hpB).2
      exact absurd hBlk.1 (Nat.not_lt_of_ge hFar.1)
  have hBlkIff : ∀ p ∈ B, (p.1 = b₀ ↔ tC p.2 = 1) := by
    let S := B.filter (fun p => p.1 = b₀)
    have hinj : Set.InjOn Prod.snd (S : Set (Fin 10 × Fin 10)) := by
      intro p hp q hq he
      exact Prod.ext
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
    have hS_card : S.card = 4 := hb₀
    have himg : S.image Prod.snd = Finset.univ.filter (fun x : Fin 10 => tC x = 1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hpB, hpb⟩ := Finset.mem_filter.mp hpS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hBlkB0 p hpB hpb⟩
      · rw [Finset.card_image_of_injOn hinj, hS_card, hC1_four]
    intro p hpB
    constructor
    · exact hBlkB0 p hpB
    · intro hc1
      have hmem : p.2 ∈ S.image Prod.snd := by
        rw [himg]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hc1⟩
      obtain ⟨q, hqS, hqc⟩ := Finset.mem_image.mp hmem
      obtain ⟨hqB, hqb⟩ := Finset.mem_filter.mp hqS
      have hle : (B.filter (fun r => r.2 = p.2)).card ≤ 1 := hc1.le
      have hpq : p = q := Finset.card_le_one.mp hle
        p (Finset.mem_filter.mpr ⟨hpB, rfl⟩)
        q (Finset.mem_filter.mpr ⟨hqB, hqc⟩)
      exact hpq ▸ hqb
  have hFarResid : ∀ c : Fin 10, tC c = 2 →
      (F.filter (fun p => p.2 = c ∧ tB p.1 = 2)).card = 1 := by
    intro c hc
    let Fc := F.filter (fun p => p.2 = c)
    have hFc_card : Fc.card = 2 := by
      have hdeg := (degreeC c).2.2
      change Fc.card = 2 * (tC c - 1) at hdeg
      omega
    have hmem : (b₀, c) ∈ Fc :=
      Finset.mem_filter.mpr ⟨hFarB0 c hc, rfl⟩
    have heq : F.filter (fun p => p.2 = c ∧ tB p.1 = 2) = Fc.erase (b₀, c) := by
      ext p
      simp only [Fc, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hpF, hpc, htb2⟩
        refine ⟨?_, hpF, hpc⟩
        intro hpeq
        have hb1 : p.1 = b₀ := congrArg Prod.fst hpeq
        have hb0' : tB b₀ = 4 := hb₀
        rw [hb1] at htb2
        omega
      · rintro ⟨hne, hpF, hpc⟩
        refine ⟨hpF, hpc, ?_⟩
        have hge := farMultiB p hpF
        rcases valuesB p.1 with h | h | h
        · omega
        · exact h
        · have hb1 : p.1 = b₀ := uniqueB4 p.1 h
          exact absurd (Prod.ext hb1 hpc) hne
    rw [heq, Finset.card_erase_of_mem hmem, hFc_card]
  exact ⟨hFarB0, hBlkIff, hFarResid⟩
