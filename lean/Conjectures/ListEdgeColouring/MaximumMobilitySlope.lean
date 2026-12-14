import Mathlib

theorem Conjectures.ListEdgeColouring.MaximumMobilitySlope : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Loose : SetE → Lists → Prop := fun S L => ∃ e c, Near S L e c ∧ 3 ≤ (Moves S L e c).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Rel : SetE → Lists → E → Color → SetE := fun S L e c => (Link S e).filter (fun f => c f ∈ L e)
    let Peak : SetE → Lists → E → Color → Prop := fun S L e c => Near S L e c ∧ 3 ≤ (Moves S L e c).card ∧ ∀ f d, Near S L f d → (Moves S L f d).card ≤ (Moves S L e c).card
    let Slope : SetE → Lists → E → Color → Prop := fun S L e c => ∀ f d, Slide S L e c f d → (Rel S L e c).card ≤ (Rel (S.erase e) L f c).card + 1
    (Loop → ∀ S k L, Bad S k L → Loose S L → ∃ e c, Peak S L e c ∧ Slope S L e c)) := by
  classical
  intro V E _ ends
  dsimp only
  intro hLoop S k L hBad hLoose
  let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
  have hAdj_symm : ∀ {e f}, Adj e f → Adj f e := by
    rintro e f ⟨hne, v, hve, hvf⟩
    exact ⟨hne.symm, v, hvf, hve⟩
  let Near : E → (E → ℕ) → Prop := fun e c =>
    e ∈ S ∧ (∀ x ∈ S.erase e, ∀ y ∈ S.erase e, Adj x y → c x ≠ c y) ∧ ∀ x ∈ S.erase e, c x ∈ L x
  let Block : (E → ℕ) → E → ℕ → Finset E := fun c e a => (S.filter (Adj e)).filter (fun f => c f = a)
  let Moves : E → (E → ℕ) → Finset ℕ := fun e c => (L e).filter (fun a => (Block c e a).card = 1)
  let Rel : Finset E → E → (E → ℕ) → Finset E := fun T e c => (T.filter (Adj e)).filter (fun f => c f ∈ L e)
  have hBlock_nonempty : ∀ e c, Near e c → ∀ a ∈ L e, (Block c e a).Nonempty := by
    intro e c hNear a ha
    by_contra hempty
    apply hBad.2.2
    refine ⟨Function.update c e a, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxe : x = e
      · subst hxe
        have hye : y ≠ x := hxy.1.symm
        simp only [Function.update_self, Function.update_of_ne hye]
        intro hEq
        exact hempty ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy, hxy⟩, hEq.symm⟩⟩
      · by_cases hye : y = e
        · subst hye
          simp only [Function.update_self, Function.update_of_ne hxe]
          intro hEq
          exact hempty ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hAdj_symm hxy⟩, hEq⟩⟩
        · simp only [Function.update_of_ne hxe, Function.update_of_ne hye]
          exact hNear.2.1 x (Finset.mem_erase.mpr ⟨hxe, hx⟩) y (Finset.mem_erase.mpr ⟨hye, hy⟩) hxy
    · intro x hx
      by_cases hxe : x = e
      · subst hxe; simpa using ha
      · simpa [hxe] using hNear.2.2 x (Finset.mem_erase.mpr ⟨hxe, hx⟩)
  have hBlock_le_two : ∀ e c, Near e c → ∀ a, (Block c e a).card ≤ 2 := by
    intro e c hNear a
    obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (ends e)
    let A := (Block c e a).filter (fun f => u ∈ ends f)
    let B := (Block c e a).filter (fun f => v ∈ ends f)
    have hsub : Block c e a ⊆ A ∪ B := by
      intro f hf
      have hadj : Adj e f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      obtain ⟨_, w, hwe, hwf⟩ := hadj
      rw [← huv] at hwe
      change w ∈ s(u, v) at hwe
      rw [Sym2.mem_iff] at hwe
      rcases hwe with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hwf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hwf⟩)
    have hA : A.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro f₁ hf₁ f₂ hf₂
      by_contra hne
      have hf1b := (Finset.mem_filter.mp hf₁).1
      have hf2b := (Finset.mem_filter.mp hf₂).1
      have hf1s : f₁ ∈ S.erase e :=
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf1b).1).2.1.symm,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf1b).1).1⟩
      have hf2s : f₂ ∈ S.erase e :=
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf2b).1).2.1.symm,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf2b).1).1⟩
      have hcf1 : c f₁ = a := (Finset.mem_filter.mp hf1b).2
      have hcf2 : c f₂ = a := (Finset.mem_filter.mp hf2b).2
      exact hNear.2.1 f₁ hf1s f₂ hf2s ⟨hne, u, (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2⟩
        (hcf1.trans hcf2.symm)
    have hB : B.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro f₁ hf₁ f₂ hf₂
      by_contra hne
      have hf1b := (Finset.mem_filter.mp hf₁).1
      have hf2b := (Finset.mem_filter.mp hf₂).1
      have hf1s : f₁ ∈ S.erase e :=
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf1b).1).2.1.symm,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf1b).1).1⟩
      have hf2s : f₂ ∈ S.erase e :=
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf2b).1).2.1.symm,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf2b).1).1⟩
      have hcf1 : c f₁ = a := (Finset.mem_filter.mp hf1b).2
      have hcf2 : c f₂ = a := (Finset.mem_filter.mp hf2b).2
      exact hNear.2.1 f₁ hf1s f₂ hf2s ⟨hne, v, (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2⟩
        (hcf1.trans hcf2.symm)
    calc
      (Block c e a).card ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 2 := by omega
  have hBalance : ∀ e c, Near e c → (Rel S e c).card + (Moves e c).card = 2 * k := by
    intro e c hNear
    have hdisj : ∀ a ∈ L e, ∀ b ∈ L e, a ≠ b → Disjoint (Block c e a) (Block c e b) := by
      intro a _ b _ hab
      rw [Finset.disjoint_left]
      intro f hfa hfb
      exact hab ((Finset.mem_filter.mp hfa).2.symm.trans (Finset.mem_filter.mp hfb).2)
    have hunion : (L e).biUnion (Block c e) = Rel S e c := by
      ext f
      simp only [Finset.mem_biUnion, Block, Rel, Finset.mem_filter]
      constructor
      · rintro ⟨a, ha, hlink, rfl⟩
        exact ⟨hlink, ha⟩
      · rintro ⟨hlink, hcf⟩
        exact ⟨c f, hcf, hlink, rfl⟩
    have hrel : (Rel S e c).card = ∑ a ∈ L e, (Block c e a).card := by
      rw [← hunion, Finset.card_biUnion hdisj]
    have hmov : (Moves e c).card = ∑ a ∈ L e, if (Block c e a).card = 1 then 1 else 0 := by
      simp [Moves, Finset.sum_boole]
    rw [hrel, hmov, ← Finset.sum_add_distrib]
    have hterm : ∀ a ∈ L e, (Block c e a).card + (if (Block c e a).card = 1 then 1 else 0) = 2 := by
      intro a ha
      have h1 : 1 ≤ (Block c e a).card := Finset.card_pos.mpr (hBlock_nonempty e c hNear a ha)
      have h2 : (Block c e a).card ≤ 2 := hBlock_le_two e c hNear a
      by_cases heq : (Block c e a).card = 1
      · simp [heq]
      · simp [heq]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hBad.2.1 e hNear.1, smul_eq_mul, mul_comm]
  have hSlide_near : ∀ e c f d, Near e c → c f ∈ L e → Block c e (c f) = {f} →
      d = Function.update c e (c f) → Near f d := by
    intro e c f d hNear hcf hblk hd
    have hf_mem : f ∈ Block c e (c f) := by rw [hblk]; exact Finset.mem_singleton_self f
    have hf_link := (Finset.mem_filter.mp hf_mem).1
    have hfS : f ∈ S := (Finset.mem_filter.mp hf_link).1
    have hef : Adj e f := (Finset.mem_filter.mp hf_link).2
    refine ⟨hfS, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [hd]
      by_cases hxe : x = e
      · subst hxe
        have hye : y ≠ x := hxy.1.symm
        have hyf : y ≠ f := (Finset.mem_erase.mp hy).1
        simp only [Function.update_self, Function.update_of_ne hye]
        intro hEq
        have hy_blk : y ∈ Block c x (c f) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hy).2, hxy⟩, hEq.symm⟩
        rw [hblk, Finset.mem_singleton] at hy_blk
        exact hyf hy_blk
      · by_cases hye : y = e
        · subst hye
          have hxf : x ≠ f := (Finset.mem_erase.mp hx).1
          simp only [Function.update_self, Function.update_of_ne hxe]
          intro hEq
          have hx_blk : x ∈ Block c y (c f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hx).2, hAdj_symm hxy⟩, hEq⟩
          rw [hblk, Finset.mem_singleton] at hx_blk
          exact hxf hx_blk
        · simp only [Function.update_of_ne hxe, Function.update_of_ne hye]
          exact hNear.2.1 x (Finset.mem_erase.mpr ⟨hxe, (Finset.mem_erase.mp hx).2⟩)
            y (Finset.mem_erase.mpr ⟨hye, (Finset.mem_erase.mp hy).2⟩) hxy
    · intro x hx
      rw [hd]
      by_cases hxe : x = e
      · subst hxe; simpa using hcf
      · simpa [hxe] using hNear.2.2 x (Finset.mem_erase.mpr ⟨hxe, (Finset.mem_erase.mp hx).2⟩)
  let M : Finset ℕ := (Finset.range (k + 1)).filter (fun m => ∃ e c, Near e c ∧ (Moves e c).card = m)
  have hM_mem : ∀ e c, Near e c → (Moves e c).card ∈ M := by
    intro e c hNear
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, e, c, hNear, rfl⟩
    have hle : (Moves e c).card ≤ (L e).card := Finset.card_filter_le _ _
    rw [hBad.2.1 e hNear.1] at hle
    omega
  obtain ⟨e₀, c₀, hNear₀, hLoose₀⟩ := hLoose
  have hMne : M.Nonempty := ⟨(Moves e₀ c₀).card, hM_mem e₀ c₀ hNear₀⟩
  let m := M.max' hMne
  obtain ⟨e, c, hNear, hcard⟩ := (Finset.mem_filter.mp (Finset.max'_mem M hMne)).2
  have hmax : ∀ f d, Near f d → (Moves f d).card ≤ (Moves e c).card := by
    intro f d hfd
    rw [hcard]
    exact Finset.le_max' M _ (hM_mem f d hfd)
  have hge3 : 3 ≤ (Moves e c).card := le_trans hLoose₀ (hmax e₀ c₀ hNear₀)
  refine ⟨e, c, ⟨hNear, hge3, hmax⟩, ?_⟩
  intro f d ⟨_, hcf, hblk, hd⟩
  have hNear_f : Near f d := hSlide_near e c f d hNear hcf hblk hd
  have hmov_le : (Moves f d).card ≤ (Moves e c).card := hmax f d hNear_f
  have hbal_e := hBalance e c hNear
  have hbal_f := hBalance f d hNear_f
  have hrel_le : (Rel S e c).card ≤ (Rel S f d).card := by omega
  have hsub_rel : Rel S f d ⊆ insert e (Rel (S.erase e) f c) := by
    intro y hy
    by_cases hye : y = e
    · subst hye; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      have hlink := (Finset.mem_filter.mp hy).1
      have hdy : d y ∈ L f := (Finset.mem_filter.mp hy).2
      rw [hd, Function.update_of_ne hye] at hdy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hye, (Finset.mem_filter.mp hlink).1⟩,
          (Finset.mem_filter.mp hlink).2⟩, hdy⟩
  have hcard_ins : (Rel S f d).card ≤ (Rel (S.erase e) f c).card + 1 :=
    (Finset.card_le_card hsub_rel).trans (Finset.card_insert_le _ _)
  exact hrel_le.trans hcard_ins
