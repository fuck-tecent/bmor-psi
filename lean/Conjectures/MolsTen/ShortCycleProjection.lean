import Mathlib

theorem Conjectures.MolsTen.ShortCycleProjection : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let NoSwap : Base → Line → Prop := fun F R => ∀ i j, i ≠ j → ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, (Finset.card {x,y,z,w} = 4) → F i x = F i y → F j y = F j z → F i z = F i w → F j w ≠ F j x
  exact (∀ F C, Four F → Cover F C → Tight F C 1 → ∀ T ∈ C, ∀ V ∈ C, T ≠ V → NoSwap F (T ∪ V))) := by
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Cover Tight NoSwap
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Cover, Tight, NoSwap]
  intro F C _hFour hCover hTight T hTC V hVC hTV i j hij x hx y hy z hz w hw hcard hxy hyz hzw hwx
  have le3 : ∀ u v t : Fin 10 × Fin 10, ({u, v, t} : Finset (Fin 10 × Fin 10)).card ≤ 3 := by
    intro u v t
    exact (Finset.card_insert_le u {v, t}).trans
      (Nat.succ_le_succ ((Finset.card_insert_le v {t}).trans (by simp)))
  have hxy_ne : x ≠ y := by
    intro h
    have h1 : ({y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
      have : (insert y ({y, z, w} : Finset (Fin 10 × Fin 10))).card = 4 := by
        simpa [h] using hcard
      rwa [Finset.insert_eq_self.mpr (by simp)] at this
    have := le3 y z w
    omega
  have hxz_ne : x ≠ z := by
    intro h
    have h1 : ({y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
      have : (insert z ({y, z, w} : Finset (Fin 10 × Fin 10))).card = 4 := by
        simpa [h] using hcard
      rwa [Finset.insert_eq_self.mpr (by simp)] at this
    have := le3 y z w
    omega
  have hyz_ne : y ≠ z := by
    intro h
    have heq : ({x, y, z, w} : Finset (Fin 10 × Fin 10)) = {x, z, w} := by
      rw [h]; ext a; simp
    have h1 : ({x, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := heq ▸ hcard
    have := le3 x z w
    omega
  have hyw_ne : y ≠ w := by
    intro h
    have heq : ({x, y, z, w} : Finset (Fin 10 × Fin 10)) = {x, z, w} := by
      rw [h]; ext a; simp [or_comm]
    have h1 : ({x, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := heq ▸ hcard
    have := le3 x z w
    omega
  have hzw_ne : z ≠ w := by
    intro h
    have h1 : ({x, y, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
      simpa [h] using hcard
    have := le3 x y w
    omega
  have inj_on_trans : ∀ S ∈ C, ∀ k : Fin 4,
      Set.InjOn (F k) (S : Set (Fin 10 × Fin 10)) := by
    intro S hS k
    obtain ⟨hS_card, hS_img⟩ := hCover.1.2 S hS k
    exact Finset.card_image_iff.mp (hS_img.trans hS_card.symm)
  have diff_class : ∀ a b : Fin 10 × Fin 10, a ≠ b →
      (∃ k : Fin 4, F k a = F k b) → ∀ S ∈ C, a ∈ S → b ∉ S := by
    intro a b hab ⟨k, hfk⟩ S hS ha hb
    exact hab (inj_on_trans S hS k ha hb hfk)
  have hmem : ((x ∈ T ∧ y ∈ V ∧ z ∈ T ∧ w ∈ V) ∨
      (x ∈ V ∧ y ∈ T ∧ z ∈ V ∧ w ∈ T)) := by
    rcases Finset.mem_union.mp hx with hxT | hxV
    · have hyT : y ∉ T := diff_class x y hxy_ne ⟨i, hxy⟩ T hTC hxT
      have hyV : y ∈ V := (Finset.mem_union.mp hy).resolve_left hyT
      have hzV : z ∉ V := diff_class y z hyz_ne ⟨j, hyz⟩ V hVC hyV
      have hzT : z ∈ T := (Finset.mem_union.mp hz).resolve_right hzV
      have hwT : w ∉ T := diff_class z w hzw_ne ⟨i, hzw⟩ T hTC hzT
      have hwV : w ∈ V := (Finset.mem_union.mp hw).resolve_left hwT
      exact Or.inl ⟨hxT, hyV, hzT, hwV⟩
    · have hyV : y ∉ V := diff_class x y hxy_ne ⟨i, hxy⟩ V hVC hxV
      have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_right hyV
      have hzT : z ∉ T := diff_class y z hyz_ne ⟨j, hyz⟩ T hTC hyT
      have hzV : z ∈ V := (Finset.mem_union.mp hz).resolve_left hzT
      have hwV : w ∉ V := diff_class z w hzw_ne ⟨i, hzw⟩ V hVC hzV
      have hwT : w ∈ T := (Finset.mem_union.mp hw).resolve_right hwV
      exact Or.inr ⟨hxV, hyT, hzV, hwT⟩
  have hFix_ne : F i x ≠ F i z := by
    intro hEq
    rcases hmem with ⟨hxT, _, hzT, _⟩ | ⟨hxV, _, hzV, _⟩
    · exact hxz_ne (inj_on_trans T hTC i hxT hzT hEq)
    · exact hxz_ne (inj_on_trans V hVC i hxV hzV hEq)
  have hFjy_ne : F j y ≠ F j w := by
    intro hEq
    rcases hmem with ⟨_, hyV, _, hwV⟩ | ⟨_, hyT, _, hwT⟩
    · exact hyw_ne (inj_on_trans V hVC j hyV hwV hEq)
    · exact hyw_ne (inj_on_trans T hTC j hyT hwT hEq)
  let U : Finset (Fin 10 × Fin 10) := {x, y, z, w}
  have hUcard : U.card = 2 * 2 := by simpa using hcard
  have hFi : (U.image (F i)).card = 2 := by
    have himg : U.image (F i) = {F i x, F i z} := by
      ext a
      simp only [U, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl hxy.symm
        · exact Or.inr rfl
        · exact Or.inr hzw.symm
      · rintro (rfl | rfl)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨z, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    rw [himg, Finset.card_pair hFix_ne]
  have hFj : (U.image (F j)).card = 2 := by
    have hFxy_j : F j x ≠ F j y := by
      rw [← hwx]
      exact hFjy_ne.symm
    have himg : U.image (F j) = {F j x, F j y} := by
      ext a
      simp only [U, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hyz.symm
        · exact Or.inl hwx
      · rintro (rfl | rfl)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr (Or.inl rfl), rfl⟩
    rw [himg, Finset.card_pair hFxy_j]
  have hfilter : (C.filter (fun S => ¬ Disjoint S U)).card = 2 := by
    have hfilt : C.filter (fun S => ¬ Disjoint S U) = {T, V} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hSC, hnot⟩
        obtain ⟨u, huS, huU⟩ := Finset.not_disjoint_iff.mp hnot
        have huTV : u ∈ T ∪ V := by
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU
          rcases huU with rfl | rfl | rfl | rfl <;> assumption
        rcases Finset.mem_union.mp huTV with huT | huV
        · left
          by_contra hST
          exact Finset.not_disjoint_iff.mpr ⟨u, huS, huT⟩ (hCover.1.1 S hSC T hTC hST)
        · right
          by_contra hSV
          exact Finset.not_disjoint_iff.mpr ⟨u, huS, huV⟩ (hCover.1.1 S hSC V hVC hSV)
      · rintro (rfl | rfl)
        · refine ⟨hTC, Finset.not_disjoint_iff.mpr ?_⟩
          rcases hmem with ⟨hxT, _, _, _⟩ | ⟨_, hyT, _, _⟩
          · exact ⟨x, hxT, by simp [U]⟩
          · exact ⟨y, hyT, by simp [U]⟩
        · refine ⟨hVC, Finset.not_disjoint_iff.mpr ?_⟩
          rcases hmem with ⟨_, hyV, _, _⟩ | ⟨hxV, _, _, _⟩
          · exact ⟨y, hyV, by simp [U]⟩
          · exact ⟨x, hxV, by simp [U]⟩
    rw [hfilt, Finset.card_pair hTV]
  exact hTight i j hij U 2 (by norm_num) (by norm_num) hUcard hFi hFj hfilter
