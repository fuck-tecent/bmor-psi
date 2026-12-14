import Mathlib

theorem Conjectures.ListEdgeColouring.DoubletonSubstitution : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    let Short : SetE → ℕ → SetE → Prop := fun S k D => D ⊆ S ∧ Match D ∧ Plain (S \ D) (k-1) ∧ ∀ F ⊆ S, Match F → Plain (S \ F) (k-1) → D.card ≤ F.card
    (∀ S k L D, Core S k L → Short S k D → D.card = 2 → ∀ e ∈ D, ∀ f ∈ S \ D, ∀ c, Proper (S \ D) c → ((S \ D).image c).card ≤ k-1 → (∀ g ∈ S \ D, c g = c f → Adj e g → g = f) → (∀ h ∈ D.erase e, ¬ Adj f h) → ∀ h ∈ D.erase e, Disjoint (L f) (L h))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Match Short S k L D core _ dcard e he f hf c hp hc unique free h hh
  obtain ⟨⟨_, hex, hno⟩, first, _⟩ := core
  have pos : 0 < k := by
    have p : 0 < ((S \ D).image c).card :=
      Finset.card_pos.mpr ⟨c f, Finset.mem_image.mpr ⟨f,hf,rfl⟩⟩
    omega
  have solve {T : SetE} {j : ℕ} {M : Lists} (lt : j < k) (plain : Plain T j)
      (bound : ∀ e ∈ T, j ≤ (M e).card) : Sol T M := by
    have shrink (e : E) : ∃ s ⊆ M e, e ∈ T → s.card = j := by
      by_cases h : e ∈ T
      · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (bound e h)
        exact ⟨s, hs, fun _ => hc⟩
      · exact ⟨M e, Finset.Subset.refl _, fun hm => (h hm).elim⟩
    choose L sub card using shrink
    have sl : Sol T L := by
      by_contra hn
      exact first T j L (.inl lt) ⟨plain, card, hn⟩
    obtain ⟨c, hp, hc⟩ := sl
    exact ⟨c, hp, fun e he => sub e (hc e he)⟩
  have omitted {D : SetE} (mtch : ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f)
      (plain : Plain (S \ D) (k-1)) (a : ℕ) : ∃ e ∈ D, a ∉ L e := by
    by_contra! all
    let M : Lists := fun e => (L e).erase a
    have bound (e : E) (he : e ∈ S \ D) : k-1 ≤ (M e).card := by
      have eq := hex e (Finset.mem_sdiff.mp he).1
      unfold M
      by_cases ha : a ∈ L e
      · rw [Finset.card_erase_of_mem ha, eq]
      · rw [Finset.erase_eq_of_notMem ha, eq]
        omega
    obtain ⟨d,proper,fit⟩ := solve (by omega : k-1 < k) plain bound
    apply hno
    refine ⟨fun x => if x ∈ D then a else d x, ?_, ?_⟩
    · intro x hx y hy adj
      change (if x ∈ D then a else d x) ≠ (if y ∈ D then a else d y)
      by_cases xd : x ∈ D <;> by_cases yd : y ∈ D
      · exact (mtch x xd y yd adj).elim
      · rw [ite_eq_left xd, ite_eq_right yd]
        exact (Finset.mem_erase.mp (fit y (Finset.mem_sdiff.mpr ⟨hy,yd⟩))).1.symm
      · rw [ite_eq_right xd, ite_eq_left yd]
        exact (Finset.mem_erase.mp (fit x (Finset.mem_sdiff.mpr ⟨hx,xd⟩))).1
      · rw [ite_eq_right xd, ite_eq_right yd]
        exact proper x (Finset.mem_sdiff.mpr ⟨hx,xd⟩) y (Finset.mem_sdiff.mpr ⟨hy,yd⟩) adj
    · intro x hx
      change (if x ∈ D then a else d x) ∈ L x
      by_cases xd : x ∈ D
      · rw [ite_eq_left xd]
        exact all x xd
      · rw [ite_eq_right xd]
        exact (Finset.mem_erase.mp (fit x (Finset.mem_sdiff.mpr ⟨hx, xd⟩))).2
  have insert_colour (F : SetE) (a : ℕ) (ha : a ∈ (S \ D).image c)
      (sub : ∀ x ∈ S \ F, x ≠ e → x ∈ S \ D)
      (avoid : ∀ x ∈ S \ F, x ≠ e → c x = a → ¬ Adj e x) :
      Plain (S \ F) (k-1) := by
    let d (x : E) := if x = e then a else c x
    have contain : (S \ F).image d ⊆ (S \ D).image c := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      unfold d
      by_cases h : x = e
      · rwa [ite_eq_left h]
      · rw [ite_eq_right h]
        exact Finset.mem_image.mpr ⟨x,sub x hx h,rfl⟩
    refine ⟨d, ?_, le_trans (Finset.card_le_card contain) hc⟩
    intro x hx y hy adj
    unfold d
    by_cases xe : x = e
    · subst x
      rw [ite_eq_left rfl, ite_eq_right adj.1.symm]
      exact fun eq => avoid y hy adj.1.symm eq.symm adj
    by_cases ye : y = e
    · subst y
      rw [ite_eq_right xe, ite_eq_left rfl]
      obtain ⟨hn,z,hx',he'⟩ := adj
      exact fun eq => avoid x hx xe eq ⟨hn.symm,z,he',hx'⟩
    rw [ite_eq_right xe, ite_eq_right ye]
    exact hp x (sub x hx xe) y (sub y hy ye) adj
  have derase : D.erase e = {h} := by
    have card := Finset.card_erase_of_mem he
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (D.erase e).card = 1 by omega)
    have eq := Finset.mem_singleton.mp (hy ▸ hh : h ∈ ({y} : Finset E))
    exact eq.symm ▸ hy
  let F : SetE := {f,h}
  have sub (x : E) (hx : x ∈ S \ F) (hne : x ≠ e) : x ∈ S \ D := by
    obtain ⟨xs, nf⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨xs, fun xd => ?_⟩
    have hmem : x ∈ D.erase e := Finset.mem_erase.mpr ⟨hne,xd⟩
    rw [derase] at hmem
    exact nf (Finset.mem_insert_of_mem hmem)
  have newplain := insert_colour F (c f) (Finset.mem_image.mpr ⟨f,hf,rfl⟩) sub (by
    intro x hx hne hxa adj
    have eq := unique x (sub x hx hne) hxa adj
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert.mpr (.inl eq)))
  have either {x : E} (hx : x ∈ F) : x = f ∨ x = h :=
    (Finset.mem_insert.mp hx).imp_right Finset.mem_singleton.mp
  have mtch : Match F := by
    intro x hx y hy adj
    rcases either hx with rfl | rfl <;> rcases either hy with rfl | rfl
    · exact adj.1 rfl
    · exact free _ hh adj
    · obtain ⟨hn,z,hy',hx'⟩ := adj
      exact free _ hh ⟨hn.symm,z,hx',hy'⟩
    · exact adj.1 rfl
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  obtain ⟨x, hx, hn⟩ := omitted mtch newplain a
  rcases either hx with rfl | rfl
  · exact hn ha
  · exact hn ha'

