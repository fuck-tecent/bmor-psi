import Mathlib



private theorem switchColor : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Band : SetE → Color → ℕ → ℕ → SetE := fun S c a b => S.filter (fun e => c e = a ∨ c e = b)
    let Switch : SetE → Color → ℕ → ℕ → Color := fun T c a b e => if e ∈ T then Equiv.swap a b (c e) else c e
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    (∀ S c a b T, Proper S c → Closed (Band S c a b) T → Proper S (Switch T c a b))) := by
  classical
  intro V E _ ends SetE Color Adj Proper Band Switch Closed S c a b T proper closed
  have outside (e f : E) (he : e ∈ T) (hf : f ∈ S) (hft : f ∉ T) (hadj : Adj e f) :
      Equiv.swap a b (c f) = c f := by
    have notBand : ¬ (c f = a ∨ c f = b) :=
      fun h => hft (closed.2 e he f (Finset.mem_filter.mpr ⟨hf, h⟩) hadj)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => notBand (.inl h)) (fun h => notBand (.inr h))
  intro e he f hf hadj
  have ne := proper e he f hf hadj
  dsimp only [Switch]
  by_cases et : e ∈ T
  · rw [ite_eq_left et]
    by_cases ft : f ∈ T
    · rw [ite_eq_left ft]
      exact (Equiv.swap a b).injective.ne ne
    · rw [ite_eq_right ft, ← outside e f et hf ft hadj]
      exact (Equiv.swap a b).injective.ne ne
  · rw [ite_eq_right et]
    by_cases ft : f ∈ T
    · have symm : Adj f e := by
        obtain ⟨h, v, hv, hw⟩ := hadj
        exact ⟨h.symm, v, hw, hv⟩
      rw [ite_eq_left ft, ← outside f e ft he et symm]
      exact (Equiv.swap a b).injective.ne ne
    · rw [ite_eq_right ft]
      exact ne

private theorem collision : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    let Band : SetE → Color → ℕ → ℕ → SetE := fun S c a b => S.filter (fun e => c e = a ∨ c e = b)
    let Reach : SetE → E → E → Prop := fun T => Relation.ReflTransGen (fun e f => e ∈ T ∧ f ∈ T ∧ Adj e f)
    let Forced : SetE → Lists → Color → ℕ → ℕ → SetE := fun S L c a b => (Only S L a b).filter (fun e => c e = a ∨ c e = b)
    (∀ S L a b c, a ≠ b → ¬ Sol S L → Fits S (Push L a b) c → ∃ e ∈ Forced S L c a b, ∃ f ∈ Forced S L c b a, Reach (Band S c a b) e f)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Supp Only Push Band Reach Forced
    S L a b c hab unsat fits
  let U := Band S c a b
  let T := U.filter (fun e => ∃ f ∈ Forced S L c b a, Reach U e f)
  by_contra bad
  have closed : ∀ e ∈ T, ∀ g ∈ U, Adj e g → g ∈ T := by
    intro e he g hg adj
    obtain ⟨heu, f, hf, path⟩ := Finset.mem_filter.mp he
    obtain ⟨ne, v, hv, hw⟩ := adj
    have symm : Adj g e := ⟨ne.symm, v, hw, hv⟩
    exact Finset.mem_filter.mpr
      ⟨hg, f, hf, Relation.ReflTransGen.head ⟨hg, heu, symm⟩ path⟩
  let d : Color := fun e => if e ∈ T then Equiv.swap a b (c e) else c e
  have pd : Proper S d := switchColor V E ends S c a b T fits.1
    ⟨Finset.filter_subset _ _, closed⟩
  apply unsat
  refine ⟨d, pd, ?_⟩
  intro e he
  have use := fits.2 e he
  dsimp only [Push] at use
  dsimp only [d]
  by_cases et : e ∈ T
  · rw [ite_eq_left et]
    obtain ⟨eU, f, hf, path⟩ := Finset.mem_filter.mp et
    rcases (Finset.mem_filter.mp eU).2 with ca | cb
    · rw [ca, Equiv.swap_apply_left]
      by_contra nb
      rw [ite_eq_right (fun h => nb h.1), ca] at use
      have ea : e ∈ Forced S L c a b := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, .inl ca⟩
        · exact Finset.mem_filter.mpr ⟨he, use⟩
        · exact fun h => nb (Finset.mem_filter.mp h).2
      exact bad ⟨e, ea, f, hf, path⟩
    · rw [cb, Equiv.swap_apply_right]
      rw [cb] at use
      by_contra na
      by_cases hb : b ∈ L e
      · rw [ite_eq_left ⟨hb, na⟩] at use
        rcases Finset.mem_insert.mp use with eq | rem
        · exact hab eq.symm
        · exact Finset.notMem_erase _ _ rem
      · rw [ite_eq_right (fun h => hb h.1)] at use
        exact hb use
  · rw [ite_eq_right et]
    by_cases h : b ∈ L e ∧ a ∉ L e
    · rw [ite_eq_left h] at use
      rcases Finset.mem_insert.mp use with ca | rem
      · have eb : e ∈ Forced S L c b a := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, .inr ca⟩
          · exact Finset.mem_filter.mpr ⟨he, h.1⟩
          · exact fun h' => h.2 (Finset.mem_filter.mp h').2
        have eu : e ∈ U := Finset.mem_filter.mpr ⟨he, .inl ca⟩
        exact (et (Finset.mem_filter.mpr ⟨eu, e, eb, .refl⟩)).elim
      · exact (Finset.mem_erase.mp rem).2
    · rwa [ite_eq_right h] at use

theorem Conjectures.ListEdgeColouring.ShortestForcedChain : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    (∀ S L a b c, a ≠ b → ¬ Sol S L → Fits S (Push L a b) c → Bridge S L a b)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Supp Shared Only Push Bridge
    S L a b c hab unsat fits
  let U := S.filter (fun e => c e = a ∨ c e = b)
  let R := fun e f => e ∈ U ∧ f ∈ U ∧ Adj e f
  let M := fun d g => (Only S L d g).filter (fun e => c e = d ∨ c e = g)
  let paths := fun m : ℕ => ∃ f : ℕ → E,
    f 0 ∈ M a b ∧ f m ∈ M b a ∧ ∀ i < m, R (f i) (f (i+1))
  have realize (u v : E) (h : Relation.ReflTransGen R u v) :
      ∃ m : ℕ, ∃ f : ℕ → E, f 0 = u ∧ f m = v ∧ ∀ i < m, R (f i) (f (i+1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | @tail y z _ step ih =>
      obtain ⟨m, p, start, last, walk⟩ := ih
      let q := fun i => if i ≤ m then p i else z
      have old (i : ℕ) (hi : i ≤ m) : q i = p i := ite_eq_left hi
      have final : q (m+1) = z := ite_eq_right (by omega)
      refine ⟨m+1, q, (old 0 (Nat.zero_le _)).trans start, final, ?_⟩
      intro i hi
      rcases (show i < m ∨ i = m by omega) with hlt | rfl
      · rw [old i hlt.le, old (i+1) hlt]
        exact walk i hlt
      · rw [old _ le_rfl, last, final]
        exact step
  have available : ∃ m, paths m := by
    obtain ⟨u, hu, v, hv, route⟩ := collision V E ends S L a b c hab unsat fits
    obtain ⟨m, p, h0, hm, walk⟩ := realize u v route
    exact ⟨m, p, by rwa [h0], by rwa [hm], walk⟩
  let m := Nat.find available
  obtain ⟨f, first, last, step⟩ := Nat.find_spec available
  have minimal (i : ℕ) (hi : i < m) : ¬ paths i := Nat.find_min available hi
  have start : f 0 ∈ Only S L a b := (Finset.mem_filter.mp first).1
  have finish : f m ∈ Only S L b a := (Finset.mem_filter.mp last).1
  have mp : 0 < m := by
    by_contra! zero
    rw [show m = 0 by omega] at finish
    exact (Finset.mem_sdiff.mp finish).2 (Finset.mem_sdiff.mp start).1
  have band (i : ℕ) (hi : i ≤ m) : f i ∈ S ∧ (c (f i) = a ∨ c (f i) = b) := by
    refine Finset.mem_filter.mp (show f i ∈ U from ?_)
    cases i with
    | zero => exact (step 0 mp).1
    | succ i => exact (step i hi).2.1
  have colored (i : ℕ) (hi : i ≤ m) (hb : c (f i) = b) : a ∈ L (f i) ∧ b ∈ L (f i) := by
    have he := fits.2 (f i) (band i hi).1
    dsimp only [Push] at he
    rw [hb] at he
    by_cases h : b ∈ L (f i) ∧ a ∉ L (f i)
    · rw [ite_eq_left h] at he
      rcases Finset.mem_insert.mp he with hba | hrem
      · exact (hab hba.symm).elim
      · exact (Finset.notMem_erase _ _ hrem).elim
    · rw [ite_eq_right h] at he
      exact ⟨Classical.byContradiction fun ha => h ⟨he, ha⟩, he⟩
  have col0 : c (f 0) = a := by
    rcases (band 0 (Nat.zero_le _)).2 with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp start).2 (Finset.mem_filter.mpr
        ⟨(band 0 (Nat.zero_le _)).1, (colored 0 (Nat.zero_le _) h).2⟩)).elim
  have colm : c (f m) = a := by
    rcases (band m le_rfl).2 with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp finish).2 (Finset.mem_filter.mpr
        ⟨(band m le_rfl).1, (colored m le_rfl h).1⟩)).elim
  have parity (i : ℕ) (hi : i ≤ m) : c (f i) = if i % 2 = 0 then a else b := by
    induction i with
    | zero => exact col0
    | succ i ih =>
      have ne := fits.1 _ (band i (by omega)).1 _ (band (i+1) hi).1 (step i hi).2.2
      rw [ih (by omega)] at ne
      rcases (band (i+1) hi).2 with ha | hb
      · rw [ha] at ne ⊢
        rw [ite_eq_left (show (i+1) % 2 = 0 by
          by_contra h
          rw [ite_eq_left (show i % 2 = 0 by omega)] at ne
          exact ne rfl)]
      · rw [hb] at ne ⊢
        rw [ite_eq_right (show ¬ (i+1) % 2 = 0 by
          intro h
          rw [ite_eq_right (show ¬ i % 2 = 0 by omega)] at ne
          exact ne rfl)]
  have even : m % 2 = 0 := by
    have h := parity m le_rfl
    by_contra ne
    rw [ite_eq_right ne, colm] at h
    exact hab h
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ m) : f i ≠ f j := by
    intro eq
    let g := fun t : ℕ => if t < i then f t else f (j+(t-i))
    have left (t : ℕ) (ht : t ≤ i) : g t = f t := by
      rcases lt_or_eq_of_le ht with h | rfl
      · exact ite_eq_left h
      · simp [g, eq]
    have right (t : ℕ) (ht : i ≤ t) : g t = f (j+(t-i)) := ite_eq_right (by omega)
    apply minimal (i+(m-j)) (by omega)
    refine ⟨g, ?_, ?_, ?_⟩
    · rwa [left 0 (Nat.zero_le _)]
    · rw [right _ (by omega), show j+(i+(m-j)-i) = m by omega]
      exact last
    · intro t ht
      by_cases h : t < i
      · rw [left _ h.le, left _ h]
        exact step t (by omega)
      · rw [right t (by omega), right (t+1) (by omega),
          show j+(t+1-i) = j+(t-i)+1 by omega]
        exact step _ (by omega)
  have inject : Set.InjOn f (Set.Iic m) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h hj eq).elim
    · exact h
    · exact (distinct j i h hi eq.symm).elim
  refine ⟨m, by omega, Nat.even_iff.mpr even, f, inject, start, finish, ?_,
    fun i hi => (step i hi).2.2, ?_⟩
  · intro i hi him
    obtain ⟨hs, hc⟩ := band i him.le
    have noRight : f i ∉ M b a := by
      intro h
      exact minimal i him ⟨f, first, h, fun j hj => step j (by omega)⟩
    have noLeft : f i ∉ M a b := by
      intro h
      apply minimal (m-i) (by omega)
      refine ⟨fun t => f (i+t), h, ?_, ?_⟩
      · change f (i+(m-i)) ∈ M b a
        rw [Nat.add_sub_of_le him.le]
        exact last
      · intro t ht
        change R (f (i+t)) (f (i+(t+1)))
        rw [← Nat.add_assoc]
        exact step _ (by omega)
    have existsOne : a ∈ L (f i) ∨ b ∈ L (f i) := by
      have he := fits.2 (f i) hs
      dsimp only [Push] at he
      by_cases h : b ∈ L (f i) ∧ a ∉ L (f i)
      · exact .inr h.1
      · rw [ite_eq_right h] at he
        rcases hc with ha | hb
        · exact .inl (ha ▸ he)
        · exact .inr (hb ▸ he)
    apply Finset.mem_inter.mpr
    rcases existsOne with ha | hb
    · have haS : f i ∈ Supp S L a := Finset.mem_filter.mpr ⟨hs, ha⟩
      refine ⟨haS, ?_⟩
      by_contra hn
      exact noLeft (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haS, hn⟩, hc⟩)
    · have hbS : f i ∈ Supp S L b := Finset.mem_filter.mpr ⟨hs, hb⟩
      refine ⟨?_, hbS⟩
      by_contra hn
      exact noRight (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbS, hn⟩, hc.symm⟩)
  · intro i hi j hj _ hij adj
    apply fits.1 _ (band i hi).1 _ (band j hj).1 adj
    rw [parity i hi, parity j hj, hij]
