import Mathlib

private theorem mergeSupports : (
by
  classical
  exact ∀ (V E : Type) [Fintype E] (_ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    (∀ S k L, Exact S k L → ∀ a b : ℕ, a ≠ b → Exact S k (Push L a b) ∧ Supp S (Push L a b) a = Supp S L a ∪ Supp S L b ∧ Supp S (Push L a b) b = Shared S L a b ∧ ∀ d, d ≠ a → d ≠ b → Supp S (Push L a b) d = Supp S L d)
  ) := by
  classical
  intro V E _ _ SetE Lists Exact Supp Shared Push S k L hex a b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    unfold Push
    split
    · next h =>
        have hn : a ∉ (L e).erase b := fun hm => h.2 (Finset.mem_erase.mp hm).2
        have hp : 1 ≤ (L e).card := Finset.card_pos.mpr ⟨b, h.1⟩
        rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem h.1,
          Nat.sub_add_cancel hp, hex e he]
    · exact hex e he
  · ext e
    rw [Finset.mem_union]
    simp only [Supp, Finset.mem_filter, Push]
    split
    · rw [Finset.mem_insert]
      tauto
    · tauto
  · ext e
    unfold Shared
    rw [Finset.mem_inter]
    simp only [Supp, Finset.mem_filter, Push]
    split
    · rw [Finset.mem_insert, Finset.mem_erase]
      have hba := hab.symm
      tauto
    · tauto
  · intro d hda hdb
    ext e
    simp only [Supp, Finset.mem_filter, Push]
    split
    · simp [hda, hdb]
    · rfl

private theorem compressed : (by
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
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    (∀ S k L, Core S k L → ∀ a b, Cmp S L a b → Sol S (Push L a b))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best
    Core Cmp Push S k L core a b cmp
  have hab : a ≠ b := by rintro rfl; exact cmp.1 (Finset.Subset.refl _)
  let M := Push L a b
  obtain ⟨hm, ha, hb, hd⟩ := mergeSupports V E ends S k L core.1.2.1 a b hab
  change Supp S M a = Supp S L a ∪ Supp S L b at ha
  change Supp S M b = Supp S L a ∩ Supp S L b at hb
  change ∀ d, d ≠ a → d ≠ b → Supp S M d = Supp S L d at hd
  by_contra bad
  have compare := core.2.2 M ⟨core.1.1, hm, bad⟩
  let P := S.biUnion L ∪ S.biUnion M ∪ ({a,b} : Finset ℕ)
  have sumOf (F : Lists) (sub : S.biUnion F ⊆ P) :
      Energy S F = ∑ t ∈ P, (Supp S F t).card ^ 2 := by
    trans ∑ e ∈ S, ∑ t ∈ P, if t ∈ F e then (Supp S F t).card else 0
    · refine Finset.sum_congr rfl fun e he => ?_
      have fsub : F e ⊆ P := fun _ h => sub (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fsub]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, sq]
  have ml : S.biUnion M ⊆ P := Finset.subset_union_right.trans Finset.subset_union_left
  have ll : S.biUnion L ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  have pp : ({a,b} : Finset ℕ) ⊆ P := Finset.subset_union_right
  have same : ∑ t ∈ P \ {a,b}, (Supp S M t).card ^ 2 =
      ∑ t ∈ P \ {a,b}, (Supp S L t).card ^ 2 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := (Finset.mem_sdiff.mp ht).2
    have neq : t ≠ a ∧ t ≠ b := by simpa using h
    rw [hd t neq.1 neq.2]
  rw [sumOf M ml, sumOf L ll,
    ← Finset.sum_sdiff (f := fun t => (Supp S M t).card ^ 2) pp,
    ← Finset.sum_sdiff (f := fun t => (Supp S L t).card ^ 2) pp,
    same, Finset.sum_pair hab, Finset.sum_pair hab] at compare
  have bound := Nat.le_of_add_le_add_left compare
  rw [ha, hb] at bound
  let I := Supp S L a ∩ Supp S L b
  let U := Supp S L a ∪ Supp S L b
  have smallA : I.card < (Supp S L a).card := by
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_left, fun sub => cmp.1 (sub.trans Finset.inter_subset_right)⟩
  have smallB : I.card < (Supp S L b).card := by
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_right, fun sub => cmp.2 (sub.trans Finset.inter_subset_left)⟩
  have total : I.card + U.card = (Supp S L a).card + (Supp S L b).card :=
    Finset.card_inter_add_card_union _ _
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le smallA.le
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le smallB.le
  have hU : U.card = I.card + x + y := by omega
  have xp : 0 < x := by omega
  have yp : 0 < y := by omega
  change U.card ^ 2 + I.card ^ 2 ≤ (Supp S L a).card ^ 2 + (Supp S L b).card ^ 2 at bound
  rw [hU, hx, hy] at bound
  nlinarith only [bound, Nat.mul_pos xp yp]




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

private theorem shortest : (by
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

private theorem auxIncomparableSupportRoutes : (by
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
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    (∀ S k L, Core S k L → BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First
    Best Core Cmp Shared Only Bridge BridgeAll S k L core
  have all : BridgeAll S L := by
    intro a b cmp
    have hab : a ≠ b := by rintro rfl; exact cmp.1 (Finset.Subset.refl _)
    obtain ⟨c, fit⟩ := compressed V E ends S k L core a b cmp
    exact shortest V E ends S L a b c hab core.1.2.2 fit
  obtain ⟨c, proper, count⟩ := core.1.1
  have sub (e : E) (he : e ∈ S) : L e ⊆ Pot S L :=
    fun _ h => Finset.mem_biUnion.mpr ⟨e, he, h⟩
  have active : S.Nonempty := by
    by_contra h
    exact core.1.2.2 ⟨c, proper, fun e he => (h ⟨e, he⟩).elim⟩
  have more : k < (Pot S L).card := by
    by_contra! low
    have same (e : E) (he : e ∈ S) : L e = Pot S L := by
      refine Finset.eq_of_subset_of_card_le (sub e he) ?_
      rw [core.1.2.1 e he]
      exact low
    obtain ⟨e, he⟩ := active
    have hcap : (S.image c).card ≤ (Pot S L).card := by
      rw [← same e he, core.1.2.1 e he]
      exact count
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(S.image c) ≤ Fintype.card ↥(Pot S L) by
        rw [Fintype.card_coe, Fintype.card_coe]
        exact hcap)
    let g : Color := fun x => if hx : x ∈ S then
        (emb ⟨c x, Finset.mem_image_of_mem _ hx⟩).val else 0
    apply core.1.2.2
    refine ⟨g, ?_, ?_⟩
    · intro x hx y hy hxy eq
      dsimp only [g] at eq
      rw [dite_eq_left hx, dite_eq_left hy] at eq
      exact proper x hx y hy hxy (congrArg Subtype.val (emb.injective (Subtype.ext eq)))
    · intro x hx
      rw [same x hx]
      dsimp only [g]
      rw [dite_eq_left hx]
      exact (emb _).property
  refine ⟨all, ?_, more⟩
  have pot : (Pot S L).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image (Pot S L) (fun d => (Supp S L d).card) pot
  obtain ⟨e, he, mem⟩ := Finset.mem_biUnion.mp ha
  have hmiss : ¬ Pot S L ⊆ L e := by
    intro h
    have le := Finset.card_le_card h
    rw [core.1.2.1 e he] at le
    exact (not_le.mpr more) le
  obtain ⟨b, hb, absent⟩ := Finset.not_subset.mp hmiss
  have noSub : ¬ Supp S L a ⊆ Supp S L b := fun h =>
    absent (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨he, mem⟩))).2
  refine ⟨a, b, noSub, ?_⟩
  intro reverse
  have eq := Finset.eq_of_subset_of_card_le reverse (least b hb)
  exact noSub (by rw [eq])

private theorem auxCooccurrenceAfterMerge : (by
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
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    (∀ S k L, Core S k L → Joint S L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First
    Best Core Shared Joint S k L core a ha b hb
  obtain ⟨e, he, ea⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨f, hf, fb⟩ := Finset.mem_biUnion.mp hb
  have eA : e ∈ Supp S L a := Finset.mem_filter.mpr ⟨he, ea⟩
  have fB : f ∈ Supp S L b := Finset.mem_filter.mpr ⟨hf, fb⟩
  by_contra none
  have noA : ¬ Supp S L a ⊆ Supp S L b :=
    fun h => none ⟨e, Finset.mem_inter.mpr ⟨eA, h eA⟩⟩
  have noB : ¬ Supp S L b ⊆ Supp S L a :=
    fun h => none ⟨f, Finset.mem_inter.mpr ⟨h fB, fB⟩⟩
  have hab : a ≠ b := by rintro rfl; exact noA (Finset.Subset.refl _)
  let M : Lists := fun t => if b ∈ L t ∧ a ∉ L t then insert a ((L t).erase b) else L t
  obtain ⟨c, proper, fits⟩ := compressed V E ends S k L core a b ⟨noA, noB⟩
  change ∀ t ∈ S, c t ∈ M t at fits
  have support : Supp S M b = Shared S L a b :=
    (mergeSupports V E ends S k L core.1.2.1 a b hab).2.2.1
  have noColor (t : E) (ht : t ∈ S) : c t ≠ b := by
    intro h
    apply none
    rw [← support]
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, h ▸ fits t ht⟩⟩
  let d : Color := fun t => if c t = a ∧ a ∉ L t then b else c t
  have recover (t : E) (ht : t ∈ S) : (if d t = b then a else d t) = c t := by
    by_cases h : c t = a ∧ a ∉ L t
    · have q : d t = b := ite_eq_left h
      rw [ite_eq_left q]
      exact h.1.symm
    · have q : d t = c t := ite_eq_right h
      have ne : d t ≠ b := fun h => noColor t ht (q.symm.trans h)
      rw [ite_eq_right ne]
      exact q
  apply core.1.2.2
  refine ⟨d, ?_, ?_⟩
  · intro u hu v hv adj h
    apply proper u hu v hv adj
    rw [← recover u hu, ← recover v hv, h]
  · intro t ht
    have mem := fits t ht
    dsimp only [M] at mem
    dsimp only [d]
    by_cases h : c t = a ∧ a ∉ L t
    · rw [ite_eq_left h]
      by_contra absent
      rw [ite_eq_right (fun q => absent q.1), h.1] at mem
      exact h.2 mem
    · rw [ite_eq_right h]
      by_cases q : b ∈ L t ∧ a ∉ L t
      · rw [ite_eq_left q] at mem
        rcases Finset.mem_insert.mp mem with eq | kept
        · exact (h ⟨eq, q.2⟩).elim
        · exact (Finset.mem_erase.mp kept).2
      · rwa [ite_eq_right q] at mem

private theorem longChain : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    (∀ S L, BridgeAll S L → ¬ ShortLink S L → ∀ a b, Cmp S L a b → 3 ≤ (Shared S L a b).card)) := by
  classical
  intro V E _ ends SetE Lists Adj Supp Cmp Shared Only Bridge BridgeAll ShortLink
    S L bridges noShort a b cmp
  obtain ⟨m, low, even, f, inj, start, finish, mid, edges, separate⟩ := bridges a b cmp
  have length : 4 ≤ m := by
    by_contra! few
    have parity := Nat.even_iff.mp even
    have eq : m = 2 := by omega
    subst m
    exact noShort ⟨a, b, f 0, f 1, f 2, start, finish, mid 1 (by decide) (by decide),
      edges 0 (by decide), edges 1 (by decide),
      separate 0 (by decide) 2 le_rfl (by decide) (by decide)⟩
  have diff (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (hne : i ≠ j) : f i ≠ f j :=
    fun eq => hne (inj hi hj eq)
  show 2 < (Shared S L a b).card
  exact Finset.two_lt_card.mpr ⟨f 1, mid 1 (by decide) (by omega),
    f 2, mid 2 (by decide) (by omega), f 3, mid 3 (by decide) (by omega),
    diff 1 2 (by omega) (by omega) (by decide), diff 1 3 (by omega) (by omega) (by decide),
    diff 2 3 (by omega) (by omega) (by decide)⟩

private theorem auxPairIncidenceCap : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    (∀ S k L, Exact S k L → Joint S L → BridgeAll S L → ¬ ShortLink S L → Count S k L)) := by
  classical
  intro V E _ ends SetE Lists Adj Exact Pot Supp Cmp Shared Only Bridge Joint BridgeAll ShortLink
    Cross Count S k L hex joint bridges noShort
  let P := Pot S L
  have occ (p : ℕ × ℕ) (hp : p ∈ P.offDiag) :
      Shared S L p.1 p.2 = S.filter (fun e => p ∈ (L e).offDiag) := by
    have ne := (Finset.mem_offDiag.mp hp).2.2
    apply Finset.ext
    intro e
    dsimp only [Shared, Supp]
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2, ne⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2.1⟩⟩
  have pairCount :
      ∑ p ∈ P.offDiag, (Shared S L p.1 p.2).card = S.card * k * (k-1) := by
    calc
      _ = ∑ p ∈ P.offDiag, ∑ e ∈ S, if p ∈ (L e).offDiag then 1 else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [occ p hp, Finset.sum_boole, Nat.cast_id]
      _ = ∑ _e ∈ S, k * (k-1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        have sub : L e ⊆ P := fun _ h => Finset.mem_biUnion.mpr ⟨e, he, h⟩
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.offDiag_mono sub),
          Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, Finset.offDiag_card, hex e he,
          Nat.mul_sub, Nat.mul_one]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]
  have sub : Cross S L ⊆ P.offDiag := by
    intro p hp
    obtain ⟨all, bad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp all
    refine Finset.mem_offDiag.mpr ⟨hp₁, hp₂, ?_⟩
    intro eq
    exact bad.1 (by rw [eq])
  have lower : ∑ p ∈ P.offDiag, (1 + (if p ∈ Cross S L then 2 else 0)) ≤
      ∑ p ∈ P.offDiag, (Shared S L p.1 p.2).card := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hp
    by_cases h : p ∈ Cross S L
    · rw [ite_eq_left h]
      exact longChain V E ends S L bridges noShort p.1 p.2 (Finset.mem_filter.mp h).2
    · rw [ite_eq_right h, Nat.add_zero]
      exact Finset.card_pos.mpr (joint p.1 ha p.2 hb)
  rw [pairCount, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id,
    Nat.mul_one, Finset.offDiag_card, Nat.mul_comm _ 2] at lower
  change P.card * (P.card - 1) + 2 * (Cross S L).card ≤ _
  rw [Nat.mul_sub, Nat.mul_one]
  exact lower

private theorem regionSwap : (by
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
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let SwapLists : SetE → Lists → ℕ → ℕ → Lists := fun T L a b e => if e ∈ T then (L e).image (Equiv.swap a b) else L e
    (∀ S L a b T, Closed (Supp S L a ∪ Supp S L b) T → (Sol S (SwapLists T L a b) ↔ Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Supp Closed SwapLists
    S L a b T closed
  let changeColor (c : Color) : Color :=
    fun e => if e ∈ T then Equiv.swap a b (c e) else c e
  have preserve (c : Color) (proper : Proper S c)
      (fits : ∀ e ∈ S, e ∉ T → c e ∈ L e) : Proper S (changeColor c) := by
    have outside (e f : E) (he : e ∈ T) (hf : f ∈ S) (hft : f ∉ T) (hadj : Adj e f) :
        Equiv.swap a b (c f) = c f := by
      have absent : f ∉ Supp S L a ∪ Supp S L b := fun h => hft (closed.2 e he f h hadj)
      have ha : c f ≠ a := fun h =>
        absent (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h ▸ fits f hf hft⟩))
      have hb : c f ≠ b := fun h =>
        absent (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, h ▸ fits f hf hft⟩))
      exact Equiv.swap_apply_of_ne_of_ne ha hb
    intro e he f hf hadj
    have ne := proper e he f hf hadj
    dsimp only [changeColor]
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
  constructor
  · rintro ⟨c, hp, fits⟩
    have outside : ∀ e ∈ S, e ∉ T → c e ∈ L e := by
      intro e he het
      have h := fits e he
      simpa only [SwapLists, ite_eq_right het] using h
    refine ⟨changeColor c, preserve c hp outside, ?_⟩
    intro e he
    dsimp only [changeColor]
    by_cases het : e ∈ T
    · rw [ite_eq_left het]
      have h := fits e he
      simp only [SwapLists, ite_eq_left het] at h
      obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h
      rw [← ex, Equiv.swap_apply_self]
      exact hx
    · rw [ite_eq_right het]
      exact outside e he het
  · rintro ⟨c, hp, fits⟩
    refine ⟨changeColor c, preserve c hp (fun e he _ => fits e he), ?_⟩
    intro e he
    dsimp only [changeColor, SwapLists]
    by_cases het : e ∈ T
    · rw [ite_eq_left het, ite_eq_left het]
      exact Finset.mem_image_of_mem _ (fits e he)
    · rw [ite_eq_right het, ite_eq_right het]
      exact fits e he

private theorem auxRegionalFrequencyOrder : (by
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
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    (∀ S k L, Core S k L → Dominates S L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best
    Core Closed Dominates S k L core a b hab order T closed
  let sw := Equiv.swap a b
  let M : Lists := fun e => if e ∈ T then (L e).image sw else L e
  have bad : Bad S k M := by
    refine ⟨core.1.1, ?_, fun h => core.1.2.2 ((regionSwap V E ends S L a b T closed).mp h)⟩
    intro e he
    dsimp only [M]
    by_cases et : e ∈ T
    · rw [ite_eq_left et, Finset.card_image_of_injective _ sw.injective]
      exact core.1.2.1 e he
    · rw [ite_eq_right et]
      exact core.1.2.1 e he
  have compare := core.2.2 M bad
  have inside (t : ℕ) : Supp S M t ∩ T = Supp S L (sw t) ∩ T := by
    apply Finset.ext
    intro e
    constructor
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_inter.mp h
      obtain ⟨es, tm⟩ := Finset.mem_filter.mp he
      dsimp only [M] at tm
      rw [ite_eq_left et] at tm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp tm
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨es, by
        simpa only [sw, Equiv.swap_apply_self] using hu⟩, et⟩
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_inter.mp h
      obtain ⟨es, tm⟩ := Finset.mem_filter.mp he
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨es, ?_⟩, et⟩
      dsimp only [M]
      rw [ite_eq_left et]
      exact Finset.mem_image.mpr ⟨sw t, tm, Equiv.swap_apply_self _ _ _⟩
  have outside (t : ℕ) : Supp S M t \ T = Supp S L t \ T := by
    apply Finset.ext
    intro e
    constructor
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_sdiff.mp h
      obtain ⟨es, tm⟩ := Finset.mem_filter.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨es, by
        simpa only [M, ite_eq_right et] using tm⟩, et⟩
    · intro h
      obtain ⟨he, et⟩ := Finset.mem_sdiff.mp h
      obtain ⟨es, tl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨es, by
        simpa only [M, ite_eq_right et] using tl⟩, et⟩
  have shift (t : ℕ) : (Supp S M t).card + (T ∩ Supp S L t).card =
      (Supp S L t).card + (T ∩ Supp S L (sw t)).card := by
    have m := Finset.card_sdiff_add_card_inter (Supp S M t) T
    have l := Finset.card_sdiff_add_card_inter (Supp S L t) T
    rw [outside, inside, Finset.inter_comm] at m
    rw [Finset.inter_comm] at l
    omega
  let P := S.biUnion L ∪ S.biUnion M ∪ ({a,b} : Finset ℕ)
  have sumOf (F : Lists) (sub : S.biUnion F ⊆ P) :
      Energy S F = ∑ t ∈ P, (Supp S F t).card ^ 2 := by
    trans ∑ e ∈ S, ∑ t ∈ P, if t ∈ F e then (Supp S F t).card else 0
    · refine Finset.sum_congr rfl fun e he => ?_
      have fsub : F e ⊆ P := fun _ h => sub (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fsub]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, sq]
  have ml : S.biUnion M ⊆ P := Finset.subset_union_right.trans Finset.subset_union_left
  have ll : S.biUnion L ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  have pp : ({a,b} : Finset ℕ) ⊆ P := Finset.subset_union_right
  have same : ∑ t ∈ P \ {a,b}, (Supp S M t).card ^ 2 =
      ∑ t ∈ P \ {a,b}, (Supp S L t).card ^ 2 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := (Finset.mem_sdiff.mp ht).2
    have neq : t ≠ a ∧ t ≠ b := by simpa using h
    have s := shift t
    rw [show sw t = t from Equiv.swap_apply_of_ne_of_ne neq.1 neq.2] at s
    rw [Nat.add_right_cancel s]
  rw [sumOf M ml, sumOf L ll,
    ← Finset.sum_sdiff (f := fun t => (Supp S M t).card ^ 2) pp,
    ← Finset.sum_sdiff (f := fun t => (Supp S L t).card ^ 2) pp,
    same, Finset.sum_pair hab, Finset.sum_pair hab] at compare
  have bound := Nat.le_of_add_le_add_left compare
  by_contra! lt
  have sa := shift a
  have sb := shift b
  rw [show sw a = b from Equiv.swap_apply_left _ _] at sa
  rw [show sw b = a from Equiv.swap_apply_right _ _] at sb
  let d := (T ∩ Supp S L b).card - (T ∩ Supp S L a).card
  have ha : (Supp S M a).card = (Supp S L a).card + d := by omega
  have hb : (Supp S L b).card = (Supp S M b).card + d := by omega
  have hlt : (Supp S M b).card < (Supp S L a).card := by omega
  have dpos : 0 < d := by omega
  rw [ha, hb] at bound
  nlinarith only [bound, Nat.mul_lt_mul_of_pos_right hlt dpos]

private theorem auxFrequencyOmissionBudget : (by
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
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    (∀ S k L, Core S k L → (∀ a : ℕ, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card * (S.card-k))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First Best Core S k L core
  obtain ⟨⟨⟨c, hp, hc⟩, hex, hno⟩, first, _⟩ := core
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
  have residual (c : Color) (hp : Proper S c) (hc : (S.image c).card ≤ k)
      (i : ℕ) (hi : i ∈ S.image c) :
      Plain (S \ S.filter (fun x => c x = i)) (k-1) := by
    let D := S.filter (fun x => c x = i)
    have sub : (S \ D).image c ⊆ (S.image c).erase i := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hxs,hxD⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hxD (Finset.mem_filter.mpr ⟨hxs,h⟩),
        Finset.mem_image.mpr ⟨x,hxs,rfl⟩⟩
    refine ⟨c, fun x hx y hy => hp x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1, ?_⟩
    exact le_trans (Finset.card_le_card sub)
      (by rw [Finset.card_erase_of_mem hi]; exact Nat.sub_le_sub_right hc 1)
  have ne : S.Nonempty := by
    by_contra hn
    exact hno ⟨c,hp,fun e he => (hn ⟨e,he⟩).elim⟩
  have pos : 0 < k := lt_of_lt_of_le (Finset.card_pos.mpr (ne.image c)) hc
  have ord : k ≤ (S.image c).card := by
    by_contra! lt
    exact hno (solve lt ⟨c,hp,le_rfl⟩ (fun e he => (hex e he).symm ▸ lt.le))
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
  have cap (a : ℕ) : (Supp S L a).card + k ≤ S.card := by
    have sub : S.image c ⊆ (S \ Supp S L a).image c := by
      intro i hi
      have mtch : ∀ e ∈ S.filter (fun x => c x = i), ∀ f ∈ S.filter (fun x => c x = i), ¬ Adj e f := by
        intro x hx y hy hxy
        obtain ⟨hxs,hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hys,hyi⟩ := Finset.mem_filter.mp hy
        exact hp x hxs y hys hxy (hxi.trans hyi.symm)
      obtain ⟨e,he,hn⟩ := omitted mtch (residual c hp hc i hi) a
      obtain ⟨hes,hei⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨hes,fun h => hn (Finset.mem_filter.mp h).2⟩,hei⟩
    have le := le_trans ord (le_trans (Finset.card_le_card sub) Finset.card_image_le)
    have card := Finset.card_sdiff_add_card_eq_card (show Supp S L a ⊆ S from Finset.filter_subset _ _)
    omega
  refine ⟨cap, ?_⟩
  have swap (w : ℕ → ℕ) :
      (∑ e ∈ S, ∑ a ∈ L e, w a) = ∑ a ∈ Pot S L, (Supp S L a).card * w a := by
    calc
      _ = ∑ e ∈ S, ∑ a ∈ Pot S L, if a ∈ L e then w a else 0 := by
        refine Finset.sum_congr rfl ?_
        intro e he
        rw [← Finset.sum_filter]
        have eq : (Pot S L).filter (fun a => a ∈ L e) = L e := by
          ext a
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, h⟩, h⟩⟩
        rw [eq]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have total : (∑ a ∈ Pot S L, (Supp S L a).card) = S.card*k := by
    have h := swap (fun _ => 1)
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
    rw [← h]
    calc
      _ = ∑ _e ∈ S, k := Finset.sum_congr rfl hex
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [← total]
  calc
    _ ≤ ∑ _a ∈ Pot S L, (S.card-k) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h := cap a
      omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

private theorem auxMobilityFloor : (by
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
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Moves : SetE → Lists → E → Color → Finset ℕ := fun S L e c => (L e).filter (fun a => (Block S c e a).card = 1)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    (Loop → ∀ S k L e c, Bad S k L → Near S L e c → 2 ≤ (Moves S L e c).card ∧ ((Moves S L e c).card = 2 ↔ Full S k e ∧ ∀ f ∈ Link S e, c f ∈ L e))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Link Star Near
    Block Moves Par Full hl S k L e c hbad hnear
  have balance : (Moves S L e c).card + ((Link S e).filter (fun f => c f ∈ L e)).card = 2*k := by
    have hex := hbad.2.1
    have hno := hbad.2.2
    have bound : ∀ a ∈ L e, 1 ≤ (Block S c e a).card ∧ (Block S c e a).card ≤ 2 := by
      intro a ha
      have symm : ∀ {f g}, Adj f g → Adj g f := by
        rintro f g ⟨hne, v, hvf, hvg⟩
        exact ⟨hne.symm, v, hvg, hvf⟩
      have extend : ∀ d : Color, Fits (S.erase e) L d →
          (∀ f ∈ S, Adj e f → d f ≠ a) → Sol S L := by
        intro d hd hfree
        refine ⟨fun f => if f = e then a else d f, ?_, ?_⟩
        · intro f hf g hg hfg
          dsimp only
          by_cases hfe : f = e
          · subst f
            rw [ite_eq_left rfl, ite_eq_right hfg.1.symm]
            exact (hfree g hg hfg).symm
          by_cases hge : g = e
          · subst g
            rw [ite_eq_right hfe, ite_eq_left rfl]
            exact hfree f hf (symm hfg)
          rw [ite_eq_right hfe, ite_eq_right hge]
          exact hd.1 f (Finset.mem_erase.mpr ⟨hfe, hf⟩) g (Finset.mem_erase.mpr ⟨hge, hg⟩) hfg
        · intro f hf
          dsimp only
          by_cases hfe : f = e
          · subst f; rw [ite_eq_left rfl]; exact ha
          · rw [ite_eq_right hfe]
            exact hd.2 f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
      let B := Block S c e a
      constructor
      · apply Finset.one_le_card.mpr
        by_contra hn
        apply hno
        refine extend c hnear.2 ?_
        intro f hf hfe heq
        exact hn ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf, hfe⟩, heq⟩⟩
      · let At : V → SetE := fun v => B.filter (fun f => v ∈ ends f)
        have off : ∀ f ∈ B, f ∈ S.erase e := by
          intro f hf
          obtain ⟨hs, hadj⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hf).1
          exact Finset.mem_erase.mpr ⟨hadj.1.symm, hs⟩
        have one : ∀ v, (At v).card ≤ 1 := by
          intro v
          refine Finset.card_le_one.mpr ?_
          intro f hf g hg
          obtain ⟨hbf, hvf⟩ := Finset.mem_filter.mp hf
          obtain ⟨hbg, hvg⟩ := Finset.mem_filter.mp hg
          by_contra hfg
          have hc := hnear.2.1 f (off f hbf) g (off g hbg) ⟨hfg, v, hvf, hvg⟩
          exact hc ((Finset.mem_filter.mp hbf).2.trans (Finset.mem_filter.mp hbg).2.symm)
        have hend : ∃ u v : V, ends e = Sym2.mk u v := by
          exact Sym2.inductionOn (f := fun i => ∃ u v, i = Sym2.mk u v) (ends e)
            (fun u v => ⟨u, v, rfl⟩)
        obtain ⟨u, v, he⟩ := hend
        have sub : B ⊆ At u ∪ At v := by
          intro f hf
          have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          obtain ⟨w, hwe, hwf⟩ := hadj.2
          rw [he] at hwe
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hf, hwf⟩))
          · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hf, hwf⟩))
        exact (Finset.card_le_card sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (one u) (one v)))
    have count : (∑ a ∈ L e, (Block S c e a).card) =
        ((Link S e).filter (fun f => c f ∈ L e)).card := by
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
    change ((L e).filter (fun a => (Block S c e a).card = 1)).card + _ = _
    rw [← count, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _a ∈ L e, 2 := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        obtain ⟨h1, h2⟩ := bound a ha
        split <;> omega
      _ = 2 * k := by rw [Finset.sum_const, smul_eq_mul, hex e hnear.1, mul_comm]
  have ordinary : (∀ u, (Star S u).card ≤ k) ∧ ∀ g ∈ S, (Link S g).card + 2 ≤ 2*k ∧
      ((Link S g).card + 2 = 2*k ↔ Full S k g) := by
    have hplain := hbad.1
    have star : ∀ u, (Star S u).card ≤ k := by
      intro u
      obtain ⟨c, hproper, hcard⟩ := hplain
      have hi : Set.InjOn c ↑(Star S u) := by
        intro f hf g hg heq
        obtain ⟨hfs, hfu⟩ := Finset.mem_filter.mp hf
        obtain ⟨hgs, hgu⟩ := Finset.mem_filter.mp hg
        by_contra hne
        exact hproper f hfs g hgs ⟨hne, u, hfu, hgu⟩ heq
      rw [← Finset.card_image_of_injOn hi]
      exact (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))).trans hcard
    refine ⟨star, ?_⟩
    intro e he
    have hends : ∃ u v : V, ends e = Sym2.mk u v :=
      Sym2.inductionOn (f := fun t => ∃ u v, t = Sym2.mk u v) (ends e)
        (fun u v => ⟨u, v, rfl⟩)
    obtain ⟨u, v, hv⟩ := hends
    have hdegree : (Link S e).card + (Par S e).card + 1 =
        (Star S u).card + (Star S v).card := by
      have h1 : u ∈ ends e := by rw [hv]; exact Sym2.mem_mk_left _ _
      have h2 : v ∈ ends e := by rw [hv]; exact Sym2.mem_mk_right _ _
      have hne : u ≠ v := fun h => hl e (hv.symm ▸ (Sym2.mk_isDiag_iff.mpr h))
      have hcap : Star S u ∩ Star S v = Par S e := by
        ext f
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hf, hu⟩, _, hv'⟩
          exact ⟨hf, Sym2.eq_of_ne_mem hne hu hv' h1 h2⟩
        · rintro ⟨hf, eq⟩
          rw [eq]
          exact ⟨⟨hf, h1⟩, hf, h2⟩
      have hcup : Star S u ∪ Star S v = insert e (Link S e) := by
        ext f
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro h
          by_cases heq : f = e
          · exact Or.inl heq
          right
          rcases h with ⟨hf, hu⟩ | ⟨hf, hv'⟩
          · exact ⟨hf, Ne.symm heq, u, h1, hu⟩
          · exact ⟨hf, Ne.symm heq, v, h2, hv'⟩
        · rintro (rfl | ⟨hf, _, x, hx, hxf⟩)
          · exact Or.inl ⟨he, h1⟩
          · rw [hv] at hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Or.inl ⟨hf, hxf⟩
            · exact Or.inr ⟨hf, hxf⟩
      have hn : e ∉ Link S e := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have h := Finset.card_union_add_card_inter (Star S u) (Star S v)
      rw [hcap, hcup, Finset.card_insert_of_notMem hn] at h
      omega
    have hpar : 1 ≤ (Par S e).card :=
      Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hu := star u
    have hv' := star v
    refine ⟨by omega, ?_⟩
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      intro w hw
      rw [hv] at hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega
    · rintro ⟨hp, hfull⟩
      have h1 := hfull u (by rw [hv]; exact Sym2.mem_mk_left _ _)
      have h2 := hfull v (by rw [hv]; exact Sym2.mem_mk_right _ _)
      omega
  obtain ⟨hd, hiff⟩ := ordinary.2 e hnear.1
  have hsub := Finset.filter_subset (fun f => c f ∈ L e) (Link S e)
  have hle := Finset.card_le_card hsub
  refine ⟨by omega, ?_⟩
  constructor
  · intro h
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨hiff.mp (by omega), ?_⟩
    intro f hf
    rw [← heq] at hf
    exact (Finset.mem_filter.mp hf).2
  · rintro ⟨hfull, hall⟩
    have heq := hiff.mpr hfull
    rw [Finset.filter_true_of_mem hall] at balance
    omega


private theorem auxOneHoleTransfer : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    (∀ S L e c, Near S L e c → ∀ a ∈ L e, ∀ f, Block S c e a = {f} → Slide S L e c f (Shift c e a) ∧ Near S L f (Shift c e a) ∧ a ∈ L f ∧ Block S (Shift c e a) f a = {e})) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Link Near Block Shift Slide S L e c near a ha f hf
  have adj_symm {u v : E} (h : Adj u v) : Adj v u := by
    obtain ⟨hn, w, hu, hv⟩ := h
    exact ⟨hn.symm, w, hv, hu⟩
  have single : f ∈ Block S c e a := by rw [hf]; exact Finset.mem_singleton_self _
  obtain ⟨hl, hfa⟩ := Finset.mem_filter.mp single
  obtain ⟨fs, ef⟩ := Finset.mem_filter.mp hl
  have fe : f ∈ S.erase e := Finset.mem_erase.mpr ⟨ef.1.symm, fs⟩
  have shift_e : Shift c e a e = a := Function.update_self _ _ _
  have shift_x {x : E} (hne : x ≠ e) : Shift c e a x = c x :=
    Function.update_of_ne hne _ _
  have distinct (x : E) (hx : x ∈ S.erase f) (h : Adj e x) :
      Shift c e a e ≠ Shift c e a x := by
    rw [shift_e, shift_x h.1.symm]
    intro heq
    have hm : x ∈ Block S c e a := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp hx).2, h⟩, heq.symm⟩
    rw [hf] at hm
    exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp hm)
  refine ⟨⟨near, hfa.symm ▸ ha, by rw [hfa, hf], by rw [hfa]⟩,
    ⟨fs, ?_, ?_⟩, hfa ▸ near.2.2 f fe, ?_⟩
  · intro x hx y hy adj
    by_cases hxe : x = e
    · subst x
      exact distinct y hy adj
    by_cases hye : y = e
    · subst y
      exact (distinct x hx (adj_symm adj)).symm
    rw [shift_x hxe, shift_x hye]
    exact near.2.1 x (Finset.mem_erase.mpr ⟨hxe, (Finset.mem_erase.mp hx).2⟩)
      y (Finset.mem_erase.mpr ⟨hye, (Finset.mem_erase.mp hy).2⟩) adj
  · intro x hx
    by_cases he : x = e
    · subst x
      rwa [shift_e]
    rw [shift_x he]
    exact near.2.2 x (Finset.mem_erase.mpr ⟨he, (Finset.mem_erase.mp hx).2⟩)
  · ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      obtain ⟨hlink, hx⟩ := Finset.mem_filter.mp hm
      obtain ⟨hxs, hfx⟩ := Finset.mem_filter.mp hlink
      by_contra hne
      rw [shift_x hne] at hx
      exact near.2.1 f fe x (Finset.mem_erase.mpr ⟨hne, hxs⟩) hfx (hfa.trans hx.symm)
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨near.1, adj_symm ef⟩, shift_e⟩



private theorem extendWalk : (by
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
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    (Loop → ∀ S k L, Bad S k L → ∀ e c, Near S L e c → ∀ m : ℕ, ∃ p z, Walk S L m p z ∧ p 0 = e ∧ z 0 = c)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Link Near Block Shift Slide Walk hl S k L bad e c he m
  induction m with
  | zero =>
    refine ⟨fun _ => e, fun _ => c, ⟨fun _ _ => he, ?_, ?_⟩, rfl, rfl⟩
    · intro _ h
      omega
    · intro _ h
      omega
  | succ m ih =>
    obtain ⟨p, z, w, hp, hz⟩ := ih
    have hn := w.1 m le_rfl
    let A := (L (p m)).filter (fun a => (Block S (z m) (p m) a).card = 1)
    have hA : 1 < A.card := (auxMobilityFloor V E ends hl S k L (p m) (z m) bad hn).1
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hA
    obtain ⟨a, ha, avoid⟩ : ∃ a ∈ A, a ≠ z m (p (m - 1)) := by
      by_cases h : b = z m (p (m - 1))
      · exact ⟨d, hd, fun q => hbd (h.trans q.symm)⟩
      · exact ⟨b, hb, h⟩
    obtain ⟨haL, hb1⟩ := Finset.mem_filter.mp ha
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hb1
    have hmf : f ∈ Block S (z m) (p m) a := by rw [hf]; exact Finset.mem_singleton_self f
    have hne : p (m-1) ≠ f := by
      intro eq
      apply avoid
      rw [eq]
      exact (Finset.mem_filter.mp hmf).2.symm
    obtain ⟨slide, near, _⟩ := auxOneHoleTransfer V E ends S L (p m) (z m) hn a haL f hf
    refine ⟨Function.update p (m+1) f, Function.update z (m+1) (Shift (z m) (p m) a), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i h
        by_cases hi : i = m+1
        · subst i
          simpa only [Function.update_self] using near
        · simp only [Function.update_of_ne hi]
          exact w.1 i (by omega)
      · intro i h
        have hi : i ≠ m+1 := by omega
        rw [Function.update_of_ne hi, Function.update_of_ne hi]
        by_cases hit : i = m
        · subst i
          simpa only [Function.update_self] using slide
        · have ht : i+1 ≠ m+1 := by omega
          simp only [Function.update_of_ne ht]
          exact w.2.1 i (by omega)
      · intro i h
        have hi : i ≠ m+1 := by omega
        rw [Function.update_of_ne hi]
        by_cases ht : i+2 = m+1
        · rw [ht, Function.update_self, show i = m-1 by omega]
          exact hne
        · rw [Function.update_of_ne ht]
          exact w.2.2 i (by omega)
    · simpa only [Function.update_of_ne (show 0 ≠ m+1 by omega)] using hp
    · simpa only [Function.update_of_ne (show 0 ≠ m+1 by omega)] using hz

private theorem auxSimpleReturnSegment : (by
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
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    (Loop → ∀ S k L, Core S k L → ∃ m p z, Ring S L m p z ∧ m ≤ S.card)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Link Near Block Shift Slide Walk Ring
    hloop S k L hcore
  obtain ⟨c, pc, cc⟩ := hcore.1.1
  have hne : S.Nonempty := by
    by_contra hn
    exact hcore.1.2.2 ⟨c, pc, fun e he => (hn ⟨e, he⟩).elim⟩
  obtain ⟨e, he⟩ := hne
  have hsub : S.erase e ⊆ S := Finset.erase_subset _ _
  have hdel : Sol (S.erase e) L := by
    by_contra h
    exact hcore.2.1 (S.erase e) k L (.inr ⟨rfl, Finset.card_erase_lt_of_mem he⟩)
      ⟨⟨c, fun f hf g hg => pc f (hsub hf) g (hsub hg),
        le_trans (Finset.card_le_card (Finset.image_subset_image hsub)) cc⟩,
        fun f hf => hcore.1.2.1 f (hsub hf), h⟩
  obtain ⟨d, hd⟩ := hdel
  obtain ⟨p, z, hw, _, _⟩ := extendWalk V E ends hloop S k L hcore.1 e d ⟨he, hd⟩ S.card
  have step : ∀ i < S.card, p i ≠ p (i+1) := by
    intro i hi
    have slide := hw.2.1 i hi
    have hmem : p (i+1) ∈ Block S (z i) (p i) (z i (p (i+1))) := by
      have hblock : Block S (z i) (p i) (z i (p (i+1))) = {p (i+1)} := slide.2.2.1
      rw [hblock]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.1
  let Rep : ℕ → Prop := fun n => n ≤ S.card ∧ ∃ i < n, p i = p n
  have repeated : ∃ n, Rep n := by
    by_contra h
    have hmaps : ∀ i ∈ Finset.range (S.card+1), p i ∈ S := by
      intro i hi
      exact (hw.1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
    have hinj : Set.InjOn p ↑(Finset.range (S.card+1)) := by
      intro i hi j hj hij
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (h ⟨j, hj', i, lt, hij⟩).elim
      · exact eq
      · exact (h ⟨i, hi', j, gt, hij.symm⟩).elim
    have hbad := Finset.card_le_card_of_injOn p hmaps hinj
    rw [Finset.card_range] at hbad
    omega
  let n := Nat.find repeated
  have hrep : Rep n := Nat.find_spec repeated
  obtain ⟨hn, i, hi, hpi⟩ := hrep
  have early : ∀ r < n, ∀ s < n, p r = p s → r = s := by
    intro r hr s hs hrs
    rcases lt_trichotomy r s with lt | eq | gt
    · exact (Nat.find_min repeated hs ⟨hs.le.trans hn, r, lt, hrs⟩).elim
    · exact eq
    · exact (Nat.find_min repeated hr ⟨hr.le.trans hn, s, gt, hrs.symm⟩).elim
  let m := n - i
  have hlen : 3 ≤ m := by
    by_contra h
    have hcases : n = i+1 ∨ n = i+2 := by omega
    rcases hcases with h1 | h2
    · exact step i (by omega) (h1 ▸ hpi)
    · exact hw.2.2 i (by omega) (h2 ▸ hpi)
  refine ⟨m, (fun j => p (i+j)), (fun j => z (i+j)), ⟨⟨?_, ?_, ?_⟩, hlen, ?_, ?_⟩, by omega⟩
  · intro j hj
    exact hw.1 (i+j) (by omega)
  · intro j hj
    exact hw.2.1 (i+j) (by omega)
  · intro j hj
    exact hw.2.2 (i+j) (by omega)
  · dsimp only
    rw [show i + m = n by omega, Nat.add_zero]
    exact hpi.symm
  · intro r hr s hs hrs
    change r < m at hr
    change s < m at hs
    exact Nat.add_left_cancel (early (i+r) (by omega) (i+s) (by omega) hrs)

private theorem auxReturnColorRotation : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    (∀ S L m p z, Ring S L m p z → Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ z m (p 1) ≠ z 0 (p 1))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Class Link Near Block Shift Slide Hist Walk Ring S L m p z ring
  have slide_aux {e f : E} {c d : Color} (slide : Slide S L e c f d) :
      Near S L f d ∧ Hist S e c f d ∧ ∃ b, Slide S L f d e b ∧ Set.EqOn b c (↑(S.erase e) : Set E) := by
    have transfer (a : ℕ) (near : Near S L e c) (ha : a ∈ L e) (hf : Block S c e a = {f}) :
        Slide S L e c f (Shift c e a) ∧ Near S L f (Shift c e a) ∧ a ∈ L f ∧
        Block S (Shift c e a) f a = {e} := by
      have adj_symm {u v : E} (h : Adj u v) : Adj v u := by
        obtain ⟨hn, w, hu, hv⟩ := h
        exact ⟨hn.symm, w, hv, hu⟩
      have single : f ∈ Block S c e a := by rw [hf]; exact Finset.mem_singleton_self _
      obtain ⟨hl, hfa⟩ := Finset.mem_filter.mp single
      obtain ⟨fs, ef⟩ := Finset.mem_filter.mp hl
      have fe : f ∈ S.erase e := Finset.mem_erase.mpr ⟨ef.1.symm, fs⟩
      have shift_e : Shift c e a e = a := Function.update_self _ _ _
      have shift_x {x : E} (hne : x ≠ e) : Shift c e a x = c x :=
        Function.update_of_ne hne _ _
      have distinct (x : E) (hx : x ∈ S.erase f) (h : Adj e x) :
          Shift c e a e ≠ Shift c e a x := by
        rw [shift_e, shift_x h.1.symm]
        intro heq
        have hm : x ∈ Block S c e a := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp hx).2, h⟩, heq.symm⟩
        rw [hf] at hm
        exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp hm)
      refine ⟨⟨near, hfa.symm ▸ ha, by rw [hfa, hf], by rw [hfa]⟩,
        ⟨fs, ?_, ?_⟩, hfa ▸ near.2.2 f fe, ?_⟩
      · intro x hx y hy adj
        by_cases hxe : x = e
        · subst x
          exact distinct y hy adj
        by_cases hye : y = e
        · subst y
          exact (distinct x hx (adj_symm adj)).symm
        rw [shift_x hxe, shift_x hye]
        exact near.2.1 x (Finset.mem_erase.mpr ⟨hxe, (Finset.mem_erase.mp hx).2⟩)
          y (Finset.mem_erase.mpr ⟨hye, (Finset.mem_erase.mp hy).2⟩) adj
      · intro x hx
        by_cases he : x = e
        · subst x
          rwa [shift_e]
        rw [shift_x he]
        exact near.2.2 x (Finset.mem_erase.mpr ⟨he, (Finset.mem_erase.mp hx).2⟩)
      · ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hm
          obtain ⟨hlink, hx⟩ := Finset.mem_filter.mp hm
          obtain ⟨hxs, hfx⟩ := Finset.mem_filter.mp hlink
          by_contra hne
          rw [shift_x hne] at hx
          exact near.2.1 f fe x (Finset.mem_erase.mpr ⟨hne, hxs⟩) hfx (hfa.trans hx.symm)
        · rintro rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨near.1, adj_symm ef⟩, shift_e⟩
    obtain ⟨near, ha, block, rfl⟩ := slide
    obtain ⟨_, nnew, hlf, rev⟩ := transfer (c f) near ha block
    have mem : f ∈ Block S c e (c f) := by rw [block]; exact Finset.mem_singleton_self _
    have hfe := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.1.symm
    let d := Shift c e (c f)
    have de : d e = c f := Function.update_self _ _ _
    have dx {x : E} (hx : x ≠ e) : d x = c x := Function.update_of_ne hx _ _
    have bf : d e ∈ L f := by rw [de]; exact hlf
    have br : Block S d f (d e) = {e} := by rw [de]; exact rev
    refine ⟨nnew, ?_, Shift d f (d e), ⟨nnew, bf, br, rfl⟩, ?_⟩
    · intro a
      let U := Class S d a
      have left : Class (S.erase e) c a = U.erase e := by
        ext x
        by_cases h : x = e
        · subst x
          simp [Class]
        · simp [Class, U, h, dx h]
      have right : Class (S.erase f) d a = U.erase f := by
        ext x
        simp [Class, U, and_assoc]
      have hm : e ∈ U ↔ f ∈ U := by
        unfold U Class
        rw [Finset.mem_filter, Finset.mem_filter, de, dx hfe, and_iff_right near.1,
          and_iff_right nnew.1]
      change (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
      rw [left, right]
      by_cases h : e ∈ U
      · rw [Finset.card_erase_of_mem h, Finset.card_erase_of_mem (hm.mp h)]
      · rw [Finset.erase_eq_of_notMem h, Finset.erase_eq_of_notMem (mt hm.mpr h)]
    · intro x hx
      have hx' := (Finset.mem_erase.mp hx).1
      by_cases h : x = f
      · subst x
        exact (Function.update_self _ _ _).trans de
      · exact (Function.update_of_ne h _ _).trans (dx hx')
  obtain ⟨⟨near,step,_⟩,big,close,inj⟩ := ring
  have different {i j : ℕ} (hi : i < m) (hj : j < m) (h : i ≠ j) : p i ≠ p j :=
    fun eq => h (inj hi hj eq)
  have stable (i r s : ℕ) (hi : i < m) (hrs : r ≤ s) (hs : s ≤ m)
      (avoid : i < r ∨ s ≤ i) : z s (p i) = z r (p i) := by
    induction s, hrs using Nat.le_induction with
    | base => rfl
    | succ s hrs ih =>
      have hne := different hi (show s < m by omega) (show i ≠ s by omega)
      rw [(step s (by omega)).2.2.2]
      exact (Function.update_of_ne hne _ _).trans (ih (by omega) (by omega))
  have changed (i : ℕ) (hi : i < m) : z (i+1) (p i) = z i (p (i+1)) := by
    rw [(step i hi).2.2.2]
    exact Function.update_self _ _ _
  have middle (i : ℕ) (_hi : 0 < i) (hj : i+1 < m) : z m (p i) = z 0 (p (i+1)) := by
    rw [stable i (i+1) m (by omega) hj.le le_rfl (by omega), changed i (by omega)]
    exact stable (i+1) 0 i hj (Nat.zero_le _) (by omega) (by omega)
  refine ⟨?_,middle,?_,?_⟩
  · have hist (n : ℕ) (hn : n ≤ m) : Hist S (p 0) (z 0) (p n) (z n) := by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro a
        exact (ih (by omega) a).trans ((slide_aux (step n (by omega))).2.1 a)
    have result := hist m le_rfl
    rw [close] at result
    exact result
  · have last := changed (m-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), close] at last
    rw [last, stable 0 1 (m-1) (by omega) (by omega) (by omega) (by omega)]
    exact changed 0 (by omega)
  · rw [middle 1 (by decide) (by omega)]
    have mem : p 2 ∈ Block S (z 1) (p 1) (z 1 (p 2)) := by
      have eq := (step 1 (by omega)).2.2.1
      exact eq.symm ▸ Finset.mem_singleton_self _
    have adj := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2
    have he (i : ℕ) (hi : i < m) (h : i ≠ 0) : p i ∈ S.erase (p 0) :=
      Finset.mem_erase.mpr ⟨different hi (by omega) h, (near i hi.le).1⟩
    exact ((near 0 (by omega)).2.1 _ (he 1 (by omega) (by decide)) _
      (he 2 (by omega) (by decide)) adj).symm

private theorem auxRotatingHoleWitness : (by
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
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    (Loop → ∀ S k L, Core S k L → Orbit S L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Class Link Near Block Shift Slide Hist Walk Ring Orbit hl S k L core
  obtain ⟨m, p, z, ring, _⟩ := auxSimpleReturnSegment V E ends hl S k L core
  change Ring S L m p z at ring
  obtain ⟨hist, rotate, last, _⟩ := auxReturnColorRotation V E ends S L m p z ring
  obtain ⟨walk, hm, ret, inj⟩ := ring
  have hi : ∀ i, 0 < i → i < m → p i ∈ S.erase (p 0) := by
    intro i hi him
    refine Finset.mem_erase.mpr ⟨?_, (walk.1 i him.le).1⟩
    intro eq
    have : i = 0 := inj (show i < m from him) (show 0 < m by omega) eq
    omega
  have adj : ∀ i, i < m → Adj (p i) (p (i+1)) := by
    intro i h
    have link : p (i+1) ∈ Block S (z i) (p i) (z i (p (i+1))) := by
      rw [(walk.2.1 i h).2.2.1]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp link).1).2
  have ne : ∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i) := by
    intro i hpos him
    by_cases h : i+1 < m
    · rw [rotate i hpos h]
      exact ((walk.1 0 (Nat.zero_le _)).2.1 _ (hi i hpos him) _ (hi (i+1) (by omega) h) (adj i him)).symm
    · have hlast : i = m-1 := by omega
      have hnext : i+1 = m := by omega
      have ai := adj i him
      rw [hnext, ret] at ai
      rw [show z m (p i) = z 0 (p 1) by rw [hlast, last]]
      intro eq
      have back : Adj (p 0) (p i) := by
        obtain ⟨ha, v, hv, hv'⟩ := ai
        exact ⟨ha.symm, v, hv', hv⟩
      have mem : p i ∈ Block S (z 0) (p 0) (z 0 (p 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(walk.1 i him.le).1, back⟩, eq.symm⟩
      rw [(walk.2.1 0 (by omega)).2.2.1] at mem
      have eq1 : p i = p 1 := Finset.mem_singleton.mp mem
      have : i = 1 := inj (show i < m from him) (show 1 < m by omega) eq1
      omega
  have h0 : z 0 (p 1) ∈ L (p 0) := (walk.2.1 0 (by omega)).2.1
  have h1 : z 0 (p 1) ∈ L (p 1) := (walk.1 0 (Nat.zero_le _)).2.2 _ (hi 1 (by omega) (by omega))
  have hlast : z 0 (p 1) ∈ L (p (m-1)) := by
    rw [← last]
    apply (walk.1 m le_rfl).2.2
    rw [ret]
    exact hi (m-1) (by omega) (by omega)
  exact ⟨m, p, z, ⟨walk, hm, ret, inj⟩, hist, rotate, last, ne, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h0,h1⟩, hlast⟩⟩

theorem Conjectures.ListEdgeColouring.FlexibleObstructionReduction.Screen.screen_aux : (by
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
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Class : SetE → Color → ℕ → SetE := fun S c a => S.filter (fun e => c e = a)
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let Shift : Color → E → ℕ → Color := fun c e a => Function.update c e a
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    let Dominates : SetE → Lists → Prop := fun S L => ∀ a b, a ≠ b → (Supp S L b).card ≤ (Supp S L a).card → ∀ T, Closed (Supp S L a ∪ Supp S L b) T → (T ∩ Supp S L b).card ≤ (T ∩ Supp S L a).card
    let Slide : SetE → Lists → E → Color → E → Color → Prop := fun S L e c f d => Near S L e c ∧ c f ∈ L e ∧ Block S c e (c f) = {f} ∧ d = Shift c e (c f)
    let Hist : SetE → E → Color → E → Color → Prop := fun S e c f d => ∀ a : ℕ, (Class (S.erase e) c a).card = (Class (S.erase f) d a).card
    let Walk : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => (∀ i ≤ m, Near S L (p i) (z i)) ∧ (∀ i < m, Slide S L (p i) (z i) (p (i+1)) (z (i+1))) ∧ ∀ i, i+2 ≤ m → p i ≠ p (i+2)
    let Ring : SetE → Lists → ℕ → (ℕ → E) → (ℕ → Color) → Prop := fun S L m p z => Walk S L m p z ∧ 3 ≤ m ∧ p m = p 0 ∧ Set.InjOn p (Set.Iio m)
    let Orbit : SetE → Lists → Prop := fun S L => ∃ (m : ℕ) (p : ℕ → E) (z : ℕ → Color), Ring S L m p z ∧ Hist S (p 0) (z 0) (p 0) (z m) ∧ (∀ i, 0 < i → i+1 < m → z m (p i) = z 0 (p (i+1))) ∧ z m (p (m-1)) = z 0 (p 1) ∧ (∀ i, 0 < i → i < m → z m (p i) ≠ z 0 (p i)) ∧ z 0 (p 1) ∈ L (p 0) ∩ L (p 1) ∩ L (p (m-1))
    let Basic : SetE → ℕ → Lists → Prop := fun S k L => 2 ≤ k ∧ Plain S k ∧ Exact S k L ∧ (∀ a, (Supp S L a).card + k ≤ S.card) ∧ S.card*k ≤ (Pot S L).card*(S.card-k)
    let Geo : SetE → ℕ → Lists → Prop := fun S k L => Joint S L ∧ Dominates S L ∧ BridgeAll S L ∧ (∃ a b, Cmp S L a b) ∧ k < (Pot S L).card ∧ (¬ ShortLink S L → Count S k L)
    let Screen : SetE → ℕ → Lists → Prop := fun S k L => Basic S k L ∧ Geo S k L ∧ Orbit S L
    (Loop → ∀ S k L, Core S k L → Screen S k L)) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Plain Exact Bad Pot Supp Energy First Best Core Class Link Cmp Shared Only Bridge Near Block Shift Closed Joint BridgeAll ShortLink Cross Count Dominates Slide Hist Walk Ring Orbit Basic Geo Screen hl S k L core
  have orbit : Orbit S L := auxRotatingHoleWitness V E ends hl S k L core
  have joint : Joint S L := auxCooccurrenceAfterMerge V E ends S k L core
  have dom : Dominates S L := auxRegionalFrequencyOrder V E ends S k L core
  obtain ⟨bridges, cmp, more⟩ := auxIncomparableSupportRoutes V E ends S k L core
  have ge : 2 ≤ k := by
    obtain ⟨a, b, hab, hba⟩ := cmp
    have neq : a ≠ b := by
      intro eq
      subst b
      exact hab (by exact Finset.Subset.refl _)
    have pot : ∀ a b : ℕ, ¬ Supp S L a ⊆ Supp S L b → a ∈ Pot S L := by
      intro u v h
      obtain ⟨e, he, _⟩ := Finset.not_subset.mp h
      obtain ⟨hs, hz⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨e, hs, hz⟩
    obtain ⟨e, he⟩ := joint a (pot a b hab) b (pot b a hba)
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp he
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp ha
    rw [← core.1.2.1 e hs]
    exact Finset.one_lt_card.mpr ⟨a, hm, b, (Finset.mem_filter.mp hb).2, neq⟩
  have budget := auxFrequencyOmissionBudget V E ends S k L core
  have count : ¬ ShortLink S L → Count S k L :=
    auxPairIncidenceCap V E ends S k L core.1.2.1 joint bridges
  exact ⟨⟨ge, core.1.1, core.1.2.1, budget⟩, ⟨joint, dom, bridges, cmp, more, count⟩, orbit⟩
