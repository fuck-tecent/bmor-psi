import Mathlib

private theorem rookTree {P D : Type} [Fintype P] (hp : Fintype.card P = 16)
    (p₀ : P) (d₀ : D) (F : (Unit ⊕ (P ⊕ (P × D))) ≃ Fin 161) :
    let r := F (Sum.inl ())
    let c := fun p => F (Sum.inr (Sum.inl p))
    let l := fun p d => F (Sum.inr (Sum.inr (p, d)))
    ∃ H : SimpleGraph (Fin 161),
      IsLeast {n : ℕ | ∃ S : Finset (Fin 161), S.card = n ∧
        ∀ z, ∃ t ∈ S, t = z ∨ H.Adj t z} 16 ∧
      (∀ p, H.Adj (c p) r) ∧
      (∀ p d, H.Adj (c p) (l p d)) ∧
      (∀ p d z, H.Adj (l p d) z → z = c p) := by
  classical
  intro r c l
  let R := fun a b => ∃ p, a = c p ∧ (b = r ∨ ∃ d, b = l p d)
  let H := SimpleGraph.fromRel R
  have cr (p : P) : H.Adj (c p) r :=
    ⟨by simp [c, r], Or.inl ⟨p, rfl, Or.inl rfl⟩⟩
  have cl (p : P) (d : D) : H.Adj (c p) (l p d) :=
    ⟨by simp [c, l], Or.inl ⟨p, rfl, Or.inr ⟨d, rfl⟩⟩⟩
  have onlyC (p : P) (d : D) (z : Fin 161) (h : H.Adj (l p d) z) : z = c p := by
    rcases h with ⟨_, ⟨q, hq, _⟩ | ⟨q, hz, hr | ⟨a, ha⟩⟩⟩
    · cases Sum.inr.inj (F.injective hq)
    · cases F.injective hr
    · have he : (p, d) = (q, a) := Sum.inr.inj (Sum.inr.inj (F.injective ha))
      exact hz.trans (congrArg c (congrArg Prod.fst he).symm)
  refine ⟨H, ⟨?_, ?_⟩, cr, cl, onlyC⟩
  · have hc : Function.Injective c := by
      intro p q h
      exact Sum.inl.inj (Sum.inr.inj (F.injective h))
    refine ⟨Finset.univ.image c, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hc, Finset.card_univ, hp]
    · have cm (p : P) : c p ∈ Finset.univ.image c :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      intro z
      obtain ⟨x, rfl⟩ := F.surjective z
      rcases x with ⟨⟩ | (p | ⟨p, d⟩)
      · exact ⟨c p₀, cm p₀, Or.inr (cr p₀)⟩
      · exact ⟨c p, cm p, Or.inl rfl⟩
      · exact ⟨c p, cm p, Or.inr (cl p d)⟩
  · rintro n ⟨S, rfl, hS⟩
    let owner : Fin 161 → P := fun y =>
      Sum.elim (fun _ => p₀) (Sum.elim id Prod.fst) (F.symm y)
    have hs : (Finset.univ : Finset P) ⊆ S.image owner := by
      intro p _
      obtain ⟨t, ht, he | he⟩ := hS (l p d₀)
      · exact Finset.mem_image.mpr ⟨t, ht, by rw [he]; simp [owner, l]⟩
      · exact Finset.mem_image.mpr ⟨t, ht, by rw [onlyC p d₀ t he.symm]; simp [owner, c]⟩
    have h := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [Finset.card_univ, hp] at h
    exact h

private theorem rookAvoid (f : Fin 3 → Fin 4) : ∃ x : Fin 4, ∀ i, f i ≠ x := by
  have h : (Finset.univ.image f).card < (Finset.univ : Finset (Fin 4)).card := by
    exact lt_of_le_of_lt Finset.card_image_le (by simp)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨x, fun i hi => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩

set_option maxHeartbeats 1000000 in
theorem Conjectures.Vizing.RookObstructionToMandatoryTargetHits : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Finset V)
      (e : Fin 4 × Fin 4 → V),
    let W := Finset.univ.image e
    let cov := fun (S : Finset V) (w : V) => ∃ u ∈ S, u = w ∨ G.Adj u w
    let minD := fun {A : Type} (K : SimpleGraph A) (m : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧
        ∀ z : A, ∃ t ∈ S, t = z ∨ K.Adj t z} m
    Function.Injective e → W ⊆ U →
    (∀ p q, ((e p = e q ∨ G.Adj (e p) (e q)) ↔
      (p.1 = q.1 ∨ p.2 = q.2))) →
    (∀ w ∈ W, ∀ t ∈ W, ¬ cov {w} t →
      ∃ b ∈ U, b ∉ W ∧ ∀ z ∈ W, (¬ cov {w,b} z ↔ z = t)) →
    ∃ (H : SimpleGraph (Fin 161)) (X : Fin 161 → Finset V),
      minD H 16 ∧ (∀ y, X y ⊆ U) ∧ (∑ y, (X y).card) = 320 ∧
      (∀ y, ∀ w ∈ W, cov (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z) ∧
      let good := fun L : Fin 161 → Finset (Fin 3) =>
        (∀ y, (L y).card ≤ (X y).card) ∧
        (∀ y i, ∃ z, (z = y ∨ H.Adj y z) ∧ i ∈ L z)
      (∃ L, good L) ∧
      (∀ S : Fin 3 → Finset V, (∀ i, (S i).Nonempty ∧ S i ⊆ W) →
        ¬ ∃ L, good L ∧ (∀ y i, (∃ w ∈ X y, w ∈ S i) → i ∈ L y))) := by
  classical
  intro V _ G U e W cov minD he hU hrook haux
  let P := Fin 4 × Fin 4
  let D := Fin 3 × Fin 3
  have hp : Fintype.card P = 16 := by simp [P]
  have ew (p : P) : e p ∈ W := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hw : W.card = 16 := by
    unfold W
    rw [Finset.card_image_of_injective _ he, Finset.card_univ]
    exact hp
  let w : P → D → V := fun p d => e (p.1.succAbove d.1, p.2.succAbove d.2)
  have ww (p : P) (d : D) : w p d ∈ W := ew _
  have aux (p : P) (d : D) :
      ∃ b ∈ U, b ∉ W ∧ ∀ z ∈ W, (¬ cov {w p d, b} z ↔ z = e p) := by
    apply haux _ (ww p d) _ (ew p)
    rintro ⟨u, hu, h⟩
    rw [Finset.mem_singleton.mp hu] at h
    exact ((hrook (p.1.succAbove d.1, p.2.succAbove d.2) p).mp h).elim
      (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  choose b bu bout bcov using aux
  let F : (Unit ⊕ (P ⊕ (P × D))) ≃ Fin 161 :=
    Fintype.equivFinOfCardEq (by simp [P, D])
  let r := F (Sum.inl ())
  let c : P → Fin 161 := fun p => F (Sum.inr (Sum.inl p))
  let l : P → D → Fin 161 := fun p d => F (Sum.inr (Sum.inr (p, d)))
  let d₀ : D := (0, 0)
  obtain ⟨H, hmin, cr, cl, onlyC⟩ := rookTree hp (0, 0) d₀ F
  have partition (y : Fin 161) :
      y = r ∨ (∃ p, y = c p) ∨ ∃ p d, y = l p d := by
    obtain ⟨x, rfl⟩ := F.surjective y
    rcases x with ⟨⟩ | (p | ⟨p, d⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, d, rfl⟩)
  let X : Fin 161 → Finset V := fun y =>
    Sum.elim (fun _ => W) (Sum.elim (fun p => {e p})
      (fun a : P × D => {w a.1 a.2, b a.1 a.2})) (F.symm y)
  have xr : X r = W := by simp [X, r]
  have xc (p : P) : X (c p) = {e p} := by simp [X, c]
  have xl (p : P) (d : D) : X (l p d) = {w p d, b p d} := by simp [X, l]
  have cc (p : P) : (X (c p)).card = 1 := by rw [xc, Finset.card_singleton]
  have lc (p : P) (d : D) : (X (l p d)).card = 2 := by
    rw [xl]
    exact Finset.card_pair (fun h => bout p d (h ▸ ww p d))
  refine ⟨H, X, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rcases partition y with rfl | ⟨p, rfl⟩ | ⟨p, d, rfl⟩
    · rw [xr]
      exact hU
    · rw [xc]
      exact Finset.singleton_subset_iff.mpr (hU (ew p))
    · rw [xl]
      exact Finset.insert_subset (hU (ww p d)) (Finset.singleton_subset_iff.mpr (bu p d))
  · rw [← F.sum_comp (fun y => (X y).card)]
    simp only [Fintype.sum_sum_type]
    have hr (u : Unit) : (X (F (Sum.inl u))).card = 16 := by
      cases u
      exact (congrArg Finset.card xr).trans hw
    have hl (a : P × D) : (X (F (Sum.inr (Sum.inr a)))).card = 2 := lc a.1 a.2
    have hc (p : P) : (X (F (Sum.inr (Sum.inl p)))).card = 1 := cc p
    simp only [hr, hc, hl]
    simp [P, D]
  · intro y z hz
    rcases partition y with rfl | ⟨p, rfl⟩ | ⟨p, d, rfl⟩
    · exact Or.inl ⟨z, xr.symm ▸ hz, Or.inl rfl⟩
    · exact Or.inr ⟨r, cr p, xr.symm ▸ hz⟩
    · by_cases h : cov (X (l p d)) z
      · exact Or.inl h
      · rw [xl] at h
        refine Or.inr ⟨c p, (cl p d).symm, ?_⟩
        rw [xc, Finset.mem_singleton]
        exact (bcov p d z hz).mp h
  · let L : Fin 161 → Finset (Fin 3) := fun y =>
      Sum.elim (fun _ => Finset.univ)
        (Sum.elim (fun _ => {0}) (fun _ => Finset.univ.erase 0)) (F.symm y)
    have lr : L r = Finset.univ := by simp [L, r]
    have lm (p : P) : L (c p) = {0} := by simp [L, c]
    have ll (p : P) (d : D) : L (l p d) = Finset.univ.erase 0 := by simp [L, l]
    refine ⟨L, ?_, ?_⟩
    · intro y
      rcases partition y with rfl | ⟨p, rfl⟩ | ⟨p, d, rfl⟩
      · rw [lr, xr, hw, Finset.card_univ, Fintype.card_fin]
        decide
      · simp [lm, cc]
      · rw [ll, lc, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
    · intro y i
      have ir : i ∈ L r := lr.symm ▸ Finset.mem_univ i
      rcases partition y with rfl | ⟨p, rfl⟩ | ⟨p, d, rfl⟩
      · exact ⟨r, Or.inl rfl, ir⟩
      · exact ⟨r, Or.inr (cr p), ir⟩
      · by_cases hi : i = 0
        · refine ⟨c p, Or.inr (cl p d).symm, ?_⟩
          rw [lm, Finset.mem_singleton]
          exact hi
        · refine ⟨l p d, Or.inl rfl, ?_⟩
          rw [ll]
          exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  · intro S hS
    rintro ⟨L, ⟨budget, dom⟩, hit⟩
    have pick (i : Fin 3) : ∃ q : P, e q ∈ S i := by
      obtain ⟨v, hv⟩ := (hS i).1
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ((hS i).2 hv)
      exact ⟨q, hq.symm ▸ hv⟩
    choose q hq using pick
    obtain ⟨a, ha⟩ := rookAvoid (fun i => (q i).1)
    obtain ⟨b₀, hb⟩ := rookAvoid (fun i => (q i).2)
    let p : P := (a, b₀)
    have forced (i : Fin 3) : ∃ d : D, i ∈ L (l p d) := by
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (ha i)
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hb i)
      have eqw : w p (s, t) = e (q i) := congrArg e (Prod.ext hs ht)
      refine ⟨(s, t), hit (l p (s, t)) i ⟨w p (s, t), ?_, ?_⟩⟩
      · rw [xl]
        exact Finset.mem_insert_self _ _
      · rw [eqw]
        exact hq i
    have missing (d : D) : ∃ i, i ∈ L (c p) ∧ i ∉ L (l p d) := by
      have hlt : (L (l p d)).card < (Finset.univ : Finset (Fin 3)).card := by
        apply lt_of_le_of_lt (budget (l p d))
        rw [lc, Finset.card_univ, Fintype.card_fin]
        decide
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨z, hz | hz, hiz⟩ := dom (l p d) i
      · exact (hi (hz ▸ hiz)).elim
      · have hzc : z = c p := onlyC p d z hz
        rw [hzc] at hiz
        exact ⟨i, hiz, hi⟩
    obtain ⟨i, hi, _⟩ := missing d₀
    obtain ⟨d, hd⟩ := forced i
    obtain ⟨j, hj, hn⟩ := missing d
    have hsmall : (L (c p)).card ≤ 1 := (budget (c p)).trans (cc p).le
    have hij : i = j := Finset.card_le_one.mp hsmall i hi j hj
    exact hn (hij ▸ hd)
