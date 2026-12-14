import Conjectures.Vizing.CleanRowPackingSelection.Selection
import Conjectures.Vizing.CleanRowPackingSelection.Shell
import Conjectures.Vizing.RedundantCenterRowReplacement

set_option maxHeartbeats 900000 in

theorem Conjectures.Vizing.CleanRowPackingSelection : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    ∀ Q : Finset W,
    let B := Q.biUnion NH \ Q
    let Z := Finset.univ \ Q.biUnion NH
    ∀ (I : Finset W) (π : W → Finset W),
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Z} I.card →
    I.biUnion π = Z → (∀ i ∈ I, π i ⊆ NH i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) →
    let Δ := (Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)
    let X := fun i : W => (π i).biUnion A
    let F := fun i : W => Finset.univ \ (X i).biUnion NG
    let m := fun g : V => ((I.filter (fun i => g ∈ F i)).card : ℝ)
    let c := fun g : V => ((I.filter (fun i => g ∈ X i)).card : ℝ)
    let a := fun g : V => ((T g ∩ Q).card : ℝ)
    let b := fun g : V => ((T g ∩ B).card : ℝ)
    let z := fun g : V => ((T g ∩ Z).card : ℝ)
    let K := fun g : V => y g - a g - m g
    let L := fun g : V => z g - c g
    let b₀ := fun h : W => ∑ j ∈ (NH h).erase h, x j
    let ξ := fun h : W => (∑ j ∈ NH h, x j) - (((NH h).biUnion A).card : ℝ)
    packH Q →
    ∃ R : W → Finset V,
      (∀ h ∈ Q, R h ⊆ U h ∧ packG (R h) ∧
        b₀ h - 2 * E h + ξ h ≤ ((R h).card : ℝ) ∧
        (u : ℝ) - ((R h).card : ℝ) + ξ h ≤ J h ∧
        (∀ g ∈ R h, (∀ g' : V, G.Adj g g' → Disjoint (T g') (NH h)) ∧
          covH (T g) (NH h))) ∧
      ∀ g : V, let f := ((Q.filter (fun h => g ∈ R h)).card : ℝ)
               max 0 (f - Δ) ≤ K g ∧ f ≤ b g) := by
  classical
  intro V W _ _ _ _ G H D dom NG NH cg ch pg ph k l u v hk hl hu hv _n _M _d _p _q _t A T x
    _y U E J _Est _Sst Q B _Z I π opt hz hs hd Δ _X _F _m _c _a b _z K _L b₀ ξ hQ
  have self : ∀ h, h ∈ NH h :=
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have horiz : ∀ g h, (∃ y ∈ A h, G.Adj g y) ∨ ∃ j ∈ T g, j = h ∨ H.Adj j h := by
    intro g h
    obtain ⟨⟨y, j⟩, hy, hem⟩ := dom (g, h)
    have good : y = g → (j = h ∨ H.Adj j h) → ∃ i ∈ T g, i = h ∨ H.Adj i h := by
      intro eq hit
      subst y
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hit⟩
    rcases hem with he | he
    · exact Or.inr (good (congrArg Prod.fst he) (Or.inl (congrArg Prod.snd he)))
    rcases SimpleGraph.boxProd_adj.mp he with ⟨hy', hj⟩ | ⟨hj, hy'⟩
    · change j = h at hj
      subst j
      exact Or.inl ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hy'.symm⟩
    exact Or.inr (good hy' (Or.inr hj))
  have miss : ∀ h, ∀ g ∈ U h, ∀ i ∈ A h, ¬(g = i ∨ G.Adj g i) := by
    intro h g hg i hi hgi
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩⟩)
  have localRows : ∀ h, ∃ S : Finset V, S ⊆ U h ∧ pg S ∧
      b₀ h - 2 * E h + ξ h ≤ (S.card : ℝ) ∧
      (u : ℝ) - (S.card : ℝ) + ξ h ≤ J h ∧
      ∀ g ∈ S, (∀ g' : V, G.Adj g g' → Disjoint (T g') (NH h)) ∧ ch (T g) (NH h) := by
    intro h
    let C := (NH h).biUnion A
    have ha : A h ⊆ C := fun _ hi => Finset.mem_biUnion.mpr ⟨h, self h, hi⟩
    have hu' : U h ⊆ C := by
      intro g hg
      rcases horiz g h with ⟨i, hi, adj⟩ | ⟨j, hj, r⟩
      · exact (miss h g hg i hi (Or.inr adj)).elim
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
    have hc : ∀ g : V, g ∉ U h → ∃ i ∈ A h, i = g ∨ G.Adj i g := by
      intro g hg
      have mem : g ∈ (A h).biUnion NG := by
        by_contra hn
        exact hg (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
      obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp mem
      exact ⟨i, hi, (Finset.mem_filter.mp hgi).2.imp Eq.symm (fun adj => adj.symm)⟩
    obtain ⟨S, hS, pack, bound, clean⟩ := CleanRow.select_rows G k
      (fun P hp => hk.2 ⟨P, rfl, fun z _ => hp z⟩) (A h) C (U h) ha hu' (miss h) hc
    have low : 2 * (k : ℝ) ≤ x h + (C.card : ℝ) + (S.card : ℝ) := by
      dsimp only [x]
      exact_mod_cast bound
    have er : b₀ h + x h = ∑ i ∈ NH h, x i := Finset.sum_erase_add _ _ (self h)
    refine ⟨S, hS, ?_, ?_, ?_, ?_⟩
    · intro g hg i hi ne
      exact Finset.disjoint_left.mpr fun z hz hz' => pack g hg i hi ne
        ⟨z, (Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2⟩
    · dsimp only [ξ, E, C] at *
      linarith only [low, er]
    · dsimp only [ξ, J, E, C] at *
      linarith only [low]
    intro g hg
    constructor
    · intro i adj
      refine Finset.disjoint_left.mpr ?_
      intro j hj hnj
      exact clean g hg i (Finset.mem_biUnion.mpr ⟨j, hnj,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩) adj
    intro j hj
    rcases horiz g j with ⟨i, hi, adj⟩ | hit
    · exact (clean g hg i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩) adj).elim
    exact hit
  choose R hR using localRows
  refine ⟨R, fun h _ => hR h, ?_⟩
  intro g
  let C := Q.filter (fun h => g ∈ R h)
  have sub : C ⊆ Q \ T g := by
    intro h hc
    obtain ⟨hq, hg⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
    intro ht
    exact miss h g ((hR h).1 hg) g (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩) (Or.inl rfl)
  have covers : ∀ h ∈ C, ch (T g) (NH h) :=
    fun h hh => ((hR h).2.2.2.2 g (Finset.mem_filter.mp hh).2).2
  constructor
  · have ledger := Conjectures.Vizing.RedundantCenterRowReplacement
      V W G H D dom k l u v hk hl hu hv Q I π opt hz hs hd g
    exact ledger.2.2.2 C sub covers
  · have shell := CleanRow.shell_card NH Q (T g) C self hQ sub
      (fun h hh => by
        obtain ⟨i, hi, hit⟩ := covers h hh h (self h)
        exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩⟩)
    exact Nat.cast_le.mpr shell
