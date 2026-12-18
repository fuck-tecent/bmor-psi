import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs
import Conjectures.ListEdgeColouring.CubicDoublingAndDigonReduction
import Conjectures.ListEdgeColouring.MultigraphVandermondeScheimIdentity
import Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination
import Conjectures.ListEdgeColouring.PlanarCoboundaryVigneronElimination
import Conjectures.ListEdgeColouring.CubicCutSigmaMultiplicativity
import Conjectures.ListEdgeColouring.CubicOrderSixMultigraphExhaustion

theorem Conjectures.ListEdgeColouring.ZeroSigmaCoreConditionalAssembly : (by
  classical
  exact
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE := Finset E
    let Lists := E → Finset ℕ
    let G := E → Sym2 V
    let R := V → Fin 3 → E
    let Loop : G → Prop := fun g => ∀ e, ¬ (g e).IsDiag
    let Adj : G → E → E → Prop := fun g e f => e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f
    let Proper : G → SetE → (E → ℕ) → Prop := fun g S c => ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f
    let Sol : G → SetE → Lists → Prop := fun g S L => ∃ c, Proper g S c ∧ ∀ e ∈ S, c e ∈ L e
    let Plain : G → SetE → ℕ → Prop := fun g S k => ∃ c, Proper g S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : G → SetE → V → SetE := fun g S v => S.filter (fun e => v ∈ g e)
    let ActV : G → SetE → Finset V := fun g S => S.biUnion (fun e => (g e).toFinset)
    let Cut : G → SetE → Finset V → SetE := fun g S W => S.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)
    let Conn : G → SetE → Prop := fun g S => S.Nonempty ∧ ∀ W ⊆ ActV g S, W.Nonempty → W ≠ ActV g S → (Cut g S W).Nonempty
    let NoBridge : G → SetE → Prop := fun g S => ∀ W ⊆ ActV g S, (Cut g S W).card ≠ 1
    let Cubic : G → SetE → Prop := fun g S => S.Nonempty ∧ ∀ v ∈ ActV g S, (Star g S v).card = 3
    let TriSgn : Fin 3 → Fin 3 → Fin 3 → ℤ := fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1
    let Col3 : G → SetE → Finset (E → Fin 3) := fun g S => Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f)
    let Rot : G → SetE → R → Prop := fun g S ρ => ∀ v ∈ ActV g S, Finset.univ.image (ρ v) = Star g S v
    let SigSum : G → SetE → R → ℤ := fun g S ρ => ∑ c ∈ Col3 g S, ∏ v ∈ ActV g S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
    let Bip : G → SetE → Prop := fun g S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ g e, ∀ v ∈ g e, u ≠ v → p u ≠ p v
    let DigonEq : G → SetE → Lists → Prop := fun g S L => ∀ e ∈ S, ∀ f ∈ S, e ≠ f → g e = g f → L e = L f
    let XorCol : Fin 4 → Fin 4 → Fin 3 := fun x y => if x.val ^^^ y.val = 1 then 0 else if x.val ^^^ y.val = 2 then 1 else 2
    let OMap : G → SetE → R → (F : Type) → (V → Fin 3 → F) → Prop := fun g S ρ F cr =>
      ∀ e ∈ S, ∀ u v, u ≠ v → g e = s(u, v) → ∀ i j : Fin 3, ρ u i = e → ρ v j = e → cr u i = cr v (j + 2) ∧ cr u (i + 2) = cr v j
    let FaceCob : G → SetE → R → Prop := fun g S ρ =>
      ∃ (F : Type) (cr : V → Fin 3 → F), OMap g S ρ F cr ∧
        ∀ c ∈ Col3 g S, ∃ φ : F → Fin 4, ∀ e ∈ S, ∀ u ∈ ActV g S, ∀ i : Fin 3, ρ u i = e →
          φ (cr u (i + 2)) ≠ φ (cr u i) ∧ c e = XorCol (φ (cr u (i + 2))) (φ (cr u i))
    let PlMap : G → SetE → R → Prop := fun g S ρ =>
      ∃ (F : Type) (_ : Fintype F) (cr : V → Fin 3 → F), OMap g S ρ F cr ∧
        (∀ f : F, ∃ v ∈ ActV g S, ∃ i : Fin 3, cr v i = f) ∧ (ActV g S).card + Fintype.card F = S.card + 2
    let Ind : G → SetE → Finset V → SetE := fun g S W => S.filter (fun e => ∀ v ∈ g e, v ∈ W)
    let Cyc : G → SetE → Finset V → Prop := fun g S W => ∃ U ⊆ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ (Star g (Ind g S U) v).card
    let C4EC : G → SetE → Prop := fun g S => Conn g S ∧ NoBridge g S ∧ ∀ W ⊆ ActV g S, Cyc g S W → Cyc g S (ActV g S \ W) → 4 ≤ (Cut g S W).card
    let Split2 : G → SetE → G → SetE → G → SetE → Prop := fun g S g1 S1 g2 S2 =>
      ∃ W ⊆ ActV g S, W.Nonempty ∧ W ≠ ActV g S ∧ ∃ f1 f2, f1 ≠ f2 ∧ Cut g S W = {f1, f2} ∧
        ∃ u1 u2 v1 v2, u1 ∈ W ∧ u2 ∈ W ∧ v1 ∉ W ∧ v2 ∉ W ∧ u1 ≠ u2 ∧ v1 ≠ v2 ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
          g1 = Function.update g f1 s(u1, u2) ∧ S1 = insert f1 (Ind g S W) ∧
          g2 = Function.update g f2 s(v1, v2) ∧ S2 = insert f2 (Ind g S (ActV g S \ W))
    let Split3 : G → SetE → G → SetE → G → SetE → Prop := fun g S g1 S1 g2 S2 =>
      (∀ U ⊆ ActV g S, U.Nonempty → U ≠ ActV g S → 3 ≤ (Cut g S U).card) ∧
      ∃ W ⊆ ActV g S, Cyc g S W ∧ Cyc g S (ActV g S \ W) ∧ ∃ f0 f1 f2, ({f0, f1, f2} : SetE).card = 3 ∧ Cut g S W = {f0, f1, f2} ∧
        ∃ u0 u1 u2 v0 v1 v2, ({u0, u1, u2} : Finset V) ⊆ W ∧ ({u0, u1, u2} : Finset V).card = 3 ∧
          Disjoint ({v0, v1, v2} : Finset V) W ∧ ({v0, v1, v2} : Finset V).card = 3 ∧
          g f0 = s(u0, v0) ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
          g1 = Function.update (Function.update g f1 s(u1, v0)) f2 s(u2, v0) ∧ S1 = Ind g S W ∪ {f0, f1, f2} ∧
          g2 = Function.update (Function.update g f1 s(u0, v1)) f2 s(u0, v2) ∧ S2 = Ind g S (ActV g S \ W) ∪ {f0, f1, f2}
    let GoodBricks : G → SetE → Prop := fun g0 S0 =>
      ∀ Q : G → SetE → Prop,
        (∀ g S, Loop g → C4EC g S → Cubic g S → (∃ ρ, Rot g S ρ ∧ SigSum g S ρ ≠ 0) → Q g S) →
        (∀ g S g1 S1 g2 S2, Loop g → Conn g S → NoBridge g S → Cubic g S → (Split2 g S g1 S1 g2 S2 ∨ Split3 g S g1 S1 g2 S2) → Q g1 S1 → Q g2 S2 → Q g S) →
        Q g0 S0
    (Loop ends → ∀ (S : SetE) (L : Lists),
      Conn ends S → NoBridge ends S → Cubic ends S → Plain ends S 3 → Exact S 3 L → DigonEq ends S L →
      ¬ Bip ends S → (∀ ρ, Rot ends S ρ → SigSum ends S ρ = 0) →
      (12 ∣ (Col3 ends S).card ∧ 12 ≤ (Col3 ends S).card) →
      (∀ ρ, Rot ends S ρ → ¬ FaceCob ends S ρ ∧ ¬ PlMap ends S ρ) →
      ¬ GoodBricks ends S →
      (Even (ActV ends S).card ∧ 8 ≤ (ActV ends S).card ∧ 12 ≤ S.card) →
      Sol ends S L)) →
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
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
    (Loop → ∀ (S : SetE) (L : Lists), Plain S 3 → Exact S 3 L → Sol S L))) := by
  classical
  intro hCore
  apply Conjectures.ListEdgeColouring.CubicDoublingAndDigonReduction
  intro V E _ ends
  dsimp only
  intro hLoop S L hConn hNoBridge hCub hPl hExact hDigon
  have hCoreInst := hCore V E ends
  dsimp only at hCoreInst
  by_cases hBip : ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
  · exact Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs V E ends hLoop S 3 L hBip hExact (Or.inl hPl)
  by_cases hSig : ∃ ρ : V → Fin 3 → E,
      (∀ v ∈ S.biUnion (fun e => (ends e).toFinset), Finset.univ.image (ρ v) = S.filter (fun e => v ∈ ends e)) ∧
      (∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
          (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f),
        ∏ v ∈ S.biUnion (fun e => (ends e).toFinset),
          if c (ρ v 0) + 1 = c (ρ v 1) ∧ c (ρ v 1) + 1 = c (ρ v 2) then (1 : ℤ) else -1) ≠ 0
  · exact Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination V E ends hLoop S L hCub hExact (Or.inl hSig)
  have hSig0 : ∀ ρ : V → Fin 3 → E,
      (∀ v ∈ S.biUnion (fun e => (ends e).toFinset), Finset.univ.image (ρ v) = S.filter (fun e => v ∈ ends e)) →
      (∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
          (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f),
        ∏ v ∈ S.biUnion (fun e => (ends e).toFinset),
          if c (ρ v 0) + 1 = c (ρ v 1) ∧ c (ρ v 1) + 1 = c (ρ v 2) then (1 : ℤ) else -1) = 0 := by
    intro ρ hR
    by_contra hne
    exact hSig ⟨ρ, hR, hne⟩
  by_cases hLe6 : (S.biUnion (fun e => (ends e).toFinset)).card ≤ 6
  · exact (Conjectures.ListEdgeColouring.CubicOrderSixMultigraphExhaustion V E ends hLoop S hConn hNoBridge hCub hPl hLe6).2 L hExact
  -- Construct an arbitrary rotation ρ0 from Cubic S
  have hExRot : ∃ ρ0 : V → Fin 3 → E,
      ∀ v ∈ S.biUnion (fun e => (ends e).toFinset), Finset.univ.image (ρ0 v) = S.filter (fun e => v ∈ ends e) := by
    obtain ⟨e0, _⟩ := hCub.1
    have hEach : ∀ v : V, ∃ f : Fin 3 → E,
        v ∈ S.biUnion (fun e => (ends e).toFinset) → Finset.univ.image f = S.filter (fun e => v ∈ ends e) := by
      intro v
      by_cases hv : v ∈ S.biUnion (fun e => (ends e).toFinset)
      · let eqv : Fin 3 ≃ {e : E // e ∈ S.filter (fun e => v ∈ ends e)} :=
          (Finset.equivFinOfCardEq (hCub.2 v hv)).symm
        refine ⟨fun i => (eqv i).val, fun _ => ?_⟩
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eqv i).property, fun he => ⟨eqv.symm ⟨e, he⟩, by simp⟩⟩
      · exact ⟨fun _ => e0, fun h => absurd h hv⟩
    exact ⟨fun v => (hEach v).choose, fun v hv => (hEach v).choose_spec hv⟩
  obtain ⟨ρ0, hRot0⟩ := hExRot
  have hVSI := Conjectures.ListEdgeColouring.MultigraphVandermondeScheimIdentity V E ends hLoop S ρ0 hCub hRot0
  dsimp only at hVSI
  have hEven : Even (S.biUnion (fun e => (ends e).toFinset)).card := hVSI.1
  have h2S3V : 2 * S.card = 3 * (S.biUnion (fun e => (ends e).toFinset)).card := hVSI.2.1
  have h6Col : 6 ∣ (Finset.univ.filter (fun c : E → Fin 3 =>
      (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)).card := hVSI.2.2.1
  have hPar := hVSI.2.2.2.2.1
  have hColNe : 0 < (Finset.univ.filter (fun c : E → Fin 3 =>
      (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)).card := by
    obtain ⟨c0, hProp, hCard⟩ := hPl
    let eFin := (S.image c0).equivFin
    let c : E → Fin 3 := fun e =>
      if he : e ∈ S then Fin.castLE hCard (eFin ⟨c0 e, Finset.mem_image_of_mem c0 he⟩) else 0
    refine Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [c, he], ?_⟩⟩
    intro e he f hf hadj hceq
    simp only [c, he, hf, ↓reduceDIte] at hceq
    exact hProp e he f hf hadj (congrArg Subtype.val (eFin.injective (Fin.castLE_injective hCard hceq)))
  have h12Col :
      12 ∣ (Finset.univ.filter (fun c : E → Fin 3 =>
        (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)).card ∧
      12 ≤ (Finset.univ.filter (fun c : E → Fin 3 =>
        (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f)).card := by
    rw [hSig0 ρ0 hRot0] at hPar
    obtain ⟨q, hq⟩ := h6Col
    rw [hq] at hPar hColNe ⊢
    have hqEven : q % 2 = 0 := by omega
    refine ⟨⟨q / 2, by omega⟩, by omega⟩
  have hNoPlanar : ∀ ρ : V → Fin 3 → E,
      (∀ v ∈ S.biUnion (fun e => (ends e).toFinset), Finset.univ.image (ρ v) = S.filter (fun e => v ∈ ends e)) →
      (¬ ∃ (F : Type) (cr : V → Fin 3 → F),
        (∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3, ρ u i = e → ρ v j = e →
          cr u i = cr v (j + 2) ∧ cr u (i + 2) = cr v j) ∧
        ∀ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
          (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f),
          ∃ φ : F → Fin 4, ∀ e ∈ S, ∀ u ∈ S.biUnion (fun e => (ends e).toFinset), ∀ i : Fin 3, ρ u i = e →
            φ (cr u (i + 2)) ≠ φ (cr u i) ∧
            c e = if (φ (cr u (i + 2))).val ^^^ (φ (cr u i)).val = 1 then 0
              else if (φ (cr u (i + 2))).val ^^^ (φ (cr u i)).val = 2 then 1 else 2) ∧
      (¬ ∃ (F : Type) (_ : Fintype F) (cr : V → Fin 3 → F),
        (∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin 3, ρ u i = e → ρ v j = e →
          cr u i = cr v (j + 2) ∧ cr u (i + 2) = cr v j) ∧
        (∀ f : F, ∃ v ∈ S.biUnion (fun e => (ends e).toFinset), ∃ i : Fin 3, cr v i = f) ∧
        (S.biUnion (fun e => (ends e).toFinset)).card + Fintype.card F = S.card + 2) := by
    intro ρ hR
    have hPV := Conjectures.ListEdgeColouring.PlanarCoboundaryVigneronElimination V E ends hLoop S ρ hConn hCub hR
    dsimp only at hPV
    refine ⟨fun hFC => hSig0 ρ hR |> fun h0 => ((hPV.1 hFC).2 hPl).1 h0,
      fun hPM => ((hPV.1 (hPV.2 hPM)).2 hPl).1 (hSig0 ρ hR)⟩
  have hGe8 : 8 ≤ (S.biUnion (fun e => (ends e).toFinset)).card := by
    obtain ⟨m, hm⟩ := hEven; omega
  have hGe12 : 12 ≤ S.card := by omega
  by_cases hGood :
      ∀ Q : (E → Sym2 V) → Finset E → Prop,
        (∀ g T, (∀ e, ¬ (g e).IsDiag) →
          ((T.Nonempty ∧ ∀ W ⊆ T.biUnion (fun e => (g e).toFinset), W.Nonempty → W ≠ T.biUnion (fun e => (g e).toFinset) →
              (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).Nonempty) ∧
            (∀ W ⊆ T.biUnion (fun e => (g e).toFinset),
              (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).card ≠ 1) ∧
            ∀ W ⊆ T.biUnion (fun e => (g e).toFinset),
              (∃ U ⊆ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ ((T.filter (fun e => ∀ w ∈ g e, w ∈ U)).filter (fun e => v ∈ g e)).card) →
              (∃ U ⊆ T.biUnion (fun e => (g e).toFinset) \ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ ((T.filter (fun e => ∀ w ∈ g e, w ∈ U)).filter (fun e => v ∈ g e)).card) →
              4 ≤ (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).card) →
          (T.Nonempty ∧ ∀ v ∈ T.biUnion (fun e => (g e).toFinset), (T.filter (fun e => v ∈ g e)).card = 3) →
          (∃ ρ : V → Fin 3 → E, (∀ v ∈ T.biUnion (fun e => (g e).toFinset), Finset.univ.image (ρ v) = T.filter (fun e => v ∈ g e)) ∧
            (∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
                (∀ e, e ∉ T → c e = 0) ∧ ∀ e ∈ T, ∀ f ∈ T, (e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f) → c e ≠ c f),
              ∏ v ∈ T.biUnion (fun e => (g e).toFinset),
                if c (ρ v 0) + 1 = c (ρ v 1) ∧ c (ρ v 1) + 1 = c (ρ v 2) then (1 : ℤ) else -1) ≠ 0) →
          Q g T) →
        (∀ g T g1 S1 g2 S2, (∀ e, ¬ (g e).IsDiag) →
          (T.Nonempty ∧ ∀ W ⊆ T.biUnion (fun e => (g e).toFinset), W.Nonempty → W ≠ T.biUnion (fun e => (g e).toFinset) →
            (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).Nonempty) →
          (∀ W ⊆ T.biUnion (fun e => (g e).toFinset),
            (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).card ≠ 1) →
          (T.Nonempty ∧ ∀ v ∈ T.biUnion (fun e => (g e).toFinset), (T.filter (fun e => v ∈ g e)).card = 3) →
          ((∃ W ⊆ T.biUnion (fun e => (g e).toFinset), W.Nonempty ∧ W ≠ T.biUnion (fun e => (g e).toFinset) ∧
              ∃ f1 f2, f1 ≠ f2 ∧ T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e) = {f1, f2} ∧
              ∃ u1 u2 v1 v2, u1 ∈ W ∧ u2 ∈ W ∧ v1 ∉ W ∧ v2 ∉ W ∧ u1 ≠ u2 ∧ v1 ≠ v2 ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
                g1 = Function.update g f1 s(u1, u2) ∧ S1 = insert f1 (T.filter (fun e => ∀ v ∈ g e, v ∈ W)) ∧
                g2 = Function.update g f2 s(v1, v2) ∧ S2 = insert f2 (T.filter (fun e => ∀ v ∈ g e, v ∈ T.biUnion (fun e => (g e).toFinset) \ W))) ∨
            ((∀ U ⊆ T.biUnion (fun e => (g e).toFinset), U.Nonempty → U ≠ T.biUnion (fun e => (g e).toFinset) →
                3 ≤ (T.filter (fun e => (∃ u ∈ U, u ∈ g e) ∧ ∃ v, v ∉ U ∧ v ∈ g e)).card) ∧
              ∃ W ⊆ T.biUnion (fun e => (g e).toFinset),
                (∃ U ⊆ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ ((T.filter (fun e => ∀ w ∈ g e, w ∈ U)).filter (fun e => v ∈ g e)).card) ∧
                (∃ U ⊆ T.biUnion (fun e => (g e).toFinset) \ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ ((T.filter (fun e => ∀ w ∈ g e, w ∈ U)).filter (fun e => v ∈ g e)).card) ∧
                ∃ f0 f1 f2, ({f0, f1, f2} : Finset E).card = 3 ∧
                  T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e) = {f0, f1, f2} ∧
                ∃ u0 u1 u2 v0 v1 v2, ({u0, u1, u2} : Finset V) ⊆ W ∧ ({u0, u1, u2} : Finset V).card = 3 ∧
                  Disjoint ({v0, v1, v2} : Finset V) W ∧ ({v0, v1, v2} : Finset V).card = 3 ∧
                  g f0 = s(u0, v0) ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
                  g1 = Function.update (Function.update g f1 s(u1, v0)) f2 s(u2, v0) ∧ S1 = T.filter (fun e => ∀ v ∈ g e, v ∈ W) ∪ {f0, f1, f2} ∧
                  g2 = Function.update (Function.update g f1 s(u0, v1)) f2 s(u0, v2) ∧ S2 = T.filter (fun e => ∀ v ∈ g e, v ∈ T.biUnion (fun e => (g e).toFinset) \ W) ∪ {f0, f1, f2})) →
          Q g1 S1 → Q g2 S2 → Q g T) →
        Q ends S
  · exact ((Conjectures.ListEdgeColouring.CubicCutSigmaMultiplicativity V E).2.2 ends S hLoop hConn hNoBridge hCub hGood).2 L hExact
  exact hCoreInst hLoop S L hConn hNoBridge hCub hPl hExact hDigon hBip hSig0 h12Col hNoPlanar hGood ⟨hEven, hGe8, hGe12⟩
