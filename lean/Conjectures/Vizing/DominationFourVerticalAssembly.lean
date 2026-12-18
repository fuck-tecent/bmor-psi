import Mathlib
import Conjectures.Vizing.DiameterTwoDominationFourOrderFloor
import Conjectures.Vizing.PrivateDomainsAndPetersenRemainders
import Conjectures.Vizing.StrictProductDominationBound
import Conjectures.Vizing.TwoCenterPackingDensityAndRemainder
import Conjectures.Vizing.DominationFourMinimalCounterexampleReduction

set_option maxHeartbeats 1400000 in

theorem Conjectures.Vizing.DominationFourVerticalAssembly : (by
  classical
  let TargetRho1 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W),
      let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
        fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
      let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
        fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
      let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
        fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
      let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
        fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
          ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
      let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
        fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
          minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
      let fracLe : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
        fun {A} _ K k => ∃ (a n : ℕ) (C : Fin n → Finset A), 0 < a ∧ n ≤ a * k ∧
          (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → K.Adj x y) ∧
          ∀ x : A, a ≤ (Finset.univ.filter (fun i => x ∈ C i)).card
      let hasQuot : SimpleGraph V → Prop :=
        fun K => ∃ (m : ℕ), m < Fintype.card V ∧
          ∃ (F : SimpleGraph (Fin m)) (f : V → Fin m),
            minD F Finset.univ 4 ∧ Function.Surjective f ∧
            ∀ X : Finset V, X.card < 4 → ∀ v : Fin m,
              (∀ x : V, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
              ∃ u ∈ X.image f, u = v ∨ F.Adj u v
      ∀ (h : ℕ) (D : Finset (V × W)),
        minD G Finset.univ 4 → minD H Finset.univ h →
        cov (G.boxProd H) D Finset.univ →
        G.Connected → crit G 4 →
        (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
        14 ≤ Fintype.card V →
        (∀ u : V, 4 ≤ (Finset.univ.filter (G.Adj u)).card) →
        (∀ u : V, 5 ≤ (Finset.univ \ N G u).card) →
        (∀ u w : V, 3 ≤ (Finset.univ \ (N G u ∪ N G w)).card) →
        ¬ fracLe G 4 → ¬ hasQuot G →
        H.Connected → crit H h → 4 ≤ h →
        (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
        ¬ fracLe H h → 2 * h + 1 ≤ Fintype.card W →
        1401 * h < 500 * D.card →
        4 * h ≤ D.card
  let TargetRho2 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W),
      let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
        fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
      let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
        fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
      let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
        fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
      let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
        fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
          ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
      let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
        fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
          minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
      let fracLe : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
        fun {A} _ K k => ∃ (a n : ℕ) (C : Fin n → Finset A), 0 < a ∧ n ≤ a * k ∧
          (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → K.Adj x y) ∧
          ∀ x : A, a ≤ (Finset.univ.filter (fun i => x ∈ C i)).card
      let hasQuot : SimpleGraph V → Prop :=
        fun K => ∃ (m : ℕ), m < Fintype.card V ∧
          ∃ (F : SimpleGraph (Fin m)) (f : V → Fin m),
            minD F Finset.univ 4 ∧ Function.Surjective f ∧
            ∀ X : Finset V, X.card < 4 → ∀ v : Fin m,
              (∀ x : V, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
              ∃ u ∈ X.image f, u = v ∨ F.Adj u v
      let badRem : V → Prop := fun z =>
        let Tz : Finset V := N G z
        let Uz : Finset V := Finset.univ \ Tz
        let Wz : Finset V := Finset.univ.filter (fun w => ¬ cov G Tz {w})
        let petals : (Fin 3 → V) → Fin 3 → Finset V := fun a i =>
          Wz.filter (fun w => (w = a i ∨ G.Adj w (a i)) ∧
            ∀ j, (w = a j ∨ G.Adj w (a j)) → j = i)
        let rooted : Prop :=
          ∃ a : Fin 3 → V, (∀ i, a i ∈ Wz) ∧
            (∀ i j, i ≠ j → a i ≠ a j ∧ ¬ G.Adj (a i) (a j)) ∧
            ∀ u ∈ Uz, ∀ i j, cov G {u} (petals a i) → cov G {u} (petals a j) → i = j
        let petersen : Prop :=
          ∃ f : V → Finset (Fin 5), (∀ w ∈ Wz, (f w).card = 2) ∧
            (∀ u ∈ Wz, ∀ w ∈ Wz, f u = f w → u = w) ∧
            (∀ s : Finset (Fin 5), s.card = 2 → ∃ w ∈ Wz, f w = s) ∧
            (∀ u ∈ Wz, ∀ w ∈ Wz, (G.Adj u w ↔ Disjoint (f u) (f w)))
        (∀ S : Finset V, S ⊆ Uz → S.card ≤ 2 → ∃ w ∈ Wz, ¬ cov G S {w}) ∧
        (rooted ∨ petersen)
      ∀ (h : ℕ) (D : Finset (V × W)) (x y : V),
        minD G Finset.univ 4 → minD H Finset.univ h →
        cov (G.boxProd H) D Finset.univ →
        G.Connected → crit G 4 →
        (∀ P : Finset V, pack G P → P.card ≤ 2) →
        (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
        let R : Finset V := Finset.univ \ (N G x ∪ N G y)
        minD G R 2 →
        (∀ r ∈ R, cov G (N G x) {r} ∨ cov G (N G y) {r}) →
        9 ≤ Fintype.card V → Fintype.card V ≠ 12 → Fintype.card V ≠ 13 →
        (∀ u : V, 4 ≤ (Finset.univ \ N G u).card) →
        ¬ fracLe G 4 → ¬ hasQuot G → (∀ z : V, ¬ badRem z) →
        H.Connected → crit H h → 4 ≤ h →
        (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
        ¬ fracLe H h → 2 * h + 1 ≤ Fintype.card W →
        26 * h ≤ 9 * D.card →
        4 * h ≤ D.card
  exact TargetRho1 → TargetRho2 →
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
      let covers : {A : Type} → SimpleGraph A → Finset A → Prop :=
        fun {A} F S => ∀ v : A, ∃ u ∈ S, u = v ∨ F.Adj u v
      let minimum : {A : Type} → SimpleGraph A → ℕ → Prop :=
        fun {A} F a => IsLeast {k : ℕ | ∃ S : Finset A, S.card = k ∧ covers F S} a
      ∀ h : ℕ, minimum G 4 → minimum H h →
        ∀ D : Finset (V × W), covers (G.boxProd H) D → 4 * h ≤ D.card) := by
  classical
  intro TargetRho1 TargetRho2 rho1 rho2
  by_contra bad
  have R := Conjectures.Vizing.DominationFourMinimalCounterexampleReduction
  obtain ⟨n, m, G, H, h, D, g4, hh, dom, ltD, gc, ge, gp, gf, outer, gn, ne12, ne13,
    noQ, hc, he, four, hp, hf, hm⟩ := R (by
      intro all
      apply bad
      intro V W _ _ _ _ A B covers minimum k a b T c
      apply all V W A B k
      · simpa only [Finset.mem_univ, forall_true_left] using a
      · simpa only [Finset.mem_univ, forall_true_left] using b
      · exact fun v _ => c v)
  have : Nonempty (Fin n) := gc.nonempty
  have : Nonempty (Fin m) := hc.nonempty
  have enough : 4 * h ≤ D.card := by
    by_cases meet : ∀ x y : Fin n, ∃ z : Fin n,
        (x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z)
    · obtain ⟨deg, out, pair, size⟩ :=
        Conjectures.Vizing.DiameterTwoDominationFourOrderFloor _ G g4 meet
      have card : Fintype.card (Fin n) = n := Fintype.card_fin _
      have strict := Conjectures.Vizing.StrictProductDominationBound _ _ G H D
        (fun v => dom v (Finset.mem_univ v)) 4 h
        (by simpa only [Finset.mem_univ, forall_true_left] using g4)
        (by simpa only [Finset.mem_univ, forall_true_left] using hh)
      exact rho1 _ _ G H h D g4 hh dom gc ge meet (by omega) (fun u => (deg u).2)
        out pair gf noQ hc he four hp hf (by simpa only [Fintype.card_fin] using hm) (by omega)
    · obtain ⟨x, hxy⟩ := not_forall.mp meet
      obtain ⟨y, dis⟩ := not_forall.mp hxy
      have sep := not_exists.mp dis
      obtain ⟨⟨_, density⟩, rem⟩ :=
        Conjectures.Vizing.TwoCenterPackingDensityAndRemainder _ _ G H h D x y g4 hh dom sep
      obtain ⟨minR, coverR, _⟩ := rem ge gp
      refine rho2 _ _ G H h D x y g4 hh dom gc ge gp sep minR coverR
        (by simpa only [Fintype.card_fin] using gn)
        (by simpa only [Fintype.card_fin] using ne12)
        (by simpa only [Fintype.card_fin] using ne13)
        ?_ gf noQ ?_ hc he four hp hf (by simpa only [Fintype.card_fin] using hm) density
      · simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ _)] using outer
      intro z hit
      have flip (u : Fin n) : G.Adj z u ↔ G.Adj u z := ⟨.symm, .symm⟩
      have exclude := Conjectures.Vizing.PrivateDomainsAndPetersenRemainders _ G z
      dsimp only at exclude hit
      simp only [flip, Finset.mem_singleton] at exclude
      simp only [Finset.mem_singleton, forall_eq] at hit
      simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hit exclude
      exact (not_le.mpr ltD) (exclude hit.1 hit.2 _ H h
        (by simpa only [Finset.mem_univ, forall_true_left] using hh) D
        (fun v => dom v (Finset.mem_univ v)))
  exact (not_le.mpr ltD) enough
