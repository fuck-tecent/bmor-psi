import Mathlib
import Conjectures.Cuts.Refute3704bd73b4eb10f6f041c1ac.Part5

/-!
# Refutation of the KNRS conjecture (L-arxiv-problems-knrs-density)

Adapted from the Apache-2.0 formalization by Ruonan Li and Chuandong Xu,
Counterexamples to the KNRS Conjecture from Subdivisions of K_4
(arXiv:2612.01621v1, github.com/Yazum/knrs-counterexamples).
-/

section KNRSBridge
open scoped Classical

private lemma card_edgeSet_induce_comap {U : Type} [Fintype U]
    {n : ℕ} (e : U ≃ Fin n) (G : SimpleGraph U) (S : Finset (Fin n)) :
    (G.induce (e.symm '' (S : Set (Fin n)))).edgeSet.ncard =
      ((G.comap e.symm).induce (S : Set (Fin n))).edgeSet.ncard := by
  let T : Set U := e.symm '' (S : Set (Fin n))
  let φ : T ≃ (S : Set (Fin n)) :=
    { toFun := fun x => ⟨e x.1, by
        rcases x.2 with ⟨y, hy, hxy⟩
        rw [← hxy]
        simpa using hy⟩
      invFun := fun y => ⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  let iso : G.induce T ≃g (G.comap e.symm).induce (S : Set (Fin n)) :=
    { toEquiv := φ
      map_rel_iff' := by
        intro x y
        change G.Adj (e.symm (e x.1)) (e.symm (e y.1)) ↔ G.Adj x.1 y.1
        simp }
  let edgeEquiv : (G.induce T).edgeSet ≃ ((G.comap e.symm).induce (S : Set (Fin n))).edgeSet :=
    { toFun := fun a => ⟨Sym2.map iso a.1, by
        rcases a with ⟨a, ha⟩
        induction a using Sym2.inductionOn with
        | hf u v =>
          change ((G.comap e.symm).induce (S : Set (Fin n))).Adj (iso u) (iso v)
          exact iso.map_rel_iff.mpr ha⟩
      invFun := fun b => ⟨Sym2.map iso.symm b.1, by
        rcases b with ⟨b, hb⟩
        induction b using Sym2.inductionOn with
        | hf u v =>
          change (G.induce T).Adj (iso.symm u) (iso.symm v)
          exact iso.symm.map_rel_iff.mpr hb⟩
      left_inv := fun a => Subtype.ext (by
        change Sym2.map iso.symm (Sym2.map iso a.1) = a.1
        rw [Sym2.map_map]
        have hid : (iso.symm ∘ iso) = id := funext fun x => iso.symm_apply_apply x
        rw [hid, Sym2.map_id]; rfl)
      right_inv := fun b => Subtype.ext (by
        change Sym2.map iso (Sym2.map iso.symm b.1) = b.1
        rw [Sym2.map_map]
        have hid : (iso ∘ iso.symm) = id := funext fun x => iso.apply_symm_apply x
        rw [hid, Sym2.map_id]; rfl) }
  rw [Set.ncard_def, Set.ncard_def]
  exact congrArg Cardinal.toNat (Cardinal.mk_congr edgeEquiv)

private lemma ncard_hom_set_eq {V U : Type} [Fintype V] [Fintype U]
    {n : ℕ} (e : U ≃ Fin n) (H : SimpleGraph V) (G : SimpleGraph U) :
    Set.ncard {f : V → Fin n | ∀ i j, H.Adj i j → (G.comap e.symm).Adj (f i) (f j)} =
      KNRSCounts.homCount H G := by
  let homEquiv : {f : V → Fin n // ∀ i j, H.Adj i j → (G.comap e.symm).Adj (f i) (f j)} ≃ (H →g G) :=
    { toFun := fun f => ⟨fun v => e.symm (f.1 v), fun {i j} hij => f.2 i j hij⟩
      invFun := fun g => ⟨fun v => e (g v), fun i j hij => by
        change G.Adj (e.symm (e (g i))) (e.symm (e (g j)))
        simpa using g.map_adj hij⟩
      left_inv := fun f => Subtype.ext (funext fun v => by
        change e (e.symm (f.1 v)) = f.1 v
        exact e.apply_symm_apply (f.1 v))
      right_inv := fun g => DFunLike.ext _ _ (fun v => by
        change e.symm (e (g v)) = g v
        exact e.symm_apply_apply (g v)) }
  rw [Set.ncard_eq_toFinset_card', KNRSCounts.homCount_eq_card]
  have h1 : (Set.toFinset {f : V → Fin n | ∀ i j, H.Adj i j → (G.comap e.symm).Adj (f i) (f j)}).card =
      Fintype.card {f : V → Fin n // ∀ i j, H.Adj i j → (G.comap e.symm).Adj (f i) (f j)} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨x.1, Set.mem_toFinset.mp x.2⟩
        invFun := fun x => ⟨x.1, Set.mem_toFinset.mpr x.2⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun x => by ext; rfl }
  rw [h1]
  exact Fintype.card_congr homEquiv

theorem Conjectures.Cuts.Refute3704bd73b4eb10f6f041c1ac : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V), ∀ p η : ℝ, 0 < p → p < 1 → 0 < η → η < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
    (∀ U : Finset (Fin n), ε*n ≤ U.card → p/2*(U.card : ℝ)^2 ≤ (G.induce (U : Set (Fin n))).edgeSet.ncard) →
    (1-η)*p^H.edgeSet.ncard ≤ (Set.ncard {f : V → Fin n | ∀ i j, H.Adj i j → G.Adj (f i) (f j)} : ℝ)/(n : ℝ)^(Fintype.card V)) := by
  intro hconj
  obtain ⟨p, ε, hp, hε, hw⟩ := HG.KNRS.Tetra.strict_kernel.counterexample
  set H := HG.KNRS.Tetra.graph
  set m := H.edgeSet.ncard
  have hpm_pos : 0 < p ^ m := pow_pos hp.1 m
  obtain ⟨U₀, _, _, G₀, _, _, hlt₀⟩ := hw 1 zero_lt_one
  have hε_lt_pm : ε < p ^ m := by
    have h0 : 0 ≤ KNRSCounts.homDensity H G₀ := KNRSCounts.homDensity_nonneg H G₀
    linarith
  let η : ℝ := ε / p ^ m
  have hη0 : 0 < η := div_pos hε.1 hpm_pos
  have hη1 : η < 1 := (div_lt_one hpm_pos).2 hε_lt_pm
  obtain ⟨δ, hδ0, _, hG⟩ := hconj HG.KNRS.Tetra.Node H p η hp.1 hp.2 hη0 hη1
  obtain ⟨U, fiU, neU, G, hloc, _, hdens⟩ := hw δ hδ0
  let n : ℕ := Fintype.card U
  have hn : 0 < n := Fintype.card_pos
  let e : U ≃ Fin n := Fintype.equivFin U
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  have hloc' : ∀ S : Finset (Fin n), δ * (n : ℝ) ≤ (S.card : ℝ) →
      p / 2 * (S.card : ℝ) ^ 2 ≤ ((G'.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) := by
    intro S hS
    let T : Set U := e.symm '' (S : Set (Fin n))
    have hTcard : T.ncard = S.card := by
      rw [Set.ncard_image_of_injective _ e.symm.injective, Set.ncard_coe_finset]
    have hTge : δ * (Fintype.card U : ℝ) ≤ (T.ncard : ℝ) := by
      rw [hTcard]
      exact hS
    have hTloc := hloc T hTge
    rw [hTcard, card_edgeSet_induce_comap e G S] at hTloc
    linarith
  have hlower := hG n hn G' hloc'
  have hdens_eq :
      (Set.ncard {f : HG.KNRS.Tetra.Node → Fin n | ∀ i j, H.Adj i j → G'.Adj (f i) (f j)} : ℝ) /
        (n : ℝ) ^ (Fintype.card HG.KNRS.Tetra.Node) = KNRSCounts.homDensity H G := by
    rw [ncard_hom_set_eq e H G, KNRSCounts.homDensity, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  have hlhs : (1 - η) * p ^ m = p ^ m - ε := by
    dsimp [η]
    field_simp [hpm_pos.ne']
  rw [hdens_eq] at hlower
  linarith

end KNRSBridge
