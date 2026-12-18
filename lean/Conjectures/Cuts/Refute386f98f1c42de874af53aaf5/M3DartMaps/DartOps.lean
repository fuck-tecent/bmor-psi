import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.PermOrbits

/-!
# Combinatorial Dart-Map Invariants, Edge Deletion, and Euler Inequality

Core `DartMap` theory for `M3DartMaps`:
- Basic invariants: `dmTwoMulNumEdges`, `dmSameCompEquiv`, `DartMapIso`
- Edge deletion `deleteEdge` with exact face and component change formulas
- Euler inequality `dartMap_euler_le` and defect parity `dartMap_defect_nonneg_and_even`
- Planarity-preserving operations: `mirrorMap`, `deleteIsolated`, `restrictComp`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section BasicDartMap

lemma dmAdjSymm (M : DartMap) {u v : M.V} (h : M.Adj u v) : M.Adj v u := by
  rcases h with ⟨d, rfl, rfl⟩
  exact ⟨M.α d, rfl, by rw [M.α_invol]⟩

lemma dmSameCompRefl (M : DartMap) (u : M.V) : M.SameComp u u :=
  Relation.ReflTransGen.refl

lemma dmSameCompTrans (M : DartMap) {u v w : M.V}
    (h1 : M.SameComp u v) (h2 : M.SameComp v w) : M.SameComp u w :=
  Relation.ReflTransGen.trans h1 h2

lemma dmSameCompSymm (M : DartMap) {u v : M.V} (h : M.SameComp u v) : M.SameComp v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (dmAdjSymm M hab)) ih

lemma dmSameCompEquiv (M : DartMap) : Equivalence M.SameComp where
  refl := dmSameCompRefl M
  symm h := dmSameCompSymm M h
  trans h1 h2 := dmSameCompTrans M h1 h2

lemma dmQuotSameCompIff (M : DartMap) {u v : M.V} :
    Quot.mk M.SameComp u = Quot.mk M.SameComp v ↔ M.SameComp u v :=
  ⟨fun h => (dmSameCompEquiv M).eqvGen_iff.mp (Quot.eq.mp h), Quot.sound⟩

lemma dmSrcσInv (M : DartMap) (d : M.D) : M.src (M.σ⁻¹ d) = M.src d := by
  have h := M.src_σ (M.σ⁻¹ d)
  simpa using h.symm

lemma dmSrcσPow (M : DartMap) (k : ℕ) (d : M.D) : M.src ((M.σ ^ k) d) = M.src d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, M.src_σ, ih]

lemma dmSrcσInvPow (M : DartMap) (k : ℕ) (d : M.D) :
    M.src (((M.σ⁻¹) ^ k) d) = M.src d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, dmSrcσInv M, ih]

lemma dmSameCompSrcα (M : DartMap) (d : M.D) :
    M.SameComp (M.src d) (M.src (M.α d)) :=
  Relation.ReflTransGen.single ⟨d, rfl, rfl⟩

lemma dmSameCompSrcφ (M : DartMap) (d : M.D) :
    M.SameComp (M.src d) (M.src (M.φ d)) := by
  change M.SameComp (M.src d) (M.src (M.α (M.σ⁻¹ d)))
  rw [← dmSrcσInv M d]
  exact dmSameCompSrcα M (M.σ⁻¹ d)

lemma dmSameCompSrcOfSameFace (M : DartMap) {d₁ d₂ : M.D}
    (h : M.SameFace d₁ d₂) : M.SameComp (M.src d₁) (M.src d₂) := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact dmSameCompRefl M _
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact dmSameCompTrans M ih (dmSameCompSrcφ M _)

lemma dmαInvEq (M : DartMap) : M.α⁻¹ = M.α := by
  ext d
  apply M.α.injective
  simp [M.α_invol]

lemma dmEvenCardD (M : DartMap) : Even (Fintype.card M.D) := by
  have haux : ∀ n : ℕ, ∀ s : Finset M.D, s.card = n →
      (∀ d ∈ s, M.α d ∈ s) → Even s.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard hinv
      by_cases hne : s.Nonempty
      · rcases hne with ⟨d, hd⟩
        have hαd : M.α d ∈ s := hinv d hd
        let s' := (s.erase d).erase (M.α d)
        have hαne : M.α d ≠ d := M.α_ne_self d
        have hmem1 : M.α d ∈ s.erase d := Finset.mem_erase.mpr ⟨hαne, hαd⟩
        have hcard1 : (s.erase d).card + 1 = s.card := Finset.card_erase_add_one hd
        have hcard2 : s'.card + 1 = (s.erase d).card := Finset.card_erase_add_one hmem1
        have hlt : s'.card < n := by omega
        have hinv' : ∀ x ∈ s', M.α x ∈ s' := by
          intro x hx
          simp only [s', Finset.mem_erase] at hx ⊢
          refine ⟨fun h1 => hx.2.1 (by rw [← M.α_invol x, h1, M.α_invol]),
                  fun h2 => hx.1 (by rw [← M.α_invol x, h2]),
                  hinv x hx.2.2⟩
        have hev := ih s'.card hlt s' rfl hinv'
        rcases hev with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨0, rfl⟩
  have h := haux (Fintype.card M.D) Finset.univ Finset.card_univ (fun _ _ => Finset.mem_univ _)
  simpa using h

lemma dmTwoMulNumEdges (M : DartMap) : 2 * M.numEdges = Fintype.card M.D := by
  rcases dmEvenCardD M with ⟨k, hk⟩
  unfold DartMap.numEdges
  omega

/-- Genus defect `2C - (V - E + F)` of a combinatorial dart map. -/
noncomputable def dmDefect (M : DartMap) : ℤ :=
  2 * (M.numComponents : ℤ) -
    ((Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ))

lemma dmIsPlanarIffDefectZero (M : DartMap) : M.IsPlanar ↔ dmDefect M = 0 := by
  unfold DartMap.IsPlanar dmDefect
  omega

/-- Explicit isomorphism of combinatorial dart maps. -/
structure DartMapIso (M₁ M₂ : DartMap) where
  eV : M₁.V ≃ M₂.V
  eD : M₁.D ≃ M₂.D
  map_src : ∀ d, eV (M₁.src d) = M₂.src (eD d)
  map_α : ∀ d, eD (M₁.α d) = M₂.α (eD d)
  map_σ : ∀ d, eD (M₁.σ d) = M₂.σ (eD d)

lemma DartMapIso.card_V {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    Fintype.card M₁.V = Fintype.card M₂.V :=
  Fintype.card_congr f.eV

lemma DartMapIso.numEdges {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    M₁.numEdges = M₂.numEdges := by
  unfold DartMap.numEdges
  rw [Fintype.card_congr f.eD]

lemma DartMapIso.numDartFaces {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    M₁.numDartFaces = M₂.numDartFaces := by
  change numOrbits M₁.φ = numOrbits M₂.φ
  refine numOrbits_congr M₁.φ M₂.φ f.eD ?_
  intro d
  change f.eD (M₁.α (M₁.σ⁻¹ d)) = M₂.α (M₂.σ⁻¹ (f.eD d))
  rw [f.map_α]
  congr 1
  apply M₂.σ.injective
  rw [← f.map_σ]
  simp

lemma DartMapIso.numIsolated {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    M₁.numIsolated = M₂.numIsolated := by
  unfold DartMap.numIsolated
  refine Finset.card_bij (fun v _ => f.eV v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro d hd
    apply hv (f.eD.symm d)
    apply f.eV.injective
    rw [f.map_src, f.eD.apply_symm_apply]
    exact hd
  · intro v1 _ v2 _ h
    exact f.eV.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨f.eV.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, f.eV.apply_symm_apply w⟩
    intro d hd
    apply hw (f.eD d)
    rw [← f.map_src, hd, f.eV.apply_symm_apply]

lemma DartMapIso.numFaces {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    M₁.numFaces = M₂.numFaces := by
  unfold DartMap.numFaces
  rw [f.numDartFaces, f.numIsolated]

lemma DartMapIso.sameComp_iff {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) (u v : M₁.V) :
    M₁.SameComp u v ↔ M₂.SameComp (f.eV u) (f.eV v) := by
  have hadj : ∀ x y : M₁.V, M₁.Adj x y ↔ M₂.Adj (f.eV x) (f.eV y) := by
    intro x y
    constructor
    · rintro ⟨d, rfl, rfl⟩
      exact ⟨f.eD d, (f.map_src d).symm, by rw [← f.map_α, f.map_src]⟩
    · rintro ⟨d, h1, h2⟩
      refine ⟨f.eD.symm d, ?_, ?_⟩
      · apply f.eV.injective
        rw [f.map_src, f.eD.apply_symm_apply, h1]
      · apply f.eV.injective
        rw [f.map_src, f.map_α, f.eD.apply_symm_apply, h2]
  constructor
  · intro h
    induction h with
    | refl => exact dmSameCompRefl M₂ _
    | tail _ hstep ih =>
      exact dmSameCompTrans M₂ ih (Relation.ReflTransGen.single ((hadj _ _).mp hstep))
  · intro h
    have hgen : ∀ a b : M₂.V, M₂.SameComp a b → M₁.SameComp (f.eV.symm a) (f.eV.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact dmSameCompRefl M₁ _
      | tail _ hstep ih =>
        refine dmSameCompTrans M₁ ih (Relation.ReflTransGen.single ?_)
        rw [hadj]
        simpa using hstep
    simpa using hgen (f.eV u) (f.eV v) h

lemma DartMapIso.numComponents {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    M₁.numComponents = M₂.numComponents := by
  unfold DartMap.numComponents
  refine Nat.card_congr ?_
  exact
    { toFun := Quot.lift (fun v => Quot.mk M₂.SameComp (f.eV v))
        (fun u v h => Quot.sound ((f.sameComp_iff u v).mp h))
      invFun := Quot.lift (fun w => Quot.mk M₁.SameComp (f.eV.symm w))
        (fun w1 w2 h => Quot.sound ((f.sameComp_iff _ _).mpr (by simpa using h)))
      left_inv := fun q => by induction q using Quot.ind with | _ v => simp
      right_inv := fun q => by induction q using Quot.ind with | _ w => simp }

lemma DartMapIso.defect {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    dmDefect M₁ = dmDefect M₂ := by
  unfold dmDefect
  rw [f.card_V, f.numEdges, f.numFaces, f.numComponents]

lemma DartMapIso.isPlanar_iff {M₁ M₂ : DartMap} (f : DartMapIso M₁ M₂) :
    M₁.IsPlanar ↔ M₂.IsPlanar := by
  rw [dmIsPlanarIffDefectZero, dmIsPlanarIffDefectZero, f.defect]

end BasicDartMap

section EdgeDeletion

/-- Predicate selecting darts outside the edge `{d₀, M.α d₀}`. -/
def keepAfterEdge (M : DartMap) (d₀ : M.D) (x : M.D) : Prop :=
  x ≠ d₀ ∧ x ≠ M.α d₀

instance instDecidablePredKeepAfterEdge (M : DartMap) (d₀ : M.D) :
    DecidablePred (keepAfterEdge M d₀) := fun x =>
  inferInstanceAs (Decidable (x ≠ d₀ ∧ x ≠ M.α d₀))

lemma keepAfterEdge_α (M : DartMap) (d₀ x : M.D) :
    keepAfterEdge M d₀ (M.α x) ↔ keepAfterEdge M d₀ x := by
  unfold keepAfterEdge
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (by rw [h]), fun h => h1 (by rw [h, M.α_invol])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h2 (by rw [← M.α_invol x, h]), fun h => h1 (M.α.injective h)⟩

/-- Delete the undirected edge `{d₀, M.α d₀}` from `M`, preserving the vertex set `M.V`. -/
def deleteEdge (M : DartMap) (d₀ : M.D) : DartMap where
  V := M.V
  finV := M.finV
  decV := M.decV
  D := { x : M.D // keepAfterEdge M d₀ x }
  finD := inferInstance
  decD := inferInstance
  src x := M.src x.1
  α :=
    { toFun := fun x => ⟨M.α x.1, (keepAfterEdge_α M d₀ x.1).mpr x.2⟩
      invFun := fun x => ⟨M.α x.1, (keepAfterEdge_α M d₀ x.1).mpr x.2⟩
      left_inv := fun x => Subtype.ext (M.α_invol x.1)
      right_inv := fun x => Subtype.ext (M.α_invol x.1) }
  σ := firstReturn M.σ (keepAfterEdge M d₀)
  α_invol x := Subtype.ext (M.α_invol x.1)
  α_ne_self x h := M.α_ne_self x.1 (congrArg Subtype.val h)
  src_σ x := dmSrcσPow M (returnTime M.σ (keepAfterEdge M d₀) x) x.1
  σ_trans x y hsrc :=
    (firstReturn_sameOrbit_iff M.σ (keepAfterEdge M d₀) x y).mpr (M.σ_trans x.1 y.1 hsrc)

lemma deleteEdge_card_D (M : DartMap) (d₀ : M.D) :
    Fintype.card (deleteEdge M d₀).D + 2 = Fintype.card M.D := by
  change Fintype.card { x : M.D // x ≠ d₀ ∧ x ≠ M.α d₀ } + 2 = Fintype.card M.D
  have h1 : Fintype.card { x : M.D // x ≠ d₀ ∧ x ≠ M.α d₀ } =
      (Finset.univ.filter (fun x : M.D => x ≠ d₀ ∧ x ≠ M.α d₀)).card :=
    Fintype.card_subtype _
  rw [h1]
  have hset : Finset.univ.filter (fun x : M.D => x ≠ d₀ ∧ x ≠ M.α d₀) =
      (Finset.univ.erase d₀).erase (M.α d₀) := by
    ext x
    simp [and_comm]
  rw [hset]
  have hmem1 : M.α d₀ ∈ (Finset.univ : Finset M.D).erase d₀ :=
    Finset.mem_erase.mpr ⟨M.α_ne_self d₀, Finset.mem_univ _⟩
  have hc1 := Finset.card_erase_add_one hmem1
  have hc2 := Finset.card_erase_add_one (Finset.mem_univ d₀)
  rw [Finset.card_univ] at hc2
  omega

lemma deleteEdge_numEdges (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numEdges + 1 = M.numEdges := by
  have h1 := dmTwoMulNumEdges (deleteEdge M d₀)
  have h2 := dmTwoMulNumEdges M
  have h3 := deleteEdge_card_D M d₀
  omega

private lemma deleteEdge_φ_eq_firstReturn (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).φ =
      firstReturn (Equiv.swap d₀ (M.α d₀) * M.φ) (keepAfterEdge M d₀) := by
  let ψ : Equiv.Perm M.D := Equiv.swap d₀ (M.α d₀) * M.φ
  let α₀ : Equiv.Perm M.D := Equiv.swap d₀ (M.α d₀) * M.α
  have hψ : ψ = α₀ * M.σ⁻¹ := by
    simp [ψ, α₀, DartMap.φ, mul_assoc]
  have hα₀_keep : ∀ y : M.D, keepAfterEdge M d₀ y → α₀ y = M.α y := by
    intro y hy
    have hαy : keepAfterEdge M d₀ (M.α y) := (keepAfterEdge_α M d₀ y).mpr hy
    change Equiv.swap d₀ (M.α d₀) (M.α y) = M.α y
    exact Equiv.swap_apply_of_ne_of_ne hαy.1 hαy.2
  have hα₀_not_keep : ∀ y : M.D, ¬ keepAfterEdge M d₀ y → α₀ y = y := by
    intro y hy
    unfold keepAfterEdge at hy
    push Not at hy
    by_cases h1 : y = d₀
    · rw [h1]
      change Equiv.swap d₀ (M.α d₀) (M.α d₀) = d₀
      exact Equiv.swap_apply_right _ _
    · have h2 : y = M.α d₀ := hy h1
      rw [h2]
      change Equiv.swap d₀ (M.α d₀) (M.α (M.α d₀)) = M.α d₀
      rw [M.α_invol]
      exact Equiv.swap_apply_left _ _
  ext x
  apply Subtype.ext
  have hφx : ((deleteEdge M d₀).φ x).1 =
      M.α ((M.σ⁻¹ ^ returnTime M.σ⁻¹ (keepAfterEdge M d₀) x) x.1) := by
    change M.α (((firstReturn M.σ (keepAfterEdge M d₀))⁻¹ x).1) = _
    rfl
  set k := returnTime M.σ⁻¹ (keepAfterEdge M d₀) x
  have hkpos : 0 < k := returnTime_pos M.σ⁻¹ (keepAfterEdge M d₀) x
  have hkmem : keepAfterEdge M d₀ ((M.σ⁻¹ ^ k) x.1) := returnTime_mem M.σ⁻¹ (keepAfterEdge M d₀) x
  have hpow_lt : ∀ j : ℕ, j < k → (ψ ^ j) x.1 = (M.σ⁻¹ ^ j) x.1 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hj), hψ,
        Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (M.σ⁻¹), ← pow_succ']
      exact hα₀_not_keep _ (returnTime_min M.σ⁻¹ (keepAfterEdge M d₀) x (Nat.succ_pos j) hj)
  have hpow_k : (ψ ^ k) x.1 = M.α ((M.σ⁻¹ ^ k) x.1) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
    rw [hk1, pow_succ', Equiv.Perm.mul_apply, hpow_lt (k - 1) (Nat.sub_lt hkpos Nat.zero_lt_one),
      hψ, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (M.σ⁻¹), ← pow_succ', ← hk1]
    exact hα₀_keep _ hkmem
  have hfr := firstReturn_eq_of_step (π := ψ) (P := keepAfterEdge M d₀) (x := x)
    hkpos (by rw [hpow_k]; exact (keepAfterEdge_α M d₀ _).mpr hkmem)
    (fun j hj0 hjlt => by
      rw [hpow_lt j hjlt]
      exact returnTime_min M.σ⁻¹ (keepAfterEdge M d₀) x hj0 hjlt)
  exact hφx.trans (hpow_k.symm.trans hfr.symm)

/-- Exact face-count formula for edge deletion (unconditional over all edge types). -/
lemma deleteEdge_numFaces_eq (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numFaces =
      numOrbits (Equiv.swap d₀ (M.α d₀) * M.φ) + M.numIsolated := by
  classical
  let ψ : Equiv.Perm M.D := Equiv.swap d₀ (M.α d₀) * M.φ
  let α₀ : Equiv.Perm M.D := Equiv.swap d₀ (M.α d₀) * M.α
  let P := keepAfterEdge M d₀
  have hψ : ψ = α₀ * M.σ⁻¹ := by
    simp [ψ, α₀, DartMap.φ, mul_assoc]
  have hψ_apply : ∀ y : M.D, ψ y = α₀ (M.σ⁻¹ y) := fun y => by
    rw [hψ]; rfl
  have hα₀_keep : ∀ y : M.D, P y → α₀ y = M.α y := by
    intro y hy
    have hαy : P (M.α y) := (keepAfterEdge_α M d₀ y).mpr hy
    change Equiv.swap d₀ (M.α d₀) (M.α y) = M.α y
    exact Equiv.swap_apply_of_ne_of_ne hαy.1 hαy.2
  have hα₀_not_keep : ∀ y : M.D, ¬ P y → α₀ y = y := by
    intro y hy
    unfold P keepAfterEdge at hy
    push Not at hy
    by_cases h1 : y = d₀
    · rw [h1]
      change Equiv.swap d₀ (M.α d₀) (M.α d₀) = d₀
      exact Equiv.swap_apply_right _ _
    · have h2 : y = M.α d₀ := hy h1
      rw [h2]
      change Equiv.swap d₀ (M.α d₀) (M.α (M.α d₀)) = M.α d₀
      rw [M.α_invol]
      exact Equiv.swap_apply_left _ _
  have hmissed := numOrbits_firstReturn_add_missed ψ P
  have hdartFaces : (deleteEdge M d₀).numDartFaces = numOrbits (firstReturn ψ P) := by
    change numOrbits (deleteEdge M d₀).φ = numOrbits (firstReturn ψ P)
    rw [deleteEdge_φ_eq_firstReturn M d₀]
    rfl
  let MissedType := { q : Quot (SameOrbit ψ) // ∀ a : M.D, Quot.mk (SameOrbit ψ) a = q → ¬ P a }
  let NewIsoType := { v : M.V // (∃ a : M.D, M.src a = v) ∧ ∀ a : M.D, M.src a = v → ¬ P a }
  have hpsi_on_missed : ∀ {a : M.D}, (∀ b : M.D, SameOrbit ψ a b → ¬ P b) →
      ∀ k : ℕ, (M.σ⁻¹ ^ k) a = (ψ ^ k) a ∧ ¬ P ((M.σ⁻¹ ^ k) a) := by
    intro a hmiss k
    induction k with
    | zero => exact ⟨rfl, hmiss a (sameOrbit_refl ψ a)⟩
    | succ k ih =>
      have hy_miss : ¬ P (ψ ((ψ ^ k) a)) := hmiss _ ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      have hpre : ¬ P (M.σ⁻¹ ((ψ ^ k) a)) := by
        intro hP
        apply hy_miss
        rw [hψ_apply, hα₀_keep _ hP]
        exact (keepAfterEdge_α M d₀ _).mpr hP
      have hstep : ψ ((ψ ^ k) a) = M.σ⁻¹ ((ψ ^ k) a) := by
        rw [hψ_apply, hα₀_not_keep _ hpre]
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ih.1, hstep]
      exact ⟨rfl, hpre⟩
  have hpsi_on_newiso : ∀ {v : M.V}, (∀ a : M.D, M.src a = v → ¬ P a) →
      ∀ {a : M.D}, M.src a = v → ∀ k : ℕ, (ψ ^ k) a = (M.σ⁻¹ ^ k) a ∧ M.src ((ψ ^ k) a) = v := by
    intro v hviso a ha k
    induction k with
    | zero => exact ⟨rfl, ha⟩
    | succ k ih =>
      have hsrc' : M.src (M.σ⁻¹ ((ψ ^ k) a)) = v := by
        rw [dmSrcσInv M, ih.2]
      have hnotP : ¬ P (M.σ⁻¹ ((ψ ^ k) a)) := hviso _ hsrc'
      have hstep : ψ ((ψ ^ k) a) = M.σ⁻¹ ((ψ ^ k) a) := by
        rw [hψ_apply, hα₀_not_keep _ hnotP]
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih.1, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact ⟨rfl, by rw [dmSrcσInvPow M, ha]⟩
  let g : NewIsoType → MissedType := fun ⟨v, hv⟩ =>
    ⟨Quot.mk (SameOrbit ψ) hv.1.choose, fun a ha => by
      have hsame : SameOrbit ψ hv.1.choose a :=
        sameOrbit_symm (quot_mk_eq_iff_sameOrbit.mp ha)
      rcases hsame with ⟨k, rfl⟩
      exact hv.2 _ (hpsi_on_newiso hv.2 hv.1.choose_spec k).2⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · rintro ⟨v1, hv1⟩ ⟨v2, hv2⟩ heq
      have hq : Quot.mk (SameOrbit ψ) hv1.1.choose = Quot.mk (SameOrbit ψ) hv2.1.choose :=
        congrArg Subtype.val heq
      rcases quot_mk_eq_iff_sameOrbit.mp hq with ⟨k, hk⟩
      have hsrc1 := (hpsi_on_newiso hv1.2 hv1.1.choose_spec k).2
      rw [hk, hv2.1.choose_spec] at hsrc1
      exact Subtype.ext hsrc1.symm
    · rintro ⟨q, hq⟩
      induction q using Quot.ind with
      | _ a =>
        have hmiss : ∀ b : M.D, SameOrbit ψ a b → ¬ P b := fun b hb =>
          hq b (Quot.sound (sameOrbit_symm hb))
        have hv : (∃ x : M.D, M.src x = M.src a) ∧ ∀ x : M.D, M.src x = M.src a → ¬ P x := by
          refine ⟨⟨a, rfl⟩, fun x hx => ?_⟩
          have hs : SameOrbit M.σ⁻¹ a x :=
            (sameOrbit_inv M.σ a x).mpr (M.σ_trans a x hx.symm)
          rcases hs with ⟨k, rfl⟩
          exact (hpsi_on_missed hmiss k).2
        refine ⟨⟨M.src a, hv⟩, Subtype.ext ?_⟩
        change Quot.mk (SameOrbit ψ) hv.1.choose = Quot.mk (SameOrbit ψ) a
        rw [quot_mk_eq_iff_sameOrbit]
        have hs : SameOrbit M.σ⁻¹ hv.1.choose a :=
          (sameOrbit_inv M.σ _ _).mpr (M.σ_trans _ _ hv.1.choose_spec)
        rcases hs with ⟨k, hk⟩
        exact ⟨k, (hpsi_on_newiso hv.2 hv.1.choose_spec k).1.trans hk⟩
  have hcard_eq : Nat.card MissedType = Nat.card NewIsoType :=
    (Nat.card_congr (Equiv.ofBijective g hg_bij)).symm
  have hiso_split : (deleteEdge M d₀).numIsolated = M.numIsolated + Nat.card NewIsoType := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold DartMap.numIsolated
    have hdisj : Disjoint
        (Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v))
        (Finset.univ.filter (fun v : M.V =>
          (∃ a : M.D, M.src a = v) ∧ ∀ a : M.D, M.src a = v → ¬ P a)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      rcases hv2.1 with ⟨a, ha⟩
      exact hv1 a ha
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    change Finset.univ.filter (fun v : M.V => ∀ x : { a : M.D // P a }, M.src x.1 ≠ v) = _
    ext v
    rw [Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hex : ∃ a : M.D, M.src a = v
      · right
        exact ⟨hex, fun a ha hPa => h ⟨a, hPa⟩ ha⟩
      · left
        push Not at hex
        exact hex
    · rintro (h1 | ⟨_, h2⟩)
      · exact fun x => h1 x.1
      · intro x hx
        exact h2 x.1 hx x.2
  unfold DartMap.numFaces
  change (deleteEdge M d₀).numDartFaces + (deleteEdge M d₀).numIsolated =
    numOrbits ψ + M.numIsolated
  have hmissed' : numOrbits (firstReturn ψ P) + Nat.card MissedType = numOrbits ψ := hmissed
  rw [hdartFaces, hiso_split, ← hcard_eq]
  omega

lemma deleteEdge_numFaces_cases (M : DartMap) (d₀ : M.D) :
    (M.SameFace d₀ (M.α d₀) → (deleteEdge M d₀).numFaces = M.numFaces + 1) ∧
    (¬ M.SameFace d₀ (M.α d₀) → (deleteEdge M d₀).numFaces + 1 = M.numFaces) := by
  have h := deleteEdge_numFaces_eq M d₀
  unfold DartMap.numFaces at h ⊢
  change (SameOrbit M.φ d₀ (M.α d₀) → _) ∧ (¬ SameOrbit M.φ d₀ (M.α d₀) → _)
  constructor
  · intro hsame
    have h1 := numOrbits_swap_mul_same M.φ (M.α_ne_self d₀).symm hsame
    change (deleteEdge M d₀).numDartFaces + (deleteEdge M d₀).numIsolated =
      numOrbits M.φ + M.numIsolated + 1
    omega
  · intro hdiff
    have h1 := numOrbits_swap_mul_diff M.φ hdiff
    change (deleteEdge M d₀).numDartFaces + (deleteEdge M d₀).numIsolated + 1 =
      numOrbits M.φ + M.numIsolated
    omega

lemma deleteEdge_sameComp_sub (M : DartMap) (d₀ : M.D) {u v : M.V}
    (h : (deleteEdge M d₀).SameComp u v) : M.SameComp u v := by
  induction h with
  | refl => exact dmSameCompRefl M _
  | tail _ hadj ih =>
    rcases hadj with ⟨d, rfl, rfl⟩
    exact dmSameCompTrans M ih (dmSameCompSrcα M d.1)

lemma deleteEdge_sameComp_char (M : DartMap) (d₀ : M.D) {u v : M.V}
    (h : M.SameComp u v) :
    let R₁ := (deleteEdge M d₀).SameComp
    R₁ u v ∨ (R₁ u (M.src d₀) ∧ R₁ v (M.src (M.α d₀))) ∨
      (R₁ u (M.src (M.α d₀)) ∧ R₁ v (M.src d₀)) := by
  intro R₁
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨d, rfl, rfl⟩
    by_cases hkeep : keepAfterEdge M d₀ d
    · have hstep : R₁ (M.src d) (M.src (M.α d)) :=
        Relation.ReflTransGen.single ⟨⟨d, hkeep⟩, rfl, rfl⟩
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (dmSameCompTrans (deleteEdge M d₀) h1 hstep)
      · exact Or.inr (Or.inl ⟨h1, dmSameCompTrans (deleteEdge M d₀) (dmSameCompSymm (deleteEdge M d₀) hstep) h2⟩)
      · exact Or.inr (Or.inr ⟨h1, dmSameCompTrans (deleteEdge M d₀) (dmSameCompSymm (deleteEdge M d₀) hstep) h2⟩)
    · unfold keepAfterEdge at hkeep
      push Not at hkeep
      by_cases hd : d = d₀
      · rw [hd] at ih ⊢
        rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h1
      · have hd2 : d = M.α d₀ := hkeep hd
        rw [hd2] at ih ⊢
        rw [M.α_invol]
        rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)

lemma deleteEdge_numComponents_and_face (M : DartMap) (d₀ : M.D) :
    ((deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀)) →
      (deleteEdge M d₀).numComponents = M.numComponents) ∧
    (¬ (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀)) →
      (deleteEdge M d₀).numComponents = M.numComponents + 1 ∧ M.SameFace d₀ (M.α d₀)) := by
  have hmerge := nat_card_quot_merge_two (dmSameCompEquiv (deleteEdge M d₀)) (dmSameCompEquiv M)
    (M.src d₀) (M.src (M.α d₀))
    (fun _ _ h => deleteEdge_sameComp_sub M d₀ h)
    (dmSameCompSrcα M d₀)
    (fun _ _ h => deleteEdge_sameComp_char M d₀ h)
  constructor
  · exact hmerge.1
  · intro hnot
    refine ⟨hmerge.2 hnot, ?_⟩
    let ψ : Equiv.Perm M.D := Equiv.swap d₀ (M.α d₀) * M.φ
    let α₀ : Equiv.Perm M.D := Equiv.swap d₀ (M.α d₀) * M.α
    have hψ_comp : ∀ x : M.D, (deleteEdge M d₀).SameComp (M.src x) (M.src (ψ x)) := by
      intro x
      have hψx : ψ x = α₀ (M.σ⁻¹ x) := by
        simp [ψ, α₀, DartMap.φ]
      rw [hψx, ← dmSrcσInv M x]
      set y := M.σ⁻¹ x
      by_cases hy : keepAfterEdge M d₀ y
      · have hαy : keepAfterEdge M d₀ (M.α y) := (keepAfterEdge_α M d₀ y).mpr hy
        have hα0 : α₀ y = M.α y := Equiv.swap_apply_of_ne_of_ne hαy.1 hαy.2
        rw [hα0]
        exact Relation.ReflTransGen.single ⟨⟨y, hy⟩, rfl, rfl⟩
      · unfold keepAfterEdge at hy
        push Not at hy
        by_cases h1 : y = d₀
        · rw [h1]
          have hα0 : α₀ d₀ = d₀ := Equiv.swap_apply_right _ _
          rw [hα0]
          exact Relation.ReflTransGen.refl
        · have h2 : y = M.α d₀ := hy h1
          rw [h2]
          have hα0 : α₀ (M.α d₀) = M.α d₀ := by
            change Equiv.swap d₀ (M.α d₀) (M.α (M.α d₀)) = M.α d₀
            rw [M.α_invol]
            exact Equiv.swap_apply_left _ _
          rw [hα0]
          exact Relation.ReflTransGen.refl
    have hnot_psi : ¬ SameOrbit ψ d₀ (M.α d₀) := by
      rintro ⟨k, hk⟩
      apply hnot
      rw [← hk]
      clear hk
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact dmSameCompTrans (deleteEdge M d₀) ih (hψ_comp _)
    have hsame_φ : SameOrbit (Equiv.swap d₀ (M.α d₀) * ψ) d₀ (M.α d₀) :=
      sameOrbit_swap_mul_diff ψ hnot_psi
    have hid : Equiv.swap d₀ (M.α d₀) * ψ = M.φ := by
      simp [ψ, ← mul_assoc]
    rwa [hid] at hsame_φ

lemma deleteEdge_defect_cases (M : DartMap) (d₀ : M.D) :
    dmDefect M = dmDefect (deleteEdge M d₀) ∨
      dmDefect M = dmDefect (deleteEdge M d₀) + 2 := by
  have hE := deleteEdge_numEdges M d₀
  have hF := deleteEdge_numFaces_cases M d₀
  have hC := deleteEdge_numComponents_and_face M d₀
  unfold dmDefect
  by_cases hcomp : (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))
  · have hCeq := hC.1 hcomp
    by_cases hface : M.SameFace d₀ (M.α d₀)
    · have hFeq := hF.1 hface
      right
      change 2 * (M.numComponents : ℤ) -
          ((Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)) =
        2 * ((deleteEdge M d₀).numComponents : ℤ) -
          ((Fintype.card M.V : ℤ) - ((deleteEdge M d₀).numEdges : ℤ) +
            ((deleteEdge M d₀).numFaces : ℤ)) + 2
      omega
    · have hFeq := hF.2 hface
      left
      change 2 * (M.numComponents : ℤ) -
          ((Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)) =
        2 * ((deleteEdge M d₀).numComponents : ℤ) -
          ((Fintype.card M.V : ℤ) - ((deleteEdge M d₀).numEdges : ℤ) +
            ((deleteEdge M d₀).numFaces : ℤ))
      omega
  · rcases hC.2 hcomp with ⟨hCeq, hface⟩
    have hFeq := hF.1 hface
    left
    change 2 * (M.numComponents : ℤ) -
        ((Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)) =
      2 * ((deleteEdge M d₀).numComponents : ℤ) -
        ((Fintype.card M.V : ℤ) - ((deleteEdge M d₀).numEdges : ℤ) +
          ((deleteEdge M d₀).numFaces : ℤ))
    omega

/-- Euler inequality and evenness of the genus defect for every combinatorial dart map. -/
theorem dartMap_defect_nonneg_and_even (M : DartMap) :
    0 ≤ dmDefect M ∧ Even (dmDefect M) := by
  have haux : ∀ n : ℕ, ∀ M : DartMap, Fintype.card M.D = n →
      0 ≤ dmDefect M ∧ Even (dmDefect M) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M hcard
      by_cases hD : Nonempty M.D
      · rcases hD with ⟨d₀⟩
        have hlt : Fintype.card (deleteEdge M d₀).D < n := by
          have := deleteEdge_card_D M d₀
          omega
        rcases ih _ hlt (deleteEdge M d₀) rfl with ⟨hnn, hev⟩
        rcases deleteEdge_defect_cases M d₀ with h0 | h2
        · rw [h0]; exact ⟨hnn, hev⟩
        · rw [h2]
          refine ⟨by omega, ?_⟩
          rcases hev with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
      · have hempty : IsEmpty M.D := not_nonempty_iff.mp hD
        have hE : M.numEdges = 0 := by
          unfold DartMap.numEdges
          rw [Fintype.card_eq_zero]
        have hDF : M.numDartFaces = 0 := by
          unfold DartMap.numDartFaces
          have : IsEmpty (Quot M.SameFace) := ⟨fun q => by
            induction q using Quot.ind with
            | _ d => exact hempty.false d⟩
          have : Fintype (Quot M.SameFace) := Fintype.ofIsEmpty
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
        have hIso : M.numIsolated = Fintype.card M.V := by
          unfold DartMap.numIsolated
          have hset : Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v) = Finset.univ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro d
            exact (hempty.false d).elim
          rw [hset, Finset.card_univ]
        have hC : M.numComponents = Fintype.card M.V := by
          unfold DartMap.numComponents
          rw [← Nat.card_eq_fintype_card]
          refine Nat.card_congr ?_
          refine
            { toFun := Quot.lift id (fun u v huv => by
                induction huv with
                | refl => rfl
                | tail _ hstep _ =>
                  rcases hstep with ⟨d, _, _⟩
                  exact (hempty.false d).elim)
              invFun := Quot.mk M.SameComp
              left_inv := fun q => by induction q using Quot.ind with | _ v => rfl
              right_inv := fun _ => rfl }
        have hdef : dmDefect M = 0 := by
          unfold dmDefect DartMap.numFaces
          omega
        rw [hdef]
        exact ⟨le_refl 0, ⟨0, rfl⟩⟩
  exact haux (Fintype.card M.D) M rfl

theorem dartMap_euler_le (M : DartMap) :
    (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) ≤
      2 * (M.numComponents : ℤ) := by
  have h := (dartMap_defect_nonneg_and_even M).1
  unfold dmDefect at h
  omega

lemma deleteEdge_isPlanar (M : DartMap) (d₀ : M.D) (hP : M.IsPlanar) :
    (deleteEdge M d₀).IsPlanar := by
  rw [dmIsPlanarIffDefectZero] at hP ⊢
  have hnn := (dartMap_defect_nonneg_and_even (deleteEdge M d₀)).1
  rcases deleteEdge_defect_cases M d₀ with h0 | h2 <;> omega

end EdgeDeletion

section MirrorAndIsolated

/-- Mirror image of a dart map: reverses cyclic orientation `σ ↦ σ⁻¹`. -/
def mirrorMap (M : DartMap) : DartMap where
  V := M.V
  finV := M.finV
  decV := M.decV
  D := M.D
  finD := M.finD
  decD := M.decD
  src := M.src
  α := M.α
  σ := M.σ⁻¹
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ := dmSrcσInv M
  σ_trans d₁ d₂ h := (sameOrbit_inv M.σ d₁ d₂).mpr (M.σ_trans d₁ d₂ h)

lemma mirrorMap_numFaces (M : DartMap) : (mirrorMap M).numFaces = M.numFaces := by
  unfold DartMap.numFaces
  congr 1
  change numOrbits (M.α * (M.σ⁻¹)⁻¹) = numOrbits M.φ
  have hconj : M.α * (M.σ⁻¹)⁻¹ = M.σ⁻¹ * M.φ⁻¹ * (M.σ⁻¹)⁻¹ := by
    simp [DartMap.φ, dmαInvEq M]
  rw [hconj, numOrbits_conj M.φ⁻¹ M.σ⁻¹, numOrbits_inv]

lemma mirrorMap_defect (M : DartMap) : dmDefect (mirrorMap M) = dmDefect M := by
  unfold dmDefect
  rw [mirrorMap_numFaces]
  rfl

lemma mirrorMap_isPlanar (M : DartMap) : (mirrorMap M).IsPlanar ↔ M.IsPlanar := by
  rw [dmIsPlanarIffDefectZero, dmIsPlanarIffDefectZero, mirrorMap_defect]

/-- Delete an isolated vertex `v₀` from `M`. -/
def deleteIsolated (M : DartMap) (v₀ : M.V) (hv₀ : ∀ d : M.D, M.src d ≠ v₀) : DartMap where
  V := { v : M.V // v ≠ v₀ }
  finV := inferInstance
  decV := inferInstance
  D := M.D
  finD := M.finD
  decD := M.decD
  src d := ⟨M.src d, hv₀ d⟩
  α := M.α
  σ := M.σ
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ d := Subtype.ext (M.src_σ d)
  σ_trans d₁ d₂ h := M.σ_trans d₁ d₂ (congrArg Subtype.val h)

lemma deleteIsolated_card_V (M : DartMap) (v₀ : M.V) (hv₀ : ∀ d : M.D, M.src d ≠ v₀) :
    Fintype.card (deleteIsolated M v₀ hv₀).V + 1 = Fintype.card M.V := by
  change Fintype.card { v : M.V // v ≠ v₀ } + 1 = Fintype.card M.V
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun v : M.V => v ≠ v₀) = Finset.univ.erase v₀ := by
    ext v; simp
  rw [hset]
  have h := Finset.card_erase_add_one (Finset.mem_univ v₀)
  simpa using h

lemma deleteIsolated_defect (M : DartMap) (v₀ : M.V) (hv₀ : ∀ d : M.D, M.src d ≠ v₀) :
    dmDefect (deleteIsolated M v₀ hv₀) = dmDefect M := by
  have hV := deleteIsolated_card_V M v₀ hv₀
  have hIso : (deleteIsolated M v₀ hv₀).numIsolated + 1 = M.numIsolated := by
    unfold DartMap.numIsolated
    have hv₀mem : v₀ ∈ Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
    rw [← Finset.card_erase_add_one hv₀mem]
    congr 1
    refine Finset.card_bij (fun (v : { w : M.V // w ≠ v₀ }) _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
      exact ⟨v.2, fun d hd => hv d (Subtype.ext hd)⟩
    · intro v1 _ v2 _ h
      exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd =>
        hw.2 d (congrArg Subtype.val hd)⟩, rfl⟩
  have hComp : (deleteIsolated M v₀ hv₀).numComponents + 1 = M.numComponents := by
    unfold DartMap.numComponents
    have hsame_iff : ∀ u v : { w : M.V // w ≠ v₀ },
        (deleteIsolated M v₀ hv₀).SameComp u v ↔ M.SameComp u.1 v.1 := by
      intro u v
      constructor
      · intro h
        induction h with
        | refl => exact dmSameCompRefl M _
        | tail _ hstep ih =>
          rcases hstep with ⟨d, rfl, rfl⟩
          exact dmSameCompTrans M ih (dmSameCompSrcα M d)
      · intro h
        have hgen : ∀ a b : M.V, M.SameComp a b →
            ∀ (ha : a ≠ v₀) (hb : b ≠ v₀),
              (deleteIsolated M v₀ hv₀).SameComp ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b hab
          induction hab with
          | refl =>
            intro ha hb
            exact Relation.ReflTransGen.refl
          | @tail x y _ hxy ih =>
            intro ha hy
            rcases hxy with ⟨d, rfl, rfl⟩
            have hx : M.src d ≠ v₀ := hv₀ d
            exact Relation.ReflTransGen.trans (ih ha hx)
              (Relation.ReflTransGen.single ⟨d, rfl, rfl⟩)
        exact hgen u.1 v.1 h u.2 v.2
    have hv₀_alone : ∀ w : M.V, M.SameComp v₀ w → w = v₀ := by
      intro w hw
      induction hw with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        rcases hstep with ⟨d, hd, _⟩
        exact (hv₀ d hd).elim
    have hsum : Nat.card (Quot (deleteIsolated M v₀ hv₀).SameComp ⊕ Unit) =
        Nat.card (Quot (deleteIsolated M v₀ hv₀).SameComp) + 1 := by
      classical
      have : Finite (Quot (deleteIsolated M v₀ hv₀).SameComp) :=
        Finite.of_surjective _ Quot.mk_surjective
      have := Fintype.ofFinite (Quot (deleteIsolated M v₀ hv₀).SameComp)
      simp [Nat.card_eq_fintype_card, Fintype.card_sum]
    rw [← hsum]
    refine Nat.card_congr ?_
    refine
      { toFun := fun s => match s with
          | Sum.inl q => Quot.lift (fun v => Quot.mk M.SameComp v.1)
              (fun u v h => Quot.sound ((hsame_iff u v).mp h)) q
          | Sum.inr () => Quot.mk M.SameComp v₀
        invFun := Quot.lift (fun w =>
            if h : w = v₀ then Sum.inr () else Sum.inl (Quot.mk _ ⟨w, h⟩)) ?_
        left_inv := fun s => by
          cases s with
          | inl q =>
            induction q using Quot.ind with
            | _ v =>
              rcases v with ⟨w, hw⟩
              simp only [hw, ↓reduceDIte]
          | inr u =>
            cases u
            simp
        right_inv := fun q => by
          induction q using Quot.ind with
          | _ w =>
            by_cases h : w = v₀
            · rw [h]; simp
            · simp [h] }
    · intro x y hxy
      by_cases hx : x = v₀
      · have hy : y = v₀ := hv₀_alone y (hx ▸ hxy)
        simp [hx, hy]
      · have hy : y ≠ v₀ := fun hy0 => hx (hv₀_alone x (dmSameCompSymm M (hy0 ▸ hxy)))
        simp only [hx, hy, ↓reduceDIte]
        congr 1
        exact Quot.sound ((hsame_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)
  unfold dmDefect DartMap.numFaces
  have hE : (deleteIsolated M v₀ hv₀).numEdges = M.numEdges := rfl
  have hDF : (deleteIsolated M v₀ hv₀).numDartFaces = M.numDartFaces := rfl
  omega

lemma deleteIsolated_isPlanar (M : DartMap) (v₀ : M.V) (hv₀ : ∀ d : M.D, M.src d ≠ v₀)
    (hP : M.IsPlanar) : (deleteIsolated M v₀ hv₀).IsPlanar := by
  rw [dmIsPlanarIffDefectZero] at hP ⊢
  rw [deleteIsolated_defect, hP]

end MirrorAndIsolated

section ComponentRestriction

/-- Restrict a dart map `M` to a single connected component `K : Quot M.SameComp`. -/
noncomputable def restrictComp (M : DartMap) (K : Quot M.SameComp) : DartMap where
  V := { v : M.V // Quot.mk M.SameComp v = K }
  finV := by classical exact inferInstance
  decV := inferInstance
  D := { d : M.D // Quot.mk M.SameComp (M.src d) = K }
  finD := by classical exact inferInstance
  decD := inferInstance
  src d := ⟨M.src d.1, d.2⟩
  α :=
    { toFun := fun d => ⟨M.α d.1, (Quot.sound (dmSameCompSymm M (dmSameCompSrcα M d.1))).trans d.2⟩
      invFun := fun d => ⟨M.α d.1, (Quot.sound (dmSameCompSymm M (dmSameCompSrcα M d.1))).trans d.2⟩
      left_inv := fun d => Subtype.ext (M.α_invol d.1)
      right_inv := fun d => Subtype.ext (M.α_invol d.1) }
  σ :=
    { toFun := fun d => ⟨M.σ d.1, by rw [M.src_σ]; exact d.2⟩
      invFun := fun d => ⟨M.σ⁻¹ d.1, by rw [dmSrcσInv M]; exact d.2⟩
      left_inv := fun d => Subtype.ext (by simp)
      right_inv := fun d => Subtype.ext (by simp) }
  α_invol d := Subtype.ext (M.α_invol d.1)
  α_ne_self d h := M.α_ne_self d.1 (congrArg Subtype.val h)
  src_σ d := Subtype.ext (M.src_σ d.1)
  σ_trans d₁ d₂ h := by
    rcases M.σ_trans d₁.1 d₂.1 (congrArg Subtype.val h) with ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    have hpow : ∀ n : ℕ, ∀ x : { d : M.D // Quot.mk M.SameComp (M.src d) = K },
        ((({ toFun := fun d => ⟨M.σ d.1, by rw [M.src_σ]; exact d.2⟩
             invFun := fun d => ⟨M.σ⁻¹ d.1, by rw [dmSrcσInv M]; exact d.2⟩
             left_inv := fun d => Subtype.ext (by simp)
             right_inv := fun d => Subtype.ext (by simp) } :
            Equiv.Perm { d : M.D // Quot.mk M.SameComp (M.src d) = K }) ^ n) x).1 =
          (M.σ ^ n) x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        exact congrArg M.σ (ih x)
    exact (hpow k d₁).trans hk

lemma restrictComp_numComponents (M : DartMap) (K : Quot M.SameComp) :
    (restrictComp M K).numComponents = 1 := by
  unfold DartMap.numComponents
  rcases Quot.exists_rep K with ⟨v₀, rfl⟩
  have hall : ∀ u v : (restrictComp M (Quot.mk M.SameComp v₀)).V,
      (restrictComp M (Quot.mk M.SameComp v₀)).SameComp u v := by
    intro u v
    have huv : M.SameComp u.1 v.1 := (dmQuotSameCompIff M).mp (u.2.trans v.2.symm)
    have hgen : ∀ a b : M.V, M.SameComp a b →
        ∀ (ha : Quot.mk M.SameComp a = Quot.mk M.SameComp v₀)
          (hb : Quot.mk M.SameComp b = Quot.mk M.SameComp v₀),
          (restrictComp M (Quot.mk M.SameComp v₀)).SameComp ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact Relation.ReflTransGen.refl
      | @tail x y hax hxy ih =>
        intro ha hy
        have hx : Quot.mk M.SameComp x = Quot.mk M.SameComp v₀ :=
          (Quot.sound (dmSameCompSymm M hax)).trans ha
        rcases hxy with ⟨d, rfl, rfl⟩
        exact Relation.ReflTransGen.trans (ih ha hx)
          (Relation.ReflTransGen.single ⟨⟨d, hx⟩, rfl, rfl⟩)
    exact hgen u.1 v.1 huv u.2 v.2
  have h1 : Nonempty (Quot (restrictComp M (Quot.mk M.SameComp v₀)).SameComp) :=
    ⟨Quot.mk _ ⟨v₀, rfl⟩⟩
  have hsub : Subsingleton (Quot (restrictComp M (Quot.mk M.SameComp v₀)).SameComp) := by
    refine ⟨fun q1 q2 => ?_⟩
    induction q1 using Quot.ind with
    | _ u =>
      induction q2 using Quot.ind with
      | _ v => exact Quot.sound (hall u v)
  have : Unique (Quot (restrictComp M (Quot.mk M.SameComp v₀)).SameComp) :=
    ⟨⟨Quot.mk _ ⟨v₀, rfl⟩⟩, fun q => Subsingleton.elim q _⟩
  exact Nat.card_unique

lemma sum_restrictComp_defect (M : DartMap) [Fintype (Quot M.SameComp)] :
    ∑ K : Quot M.SameComp, dmDefect (restrictComp M K) = dmDefect M := by
  classical
  have hV : ∑ K : Quot M.SameComp, Fintype.card (restrictComp M K).V = Fintype.card M.V := by
    have heq : (Σ K : Quot M.SameComp, (restrictComp M K).V) ≃ M.V :=
      { toFun := fun p => p.2.1
        invFun := fun v => ⟨Quot.mk M.SameComp v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨K, ⟨v, hv⟩⟩ => by subst hv; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr heq
  have hD : ∑ K : Quot M.SameComp, Fintype.card (restrictComp M K).D = Fintype.card M.D := by
    have heq : (Σ K : Quot M.SameComp, (restrictComp M K).D) ≃ M.D :=
      { toFun := fun p => p.2.1
        invFun := fun d => ⟨Quot.mk M.SameComp (M.src d), ⟨d, rfl⟩⟩
        left_inv := fun ⟨K, ⟨d, hd⟩⟩ => by subst hd; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr heq
  have hE : ∑ K : Quot M.SameComp, (restrictComp M K).numEdges = M.numEdges := by
    have h2 : 2 * ∑ K : Quot M.SameComp, (restrictComp M K).numEdges = 2 * M.numEdges := by
      rw [Finset.mul_sum, dmTwoMulNumEdges M, ← hD]
      refine Finset.sum_congr rfl (fun K _ => dmTwoMulNumEdges (restrictComp M K))
    omega
  have hIso : ∑ K : Quot M.SameComp, (restrictComp M K).numIsolated = M.numIsolated := by
    unfold DartMap.numIsolated
    have hcard : ∀ K : Quot M.SameComp,
        (Finset.univ.filter (fun v : (restrictComp M K).V =>
          ∀ d : (restrictComp M K).D, (restrictComp M K).src d ≠ v)).card =
        (Finset.univ.filter (fun v : M.V =>
          Quot.mk M.SameComp v = K ∧ ∀ d : M.D, M.src d ≠ v)).card := by
      intro K
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨v.2, fun d hd => hv ⟨d, by rw [hd]; exact v.2⟩ (Subtype.ext hd)⟩
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd =>
          hw.2 d.1 (congrArg Subtype.val hd)⟩, rfl⟩
    rw [Finset.sum_congr rfl (fun K _ => hcard K), ← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro K1 _ K2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.1.symm.trans hv2.1)
  have hDF : ∑ K : Quot M.SameComp, (restrictComp M K).numDartFaces = M.numDartFaces := by
    have hpow_φ : ∀ (K : Quot M.SameComp) (n : ℕ) (x : (restrictComp M K).D),
        (((restrictComp M K).φ ^ n) x).1 = (M.φ ^ n) x.1 := by
      intro K n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        change M.α (M.σ⁻¹ (((restrictComp M K).φ ^ n) x).1) = M.α (M.σ⁻¹ ((M.φ ^ n) x.1))
        rw [ih x]
    have hsame_φ : ∀ (K : Quot M.SameComp) (x y : (restrictComp M K).D),
        (restrictComp M K).SameFace x y ↔ M.SameFace x.1 y.1 := by
      intro K x y
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (hpow_φ K n x).symm.trans (congrArg Subtype.val hn)⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, Subtype.ext ((hpow_φ K n x).trans hn)⟩
    have hfin : ∀ K : Quot M.SameComp, Fintype (Quot (restrictComp M K).SameFace) := fun K => by
      have : Finite (Quot (restrictComp M K).SameFace) := Finite.of_surjective _ Quot.mk_surjective
      exact Fintype.ofFinite _
    have hfinM : Finite (Quot M.SameFace) := Finite.of_surjective _ Quot.mk_surjective
    have := Fintype.ofFinite (Quot M.SameFace)
    have hsum : ∑ K : Quot M.SameComp, (restrictComp M K).numDartFaces =
        Nat.card (Σ K : Quot M.SameComp, Quot (restrictComp M K).SameFace) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl (fun K _ => ?_)
      unfold DartMap.numDartFaces
      rw [Nat.card_eq_fintype_card]
    rw [hsum]
    unfold DartMap.numDartFaces
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨K, q⟩ => Quot.lift (fun x => Quot.mk M.SameFace x.1)
          (fun x y h => Quot.sound ((hsame_φ K x y).mp h)) q
        invFun := Quot.lift (fun d => ⟨Quot.mk M.SameComp (M.src d),
            Quot.mk (restrictComp M (Quot.mk M.SameComp (M.src d))).SameFace ⟨d, rfl⟩⟩) ?_
        left_inv := fun ⟨K, q⟩ => by
          induction q using Quot.ind with
          | _ x =>
            rcases x with ⟨d, rfl⟩
            rfl
        right_inv := fun q => by
          induction q using Quot.ind with
          | _ d => rfl }
    · intro d₁ d₂ h12
      have hK : Quot.mk M.SameComp (M.src d₁) = Quot.mk M.SameComp (M.src d₂) :=
        Quot.sound (dmSameCompSrcOfSameFace M h12)
      have haux : ∀ (K₁ K₂ : Quot M.SameComp) (hKeq : K₁ = K₂)
          (x₁ : (restrictComp M K₁).D) (x₂ : (restrictComp M K₂).D),
          M.SameFace x₁.1 x₂.1 →
          (⟨K₁, Quot.mk (restrictComp M K₁).SameFace x₁⟩ :
            Σ K : Quot M.SameComp, Quot (restrictComp M K).SameFace) =
          ⟨K₂, Quot.mk (restrictComp M K₂).SameFace x₂⟩ := by
        intro K₁ K₂ hKeq
        subst hKeq
        intro x₁ x₂ hsf
        congr 1
        exact Quot.sound ((hsame_φ K₁ x₁ x₂).mpr hsf)
      exact haux _ _ hK ⟨d₁, rfl⟩ ⟨d₂, rfl⟩ h12
  have hC : ∑ K : Quot M.SameComp, (restrictComp M K).numComponents = M.numComponents := by
    rw [Finset.sum_congr rfl (fun K _ => restrictComp_numComponents M K)]
    simp [DartMap.numComponents, Nat.card_eq_fintype_card]
  unfold dmDefect DartMap.numFaces
  have hsum_cast :
      ∑ K : Quot M.SameComp,
        (2 * ((restrictComp M K).numComponents : ℤ) -
          ((Fintype.card (restrictComp M K).V : ℤ) - ((restrictComp M K).numEdges : ℤ) +
            ((restrictComp M K).numDartFaces + (restrictComp M K).numIsolated : ℕ))) =
      2 * (∑ K : Quot M.SameComp, (restrictComp M K).numComponents : ℕ) -
        ((∑ K : Quot M.SameComp, Fintype.card (restrictComp M K).V : ℕ) -
          (∑ K : Quot M.SameComp, (restrictComp M K).numEdges : ℕ) +
          ((∑ K : Quot M.SameComp, (restrictComp M K).numDartFaces : ℕ) +
            (∑ K : Quot M.SameComp, (restrictComp M K).numIsolated : ℕ))) := by
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa [hV, hE, hDF, hIso, hC] using hsum_cast

lemma restrictComp_isPlanar (M : DartMap) (K : Quot M.SameComp) (hP : M.IsPlanar) :
    (restrictComp M K).IsPlanar := by
  classical
  have : Finite (Quot M.SameComp) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot M.SameComp)
  rw [dmIsPlanarIffDefectZero] at hP ⊢
  have hsum := sum_restrictComp_defect M
  rw [hP] at hsum
  have hnn : ∀ K' ∈ (Finset.univ : Finset (Quot M.SameComp)), 0 ≤ dmDefect (restrictComp M K') :=
    fun K' _ => (dartMap_defect_nonneg_and_even (restrictComp M K')).1
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum K (Finset.mem_univ K)

end ComponentRestriction

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
