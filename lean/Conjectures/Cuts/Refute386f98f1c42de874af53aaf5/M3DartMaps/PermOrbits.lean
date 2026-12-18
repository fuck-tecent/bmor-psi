import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# Permutation Orbits, Transposition Splitting, and First-Return Maps

Combinatorial permutation toolkit for `M3DartMaps`:
- Equivalence relation `SameOrbit` and orbit count `numOrbits`
- Conjugacy, inverse, and disjoint-sum invariance
- Transposition splitting/merging (`Equiv.swap a b * π` and `π * Equiv.swap a b`)
- First-return permutation `firstReturn` and orbit count defect
- Two-class quotient merge cardinality lemma
- Fixed-point lower bound `2 * numOrbits π ≤ card α + fixCard π`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

section PermOrbits

/-- Two elements lie in the same orbit of a permutation `π`. -/
def SameOrbit {α : Type*} (π : Equiv.Perm α) (x y : α) : Prop :=
  ∃ k : ℕ, (π ^ k) x = y

/-- Number of orbits of a permutation `π`. -/
noncomputable def numOrbits {α : Type*} (π : Equiv.Perm α) : ℕ :=
  Nat.card (Quot (SameOrbit π))

lemma sameOrbit_refl {α : Type*} (π : Equiv.Perm α) (x : α) :
    SameOrbit π x x :=
  ⟨0, rfl⟩

lemma sameOrbit_trans {α : Type*} {π : Equiv.Perm α} {x y z : α}
    (h1 : SameOrbit π x y) (h2 : SameOrbit π y z) : SameOrbit π x z := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k2 + k1, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply]

lemma perm_orderOf_pos {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    0 < orderOf π :=
  orderOf_pos_iff.mpr (isOfFinOrder_of_finite π)

lemma sameOrbit_symm {α : Type*} [Fintype α] {π : Equiv.Perm α} {x y : α}
    (h : SameOrbit π x y) : SameOrbit π y x := by
  rcases h with ⟨k, rfl⟩
  let m := orderOf π
  have hm : 0 < m := perm_orderOf_pos π
  refine ⟨m - k % m, ?_⟩
  have hmod : (m - k % m) + k = (k / m + 1) * m := by
    have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
    have hle : k % m ≤ m := le_of_lt (Nat.mod_lt k hm)
    calc (m - k % m) + k
        = (m - k % m) + (m * (k / m) + k % m) := by rw [hdiv]
      _ = ((m - k % m) + k % m) + m * (k / m) := by ring
      _ = m + m * (k / m) := by rw [Nat.sub_add_cancel hle]
      _ = (k / m + 1) * m := by ring
  rw [← Equiv.Perm.mul_apply, ← pow_add, hmod, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rfl

lemma sameOrbit_equivalence {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    Equivalence (SameOrbit π) where
  refl := sameOrbit_refl π
  symm h := sameOrbit_symm h
  trans h1 h2 := sameOrbit_trans h1 h2

lemma quot_mk_eq_iff_sameOrbit {α : Type*} [Fintype α] {π : Equiv.Perm α} {x y : α} :
    Quot.mk (SameOrbit π) x = Quot.mk (SameOrbit π) y ↔ SameOrbit π x y := by
  constructor
  · intro h
    exact (sameOrbit_equivalence π).eqvGen_iff.mp (Quot.eq.mp h)
  · exact Quot.sound

lemma sameOrbit_apply_left {α : Type*} [Fintype α] (π : Equiv.Perm α) (x y : α) :
    SameOrbit π (π x) y ↔ SameOrbit π x y := by
  constructor
  · intro h
    exact sameOrbit_trans ⟨1, by simp⟩ h
  · intro h
    exact sameOrbit_trans (sameOrbit_symm ⟨1, by simp⟩) h

lemma sameOrbit_apply_right {α : Type*} [Fintype α] (π : Equiv.Perm α) (x y : α) :
    SameOrbit π x (π y) ↔ SameOrbit π x y := by
  constructor
  · intro h
    exact sameOrbit_trans h (sameOrbit_symm ⟨1, by simp⟩)
  · intro h
    exact sameOrbit_trans h ⟨1, by simp⟩

lemma sameOrbit_inv_apply_left {α : Type*} [Fintype α] (π : Equiv.Perm α) (x y : α) :
    SameOrbit π (π⁻¹ x) y ↔ SameOrbit π x y := by
  have h := sameOrbit_apply_left π (π⁻¹ x) y
  simpa using h.symm

lemma sameOrbit_inv_apply_right {α : Type*} [Fintype α] (π : Equiv.Perm α) (x y : α) :
    SameOrbit π x (π⁻¹ y) ↔ SameOrbit π x y := by
  have h := sameOrbit_apply_right π x (π⁻¹ y)
  simpa using h.symm

lemma sameOrbit_inv {α : Type*} [Fintype α] (π : Equiv.Perm α) (x y : α) :
    SameOrbit π⁻¹ x y ↔ SameOrbit π x y := by
  constructor
  · rintro ⟨k, hk⟩
    have h2 : (π ^ k) y = x := by
      rw [← hk, ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel]
      rfl
    exact sameOrbit_symm ⟨k, h2⟩
  · intro h
    rcases sameOrbit_symm h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← hk, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel]
    rfl

lemma numOrbits_inv {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    numOrbits π⁻¹ = numOrbits π := by
  unfold numOrbits
  refine Nat.card_congr ?_
  exact
    { toFun := Quot.lift (Quot.mk (SameOrbit π)) (fun _ _ h => Quot.sound ((sameOrbit_inv π _ _).mp h))
      invFun := Quot.lift (Quot.mk (SameOrbit π⁻¹)) (fun _ _ h => Quot.sound ((sameOrbit_inv π _ _).mpr h))
      left_inv := fun q => by induction q using Quot.ind with | _ x => rfl
      right_inv := fun q => by induction q using Quot.ind with | _ x => rfl }

lemma numOrbits_congr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) (e : α ≃ β)
    (he : ∀ x, e (π₁ x) = π₂ (e x)) :
    numOrbits π₁ = numOrbits π₂ := by
  have hpow : ∀ (k : ℕ) (x : α), e ((π₁ ^ k) x) = (π₂ ^ k) (e x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, he, ih, pow_succ', Equiv.Perm.mul_apply]
  have he_symm : ∀ y, e.symm (π₂ y) = π₁ (e.symm y) := by
    intro y
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hpow_symm : ∀ (k : ℕ) (y : β), e.symm ((π₂ ^ k) y) = (π₁ ^ k) (e.symm y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, he_symm, ih, pow_succ', Equiv.Perm.mul_apply]
  unfold numOrbits
  refine Nat.card_congr ?_
  refine
    { toFun := Quot.lift (fun x => Quot.mk (SameOrbit π₂) (e x)) ?_
      invFun := Quot.lift (fun y => Quot.mk (SameOrbit π₁) (e.symm y)) ?_
      left_inv := fun q => by induction q using Quot.ind with | _ x => simp
      right_inv := fun q => by induction q using Quot.ind with | _ y => simp }
  · intro x y ⟨k, hk⟩
    exact Quot.sound ⟨k, by rw [← hpow, hk]⟩
  · intro x y ⟨k, hk⟩
    exact Quot.sound ⟨k, by rw [← hpow_symm, hk]⟩

lemma numOrbits_conj {α : Type*} [Fintype α] (π τ : Equiv.Perm α) :
    numOrbits (τ * π * τ⁻¹) = numOrbits π := by
  symm
  refine numOrbits_congr π (τ * π * τ⁻¹) τ ?_
  intro x
  simp

lemma numOrbits_one {α : Type*} [Fintype α] :
    numOrbits (1 : Equiv.Perm α) = Fintype.card α := by
  unfold numOrbits
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := Quot.lift id (fun x y ⟨k, hk⟩ => by simpa using hk)
      invFun := Quot.mk (SameOrbit (1 : Equiv.Perm α))
      left_inv := fun q => by induction q using Quot.ind with | _ x => rfl
      right_inv := fun _ => rfl }

lemma numOrbits_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) :
    numOrbits (Equiv.Perm.sumCongr π₁ π₂) = numOrbits π₁ + numOrbits π₂ := by
  have hpow_inl : ∀ (k : ℕ) (x : α),
      ((Equiv.Perm.sumCongr π₁ π₂) ^ k) (Sum.inl x) = Sum.inl ((π₁ ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        pow_succ', Equiv.Perm.mul_apply]
  have hpow_inr : ∀ (k : ℕ) (y : β),
      ((Equiv.Perm.sumCongr π₁ π₂) ^ k) (Sum.inr y) = Sum.inr ((π₂ ^ k) y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inr,
        pow_succ', Equiv.Perm.mul_apply]
  unfold numOrbits
  have hsum : Nat.card (Quot (SameOrbit π₁) ⊕ Quot (SameOrbit π₂)) =
      Nat.card (Quot (SameOrbit π₁)) + Nat.card (Quot (SameOrbit π₂)) := by
    classical
    have : Finite (Quot (SameOrbit π₁)) := Finite.of_surjective _ Quot.mk_surjective
    have : Finite (Quot (SameOrbit π₂)) := Finite.of_surjective _ Quot.mk_surjective
    have := Fintype.ofFinite (Quot (SameOrbit π₁))
    have := Fintype.ofFinite (Quot (SameOrbit π₂))
    simp [Nat.card_eq_fintype_card, Fintype.card_sum]
  rw [← hsum]
  refine Nat.card_congr ?_
  refine
    { toFun := Quot.lift
        (fun s => match s with
          | Sum.inl x => Sum.inl (Quot.mk (SameOrbit π₁) x)
          | Sum.inr y => Sum.inr (Quot.mk (SameOrbit π₂) y)) ?_
      invFun := fun s => match s with
        | Sum.inl q => Quot.lift (fun x => Quot.mk _ (Sum.inl x))
            (fun x y ⟨k, hk⟩ => Quot.sound ⟨k, by rw [hpow_inl, hk]⟩) q
        | Sum.inr q => Quot.lift (fun y => Quot.mk _ (Sum.inr y))
            (fun x y ⟨k, hk⟩ => Quot.sound ⟨k, by rw [hpow_inr, hk]⟩) q
      left_inv := fun q => by
        induction q using Quot.ind with
        | _ s => cases s <;> rfl
      right_inv := fun s => by
        cases s with
        | inl q => induction q using Quot.ind with | _ x => rfl
        | inr q => induction q using Quot.ind with | _ y => rfl }
  · intro s₁ s₂ ⟨k, hk⟩
    cases s₁ with
    | inl x =>
      rw [hpow_inl] at hk
      cases s₂ with
      | inl x' =>
        simp only [Sum.inl.injEq] at hk ⊢
        exact Quot.sound ⟨k, hk⟩
      | inr _ => cases hk
    | inr y =>
      rw [hpow_inr] at hk
      cases s₂ with
      | inl _ => cases hk
      | inr y' =>
        simp only [Sum.inr.injEq] at hk ⊢
        exact Quot.sound ⟨k, hk⟩

/-- Two-class merge cardinality lemma for equivalence relations on a finite type. -/
lemma nat_card_quot_merge_two {α : Type*} [Fintype α]
    {R₁ R₂ : α → α → Prop}
    (hEq₁ : Equivalence R₁) (hEq₂ : Equivalence R₂)
    (u v : α)
    (hsub : ∀ x y, R₁ x y → R₂ x y)
    (huv₂ : R₂ u v)
    (hchar : ∀ x y, R₂ x y → R₁ x y ∨ (R₁ x u ∧ R₁ y v) ∨ (R₁ x v ∧ R₁ y u)) :
    (R₁ u v → Nat.card (Quot R₁) = Nat.card (Quot R₂)) ∧
    (¬ R₁ u v → Nat.card (Quot R₁) = Nat.card (Quot R₂) + 1) := by
  classical
  have : Finite (Quot R₁) := Finite.of_surjective _ Quot.mk_surjective
  have : Finite (Quot R₂) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot R₁)
  have := Fintype.ofFinite (Quot R₂)
  have hmk₁ : ∀ x y, Quot.mk R₁ x = Quot.mk R₁ y ↔ R₁ x y :=
    fun x y => ⟨fun h => hEq₁.eqvGen_iff.mp (Quot.eq.mp h), Quot.sound⟩
  have hmk₂ : ∀ x y, Quot.mk R₂ x = Quot.mk R₂ y ↔ R₂ x y :=
    fun x y => ⟨fun h => hEq₂.eqvGen_iff.mp (Quot.eq.mp h), Quot.sound⟩
  let f : Quot R₁ → Quot R₂ := Quot.lift (Quot.mk R₂) (fun x y h => Quot.sound (hsub x y h))
  have hf_surj : Function.Surjective f := fun q => by
    induction q using Quot.ind with
    | _ x => exact ⟨Quot.mk R₁ x, rfl⟩
  constructor
  · intro huv₁
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, hf_surj⟩)
    intro q1 q2 hq
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y =>
        have hr2 : R₂ x y := (hmk₂ x y).mp hq
        rw [hmk₁]
        rcases hchar x y hr2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exact hEq₁.trans (hEq₁.trans h1 huv₁) (hEq₁.symm h2)
        · exact hEq₁.trans (hEq₁.trans h1 (hEq₁.symm huv₁)) (hEq₁.symm h2)
  · intro hnuv₁
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qU : Quot R₂ := Quot.mk R₂ u
    have hcard : Fintype.card (Quot R₁) =
        ∑ q : Quot R₂, (Finset.univ.filter (fun p : Quot R₁ => f p = q)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1
        ext p
        simp
      · intro a _ b _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hab (hp1.symm.trans hp2)
    rw [hcard]
    have hfiber_qU : (Finset.univ.filter (fun p : Quot R₁ => f p = qU)).card = 2 := by
      have hset : Finset.univ.filter (fun p : Quot R₁ => f p = qU) =
          {Quot.mk R₁ u, Quot.mk R₁ v} := by
        ext p
        induction p using Quot.ind with
        | _ x =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hmk₁]
          change Quot.mk R₂ x = Quot.mk R₂ u ↔ R₁ x u ∨ R₁ x v
          rw [hmk₂]
          constructor
          · intro hx
            rcases hchar x u hx with h | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h
            · exact Or.inl h1
            · exact Or.inr h1
          · rintro (h | h)
            · exact hsub x u h
            · exact hEq₂.trans (hsub x v h) (hEq₂.symm huv₂)
      rw [hset, Finset.card_pair]
      intro heq
      exact hnuv₁ ((hmk₁ u v).mp heq)
    have hfiber_ne : ∀ q : Quot R₂, q ≠ qU →
        (Finset.univ.filter (fun p : Quot R₁ => f p = q)).card = 1 := by
      intro q hq
      rcases hf_surj q with ⟨p0, rfl⟩
      induction p0 using Quot.ind with
      | _ x0 =>
        have hset : Finset.univ.filter (fun p : Quot R₁ => f p = f (Quot.mk R₁ x0)) =
            {Quot.mk R₁ x0} := by
          ext p
          induction p using Quot.ind with
          | _ x =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmk₁]
            change Quot.mk R₂ x = Quot.mk R₂ x0 ↔ R₁ x x0
            rw [hmk₂]
            constructor
            · intro hx
              rcases hchar x x0 hx with h | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h
              · exfalso
                apply hq
                exact (hmk₂ x0 u).mpr (hEq₂.trans (hsub x0 v h2) (hEq₂.symm huv₂))
              · exfalso
                apply hq
                exact (hmk₂ x0 u).mpr (hsub x0 u h2)
            · exact hsub x x0
        rw [hset, Finset.card_singleton]
    have hsum : ∑ q : Quot R₂, (Finset.univ.filter (fun p : Quot R₁ => f p = q)).card =
        (Finset.univ.filter (fun p : Quot R₁ => f p = qU)).card +
        ∑ q ∈ Finset.univ.erase qU, (Finset.univ.filter (fun p : Quot R₁ => f p = q)).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ qU)).symm
    rw [hsum, hfiber_qU]
    have hsum1 : ∑ q ∈ Finset.univ.erase qU,
        (Finset.univ.filter (fun p : Quot R₁ => f p = q)).card =
        (Finset.univ.erase qU).card := by
      rw [Finset.sum_congr rfl (fun q hq => hfiber_ne q (Finset.ne_of_mem_erase hq))]
      simp
    rw [hsum1, Finset.card_erase_of_mem (Finset.mem_univ qU), Finset.card_univ]
    have hpos : 0 < Fintype.card (Quot R₂) := Fintype.card_pos_iff.mpr ⟨qU⟩
    omega

section SwapOrbits

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private lemma orbit_minimal_step {π : Equiv.Perm α} {a b : α}
    (hne : a ≠ b) (h : SameOrbit π a b) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b ∧ ∀ j : ℕ, 0 < j → j < k → (π ^ j) a ≠ a ∧ (π ^ j) a ≠ b := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
    rcases h with ⟨k, hk⟩
    cases k with
    | zero => exact False.elim (hne hk)
    | succ k => exact ⟨k + 1, Nat.succ_pos _, hk⟩
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ (π ^ k) a = b := Nat.find_spec hex
  refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
  intro j hjpos hjlt
  constructor
  · intro hja
    have hrem : (π ^ (k - j)) a = b := by
      have h1 : (π ^ (k - j)) ((π ^ j) a) = (π ^ k) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hjlt)]
      rw [hja] at h1
      exact h1.trans hk_spec.2
    have hlt' : k - j < k := Nat.sub_lt hk_spec.1 hjpos
    exact Nat.find_min hex hlt' ⟨Nat.sub_pos_of_lt hjlt, hrem⟩
  · intro hjb
    exact Nat.find_min hex hjlt ⟨hjpos, hjb⟩

/-- Orbit decomposition for `Equiv.swap a b * π` when `a ≠ b` lie in the same `π`-orbit. -/
lemma swap_mul_sameOrbit_spec (π : Equiv.Perm α) {a b : α}
    (hne : a ≠ b) (hsame : SameOrbit π a b) :
    let π' := Equiv.swap a b * π
    ¬ SameOrbit π' a b ∧
    (∀ x, SameOrbit π' x a ∨ SameOrbit π' x b ↔ SameOrbit π x a) ∧
    (∀ x, ¬ SameOrbit π x a → ∀ y, SameOrbit π' x y ↔ SameOrbit π x y) ∧
    numOrbits π' = numOrbits π + 1 := by
  classical
  intro π'
  rcases orbit_minimal_step hne hsame with ⟨k, hkpos, hkab, hkmin⟩
  rcases orbit_minimal_step hne.symm (sameOrbit_symm hsame) with ⟨m, hmpos, hmba, hmmin⟩
  have hpow_a : ∀ j : ℕ, j < k → (π' ^ j) a = (π ^ j) a := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_lt hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih hj']
      change Equiv.swap a b (π ((π ^ j) a)) = (π ^ (j + 1)) a
      have hstep : π ((π ^ j) a) = (π ^ (j + 1)) a := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      have hne_ab := hkmin (j + 1) (Nat.succ_pos j) hj
      exact Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2
  have hpow_a_k : (π' ^ k) a = a := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
    rw [hk1, pow_succ', Equiv.Perm.mul_apply, hpow_a (k - 1) (Nat.sub_lt hkpos Nat.zero_lt_one)]
    change Equiv.swap a b (π ((π ^ (k - 1)) a)) = a
    have hstep : π ((π ^ (k - 1)) a) = b := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1, hkab]
    rw [hstep, Equiv.swap_apply_right]
  have hpow_b : ∀ j : ℕ, j < m → (π' ^ j) b = (π ^ j) b := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj' : j < m := Nat.lt_of_succ_lt hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih hj']
      change Equiv.swap a b (π ((π ^ j) b)) = (π ^ (j + 1)) b
      have hstep : π ((π ^ j) b) = (π ^ (j + 1)) b := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      have hne_ba := hmmin (j + 1) (Nat.succ_pos j) hj
      exact Equiv.swap_apply_of_ne_of_ne hne_ba.2 hne_ba.1
  have hpow_b_m : (π' ^ m) b = b := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hmpos).symm
    rw [hm1, pow_succ', Equiv.Perm.mul_apply, hpow_b (m - 1) (Nat.sub_lt hmpos Nat.zero_lt_one)]
    change Equiv.swap a b (π ((π ^ (m - 1)) b)) = b
    have hstep : π ((π ^ (m - 1)) b) = a := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hm1, hmba]
    rw [hstep, Equiv.swap_apply_left]
  have hmod_a : ∀ n : ℕ, (π' ^ n) a = (π ^ (n % k)) a := by
    intro n
    have hdiv := Nat.div_add_mod n k
    have h1 : (π' ^ (k * (n / k) + n % k)) a = (π' ^ (n % k)) ((π' ^ (k * (n / k))) a) := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply]
    have h2 : ∀ t : ℕ, (π' ^ (k * t)) a = a := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_a_k, ih]
    conv_lhs => rw [← hdiv, h1, h2]
    exact hpow_a _ (Nat.mod_lt n hkpos)
  have hmod_b : ∀ n : ℕ, (π' ^ n) b = (π ^ (n % m)) b := by
    intro n
    have hdiv := Nat.div_add_mod n m
    have h1 : (π' ^ (m * (n / m) + n % m)) b = (π' ^ (n % m)) ((π' ^ (m * (n / m))) b) := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply]
    have h2 : ∀ t : ℕ, (π' ^ (m * t)) b = b := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_b_m, ih]
    conv_lhs => rw [← hdiv, h1, h2]
    exact hpow_b _ (Nat.mod_lt n hmpos)
  have hnot_ab : ¬ SameOrbit π' a b := by
    rintro ⟨n, hn⟩
    rw [hmod_a] at hn
    by_cases h0 : n % k = 0
    · rw [h0] at hn
      exact hne hn
    · exact (hkmin (n % k) (Nat.pos_of_ne_zero h0) (Nat.mod_lt n hkpos)).2 hn
  have hmem_ab : ∀ x, SameOrbit π' x a ∨ SameOrbit π' x b ↔ SameOrbit π x a := by
    intro x
    constructor
    · rintro (h | h)
      · rcases sameOrbit_symm h with ⟨n, rfl⟩
        rw [hmod_a]
        exact sameOrbit_symm ⟨n % k, rfl⟩
      · rcases sameOrbit_symm h with ⟨n, rfl⟩
        rw [hmod_b]
        exact sameOrbit_trans (sameOrbit_symm ⟨n % m, rfl⟩) (sameOrbit_symm hsame)
    · intro hx
      rcases sameOrbit_symm hx with ⟨n, rfl⟩
      have hkm : (π ^ (k + m)) a = a := by
        rw [add_comm, pow_add, Equiv.Perm.mul_apply, hkab, hmba]
      have hmod_km : ∀ t : ℕ, (π ^ ((k + m) * t)) a = a := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkm, ih]
      have hred : (π ^ n) a = (π ^ (n % (k + m))) a := by
        have hdiv := Nat.div_add_mod n (k + m)
        conv_lhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hmod_km]
      rw [hred]
      set r := n % (k + m)
      have hr : r < k + m := Nat.mod_lt n (by omega)
      by_cases hrk : r < k
      · left
        exact sameOrbit_symm ⟨r, hpow_a r hrk⟩
      · right
        have hrm : r - k < m := by omega
        have heq : (π ^ r) a = (π ^ (r - k)) b := by
          rw [← hkab, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
        rw [heq]
        exact sameOrbit_symm ⟨r - k, hpow_b (r - k) hrm⟩
  have houtside_step : ∀ x, ¬ SameOrbit π x a → π' x = π x := by
    intro x hx
    change Equiv.swap a b (π x) = π x
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h1
      exact hx ⟨1, by simpa using h1⟩
    · intro h2
      exact hx (sameOrbit_trans ⟨1, by simpa using h2⟩ (sameOrbit_symm hsame))
  have houtside_pow : ∀ x, ¬ SameOrbit π x a → ∀ n, (π' ^ n) x = (π ^ n) x := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hxn : ¬ SameOrbit π ((π ^ n) x) a := fun h => hx (sameOrbit_trans ⟨n, rfl⟩ h)
      rw [houtside_step _ hxn, pow_succ', Equiv.Perm.mul_apply]
  have houtside : ∀ x, ¬ SameOrbit π x a → ∀ y, SameOrbit π' x y ↔ SameOrbit π x y := by
    intro x hx y
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rwa [houtside_pow x hx n] at hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rwa [houtside_pow x hx n]⟩
  have hsub : ∀ x y, SameOrbit π' x y → SameOrbit π x y := by
    intro x y hxy
    by_cases hxa : SameOrbit π x a
    · rcases (hmem_ab x).mpr hxa with h1 | h1
      · have hy : SameOrbit π' y a := sameOrbit_trans (sameOrbit_symm hxy) h1
        exact sameOrbit_trans hxa (sameOrbit_symm ((hmem_ab y).mp (Or.inl hy)))
      · have hy : SameOrbit π' y b := sameOrbit_trans (sameOrbit_symm hxy) h1
        exact sameOrbit_trans hxa (sameOrbit_symm ((hmem_ab y).mp (Or.inr hy)))
    · exact (houtside x hxa y).mp hxy
  have hchar : ∀ x y, SameOrbit π x y →
      SameOrbit π' x y ∨ (SameOrbit π' x a ∧ SameOrbit π' y b) ∨
        (SameOrbit π' x b ∧ SameOrbit π' y a) := by
    intro x y hxy
    by_cases hxa : SameOrbit π x a
    · have hya : SameOrbit π y a := sameOrbit_trans (sameOrbit_symm hxy) hxa
      rcases (hmem_ab x).mpr hxa with hx1 | hx2 <;> rcases (hmem_ab y).mpr hya with hy1 | hy2
      · exact Or.inl (sameOrbit_trans hx1 (sameOrbit_symm hy1))
      · exact Or.inr (Or.inl ⟨hx1, hy2⟩)
      · exact Or.inr (Or.inr ⟨hx2, hy1⟩)
      · exact Or.inl (sameOrbit_trans hx2 (sameOrbit_symm hy2))
    · exact Or.inl ((houtside x hxa y).mpr hxy)
  have hcard := (nat_card_quot_merge_two (sameOrbit_equivalence π') (sameOrbit_equivalence π)
    a b hsub hsame hchar).2 hnot_ab
  exact ⟨hnot_ab, hmem_ab, houtside, hcard⟩

lemma numOrbits_swap_mul_same (π : Equiv.Perm α) {a b : α}
    (hne : a ≠ b) (hsame : SameOrbit π a b) :
    numOrbits (Equiv.swap a b * π) = numOrbits π + 1 :=
  (swap_mul_sameOrbit_spec π hne hsame).2.2.2

lemma not_sameOrbit_swap_mul_same (π : Equiv.Perm α) {a b : α}
    (hne : a ≠ b) (hsame : SameOrbit π a b) :
    ¬ SameOrbit (Equiv.swap a b * π) a b :=
  (swap_mul_sameOrbit_spec π hne hsame).1

lemma sameOrbit_swap_mul_diff (π : Equiv.Perm α) {a b : α}
    (hdiff : ¬ SameOrbit π a b) :
    SameOrbit (Equiv.swap a b * π) a b := by
  classical
  let π' := Equiv.swap a b * π
  have hex : ∃ p : ℕ, 0 < p ∧ (π ^ p) a = a :=
    ⟨orderOf π, perm_orderOf_pos π, by rw [pow_orderOf_eq_one]; rfl⟩
  let p := Nat.find hex
  have hp : 0 < p ∧ (π ^ p) a = a := Nat.find_spec hex
  have hpow : ∀ j : ℕ, j < p → (π' ^ j) a = (π ^ j) a := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hj)]
      change Equiv.swap a b (π ((π ^ j) a)) = (π ^ (j + 1)) a
      have hstep : π ((π ^ j) a) = (π ^ (j + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h1
        exact Nat.find_min hex hj ⟨Nat.succ_pos j, h1⟩
      · intro h2
        exact hdiff ⟨j + 1, h2⟩
  refine ⟨p, ?_⟩
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.1).symm
  rw [hp1, pow_succ', Equiv.Perm.mul_apply, hpow (p - 1) (Nat.sub_lt hp.1 Nat.zero_lt_one)]
  change Equiv.swap a b (π ((π ^ (p - 1)) a)) = b
  have hstep : π ((π ^ (p - 1)) a) = a := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hp1, hp.2]
  rw [hstep, Equiv.swap_apply_left]

lemma numOrbits_swap_mul_diff (π : Equiv.Perm α) {a b : α}
    (hdiff : ¬ SameOrbit π a b) :
    numOrbits (Equiv.swap a b * π) + 1 = numOrbits π := by
  have hne : a ≠ b := fun h => hdiff (h ▸ sameOrbit_refl π a)
  have hsame' : SameOrbit (Equiv.swap a b * π) a b := sameOrbit_swap_mul_diff π hdiff
  have hback := numOrbits_swap_mul_same (Equiv.swap a b * π) hne hsame'
  have hid : Equiv.swap a b * (Equiv.swap a b * π) = π := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [hid] at hback
  exact hback.symm

lemma sameOrbit_swap_mul_outside (π : Equiv.Perm α) {a b x y : α}
    (hxa : ¬ SameOrbit π x a) (hxb : ¬ SameOrbit π x b) :
    SameOrbit (Equiv.swap a b * π) x y ↔ SameOrbit π x y := by
  by_cases hne : a = b
  · subst hne
    have h1 : Equiv.swap a a * π = π := by
      ext z
      simp
    rw [h1]
  · by_cases hab : SameOrbit π a b
    · exact (swap_mul_sameOrbit_spec π hne hab).2.2.1 x hxa y
    · have hsame' := sameOrbit_swap_mul_diff π hab
      have hspec := swap_mul_sameOrbit_spec (Equiv.swap a b * π) hne hsame'
      have hid : Equiv.swap a b * (Equiv.swap a b * π) = π := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [hid] at hspec
      have hx' : ¬ SameOrbit (Equiv.swap a b * π) x a := by
        intro h
        rcases hspec.2.1 x |>.mpr h with h1 | h2
        · exact hxa h1
        · exact hxb h2
      exact (hspec.2.2.1 x hx' y).symm

lemma numOrbits_mul_swap_eq (π : Equiv.Perm α) (a b : α) :
    numOrbits (π * Equiv.swap a b) = numOrbits (Equiv.swap a b * π) := by
  have h : π * (Equiv.swap a b * π) * π⁻¹ = π * Equiv.swap a b := by
    simp [mul_assoc]
  rw [← h, numOrbits_conj]

lemma numOrbits_mul_swap_same (π : Equiv.Perm α) {a b : α}
    (hne : a ≠ b) (hsame : SameOrbit π a b) :
    numOrbits (π * Equiv.swap a b) = numOrbits π + 1 := by
  rw [numOrbits_mul_swap_eq]
  exact numOrbits_swap_mul_same π hne hsame

lemma numOrbits_mul_swap_diff (π : Equiv.Perm α) {a b : α}
    (hdiff : ¬ SameOrbit π a b) :
    numOrbits (π * Equiv.swap a b) + 1 = numOrbits π := by
  rw [numOrbits_mul_swap_eq]
  exact numOrbits_swap_mul_diff π hdiff

lemma mul_swap_sameOrbit_spec (π : Equiv.Perm α) {a b : α}
    (hne : a ≠ b) (hsame : SameOrbit π a b) :
    let π' := π * Equiv.swap a b
    ¬ SameOrbit π' a b ∧
    (∀ x, SameOrbit π' x a ∨ SameOrbit π' x b ↔ SameOrbit π x a) ∧
    (∀ x, ¬ SameOrbit π x a → ∀ y, SameOrbit π' x y ↔ SameOrbit π x y) := by
  intro π'
  have hinv : π'⁻¹ = Equiv.swap a b * π⁻¹ := by
    simp [π']
  have hiff : ∀ x y, SameOrbit π' x y ↔ SameOrbit (Equiv.swap a b * π⁻¹) x y := by
    intro x y
    rw [← hinv, sameOrbit_inv]
  have hspec := swap_mul_sameOrbit_spec π⁻¹ hne ((sameOrbit_inv π a b).mpr hsame)
  refine ⟨?_, ?_, ?_⟩
  · rw [hiff]
    exact hspec.1
  · intro x
    rw [hiff, hiff, ← sameOrbit_inv π x a]
    exact hspec.2.1 x
  · intro x hx y
    rw [hiff, ← sameOrbit_inv π x y]
    exact hspec.2.2.1 x (fun h => hx ((sameOrbit_inv π x a).mp h)) y

lemma sameOrbit_mul_swap_diff (π : Equiv.Perm α) {a b : α}
    (hdiff : ¬ SameOrbit π a b) :
    SameOrbit (π * Equiv.swap a b) a b := by
  have hinv : (π * Equiv.swap a b)⁻¹ = Equiv.swap a b * π⁻¹ := by simp
  rw [← sameOrbit_inv, hinv]
  exact sameOrbit_swap_mul_diff π⁻¹ (fun h => hdiff ((sameOrbit_inv π a b).mp h))

lemma sameOrbit_mul_swap_outside (π : Equiv.Perm α) {a b x y : α}
    (hxa : ¬ SameOrbit π x a) (hxb : ¬ SameOrbit π x b) :
    SameOrbit (π * Equiv.swap a b) x y ↔ SameOrbit π x y := by
  have hinv : (π * Equiv.swap a b)⁻¹ = Equiv.swap a b * π⁻¹ := by simp
  rw [← sameOrbit_inv, hinv, ← sameOrbit_inv π x y]
  exact sameOrbit_swap_mul_outside π⁻¹
    (fun h => hxa ((sameOrbit_inv π x a).mp h))
    (fun h => hxb ((sameOrbit_inv π x b).mp h))

end SwapOrbits

section FirstReturn

variable {α : Type*} [Fintype α]

private lemma exists_return_step (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : { a : α // P a }) :
    ∃ k : ℕ, 0 < k ∧ P ((π ^ k) x.1) :=
  ⟨orderOf π, perm_orderOf_pos π, by rw [pow_orderOf_eq_one]; exact x.2⟩

/-- Minimal positive return time of `x` to `P` under `π`. -/
def returnTime (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : { a : α // P a }) : ℕ :=
  Nat.find (exists_return_step π P x)

lemma returnTime_pos (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : { a : α // P a }) :
    0 < returnTime π P x :=
  (Nat.find_spec (exists_return_step π P x)).1

lemma returnTime_mem (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : { a : α // P a }) :
    P ((π ^ returnTime π P x) x.1) :=
  (Nat.find_spec (exists_return_step π P x)).2

lemma returnTime_min (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P] (x : { a : α // P a })
    {j : ℕ} (hj0 : 0 < j) (hjlt : j < returnTime π P x) :
    ¬ P ((π ^ j) x.1) := by
  intro hp
  exact Nat.find_min (exists_return_step π P x) hjlt ⟨hj0, hp⟩

/-- First-return map of `π` to the subtype `{ a // P a }`. -/
def firstReturnFun (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : { a : α // P a }) : { a : α // P a } :=
  ⟨(π ^ returnTime π P x) x.1, returnTime_mem π P x⟩

lemma firstReturnFun_inv_left (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : { a : α // P a }) :
    firstReturnFun π⁻¹ P (firstReturnFun π P x) = x := by
  set k := returnTime π P x
  set y := firstReturnFun π P x
  have hkpos : 0 < k := returnTime_pos π P x
  have hyk : ((π⁻¹) ^ k) y.1 = x.1 := by
    change ((π⁻¹) ^ k) ((π ^ k) x.1) = x.1
    rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel]
    rfl
  have hle : returnTime π⁻¹ P y ≤ k :=
    Nat.find_min' (exists_return_step π⁻¹ P y) ⟨hkpos, by rw [hyk]; exact x.2⟩
  have hge : k ≤ returnTime π⁻¹ P y := by
    by_contra hlt
    push Not at hlt
    set j := returnTime π⁻¹ P y
    have hjpos : 0 < j := returnTime_pos π⁻¹ P y
    have hkj : 0 < k - j := Nat.sub_pos_of_lt hlt
    have hkjlt : k - j < k := Nat.sub_lt hkpos hjpos
    have hstep : (π ^ (k - j)) x.1 = ((π⁻¹) ^ j) y.1 := by
      change (π ^ (k - j)) x.1 = ((π⁻¹) ^ j) ((π ^ k) x.1)
      have hsplit : k = j + (k - j) := (Nat.add_sub_cancel' (le_of_lt hlt)).symm
      conv_rhs => rw [hsplit, pow_add, inv_pow, ← Equiv.Perm.mul_apply, ← mul_assoc,
        inv_mul_cancel, one_mul]
    have hP : P ((π ^ (k - j)) x.1) := by
      rw [hstep]
      exact returnTime_mem π⁻¹ P y
    exact returnTime_min π P x hkj hkjlt hP
  have heq : returnTime π⁻¹ P y = k := le_antisymm hle hge
  ext
  change ((π⁻¹) ^ returnTime π⁻¹ P y) y.1 = x.1
  rw [heq, hyk]

/-- First-return permutation of `π` restricted to `{ a // P a }`. -/
def firstReturn (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P] :
    Equiv.Perm { a : α // P a } where
  toFun := firstReturnFun π P
  invFun := firstReturnFun π⁻¹ P
  left_inv := firstReturnFun_inv_left π P
  right_inv x := by
    have h := firstReturnFun_inv_left π⁻¹ P x
    simpa using h

lemma firstReturn_apply_val (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x : { a : α // P a }) :
    (firstReturn π P x).1 = (π ^ returnTime π P x) x.1 := rfl

lemma firstReturn_eq_of_step {π : Equiv.Perm α} {P : α → Prop} [DecidablePred P]
    {x : { a : α // P a }} {k : ℕ} (hkpos : 0 < k)
    (hPk : P ((π ^ k) x.1))
    (hmin : ∀ j, 0 < j → j < k → ¬ P ((π ^ j) x.1)) :
    (firstReturn π P x).1 = (π ^ k) x.1 := by
  have hle : returnTime π P x ≤ k := Nat.find_min' (exists_return_step π P x) ⟨hkpos, hPk⟩
  have hge : k ≤ returnTime π P x := by
    by_contra hlt
    push Not at hlt
    exact hmin _ (returnTime_pos π P x) hlt (returnTime_mem π P x)
  rw [firstReturn_apply_val, le_antisymm hle hge]

lemma firstReturn_sameOrbit_iff (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (x y : { a : α // P a }) :
    SameOrbit (firstReturn π P) x y ↔ SameOrbit π x.1 y.1 := by
  constructor
  · rintro ⟨n, hn⟩
    have hpow : ∀ (n : ℕ) (z : { a : α // P a }),
        ∃ m : ℕ, ((firstReturn π P ^ n) z).1 = (π ^ m) z.1 := by
      intro n
      induction n with
      | zero => intro z; exact ⟨0, rfl⟩
      | succ n ih =>
        intro z
        rcases ih z with ⟨m, hm⟩
        refine ⟨returnTime π P ((firstReturn π P ^ n) z) + m, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, firstReturn_apply_val, hm,
          ← Equiv.Perm.mul_apply, ← pow_add]
    rcases hpow n x with ⟨m, hm⟩
    exact ⟨m, hm.symm.trans (congrArg Subtype.val hn)⟩
  · rintro ⟨m, hm⟩
    induction m using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      cases m with
      | zero =>
        have hxy : x = y := Subtype.ext hm
        subst hxy
        exact sameOrbit_refl _ _
      | succ m' =>
        have hle : returnTime π P x ≤ m' + 1 :=
          Nat.find_min' (exists_return_step π P x) ⟨Nat.succ_pos _, by rw [hm]; exact y.2⟩
        let x1 := firstReturn π P x
        have hx1 : (π ^ (m' + 1 - returnTime π P x)) x1.1 = y.1 := by
          change (π ^ (m' + 1 - returnTime π P x)) ((π ^ returnTime π P x) x.1) = y.1
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hm]
        have hlt : m' + 1 - returnTime π P x < m' + 1 :=
          Nat.sub_lt (Nat.succ_pos _) (returnTime_pos π P x)
        have hrec := ih _ hlt x1 hx1
        exact sameOrbit_trans ⟨1, by simp [x1]⟩ hrec

/-- Orbit count of `firstReturn π P` plus orbits of `π` completely outside `P` equals `numOrbits π`. -/
lemma numOrbits_firstReturn_add_missed (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P] :
    numOrbits (firstReturn π P) +
      Nat.card { q : Quot (SameOrbit π) // ∀ a : α, Quot.mk (SameOrbit π) a = q → ¬ P a } =
    numOrbits π := by
  classical
  have : Finite (Quot (SameOrbit π)) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot (SameOrbit π))
  have : Finite (Quot (SameOrbit (firstReturn π P))) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot (SameOrbit (firstReturn π P)))
  let Hits : Quot (SameOrbit π) → Prop := fun q => ∃ a : α, Quot.mk (SameOrbit π) a = q ∧ P a
  let f : Quot (SameOrbit (firstReturn π P)) → { q : Quot (SameOrbit π) // Hits q } :=
    Quot.lift (fun x => ⟨Quot.mk (SameOrbit π) x.1, x.1, rfl, x.2⟩)
      (fun x y h => Subtype.ext (Quot.sound ((firstReturn_sameOrbit_iff π P x y).mp h)))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q1 q2 hq
      induction q1 using Quot.ind with
      | _ x =>
        induction q2 using Quot.ind with
        | _ y =>
          have h1 : Quot.mk (SameOrbit π) x.1 = Quot.mk (SameOrbit π) y.1 :=
            congrArg Subtype.val hq
          exact Quot.sound ((firstReturn_sameOrbit_iff π P x y).mpr
            (quot_mk_eq_iff_sameOrbit.mp h1))
    · rintro ⟨q, a, rfl, ha⟩
      exact ⟨Quot.mk _ ⟨a, ha⟩, rfl⟩
  have h1 : numOrbits (firstReturn π P) = Nat.card { q : Quot (SameOrbit π) // Hits q } :=
    Nat.card_congr (Equiv.ofBijective f hf_bij)
  have h2 : Nat.card { q : Quot (SameOrbit π) // ∀ a : α, Quot.mk (SameOrbit π) a = q → ¬ P a } =
      Nat.card { q : Quot (SameOrbit π) // ¬ Hits q } := by
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro q
    simp [Hits]
  rw [h1, h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, numOrbits,
    Nat.card_eq_fintype_card]
  have heq := Fintype.card_congr (Equiv.sumCompl Hits)
  simpa [Fintype.card_sum] using heq

lemma numOrbits_firstReturn_of_hits_all (π : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (hhits : ∀ a : α, ∃ k : ℕ, P ((π ^ k) a)) :
    numOrbits (firstReturn π P) = numOrbits π := by
  have h := numOrbits_firstReturn_add_missed π P
  have hempty : IsEmpty { q : Quot (SameOrbit π) // ∀ a : α, Quot.mk (SameOrbit π) a = q → ¬ P a } := by
    refine ⟨fun ⟨q, hq⟩ => ?_⟩
    induction q using Quot.ind with
    | _ a =>
      rcases hhits a with ⟨k, hk⟩
      exact hq ((π ^ k) a) (Quot.sound (sameOrbit_symm ⟨k, rfl⟩)) hk
  have hzero : Nat.card { q : Quot (SameOrbit π) // ∀ a : α, Quot.mk (SameOrbit π) a = q → ¬ P a } = 0 := by
    have : Fintype { q : Quot (SameOrbit π) // ∀ a : α, Quot.mk (SameOrbit π) a = q → ¬ P a } :=
      Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  omega

end FirstReturn

section FixedPointBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every orbit has size at least 1, and size 1 implies its element is a fixed point,
    giving `2 * numOrbits π ≤ |α| + |Fix(π)|`. -/
lemma two_mul_numOrbits_le_card_add_fix (π : Equiv.Perm α) :
    2 * numOrbits π ≤ Fintype.card α + (Finset.univ.filter (fun x : α => π x = x)).card := by
  classical
  have : Finite (Quot (SameOrbit π)) := Finite.of_surjective _ Quot.mk_surjective
  have := Fintype.ofFinite (Quot (SameOrbit π))
  rw [numOrbits, Nat.card_eq_fintype_card]
  let orb (q : Quot (SameOrbit π)) : Finset α :=
    Finset.univ.filter (fun x : α => Quot.mk (SameOrbit π) x = q)
  have hpart : Fintype.card α = ∑ q : Quot (SameOrbit π), (orb q).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1
      ext x
      simp [orb]
    · intro q1 _ q2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  have hfix : (Finset.univ.filter (fun x : α => π x = x)).card =
      ∑ q : Quot (SameOrbit π), ((orb q).filter (fun x => π x = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp [orb]
    · intro q1 _ q2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.1.symm.trans hx2.1)
  rw [hpart, hfix, ← Finset.sum_add_distrib]
  have htwo : 2 * Fintype.card (Quot (SameOrbit π)) = ∑ _q : Quot (SameOrbit π), 2 := by
    simp [mul_comm]
  rw [htwo]
  refine Finset.sum_le_sum ?_
  intro q _
  induction q using Quot.ind with
  | _ x =>
  have hxmem : x ∈ orb (Quot.mk (SameOrbit π) x) := by simp [orb]
  by_cases hfx : π x = x
  · have h1 : 1 ≤ (orb (Quot.mk (SameOrbit π) x)).card := Finset.one_le_card.mpr ⟨x, hxmem⟩
    have h2 : 1 ≤ ((orb (Quot.mk (SameOrbit π) x)).filter (fun y => π y = y)).card :=
      Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hxmem, hfx⟩⟩
    omega
  · have hpxmem : π x ∈ orb (Quot.mk (SameOrbit π) x) := by
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact quot_mk_eq_iff_sameOrbit.mpr (sameOrbit_symm ⟨1, by simp⟩)
    have h2 : 2 ≤ (orb (Quot.mk (SameOrbit π) x)).card := by
      have hsub : ({x, π x} : Finset α) ⊆ orb (Quot.mk (SameOrbit π) x) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hpair : ({x, π x} : Finset α).card = 2 := Finset.card_pair (Ne.symm hfx)
      calc 2 = ({x, π x} : Finset α).card := hpair.symm
        _ ≤ (orb (Quot.mk (SameOrbit π) x)).card := Finset.card_le_card hsub
    omega

end FixedPointBound

end PermOrbits

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
