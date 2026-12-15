import Mathlib

namespace CanonicalFlowPartitionSwitchingAux

open scoped Classical

section Setup

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

def Cut (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))

def Deg (v : V) : ℕ :=
  ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
  ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card

def DegC (col : Fin 4) (v : V) : ℕ :=
  ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
  ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card

def AdjF2 (x y : V) : Prop :=
  ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))

def CanonColor : Prop :=
  (∀ v : V, DegC t h c (1 : Fin 4) v = 1) ∧
  (∀ v : V, v ∉ Z → DegC t h c (2 : Fin 4) v = 1 ∧ DegC t h c (0 : Fin 4) v + DegC t h c (3 : Fin 4) v = 1) ∧
  (∀ z ∈ Z, DegC t h c (2 : Fin 4) z = 0 ∧ DegC t h c (0 : Fin 4) z = 1 ∧ DegC t h c (3 : Fin 4) z = 1) ∧
  (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
  (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 t h c) z₁ z₂ → z₁ = z₂)

def AdjH (x y : V) : Prop :=
  ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
    ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))

def ReachH (x y : V) : Prop :=
  Relation.ReflTransGen (AdjH t h c) x y

def FlowPart (A : Finset V) : Prop :=
  ∀ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) → ¬ (t e ∈ A ↔ h e ∈ A)

def Circ2 (g : E → ZMod 2) : Prop :=
  ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
    (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)

def HasCycle (S : Finset V) : Prop :=
  ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
    (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 t h g

lemma adjH_symm {x y : V} (hxy : AdjH t h c x y) : AdjH t h c y x := by
  rcases hxy with ⟨e, hce, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, hce, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, hce, Or.inl ⟨rfl, rfl⟩⟩

lemma reachH_symm {x y : V} (hxy : ReachH t h c x y) : ReachH t h c y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjH_symm t h c hstep) ih

/-! ### Part 1: Color-1 and Color-2 Matchings -/

lemma unique_edge_of_degC_eq_one {col : Fin 4} {v : V} (hv : DegC t h c col v = 1) :
    ∃! e : E, c e = col ∧ (t e = v ∨ h e = v) := by
  unfold DegC at hv
  set A1 := (Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)
  set A2 := (Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)
  have hcases : (A1.card = 1 ∧ A2.card = 0) ∨ (A1.card = 0 ∧ A2.card = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have he1 : e ∈ A1 := by rw [he]; simp
    have he_prop : c e = col ∧ t e = v := (Finset.mem_filter.mp he1).2
    refine ⟨e, ⟨he_prop.1, Or.inl he_prop.2⟩, ?_⟩
    intro e' ⟨hc', hth'⟩
    rcases hth' with ht' | hh'
    · have : e' ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', ht'⟩
      rw [he] at this; exact Finset.mem_singleton.mp this
    · have : e' ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', hh'⟩
      rw [Finset.card_eq_zero.mp h2] at this; exact (Finset.notMem_empty _ this).elim
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h2
    have he2 : e ∈ A2 := by rw [he]; simp
    have he_prop : c e = col ∧ h e = v := (Finset.mem_filter.mp he2).2
    refine ⟨e, ⟨he_prop.1, Or.inr he_prop.2⟩, ?_⟩
    intro e' ⟨hc', hth'⟩
    rcases hth' with ht' | hh'
    · have : e' ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', ht'⟩
      rw [Finset.card_eq_zero.mp h1] at this; exact (Finset.notMem_empty _ this).elim
    · have : e' ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc', hh'⟩
      rw [he] at this; exact Finset.mem_singleton.mp this

lemma ne_of_degC_eq_one {col : Fin 4} {e : E} (hce : c e = col) (hv : DegC t h c col (t e) = 1) :
    t e ≠ h e := by
  intro heq
  unfold DegC at hv
  have h1 : 1 ≤ ((Finset.univ : Finset E).filter (fun x : E => c x = col ∧ t x = t e)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce, rfl⟩⟩
  have h2 : 1 ≤ ((Finset.univ : Finset E).filter (fun x : E => c x = col ∧ h x = t e)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce, heq.symm⟩⟩
  omega

lemma no_edge_of_degC_eq_zero {col : Fin 4} {v : V} (hv : DegC t h c col v = 0)
    {e : E} (hce : c e = col) : t e ≠ v ∧ h e ≠ v := by
  unfold DegC at hv
  have h1 : ((Finset.univ : Finset E).filter (fun x : E => c x = col ∧ t x = v)).card = 0 := by omega
  have h2 : ((Finset.univ : Finset E).filter (fun x : E => c x = col ∧ h x = v)).card = 0 := by omega
  constructor
  · intro ht
    have : e ∈ (Finset.univ : Finset E).filter (fun x : E => c x = col ∧ t x = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce, ht⟩
    rw [Finset.card_eq_zero.mp h1] at this; exact Finset.notMem_empty _ this
  · intro hh
    have : e ∈ (Finset.univ : Finset E).filter (fun x : E => c x = col ∧ h x = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce, hh⟩
    rw [Finset.card_eq_zero.mp h2] at this; exact Finset.notMem_empty _ this

noncomputable def f1 (hC : CanonColor t h c Z) (v : V) : V :=
  let e := Classical.choose (unique_edge_of_degC_eq_one t h c (hC.1 v))
  if t e = v then h e else t e

lemma f1_spec (hC : CanonColor t h c Z) (v : V) :
    ∃ e : E, c e = 1 ∧ ((t e = v ∧ h e = f1 t h c Z hC v) ∨ (h e = v ∧ t e = f1 t h c Z hC v)) := by
  classical
  let huniq := unique_edge_of_degC_eq_one t h c (hC.1 v)
  let e := Classical.choose huniq
  have he := (Classical.choose_spec huniq).1
  refine ⟨e, he.1, ?_⟩
  change (t e = v ∧ h e = (if t e = v then h e else t e)) ∨
         (h e = v ∧ t e = (if t e = v then h e else t e))
  by_cases ht : t e = v
  · exact Or.inl ⟨ht, by simp [ht]⟩
  · have hh : h e = v := he.2.resolve_left ht
    exact Or.inr ⟨hh, by simp [ht]⟩

lemma f1_eq_of_edge (hC : CanonColor t h c Z) {e : E} (hce : c e = 1) :
    f1 t h c Z hC (t e) = h e ∧ f1 t h c Z hC (h e) = t e := by
  have hne : t e ≠ h e := ne_of_degC_eq_one t h c hce (hC.1 (t e))
  constructor
  · obtain ⟨e', hce', hth'⟩ := f1_spec t h c Z hC (t e)
    have heq : e' = e := by
      obtain ⟨e0, _, h0⟩ := unique_edge_of_degC_eq_one t h c (hC.1 (t e))
      have h1 := h0 e' ⟨hce', by rcases hth' with ⟨a, _⟩ | ⟨a, _⟩ <;> [exact Or.inl a; exact Or.inr a]⟩
      have h2 := h0 e ⟨hce, Or.inl rfl⟩
      exact h1.trans h2.symm
    subst heq
    rcases hth' with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact hb.symm
    · exact (hne ha.symm).elim
  · obtain ⟨e', hce', hth'⟩ := f1_spec t h c Z hC (h e)
    have heq : e' = e := by
      obtain ⟨e0, _, h0⟩ := unique_edge_of_degC_eq_one t h c (hC.1 (h e))
      have h1 := h0 e' ⟨hce', by rcases hth' with ⟨a, _⟩ | ⟨a, _⟩ <;> [exact Or.inl a; exact Or.inr a]⟩
      have h2 := h0 e ⟨hce, Or.inr rfl⟩
      exact h1.trans h2.symm
    subst heq
    rcases hth' with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact (hne ha).elim
    · exact hb.symm

lemma f1_ne (hC : CanonColor t h c Z) (v : V) : f1 t h c Z hC v ≠ v := by
  obtain ⟨e, hce, hth⟩ := f1_spec t h c Z hC v
  have hne := ne_of_degC_eq_one t h c hce (hC.1 (t e))
  rcases hth with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact hb ▸ hne.symm
  · exact hb ▸ hne

lemma f1_invol (hC : CanonColor t h c Z) (v : V) : f1 t h c Z hC (f1 t h c Z hC v) = v := by
  obtain ⟨e, hce, hth⟩ := f1_spec t h c Z hC v
  have ⟨ht, hh⟩ := f1_eq_of_edge t h c Z hC hce
  rcases hth with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rw [← hb, hh]
  · rw [← hb, ht]

noncomputable def f2 (hC : CanonColor t h c Z) (v : V) : V :=
  if hv : v ∉ Z then
    let e := Classical.choose (unique_edge_of_degC_eq_one t h c (hC.2.1 v hv).1)
    if t e = v then h e else t e
  else v

lemma f2_spec (hC : CanonColor t h c Z) {v : V} (hv : v ∉ Z) :
    ∃ e : E, c e = 2 ∧ ((t e = v ∧ h e = f2 t h c Z hC v) ∨ (h e = v ∧ t e = f2 t h c Z hC v)) := by
  classical
  let huniq := unique_edge_of_degC_eq_one t h c (hC.2.1 v hv).1
  let e := Classical.choose huniq
  have he := (Classical.choose_spec huniq).1
  refine ⟨e, he.1, ?_⟩
  have hdef : f2 t h c Z hC v = if t e = v then h e else t e := by
    unfold f2; rw [dif_pos hv]
  rw [hdef]
  by_cases ht : t e = v
  · exact Or.inl ⟨ht, by simp [ht]⟩
  · have hh : h e = v := he.2.resolve_left ht
    exact Or.inr ⟨hh, by simp [ht]⟩

lemma edge_col2_notMem_Z (hC : CanonColor t h c Z) {e : E} (hce : c e = 2) :
    t e ∉ Z ∧ h e ∉ Z := by
  constructor
  · intro hz; exact (no_edge_of_degC_eq_zero t h c (hC.2.2.1 (t e) hz).1 hce).1 rfl
  · intro hz; exact (no_edge_of_degC_eq_zero t h c (hC.2.2.1 (h e) hz).1 hce).2 rfl

lemma f2_notMem_Z (hC : CanonColor t h c Z) {v : V} (hv : v ∉ Z) :
    f2 t h c Z hC v ∉ Z := by
  obtain ⟨e, hce, hth⟩ := f2_spec t h c Z hC hv
  have ⟨ht, hh⟩ := edge_col2_notMem_Z t h c Z hC hce
  rcases hth with ⟨_, hb⟩ | ⟨_, hb⟩
  · exact hb ▸ hh
  · exact hb ▸ ht

lemma f2_eq_of_edge (hC : CanonColor t h c Z) {e : E} (hce : c e = 2) :
    f2 t h c Z hC (t e) = h e ∧ f2 t h c Z hC (h e) = t e := by
  have ⟨htZ, hhZ⟩ := edge_col2_notMem_Z t h c Z hC hce
  have hne : t e ≠ h e := ne_of_degC_eq_one t h c hce (hC.2.1 (t e) htZ).1
  constructor
  · obtain ⟨e', hce', hth'⟩ := f2_spec t h c Z hC htZ
    have heq : e' = e := by
      obtain ⟨e0, _, h0⟩ := unique_edge_of_degC_eq_one t h c (hC.2.1 (t e) htZ).1
      have h1 := h0 e' ⟨hce', by rcases hth' with ⟨a, _⟩ | ⟨a, _⟩ <;> [exact Or.inl a; exact Or.inr a]⟩
      have h2 := h0 e ⟨hce, Or.inl rfl⟩
      exact h1.trans h2.symm
    subst heq
    rcases hth' with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact hb.symm
    · exact (hne ha.symm).elim
  · obtain ⟨e', hce', hth'⟩ := f2_spec t h c Z hC hhZ
    have heq : e' = e := by
      obtain ⟨e0, _, h0⟩ := unique_edge_of_degC_eq_one t h c (hC.2.1 (h e) hhZ).1
      have h1 := h0 e' ⟨hce', by rcases hth' with ⟨a, _⟩ | ⟨a, _⟩ <;> [exact Or.inl a; exact Or.inr a]⟩
      have h2 := h0 e ⟨hce, Or.inr rfl⟩
      exact h1.trans h2.symm
    subst heq
    rcases hth' with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact (hne ha).elim
    · exact hb.symm

lemma f2_ne (hC : CanonColor t h c Z) {v : V} (hv : v ∉ Z) : f2 t h c Z hC v ≠ v := by
  obtain ⟨e, hce, hth⟩ := f2_spec t h c Z hC hv
  have htZ := (edge_col2_notMem_Z t h c Z hC hce).1
  have hne := ne_of_degC_eq_one t h c hce (hC.2.1 (t e) htZ).1
  rcases hth with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact hb ▸ hne.symm
  · exact hb ▸ hne

lemma f2_invol (hC : CanonColor t h c Z) {v : V} (hv : v ∉ Z) :
    f2 t h c Z hC (f2 t h c Z hC v) = v := by
  obtain ⟨e, hce, hth⟩ := f2_spec t h c Z hC hv
  have ⟨ht, hh⟩ := f2_eq_of_edge t h c Z hC hce
  rcases hth with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rw [← hb, hh]
  · rw [← hb, ht]

/-! ### Part 2: Alternating Walk Automaton and Bipartiteness / Z-Pairing -/

noncomputable def stepT (hC : CanonColor t h c Z) : V × Bool → Option (V × Bool)
  | (v, false) => some (f1 t h c Z hC v, true)
  | (v, true) => if v ∈ Z then none else some (f2 t h c Z hC v, false)

def revS : V × Bool → V × Bool := fun s => (s.1, !s.2)

@[simp] lemma revS_revS (s : V × Bool) : revS (revS s) = s := by
  cases s; simp [revS]

lemma stepT_rev (hC : CanonColor t h c Z) {s₁ s₂ : V × Bool}
    (hs : stepT t h c Z hC s₁ = some s₂) :
    stepT t h c Z hC (revS s₂) = some (revS s₁) := by
  rcases s₁ with ⟨v, b⟩
  cases b
  · simp only [stepT, Option.some.injEq] at hs
    subst hs
    simp [stepT, revS, f1_invol]
  · simp only [stepT] at hs
    by_cases hv : v ∈ Z
    · simp [hv] at hs
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      have hf2 : f2 t h c Z hC v ∉ Z := f2_notMem_Z t h c Z hC hv
      simp [stepT, revS, hf2, f2_invol t h c Z hC hv]

lemma stepT_inj (hC : CanonColor t h c Z) {s₁ s₂ s : V × Bool}
    (h1 : stepT t h c Z hC s₁ = some s) (h2 : stepT t h c Z hC s₂ = some s) : s₁ = s₂ := by
  have r1 := stepT_rev t h c Z hC h1
  have r2 := stepT_rev t h c Z hC h2
  rw [r1] at r2
  have heq : revS s₁ = revS s₂ := Option.some.inj r2
  simpa using congrArg revS heq

lemma stepT_ne_fst (hC : CanonColor t h c Z) {s₁ s₂ : V × Bool}
    (hs : stepT t h c Z hC s₁ = some s₂) : s₁.1 ≠ s₂.1 := by
  rcases s₁ with ⟨v, b⟩
  cases b
  · simp only [stepT, Option.some.injEq] at hs; subst hs
    exact (f1_ne t h c Z hC v).symm
  · simp only [stepT] at hs
    by_cases hv : v ∈ Z
    · simp [hv] at hs
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hs; subst hs
      exact (f2_ne t h c Z hC hv).symm

lemma stepT_snd (hC : CanonColor t h c Z) {s₁ s₂ : V × Bool}
    (hs : stepT t h c Z hC s₁ = some s₂) : s₂.2 = !s₁.2 := by
  rcases s₁ with ⟨v, b⟩
  cases b
  · simp only [stepT, Option.some.injEq] at hs; subst hs; rfl
  · simp only [stepT] at hs
    by_cases hv : v ∈ Z
    · simp [hv] at hs
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hs; subst hs; rfl

lemma stepT_adjH (hC : CanonColor t h c Z) {s₁ s₂ : V × Bool}
    (hs : stepT t h c Z hC s₁ = some s₂) : AdjH t h c s₁.1 s₂.1 := by
  rcases s₁ with ⟨v, b⟩
  cases b
  · simp only [stepT, Option.some.injEq] at hs; subst hs
    obtain ⟨e, hce, hth⟩ := f1_spec t h c Z hC v
    exact ⟨e, Or.inl hce, hth⟩
  · simp only [stepT] at hs
    by_cases hv : v ∈ Z
    · simp [hv] at hs
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hs; subst hs
      obtain ⟨e, hce, hth⟩ := f2_spec t h c Z hC hv
      exact ⟨e, Or.inr hce, hth⟩

lemma adjH_iff_stepT (hC : CanonColor t h c Z) {x y : V} :
    AdjH t h c x y ↔ ∃ b : Bool, stepT t h c Z hC (x, b) = some (y, !b) := by
  constructor
  · rintro ⟨e, hce | hce, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨false, ?_⟩
      simp [stepT, (f1_eq_of_edge t h c Z hC hce).1]
    · refine ⟨false, ?_⟩
      simp [stepT, (f1_eq_of_edge t h c Z hC hce).2]
    · have htZ := (edge_col2_notMem_Z t h c Z hC hce).1
      refine ⟨true, ?_⟩
      simp [stepT, htZ, (f2_eq_of_edge t h c Z hC hce).1]
    · have hhZ := (edge_col2_notMem_Z t h c Z hC hce).2
      refine ⟨true, ?_⟩
      simp [stepT, hhZ, (f2_eq_of_edge t h c Z hC hce).2]
  · rintro ⟨b, hb⟩
    exact stepT_adjH t h c Z hC hb

lemma stepT_output_false_notMem_Z (hC : CanonColor t h c Z) {s : V × Bool} {v : V}
    (hs : stepT t h c Z hC s = some (v, false)) : v ∉ Z := by
  rcases s with ⟨u, b⟩
  cases b
  · simp [stepT] at hs
  · simp only [stepT] at hs
    by_cases hu : u ∈ Z
    · simp [hu] at hs
    · simp only [hu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hs
      subst hs
      exact f2_notMem_Z t h c Z hC hu

noncomputable def iterT (hC : CanonColor t h c Z) : ℕ → V × Bool → Option (V × Bool)
  | 0, s => some s
  | k + 1, s => (iterT hC k s).bind (stepT t h c Z hC)

lemma iterT_add (hC : CanonColor t h c Z) (a b : ℕ) (s : V × Bool) :
    iterT t h c Z hC (a + b) s = (iterT t h c Z hC a s).bind (iterT t h c Z hC b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, iterT]
    cases iterT t h c Z hC a s <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [iterT, ih]
    cases iterT t h c Z hC a s <;> rfl

lemma iterT_succ_left (hC : CanonColor t h c Z) (k : ℕ) (s : V × Bool) :
    iterT t h c Z hC (k + 1) s = (stepT t h c Z hC s).bind (iterT t h c Z hC k) := by
  have h1 : k + 1 = 1 + k := Nat.add_comm k 1
  rw [h1, iterT_add]
  simp [iterT]

lemma iterT_ne_rev (hC : CanonColor t h c Z) :
    ∀ (k : ℕ) (s : V × Bool), iterT t h c Z hC k s ≠ some (revS s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hk
    match k with
    | 0 =>
      simp only [iterT, Option.some.injEq] at hk
      have := congrArg Prod.snd hk
      simp [revS] at this
    | 1 =>
      simp only [iterT, Option.bind_some] at hk
      exact stepT_ne_fst t h c Z hC hk rfl
    | m + 2 =>
      rw [iterT_succ_left] at hk
      cases h1 : stepT t h c Z hC s with
      | none => rw [h1] at hk; simp at hk
      | some s₁ =>
        rw [h1, Option.bind_some] at hk
        simp only [iterT] at hk
        cases h2 : iterT t h c Z hC m s₁ with
        | none => rw [h2] at hk; simp at hk
        | some s₂ =>
          rw [h2, Option.bind_some] at hk
          have hrev := stepT_rev t h c Z hC hk
          rw [revS_revS, h1] at hrev
          have hs2 : s₂ = revS s₁ := by
            have := Option.some.inj hrev
            simpa using congrArg revS this.symm
          rw [hs2] at h2
          exact ih m (by omega) s₁ h2

lemma iterT_same_fst_eq_snd (hC : CanonColor t h c Z) {s₀ s₁ s₂ : V × Bool} {k₁ k₂ : ℕ}
    (h1 : iterT t h c Z hC k₁ s₀ = some s₁) (h2 : iterT t h c Z hC k₂ s₀ = some s₂)
    (hfst : s₁.1 = s₂.1) : s₁.2 = s₂.2 := by
  by_contra hne
  have hle_or : k₁ ≤ k₂ ∨ k₂ ≤ k₁ := le_total k₁ k₂
  rcases hle_or with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [iterT_add, h1, Option.bind_some] at h2
    have hrev : s₂ = revS s₁ :=
      Prod.ext hfst.symm (by cases h1b : s₁.2 <;> cases h2b : s₂.2 <;> simp_all [revS])
    rw [hrev] at h2
    exact iterT_ne_rev t h c Z hC d s₁ h2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [iterT_add, h2, Option.bind_some] at h1
    have hrev : s₁ = revS s₂ :=
      Prod.ext hfst (by cases h1b : s₁.2 <;> cases h2b : s₂.2 <;> simp_all [revS])
    rw [hrev] at h1
    exact iterT_ne_rev t h c Z hC d s₂ h1

lemma iterT_reachH (hC : CanonColor t h c Z) {s₀ s : V × Bool} {k : ℕ}
    (hk : iterT t h c Z hC k s₀ = some s) : ReachH t h c s₀.1 s.1 := by
  induction k generalizing s with
  | zero =>
    simp only [iterT, Option.some.injEq] at hk
    rw [hk]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    simp only [iterT] at hk
    cases hm : iterT t h c Z hC k s₀ with
    | none => rw [hm] at hk; simp at hk
    | some sm =>
      rw [hm, Option.bind_some] at hk
      exact Relation.ReflTransGen.tail (ih hm) (stepT_adjH t h c Z hC hk)

lemma iterT_flowPart (hC : CanonColor t h c Z) {A : Finset V} (hA : FlowPart t h c A)
    {s₀ s : V × Bool} {k : ℕ} (hk : iterT t h c Z hC k s₀ = some s) :
    (s.1 ∈ A ↔ s₀.1 ∈ A) ↔ s.2 = s₀.2 := by
  induction k generalizing s with
  | zero =>
    simp only [iterT, Option.some.injEq] at hk
    subst hk; simp
  | succ k ih =>
    simp only [iterT] at hk
    cases hm : iterT t h c Z hC k s₀ with
    | none => rw [hm] at hk; simp at hk
    | some sm =>
      rw [hm, Option.bind_some] at hk
      have h1 := ih hm
      have hsnd := stepT_snd t h c Z hC hk
      have hadj := stepT_adjH t h c Z hC hk
      have hflip : ¬ (sm.1 ∈ A ↔ s.1 ∈ A) := by
        rcases hadj with ⟨e, hce, ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩⟩
        · rw [← h1e, ← h2e]; exact hA e hce
        · rw [← h1e, ← h2e]; intro hx; exact hA e hce hx.symm
      rw [hsnd]
      cases hb1 : sm.2 <;> cases hb0 : s₀.2 <;> simp_all <;> tauto

lemma iterT_cancel_left (hC : CanonColor t h c Z) {s₀ : V × Bool} {i j : ℕ}
    (hij : i ≤ j) {s : V × Bool}
    (hi : iterT t h c Z hC i s₀ = some s) (hj : iterT t h c Z hC j s₀ = some s) :
    iterT t h c Z hC (j - i) s₀ = some s₀ := by
  induction i generalizing j s with
  | zero =>
    simp only [iterT, Option.some.injEq] at hi
    subst hi; simpa using hj
  | succ i ih =>
    have hj1 : 1 ≤ j := by omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
    simp only [iterT] at hi hj
    cases hpi : iterT t h c Z hC i s₀ with
    | none => rw [hpi] at hi; simp at hi
    | some si =>
      cases hpj : iterT t h c Z hC j' s₀ with
      | none => rw [hpj] at hj; simp at hj
      | some sj =>
        rw [hpi, Option.bind_some] at hi
        rw [hpj, Option.bind_some] at hj
        have heq : si = sj := stepT_inj t h c Z hC hi hj
        subst heq
        have hsub : j' + 1 - (i + 1) = j' - i := by omega
        rw [hsub]
        exact ih (by omega) hpi hpj

lemma iterT_z_terminates (hC : CanonColor t h c Z) {z : V} (hz : z ∈ Z) :
    ∃ m : ℕ, ∃ z' ∈ Z, iterT t h c Z hC m (z, false) = some (z', true) := by
  by_contra hnone
  push_neg at hnone
  have hall : ∀ k : ℕ, ∃ s : V × Bool, iterT t h c Z hC k (z, false) = some s := by
    intro k
    induction k with
    | zero => exact ⟨(z, false), rfl⟩
    | succ k ih =>
      obtain ⟨⟨v, b⟩, hv⟩ := ih
      cases b
      · exact ⟨(f1 t h c Z hC v, true), by simp [iterT, hv, stepT]⟩
      · have hvZ : v ∉ Z := fun hv' => hnone k v hv' hv
        exact ⟨(f2 t h c Z hC v, false), by simp [iterT, hv, stepT, hvZ]⟩
  let g : ℕ → V × Bool := fun k => Classical.choose (hall k)
  have hg : ∀ k, iterT t h c Z hC k (z, false) = some (g k) :=
    fun k => Classical.choose_spec (hall k)
  have hnotinj : ¬ Function.Injective g := fun hinj =>
    @not_finite ℕ inferInstance (Finite.of_injective g hinj)
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hlt : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  have hret := iterT_cancel_left t h c Z hC hlt.le (hg i) (by rw [hij_eq]; exact hg j)
  have hpos : 1 ≤ j - i := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hpos
  rw [hd] at hret
  simp only [iterT] at hret
  cases hp : iterT t h c Z hC d (z, false) with
  | none => rw [hp] at hret; simp at hret
  | some sd =>
    rw [hp, Option.bind_some] at hret
    exact stepT_output_false_notMem_Z t h c Z hC hret hz

lemma iterT_z_covers_component (hC : CanonColor t h c Z) {z : V} (hz : z ∈ Z)
    {v : V} (hv : ReachH t h c z v) :
    ∃ k b, iterT t h c Z hC k (z, false) = some (v, b) := by
  induction hv with
  | refl => exact ⟨0, false, rfl⟩
  | tail _ hstep ih =>
    rename_i u w
    obtain ⟨k, b, hk⟩ := ih
    obtain ⟨b', hb'⟩ := (adjH_iff_stepT t h c Z hC).mp hstep
    by_cases hbb : b' = b
    · subst hbb
      refine ⟨k + 1, !b', ?_⟩
      simp [iterT, hk, hb']
    · have hbn : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hbn
      have hrev := stepT_rev t h c Z hC hb'
      simp only [revS, Bool.not_not] at hrev
      cases k with
      | zero =>
        simp only [iterT, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact (stepT_output_false_notMem_Z t h c Z hC hrev hz).elim
      | succ k' =>
        simp only [iterT] at hk
        cases hp : iterT t h c Z hC k' (z, false) with
        | none => rw [hp] at hk; simp at hk
        | some sp =>
          rw [hp, Option.bind_some] at hk
          have heq := stepT_inj t h c Z hC hk hrev
          exact ⟨k', !b, by rw [← heq]; exact hp⟩

lemma iterT_cycle_periodic (hC : CanonColor t h c Z) {x : V}
    (hnoZ : ∀ v : V, ReachH t h c x v → v ∉ Z) :
    ∃ L > 0, iterT t h c Z hC L (x, false) = some (x, false) := by
  have hall : ∀ k : ℕ, ∃ s : V × Bool, iterT t h c Z hC k (x, false) = some s := by
    intro k
    induction k with
    | zero => exact ⟨(x, false), rfl⟩
    | succ k ih =>
      obtain ⟨⟨u, b⟩, hu⟩ := ih
      cases b
      · exact ⟨(f1 t h c Z hC u, true), by simp [iterT, hu, stepT]⟩
      · have huZ : u ∉ Z := hnoZ u (iterT_reachH t h c Z hC hu)
        exact ⟨(f2 t h c Z hC u, false), by simp [iterT, hu, stepT, huZ]⟩
  let g : ℕ → V × Bool := fun k => Classical.choose (hall k)
  have hg : ∀ k, iterT t h c Z hC k (x, false) = some (g k) :=
    fun k => Classical.choose_spec (hall k)
  have hnotinj : ¬ Function.Injective g := fun hinj =>
    @not_finite ℕ inferInstance (Finite.of_injective g hinj)
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  rcases lt_or_gt_of_ne hij_ne with hlt | hlt
  · exact ⟨j - i, by omega, iterT_cancel_left t h c Z hC hlt.le (hg i) (by rw [hij_eq]; exact hg j)⟩
  · exact ⟨i - j, by omega, iterT_cancel_left t h c Z hC hlt.le (hg j) (by rw [← hij_eq]; exact hg i)⟩

lemma iterT_cycle_covers_component (hC : CanonColor t h c Z) {x : V}
    (hnoZ : ∀ v : V, ReachH t h c x v → v ∉ Z)
    {v : V} (hv : ReachH t h c x v) :
    ∃ k b, iterT t h c Z hC k (x, false) = some (v, b) := by
  obtain ⟨L, hLpos, hL⟩ := iterT_cycle_periodic t h c Z hC hnoZ
  induction hv with
  | refl => exact ⟨0, false, rfl⟩
  | tail _ hstep ih =>
    rename_i u w
    obtain ⟨k, b, hk⟩ := ih
    obtain ⟨b', hb'⟩ := (adjH_iff_stepT t h c Z hC).mp hstep
    by_cases hbb : b' = b
    · subst hbb
      refine ⟨k + 1, !b', ?_⟩
      simp [iterT, hk, hb']
    · have hbn : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hbn
      have hrev := stepT_rev t h c Z hC hb'
      simp only [revS, Bool.not_not] at hrev
      cases k with
      | zero =>
        simp only [iterT, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        obtain ⟨L', hL'⟩ := Nat.exists_eq_add_of_le' hLpos
        rw [hL'] at hL
        simp only [iterT] at hL
        cases hp : iterT t h c Z hC L' (x, false) with
        | none => rw [hp] at hL; simp at hL
        | some sp =>
          rw [hp, Option.bind_some] at hL
          have heq := stepT_inj t h c Z hC hL hrev
          exact ⟨L', true, by simpa [heq] using hp⟩
      | succ k' =>
        simp only [iterT] at hk
        cases hp : iterT t h c Z hC k' (x, false) with
        | none => rw [hp] at hk; simp at hk
        | some sp =>
          rw [hp, Option.bind_some] at hk
          have heq := stepT_inj t h c Z hC hk hrev
          exact ⟨k', !b, by rw [← heq]; exact hp⟩

lemma exists_flowPart (hC : CanonColor t h c Z) : ∃ A : Finset V, FlowPart t h c A := by
  classical
  by_cases hV : Nonempty V
  · haveI : Nonempty V := hV
    let comp : V → Finset V := fun v => Finset.univ.filter (fun u => ReachH t h c v u)
    have hcomp_eq : ∀ u v, ReachH t h c u v → comp u = comp v := by
      intro u v huv
      ext w
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun huw => Relation.ReflTransGen.trans (reachH_symm t h c huv) huw,
             fun hvw => Relation.ReflTransGen.trans huv hvw⟩
    let baseOf : Finset V → V := fun C =>
      if hZ : (C ∩ Z).Nonempty then Classical.choose hZ
      else if hCne : C.Nonempty then Classical.choose hCne
      else Classical.arbitrary V
    let base : V → V := fun v => baseOf (comp v)
    have hbase_mem : ∀ v, base v ∈ comp v := by
      intro v
      dsimp only [base, baseOf]
      by_cases hZ : (comp v ∩ Z).Nonempty
      · rw [dif_pos hZ]
        exact (Finset.mem_inter.mp (Classical.choose_spec hZ)).1
      · rw [dif_neg hZ]
        have hne : (comp v).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
        rw [dif_pos hne]
        exact Classical.choose_spec hne
    have hbase_reach : ∀ v, ReachH t h c (base v) v := fun v =>
      reachH_symm t h c (Finset.mem_filter.mp (hbase_mem v)).2
    have hbase_covers : ∀ v, ∃ k b, iterT t h c Z hC k (base v, false) = some (v, b) := by
      intro v
      by_cases hZ : (comp v ∩ Z).Nonempty
      · have hbz : base v ∈ Z := by
          dsimp only [base, baseOf]; rw [dif_pos hZ]
          exact (Finset.mem_inter.mp (Classical.choose_spec hZ)).2
        exact iterT_z_covers_component t h c Z hC hbz (hbase_reach v)
      · have hnoZ : ∀ w, ReachH t h c (base v) w → w ∉ Z := by
          intro w hbw hwZ
          have hvw : ReachH t h c v w := Relation.ReflTransGen.trans (reachH_symm t h c (hbase_reach v)) hbw
          exact hZ ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, hwZ⟩⟩
        exact iterT_cycle_covers_component t h c Z hC hnoZ (hbase_reach v)
    let A : Finset V := Finset.univ.filter (fun v => ∃ k, iterT t h c Z hC k (base v, false) = some (v, false))
    refine ⟨A, ?_⟩
    intro e hce
    have hadj : AdjH t h c (t e) (h e) := ⟨e, hce, Or.inl ⟨rfl, rfl⟩⟩
    have hreach : ReachH t h c (t e) (h e) := Relation.ReflTransGen.single hadj
    have hbeq : base (t e) = base (h e) := congrArg baseOf (hcomp_eq (t e) (h e) hreach)
    obtain ⟨k₁, b₁, hk₁⟩ := hbase_covers (t e)
    obtain ⟨k₂, b₂, hk₂⟩ := hbase_covers (h e)
    rw [← hbeq] at hk₂
    obtain ⟨b', hb'⟩ := (adjH_iff_stepT t h c Z hC).mp hadj
    have hb2_eq : b₂ = !b₁ := by
      by_cases hbb : b' = b₁
      · subst hbb
        have hstep : iterT t h c Z hC (k₁ + 1) (base (t e), false) = some (h e, !b') := by
          simp [iterT, hk₁, hb']
        exact (iterT_same_fst_eq_snd t h c Z hC hk₂ hstep rfl)
      · have hbn : b' = !b₁ := by cases b₁ <;> cases b' <;> simp_all
        subst hbn
        simp only [Bool.not_not] at hb'
        by_contra hne
        have hb21 : b₂ = b₁ := by cases b₁ <;> cases b₂ <;> simp_all
        subst hb21
        cases k₂ with
        | zero =>
          simp only [iterT, Option.some.injEq, Prod.mk.injEq] at hk₂
          obtain ⟨hx0, hb2f⟩ := hk₂
          rw [← hb2f] at hb' hk₁
          rw [← hx0] at hb'
          by_cases hZ : (comp (t e) ∩ Z).Nonempty
          · have hbz : base (t e) ∈ Z := by
              dsimp only [base, baseOf]; rw [dif_pos hZ]
              exact (Finset.mem_inter.mp (Classical.choose_spec hZ)).2
            exact stepT_output_false_notMem_Z t h c Z hC hb' hbz
          · have hnoZ : ∀ w, ReachH t h c (base (t e)) w → w ∉ Z := by
              intro w hbw hwZ
              have hvw : ReachH t h c (t e) w :=
                Relation.ReflTransGen.trans (reachH_symm t h c (hbase_reach (t e))) hbw
              exact hZ ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, hwZ⟩⟩
            obtain ⟨L, hLpos, hL⟩ := iterT_cycle_periodic t h c Z hC hnoZ
            obtain ⟨L', hL'⟩ := Nat.exists_eq_add_of_le' hLpos
            rw [hL'] at hL
            simp only [iterT] at hL
            cases hp : iterT t h c Z hC L' (base (t e), false) with
            | none => rw [hp] at hL; simp at hL
            | some sp =>
              rw [hp, Option.bind_some] at hL
              have hsp := stepT_inj t h c Z hC hL hb'
              rw [hsp] at hp
              have hbad := iterT_same_fst_eq_snd t h c Z hC hk₁ hp rfl
              simp at hbad
        | succ k₂' =>
          simp only [iterT] at hk₂
          cases hp : iterT t h c Z hC k₂' (base (t e), false) with
          | none => rw [hp] at hk₂; simp at hk₂
          | some sp =>
            rw [hp, Option.bind_some] at hk₂
            have hsp := stepT_inj t h c Z hC hk₂ hb'
            rw [hsp] at hp
            have hbad := iterT_same_fst_eq_snd t h c Z hC hk₁ hp rfl
            cases b₂ <;> simp at hbad
    have htA : t e ∈ A ↔ b₁ = false := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        exact (iterT_same_fst_eq_snd t h c Z hC hk₁ hk rfl)
      · rintro rfl; exact ⟨k₁, hk₁⟩
    have hhA : h e ∈ A ↔ b₂ = false := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ← hbeq]
      constructor
      · rintro ⟨k, hk⟩
        exact (iterT_same_fst_eq_snd t h c Z hC hk₂ hk rfl)
      · rintro rfl; exact ⟨k₂, hk₂⟩
    rw [htA, hhA, hb2_eq]
    cases b₁ <;> simp
  · refine ⟨∅, fun e _ => (hV ⟨t e⟩).elim⟩

lemma card_eq_compl_of_flowPart (hC : CanonColor t h c Z) {A : Finset V} (hA : FlowPart t h c A) :
    A.card = ((Finset.univ : Finset V) \ A).card := by
  have hflip : ∀ v : V, v ∈ A ↔ f1 t h c Z hC v ∉ A := by
    intro v
    obtain ⟨e, hce, hth⟩ := f1_spec t h c Z hC v
    have hf := hA e (Or.inl hce)
    rcases hth with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · rw [← hb]; tauto
    · rw [← hb]; tauto
  refine Finset.card_bij (fun v _ => f1 t h c Z hC v) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hflip v).mp hv⟩
  · intro v₁ _ v₂ _ heq
    have := congrArg (f1 t h c Z hC) heq
    simpa [f1_invol] using this
  · intro w hw
    have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
    refine ⟨f1 t h c Z hC w, ?_, f1_invol t h c Z hC w⟩
    rw [hflip, f1_invol]
    exact hwA

lemma z_pairing_of_flowPart (hC : CanonColor t h c Z) {A : Finset V} (hA : FlowPart t h c A)
    {z : V} (hz : z ∈ Z) :
    ∃ z' ∈ Z, z' ≠ z ∧ ReachH t h c z z' ∧ ¬ (z ∈ A ↔ z' ∈ A) ∧
      ∀ u ∈ Z, ReachH t h c z u → u = z ∨ u = z' := by
  obtain ⟨m, z', hz'Z, hm⟩ := iterT_z_terminates t h c Z hC hz
  refine ⟨z', hz'Z, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    exact iterT_ne_rev t h c Z hC m (z', false) hm
  · exact iterT_reachH t h c Z hC hm
  · have hfp := iterT_flowPart t h c Z hC hA hm
    simp only [Bool.true_eq_false, iff_false] at hfp
    intro hiff; exact hfp hiff.symm
  · intro u huZ hzu
    obtain ⟨k, b, hk⟩ := iterT_z_covers_component t h c Z hC hz hzu
    cases b
    · cases k with
      | zero =>
        simp only [iterT, Option.some.injEq, Prod.mk.injEq] at hk
        exact Or.inl hk.1.symm
      | succ k' =>
        simp only [iterT] at hk
        cases hp : iterT t h c Z hC k' (z, false) with
        | none => rw [hp] at hk; simp at hk
        | some sp =>
          rw [hp, Option.bind_some] at hk
          exact (stepT_output_false_notMem_Z t h c Z hC hk huZ).elim
    · rcases lt_trichotomy k m with hlt | rfl | hgt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ m by omega)
        rw [show k + 1 + d = k + (d + 1) by omega, iterT_add, hk, Option.bind_some,
            iterT_succ_left] at hm
        simp [stepT, huZ] at hm
      · rw [hk] at hm
        exact Or.inr (congrArg Prod.fst (Option.some.inj hm))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ k by omega)
        rw [show m + 1 + d = m + (d + 1) by omega, iterT_add, hm, Option.bind_some,
            iterT_succ_left] at hk
        simp [stepT, hz'Z] at hk

lemma flowPart_switch (hC : CanonColor t h c Z) {A : Finset V} (hA : FlowPart t h c A) (z : V) :
    FlowPart t h c ((Finset.univ : Finset V).filter (fun v : V => if ReachH t h c z v then v ∉ A else v ∈ A)) := by
  intro e hce
  have hadj : AdjH t h c (t e) (h e) := ⟨e, hce, Or.inl ⟨rfl, rfl⟩⟩
  have hiff : ReachH t h c z (t e) ↔ ReachH t h c z (h e) :=
    ⟨fun ht => Relation.ReflTransGen.tail ht hadj,
     fun hh => Relation.ReflTransGen.tail hh (adjH_symm t h c hadj)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hr : ReachH t h c z (t e)
  · have hr' : ReachH t h c z (h e) := hiff.mp hr
    simp only [hr, hr', ↓reduceIte]
    have := hA e hce; tauto
  · have hr' : ¬ ReachH t h c z (h e) := fun hh => hr (hiff.mpr hh)
    simp only [hr, hr', ↓reduceIte]
    exact hA e hce

/-! ### Part 3: Double Counting for Cut Bounds and Parities -/

lemma handshaking_filter (P : E → Prop) [DecidablePred P] (S : Finset V) :
    ∑ v ∈ S, (((Finset.univ : Finset E).filter (fun e => P e ∧ t e = v)).card +
              ((Finset.univ : Finset E).filter (fun e => P e ∧ h e = v)).card) =
      2 * ((Finset.univ : Finset E).filter (fun e => P e ∧ t e ∈ S ∧ h e ∈ S)).card +
      ((Cut t h S).filter P).card := by
  classical
  have h1 : ∀ f : E → V,
      ∑ v ∈ S, ((Finset.univ : Finset E).filter (fun e => P e ∧ f e = v)).card =
      ∑ e : E, if P e ∧ f e ∈ S then 1 else 0 := by
    intro f
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hp : P e
    · by_cases hf : f e ∈ S
      · simp [hp, hf]
      · simp only [hp, hf, and_false, ↓reduceIte, true_and]
        exact Finset.sum_eq_zero fun v hv => by simp [show f e ≠ v from fun heq => hf (heq ▸ hv)]
    · simp [hp]
  rw [Finset.sum_add_distrib, h1 t, h1 h, ← Finset.sum_add_distrib]
  simp only [Cut, Finset.filter_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [hp, ht, hh]

lemma bipartite_double_count (P : E → Prop) [DecidablePred P] (A S : Finset V)
    (hbip : ∀ e : E, P e → ¬ (t e ∈ A ↔ h e ∈ A)) :
    let degP : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e => P e ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => P e ∧ h e = v)).card
    let mP := ((Finset.univ : Finset E).filter (fun e => P e ∧ t e ∈ S ∧ h e ∈ S)).card
    let cA := ((Cut t h S).filter (fun e => P e ∧ ((t e ∈ S ∧ t e ∈ A) ∨ (h e ∈ S ∧ h e ∈ A)))).card
    let cB := ((Cut t h S).filter (fun e => P e ∧ ((t e ∈ S ∧ t e ∉ A) ∨ (h e ∈ S ∧ h e ∉ A)))).card
    (∑ v ∈ S ∩ A, degP v = mP + cA) ∧
    (∑ v ∈ S \ A, degP v = mP + cB) ∧
    (cA + cB = ((Cut t h S).filter P).card) := by
  classical
  have hsum : ∀ U : Finset V,
      ∑ v ∈ U, (((Finset.univ : Finset E).filter (fun e => P e ∧ t e = v)).card +
                ((Finset.univ : Finset E).filter (fun e => P e ∧ h e = v)).card) =
      ∑ e : E, ((if P e ∧ t e ∈ U then 1 else 0) + (if P e ∧ h e ∈ U then 1 else 0)) := by
    intro U
    rw [Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∀ f : E → V,
        ∑ v ∈ U, ((Finset.univ : Finset E).filter (fun e => P e ∧ f e = v)).card =
        ∑ e : E, if P e ∧ f e ∈ U then 1 else 0 := by
      intro f
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hp : P e
      · by_cases hf : f e ∈ U
        · simp [hp, hf]
        · simp only [hp, hf, and_false, ↓reduceIte, true_and]
          exact Finset.sum_eq_zero fun v hv => by simp [show f e ≠ v from fun heq => hf (heq ▸ hv)]
      · simp [hp]
    rw [Finset.sum_add_distrib, h1 t, h1 h, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hsum (S ∩ A)]
    simp only [Cut, Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hp : P e
    · have hne := hbip e hp
      by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S <;>
        by_cases htA : t e ∈ A <;> by_cases hhA : h e ∈ A <;> simp_all
    · simp [hp]
  · dsimp only
    rw [hsum (S \ A)]
    simp only [Cut, Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hp : P e
    · have hne := hbip e hp
      by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S <;>
        by_cases htA : t e ∈ A <;> by_cases hhA : h e ∈ A <;> simp_all
    · simp [hp]
  · simp only [Cut, Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hp : P e <;> by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S <;>
      by_cases htA : t e ∈ A <;> by_cases hhA : h e ∈ A <;> simp_all

lemma cut_basic_bounds (hDeg : ∀ v : V, Deg t h v = 3) (hC : CanonColor t h c Z)
    {A : Finset V} (hA : FlowPart t h c A) (S : Finset V) :
    let d : ℤ := ((Cut t h S).card : ℤ)
    let k : ℤ := |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)|
    let q : ℤ := |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)|
    let c1 : ℤ := (((Cut t h S).filter (fun e : E => c e = (1 : Fin 4))).card : ℤ)
    let c2 : ℤ := (((Cut t h S).filter (fun e : E => c e = (2 : Fin 4))).card : ℤ)
    d % 2 = k % 2 ∧ k ≤ c1 ∧ c1 % 2 = k % 2 ∧ k ≤ c2 + q ∧ (c2 + q) % 2 = k % 2 := by
  classical
  dsimp only
  -- 1. d % 2 = k % 2
  have hhand := handshaking_filter t h (fun _ => True) S
  have hdeg_sum : ∑ v ∈ S, (((Finset.univ : Finset E).filter (fun e => True ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => True ∧ h e = v)).card) = 3 * S.card := by
    have : ∀ v ∈ S, (((Finset.univ : Finset E).filter (fun e => True ∧ t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => True ∧ h e = v)).card) = 3 := by
      intro v _
      simpa [Deg] using hDeg v
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcut_true : ((Cut t h S).filter (fun _ => True)).card = (Cut t h S).card := by simp
  rw [hdeg_sum, hcut_true] at hhand
  have hSsplit : S.card = (S ∩ A).card + (S \ A).card := (Finset.card_inter_add_card_sdiff S A).symm
  have hd_mod : ((Cut t h S).card : ℤ) % 2 = |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| % 2 := by
    have hZ : (3 : ℤ) * ((S ∩ A).card + (S \ A).card) =
        2 * (((Finset.univ : Finset E).filter (fun e => True ∧ t e ∈ S ∧ h e ∈ S)).card : ℤ) +
        ((Cut t h S).card : ℤ) := by exact_mod_cast (hSsplit ▸ hhand)
    rcases abs_cases (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> omega
  -- 2. Color 1
  obtain ⟨h1A, h1B, h1C⟩ := bipartite_double_count t h (fun e => c e = 1) A S
    (fun e hce => hA e (Or.inl hce))
  have hsum1A : ∑ v ∈ S ∩ A, (((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ h e = v)).card) = (S ∩ A).card := by
    have : ∀ v ∈ S ∩ A, (((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ h e = v)).card) = 1 :=
      fun v _ => hC.1 v
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum1B : ∑ v ∈ S \ A, (((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ h e = v)).card) = (S \ A).card := by
    have : ∀ v ∈ S \ A, (((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ h e = v)).card) = 1 :=
      fun v _ => hC.1 v
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum1A] at h1A
  rw [hsum1B] at h1B
  have hc1_le : |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| ≤
      (((Cut t h S).filter (fun e : E => c e = 1)).card : ℤ) := by
    rcases abs_cases (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> omega
  have hc1_mod : (((Cut t h S).filter (fun e : E => c e = 1)).card : ℤ) % 2 =
      |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| % 2 := by
    rcases abs_cases (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> omega
  -- 3. Color 2
  obtain ⟨h2A, h2B, h2C⟩ := bipartite_double_count t h (fun e => c e = 2) A S
    (fun e hce => hA e (Or.inr hce))
  have hsum2 : ∀ U : Finset V,
      ∑ v ∈ U, (((Finset.univ : Finset E).filter (fun e => c e = 2 ∧ t e = v)).card +
                ((Finset.univ : Finset E).filter (fun e => c e = 2 ∧ h e = v)).card) = (U \ Z).card := by
    intro U
    have hsdiff : U \ Z = U.filter (fun v => v ∉ Z) := by
      ext v; simp [Finset.mem_sdiff, Finset.mem_filter]
    rw [hsdiff, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ Z
    · simp only [hv, not_true_eq_false, ↓reduceIte]
      exact (hC.2.2.1 v hv).1
    · simp only [hv, not_false_eq_true, ↓reduceIte]
      exact (hC.2.1 v hv).1
  rw [hsum2 (S ∩ A)] at h2A
  rw [hsum2 (S \ A)] at h2B
  have hSA_Z : (S ∩ A).card = ((S ∩ Z) ∩ A).card + ((S ∩ A) \ Z).card := by
    have heq : (S ∩ A) ∩ Z = (S ∩ Z) ∩ A := by ext v; simp; tauto
    rw [← heq, Finset.card_inter_add_card_sdiff]
  have hSB_Z : (S \ A).card = ((S ∩ Z) \ A).card + ((S \ A) \ Z).card := by
    have heq : (S \ A) ∩ Z = (S ∩ Z) \ A := by ext v; simp; tauto
    rw [← heq, Finset.card_inter_add_card_sdiff]
  have hc2_le : |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| ≤
      (((Cut t h S).filter (fun e : E => c e = 2)).card : ℤ) +
      |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)| := by
    rcases abs_cases (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases abs_cases ((((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)) with ⟨hqb, _⟩ | ⟨hqb, _⟩ <;>
    omega
  have hc2_mod : ((((Cut t h S).filter (fun e : E => c e = 2)).card : ℤ) +
      |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)|) % 2 =
      |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| % 2 := by
    rcases abs_cases (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases abs_cases ((((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)) with ⟨hqb, _⟩ | ⟨hqb, _⟩ <;>
    omega
  exact ⟨hd_mod, hc1_le, hc1_mod, hc2_le, hc2_mod⟩

/-! ### Part 4: Forest-Cut Impossibility Law -/

def AdjIn (F : Finset E) (x y : V) : Prop :=
  ∃ e ∈ F, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)

def ReachIn (F : Finset E) (x y : V) : Prop :=
  Relation.ReflTransGen (AdjIn t h F) x y

lemma adjIn_symm {F : Finset E} {x y : V} (hxy : AdjIn t h F x y) : AdjIn t h F y x := by
  rcases hxy with ⟨e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, heF, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩

lemma reachIn_symm {F : Finset E} {x y : V} (hxy : ReachIn t h F x y) : ReachIn t h F y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjIn_symm t h hstep) ih

lemma reachIn_mono {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂) {x y : V}
    (hxy : ReachIn t h F₁ x y) : ReachIn t h F₂ x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, hth⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hth⟩

lemma reachIn_boundary (F : Finset E) {u w : V} (huw : ReachIn t h F u w) :
    ∃ g : E → ZMod 2, (∀ e : E, g e ≠ 0 → e ∈ F) ∧
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) =
        (if u = v then (1 : ZMod 2) else 0) + (if w = v then (1 : ZMod 2) else 0) := by
  induction huw with
  | refl =>
    refine ⟨fun _ => 0, fun _ h0 => (h0 rfl).elim, fun v => ?_⟩
    simp only [ite_self, add_zero, Finset.sum_const_zero]
    by_cases huv : u = v <;> simp [huv]
    decide
  | @tail x y _ hstep ih =>
    obtain ⟨g, hgsupp, hgbd⟩ := ih
    rcases hstep with ⟨e₀, he₀F, hxy⟩
    let δ : E → ZMod 2 := fun e => if e = e₀ then 1 else 0
    refine ⟨fun e => g e + δ e, ?_, ?_⟩
    · intro e hne
      dsimp only at hne
      by_cases he : e = e₀
      · exact he ▸ he₀F
      · have : δ e = 0 := if_neg he
        rw [this, add_zero] at hne
        exact hgsupp e hne
    · intro v
      have hsplit : ∀ e : E,
          ((if t e = v then g e + δ e else (0 : ZMod 2)) +
           (if h e = v then g e + δ e else (0 : ZMod 2))) =
          ((if t e = v then g e else 0) + (if h e = v then g e else 0)) +
          ((if t e = v then δ e else 0) + (if h e = v then δ e else 0)) := by
        intro e
        by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh] <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hgbd v]
      have hδsum : (∑ e : E, ((if t e = v then δ e else (0 : ZMod 2)) +
          (if h e = v then δ e else (0 : ZMod 2)))) =
          (if x = v then (1 : ZMod 2) else 0) + (if y = v then (1 : ZMod 2) else 0) := by
        have h1 : ∀ e : E, e ≠ e₀ →
            ((if t e = v then δ e else (0 : ZMod 2)) +
             (if h e = v then δ e else (0 : ZMod 2))) = 0 := by
          intro e hne; simp [δ, hne]
        rw [Finset.sum_eq_single e₀ (fun e _ hne => h1 e hne) (fun hne => (hne (Finset.mem_univ _)).elim)]
        simp only [δ, ↓reduceIte]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · ring
      rw [hδsum]
      have hcancel : (if x = v then (1 : ZMod 2) else 0) + (if x = v then (1 : ZMod 2) else 0) = 0 := by
        by_cases hx : x = v <;> simp [hx]
        decide
      calc (if u = v then (1 : ZMod 2) else 0) + (if x = v then 1 else 0) +
            ((if x = v then 1 else 0) + (if y = v then 1 else 0))
          = (if u = v then (1 : ZMod 2) else 0) +
            ((if x = v then 1 else 0) + (if x = v then 1 else 0)) +
            (if y = v then 1 else 0) := by ring
        _ = (if u = v then (1 : ZMod 2) else 0) + (if y = v then 1 else 0) := by rw [hcancel, add_zero]

lemma not_reachIn_of_no_cycle {S : Finset V} (hnc : ¬ HasCycle t h S)
    {F : Finset E} (hFin : ∀ e ∈ F, t e ∈ S ∧ h e ∈ S)
    {e₀ : E} (he₀S : t e₀ ∈ S ∧ h e₀ ∈ S) (he₀F : e₀ ∉ F) :
    ¬ ReachIn t h F (t e₀) (h e₀) := by
  intro hreach
  obtain ⟨g, hgsupp, hgbd⟩ := reachIn_boundary t h F hreach
  let δ : E → ZMod 2 := fun e => if e = e₀ then 1 else 0
  let g' : E → ZMod 2 := fun e => g e + δ e
  apply hnc
  refine ⟨g', ⟨e₀, ?_⟩, ?_, ?_⟩
  · have hg0 : g e₀ = 0 := by
      by_contra hne; exact he₀F (hgsupp e₀ hne)
    simp [g', δ, hg0]
  · intro e hne
    by_cases he : e = e₀
    · exact he ▸ he₀S
    · have : δ e = 0 := if_neg he
      rw [show g' e = g e + δ e from rfl, this, add_zero] at hne
      exact hFin e (hgsupp e hne)
  · intro v
    have hsplit : ∀ e : E,
        ((if t e = v then g' e else (0 : ZMod 2)) +
         (if h e = v then g' e else (0 : ZMod 2))) =
        ((if t e = v then g e else 0) + (if h e = v then g e else 0)) +
        ((if t e = v then δ e else 0) + (if h e = v then δ e else 0)) := by
      intro e
      by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [g', ht, hh] <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hgbd v]
    have hδsum : (∑ e : E, ((if t e = v then δ e else (0 : ZMod 2)) +
        (if h e = v then δ e else (0 : ZMod 2)))) =
        (if t e₀ = v then (1 : ZMod 2) else 0) + (if h e₀ = v then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_eq_single e₀ (fun e _ hne => by simp [δ, hne])
          (fun hne => (hne (Finset.mem_univ _)).elim)]
      simp [δ]
    rw [hδsum]
    have ht0 : (if t e₀ = v then (1 : ZMod 2) else 0) + (if t e₀ = v then (1 : ZMod 2) else 0) = 0 := by
      by_cases ht : t e₀ = v <;> simp [ht]; decide
    have hh0 : (if h e₀ = v then (1 : ZMod 2) else 0) + (if h e₀ = v then (1 : ZMod 2) else 0) = 0 := by
      by_cases hh : h e₀ = v <;> simp [hh]; decide
    calc (if t e₀ = v then (1 : ZMod 2) else 0) + (if h e₀ = v then 1 else 0) +
          ((if t e₀ = v then 1 else 0) + (if h e₀ = v then 1 else 0))
        = ((if t e₀ = v then (1 : ZMod 2) else 0) + (if t e₀ = v then 1 else 0)) +
          ((if h e₀ = v then 1 else 0) + (if h e₀ = v then 1 else 0)) := by ring
      _ = 0 := by rw [ht0, hh0, add_zero]

lemma reachIn_insert_iff {F : Finset E} {e₀ : E} {x y : V} :
    ReachIn t h (insert e₀ F) x y ↔
      ReachIn t h F x y ∨
      (ReachIn t h F x (t e₀) ∧ ReachIn t h F (h e₀) y) ∨
      (ReachIn t h F x (h e₀) ∧ ReachIn t h F (t e₀) y) := by
  constructor
  · intro hxy
    induction hxy with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail u w _ hstep ih =>
      rcases hstep with ⟨e, he, hth⟩
      rcases Finset.mem_insert.mp he with rfl | heF
      · rcases hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · have huw : AdjIn t h F u w := ⟨e, heF, hth⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.ReflTransGen.tail h1 huw)
        · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.tail h2 huw⟩)
        · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.tail h2 huw⟩)
  · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachIn_mono t h (Finset.subset_insert e₀ F) h1
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.tail (reachIn_mono t h (Finset.subset_insert e₀ F) h1)
          ⟨e₀, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩)
        (reachIn_mono t h (Finset.subset_insert e₀ F) h2)
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.tail (reachIn_mono t h (Finset.subset_insert e₀ F) h1)
          ⟨e₀, Finset.mem_insert_self _ _, Or.inr ⟨rfl, rfl⟩⟩)
        (reachIn_mono t h (Finset.subset_insert e₀ F) h2)

lemma forest_card_add_comps (S : Finset V) (hnc : ¬ HasCycle t h S) (F : Finset E)
    (hFin : ∀ e ∈ F, t e ∈ S ∧ h e ∈ S) :
    F.card + (S.image (fun v => S.filter (fun u => ReachIn t h F v u))).card = S.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_add]
    have hinj : Set.InjOn (fun v => S.filter (fun u => ReachIn t h ∅ v u)) (S : Set V) := by
      intro x hx y hy heq
      have hxin : x ∈ S.filter (fun u => ReachIn t h ∅ x u) :=
        Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
      dsimp only at heq
      rw [heq] at hxin
      have hreach := (Finset.mem_filter.mp hxin).2
      cases hreach with
      | refl => rfl
      | tail _ hstep =>
        rcases hstep with ⟨e, he, _⟩
        exact (Finset.notMem_empty e he).elim
    exact Finset.card_image_of_injOn hinj
  | @insert e₀ F' he₀F' ih =>
    have hF'in : ∀ e ∈ F', t e ∈ S ∧ h e ∈ S := fun e he => hFin e (Finset.mem_insert_of_mem he)
    have he₀S : t e₀ ∈ S ∧ h e₀ ∈ S := hFin e₀ (Finset.mem_insert_self _ _)
    have hih := ih hF'in
    have hnotr : ¬ ReachIn t h F' (t e₀) (h e₀) :=
      not_reachIn_of_no_cycle t h hnc hF'in he₀S he₀F'
    let compF' : V → Finset V := fun v => S.filter (fun u => ReachIn t h F' v u)
    let compF : V → Finset V := fun v => S.filter (fun u => ReachIn t h (insert e₀ F') v u)
    let C1 := compF' (t e₀)
    let C2 := compF' (h e₀)
    have hC1_mem : C1 ∈ S.image compF' := Finset.mem_image.mpr ⟨t e₀, he₀S.1, rfl⟩
    have hC2_mem : C2 ∈ S.image compF' := Finset.mem_image.mpr ⟨h e₀, he₀S.2, rfl⟩
    have hC1_ne_C2 : C1 ≠ C2 := by
      intro heq
      have hmem : h e₀ ∈ C2 := Finset.mem_filter.mpr ⟨he₀S.2, Relation.ReflTransGen.refl⟩
      rw [← heq] at hmem
      exact hnotr (Finset.mem_filter.mp hmem).2
    have hcompF_val : ∀ v ∈ S, compF v = if v ∈ C1 ∪ C2 then C1 ∪ C2 else compF' v := by
      intro v hvS
      by_cases hv12 : v ∈ C1 ∪ C2
      · rw [if_pos hv12]
        ext u
        simp only [compF, C1, C2, compF', Finset.mem_filter, Finset.mem_union]
        rw [reachIn_insert_iff]
        simp only [C1, C2, compF', Finset.mem_union, Finset.mem_filter] at hv12
        constructor
        · rintro ⟨huS, h1 | ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · rcases hv12 with ⟨_, htv⟩ | ⟨_, hhv⟩
            · exact Or.inl ⟨huS, Relation.ReflTransGen.trans htv h1⟩
            · exact Or.inr ⟨huS, Relation.ReflTransGen.trans hhv h1⟩
          · exact Or.inr ⟨huS, h2⟩
          · exact Or.inl ⟨huS, h2⟩
        · rintro (⟨huS, htu⟩ | ⟨huS, hhu⟩)
          · refine ⟨huS, ?_⟩
            rcases hv12 with ⟨_, htv⟩ | ⟨_, hhv⟩
            · exact Or.inl (Relation.ReflTransGen.trans (reachIn_symm t h htv) htu)
            · exact Or.inr (Or.inr ⟨reachIn_symm t h hhv, htu⟩)
          · refine ⟨huS, ?_⟩
            rcases hv12 with ⟨_, htv⟩ | ⟨_, hhv⟩
            · exact Or.inr (Or.inl ⟨reachIn_symm t h htv, hhu⟩)
            · exact Or.inl (Relation.ReflTransGen.trans (reachIn_symm t h hhv) hhu)
      · rw [if_neg hv12]
        ext u
        simp only [compF, compF', Finset.mem_filter]
        rw [reachIn_insert_iff]
        simp only [C1, C2, compF', Finset.mem_union, Finset.mem_filter, not_or] at hv12
        constructor
        · rintro ⟨huS, h1 | ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact ⟨huS, h1⟩
          · exact (hv12.1 ⟨hvS, reachIn_symm t h h1⟩).elim
          · exact (hv12.2 ⟨hvS, reachIn_symm t h h1⟩).elim
        · rintro ⟨huS, h1⟩
          exact ⟨huS, Or.inl h1⟩
    have himg_eq : S.image compF = insert (C1 ∪ C2) (((S.image compF').erase C1).erase C2) := by
      ext C
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨v, hvS, rfl⟩
        rw [hcompF_val v hvS]
        by_cases hv12 : v ∈ C1 ∪ C2
        · rw [if_pos hv12]; exact Or.inl rfl
        · rw [if_neg hv12]
          refine Or.inr ⟨?_, ?_, v, hvS, rfl⟩
          · intro heq
            have hvC2 : v ∈ C2 := heq ▸ Finset.mem_filter.mpr ⟨hvS, Relation.ReflTransGen.refl⟩
            exact hv12 (Finset.mem_union_right C1 hvC2)
          · intro heq
            have hvC1 : v ∈ C1 := heq ▸ Finset.mem_filter.mpr ⟨hvS, Relation.ReflTransGen.refl⟩
            exact hv12 (Finset.mem_union_left C2 hvC1)
      · rintro (rfl | ⟨hC2ne, hC1ne, v, hvS, rfl⟩)
        · refine ⟨t e₀, he₀S.1, ?_⟩
          rw [hcompF_val (t e₀) he₀S.1, if_pos]
          exact Finset.mem_union_left C2 (Finset.mem_filter.mpr ⟨he₀S.1, Relation.ReflTransGen.refl⟩)
        · refine ⟨v, hvS, ?_⟩
          rw [hcompF_val v hvS, if_neg]
          intro hv12
          rcases Finset.mem_union.mp hv12 with hv1 | hv2
          · apply hC1ne
            have htv := (Finset.mem_filter.mp hv1).2
            ext u; simp only [C1, compF', Finset.mem_filter]
            exact ⟨fun ⟨huS, hvu⟩ => ⟨huS, Relation.ReflTransGen.trans htv hvu⟩,
                   fun ⟨huS, htu⟩ => ⟨huS, Relation.ReflTransGen.trans (reachIn_symm t h htv) htu⟩⟩
          · apply hC2ne
            have hhv := (Finset.mem_filter.mp hv2).2
            ext u; simp only [C2, compF', Finset.mem_filter]
            exact ⟨fun ⟨huS, hvu⟩ => ⟨huS, Relation.ReflTransGen.trans hhv hvu⟩,
                   fun ⟨huS, hhu⟩ => ⟨huS, Relation.ReflTransGen.trans (reachIn_symm t h hhv) hhu⟩⟩
    have hnotmem : C1 ∪ C2 ∉ ((S.image compF').erase C1).erase C2 := by
      intro hmem
      obtain ⟨_, hne1, v, hvS, heq⟩ := by
        simpa [Finset.mem_erase, Finset.mem_image] using hmem
      have ht_in : t e₀ ∈ compF' v := by
        rw [heq]; exact Finset.mem_union_left C2 (Finset.mem_filter.mpr ⟨he₀S.1, Relation.ReflTransGen.refl⟩)
      have hvt := (Finset.mem_filter.mp ht_in).2
      have hvc : compF' v = C1 := by
        ext u; simp only [C1, compF', Finset.mem_filter]
        exact ⟨fun ⟨huS, hvu⟩ => ⟨huS, Relation.ReflTransGen.trans (reachIn_symm t h hvt) hvu⟩,
               fun ⟨huS, htu⟩ => ⟨huS, Relation.ReflTransGen.trans hvt htu⟩⟩
      exact hne1 (Finset.union_eq_left.mp (heq.symm.trans hvc))
    have hcard_img : (S.image compF).card + 1 = (S.image compF').card := by
      rw [himg_eq, Finset.card_insert_of_notMem hnotmem]
      have hC2_er : C2 ∈ (S.image compF').erase C1 := Finset.mem_erase.mpr ⟨hC1_ne_C2.symm, hC2_mem⟩
      have h1 := Finset.card_erase_add_one hC2_er
      have h2 := Finset.card_erase_add_one hC1_mem
      omega
    dsimp only [compF, compF'] at hcard_img
    rw [Finset.card_insert_of_notMem he₀F']
    omega

lemma no_cycle_implies_cut_bound (hDeg : ∀ v : V, Deg t h v = 3) (hC : CanonColor t h c Z)
    {A : Finset V} (hA : FlowPart t h c A) (S : Finset V) (hnc : ¬ HasCycle t h S) :
    5 * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| ≤ 3 * ((Cut t h S).card : ℤ) := by
  classical
  have hbas := cut_basic_bounds t h c Z hDeg hC hA S
  dsimp only at hbas
  obtain ⟨_, hk_c1, _, hk_c2q, _⟩ := hbas
  let F2S : Finset E := (Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ t e ∈ S ∧ h e ∈ S)
  have hF2S_in : ∀ e ∈ F2S, t e ∈ S ∧ h e ∈ S := fun e he => (Finset.mem_filter.mp he).2.2
  have hforest := forest_card_add_comps t h S hnc F2S hF2S_in
  -- Inject S ∩ Z into components of F2S
  have hinjZ : Set.InjOn (fun v => S.filter (fun u => ReachIn t h F2S v u)) ((S ∩ Z : Finset V) : Set V) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁' := Finset.mem_inter.mp hz₁
    have hz₂' := Finset.mem_inter.mp hz₂
    have hmem : z₂ ∈ S.filter (fun u => ReachIn t h F2S z₂ u) :=
      Finset.mem_filter.mpr ⟨hz₂'.1, Relation.ReflTransGen.refl⟩
    dsimp only at heq
    rw [← heq] at hmem
    have hreach : ReachIn t h F2S z₁ z₂ := (Finset.mem_filter.mp hmem).2
    have hF2reach : Relation.ReflTransGen (AdjF2 t h c) z₁ z₂ :=
      @Relation.ReflTransGen.mono V (AdjIn t h F2S) (AdjF2 t h c)
        (fun _ _ ⟨e, heF2, hth⟩ => ⟨e, (Finset.mem_filter.mp heF2).2.1, hth⟩) z₁ z₂ hreach
    exact hC.2.2.2.2 z₁ hz₁'.2 z₂ hz₂'.2 hF2reach
  have hSZ_le_comps : (S ∩ Z).card ≤ (S.image (fun v => S.filter (fun u => ReachIn t h F2S v u))).card := by
    calc (S ∩ Z).card
        = ((S ∩ Z).image (fun v => S.filter (fun u => ReachIn t h F2S v u))).card :=
          (Finset.card_image_of_injOn hinjZ).symm
      _ ≤ (S.image (fun v => S.filter (fun u => ReachIn t h F2S v u))).card :=
          Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_left)
  -- Handshaking for c e ≠ 1 on S
  have hhand2 := handshaking_filter t h (fun e => c e ≠ 1) S
  have hdegF2 : ∀ v : V,
      ((Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ h e = v)).card = 2 := by
    intro v
    have h3 := hDeg v
    have h1 := hC.1 v
    unfold Deg at h3; unfold DegC at h1
    have hst : ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ t e = v)).card =
        ((Finset.univ : Finset E).filter (fun e => t e = v)).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : c e = 1 <;> by_cases ht : t e = v <;> simp [hc, ht]
    have hsh : ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ h e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ h e = v)).card =
        ((Finset.univ : Finset E).filter (fun e => h e = v)).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : c e = 1 <;> by_cases hh : h e = v <;> simp [hc, hh]
    omega
  have hsumF2 : ∑ v ∈ S, (((Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => c e ≠ 1 ∧ h e = v)).card) = 2 * S.card := by
    rw [Finset.sum_congr rfl (fun v _ => hdegF2 v), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsumF2] at hhand2
  have h2SZ_le_dF2 : 2 * (S ∩ Z).card ≤ ((Cut t h S).filter (fun e => c e ≠ 1)).card := by
    change 2 * S.card = 2 * F2S.card + ((Cut t h S).filter (fun e => c e ≠ 1)).card at hhand2
    omega
  have hq_le_SZ : |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)| ≤ ((S ∩ Z).card : ℤ) := by
    have hsp : (S ∩ Z).card = ((S ∩ Z) ∩ A).card + ((S ∩ Z) \ A).card :=
      (Finset.card_inter_add_card_sdiff (S ∩ Z) A).symm
    rcases abs_cases ((((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> omega
  have hc2_le_dF2 : ((Cut t h S).filter (fun e => c e = 2)).card ≤
      ((Cut t h S).filter (fun e => c e ≠ 1)).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨heC, he2⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heC, by rw [he2]; decide⟩
  have hcut_split : ((Cut t h S).filter (fun e => c e = 1)).card +
      ((Cut t h S).filter (fun e => c e ≠ 1)).card = (Cut t h S).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ e ∈ Cut t h S,
        (if c e = 1 then 1 else 0) + (if c e ≠ 1 then 1 else 0) = 1 :=
      fun e _ => by by_cases hc : c e = 1 <;> simp [hc]
    rw [Finset.sum_congr rfl h1]
    simp
  omega

lemma cyclic_of_violating_cut (hDeg : ∀ v : V, Deg t h v = 3) (hC : CanonColor t h c Z)
    {A : Finset V} (hA : FlowPart t h c A) (S : Finset V)
    (hviol : (3 : ℤ) * ((Cut t h S).card : ℤ) < (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)|) :
    HasCycle t h S ∧ HasCycle t h ((Finset.univ : Finset V) \ S) := by
  constructor
  · by_contra hnc
    have := no_cycle_implies_cut_bound t h c Z hDeg hC hA S hnc
    omega
  · by_contra hnc
    have hbound := no_cycle_implies_cut_bound t h c Z hDeg hC hA ((Finset.univ : Finset V) \ S) hnc
    have hcut_eq : Cut t h ((Finset.univ : Finset V) \ S) = Cut t h S := by
      ext e
      simp only [Cut, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
      tauto
    have hbal := card_eq_compl_of_flowPart t h c Z hC hA
    have hA_split : A.card = (S ∩ A).card + (((Finset.univ : Finset V) \ S) ∩ A).card := by
      have hdisj : Disjoint (S ∩ A) (((Finset.univ : Finset V) \ S) ∩ A) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hunion : (S ∩ A) ∪ (((Finset.univ : Finset V) \ S) ∩ A) = A := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hAc_split : ((Finset.univ : Finset V) \ A).card =
        (S \ A).card + (((Finset.univ : Finset V) \ S) \ A).card := by
      have hdisj : Disjoint (S \ A) (((Finset.univ : Finset V) \ S) \ A) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
      have hunion : (S \ A) ∪ (((Finset.univ : Finset V) \ S) \ A) = (Finset.univ : Finset V) \ A := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hk_eq : |((((Finset.univ : Finset V) \ S) ∩ A).card : ℤ) -
                  ((((Finset.univ : Finset V) \ S) \ A).card : ℤ)| =
                 |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| := by
      have hneg : ((((Finset.univ : Finset V) \ S) ∩ A).card : ℤ) -
                  ((((Finset.univ : Finset V) \ S) \ A).card : ℤ) =
                  -(((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) := by omega
      rw [hneg, abs_neg]
    rw [hcut_eq, hk_eq] at hbound
    omega

end Setup

end CanonicalFlowPartitionSwitchingAux

theorem Conjectures.FiveFlow.CanonicalFlowPartitionSwitching : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (t h : E → V) (c : E → Fin 4) (Z : Finset V),
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let DegC : Fin 4 → V → ℕ := fun col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : V → V → Prop := fun x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : Prop :=
      (∀ v : V, DegC (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC (2 : Fin 4) v = 1 ∧ DegC (0 : Fin 4) v + DegC (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC (2 : Fin 4) z = 0 ∧ DegC (0 : Fin 4) z = 1 ∧ DegC (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen AdjF2 z₁ z₂ → z₁ = z₂)
    let AdjH : V → V → Prop := fun x y =>
      ∃ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
        ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let ReachH : V → V → Prop := Relation.ReflTransGen AdjH
    let FlowPart : Finset V → Prop := fun A =>
      ∀ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) → ¬ (t e ∈ A ↔ h e ∈ A)
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun S =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 g
    (∀ v : V, Deg v = 3) → CanonColor →
    (∃ A : Finset V, FlowPart A) ∧
    (∀ A : Finset V, FlowPart A →
      A.card = ((Finset.univ : Finset V) \ A).card ∧
      (∀ z ∈ Z, ∃ z' ∈ Z, z' ≠ z ∧ ReachH z z' ∧ ¬ (z ∈ A ↔ z' ∈ A) ∧
        ∀ u ∈ Z, ReachH z u → u = z ∨ u = z') ∧
      (∀ z ∈ Z, FlowPart ((Finset.univ : Finset V).filter (fun v : V => if ReachH z v then v ∉ A else v ∈ A))) ∧
      (∀ S : Finset V,
        let d : ℤ := ((Cut S).card : ℤ)
        let k : ℤ := |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)|
        let q : ℤ := |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)|
        let c1 : ℤ := (((Cut S).filter (fun e : E => c e = (1 : Fin 4))).card : ℤ)
        let c2 : ℤ := (((Cut S).filter (fun e : E => c e = (2 : Fin 4))).card : ℤ)
        d % 2 = k % 2 ∧ k ≤ c1 ∧ c1 % 2 = k % 2 ∧ k ≤ c2 + q ∧ (c2 + q) % 2 = k % 2 ∧
        ((3 : ℤ) * d < (5 : ℤ) * k → HasCycle S ∧ HasCycle ((Finset.univ : Finset V) \ S))))) := by
  classical
  intro V E _ _ _ _ t h c Z Cut Deg DegC AdjF2 CanonColor AdjH ReachH FlowPart Circ2 HasCycle hDeg hCanon
  have hDeg' : ∀ v : V, CanonicalFlowPartitionSwitchingAux.Deg t h v = 3 := hDeg
  have hCanon' : CanonicalFlowPartitionSwitchingAux.CanonColor t h c Z := hCanon
  refine ⟨CanonicalFlowPartitionSwitchingAux.exists_flowPart t h c Z hCanon', ?_⟩
  intro A hA
  have hA' : CanonicalFlowPartitionSwitchingAux.FlowPart t h c A := hA
  refine ⟨CanonicalFlowPartitionSwitchingAux.card_eq_compl_of_flowPart t h c Z hCanon' hA',
          fun z hz => CanonicalFlowPartitionSwitchingAux.z_pairing_of_flowPart t h c Z hCanon' hA' hz,
          fun z _ => ?_,
          fun S => ?_⟩
  · intro e hce
    have hsw := CanonicalFlowPartitionSwitchingAux.flowPart_switch t h c Z hCanon' hA' z e hce
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsw ⊢
    exact hsw
  · have hbas := CanonicalFlowPartitionSwitchingAux.cut_basic_bounds t h c Z hDeg' hCanon' hA' S
    have hcyc := CanonicalFlowPartitionSwitchingAux.cyclic_of_violating_cut t h c Z hDeg' hCanon' hA' S
    exact ⟨hbas.1, hbas.2.1, hbas.2.2.1, hbas.2.2.2.1, hbas.2.2.2.2, hcyc⟩
