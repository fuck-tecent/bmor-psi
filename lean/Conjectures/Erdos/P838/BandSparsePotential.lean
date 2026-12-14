import Conjectures.Erdos.P838.BandSparseProb

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Poset

variable {α β ι : Type*} {s : Finset α} {π : α → ℝ}

def cliqueHeight (s : Finset α) (R : α → α → Prop) : ℕ := (Poset.chains s R).sup card

def bandPotential (s : Finset α) (I : Finset ι) (R : ι → α → α → Prop) : ℕ :=
  ∑ r ∈ I, cliqueHeight s (R r)

def profileFiber (s : Finset α) (f : α → β) (a : α) : Finset α :=
  s.filter (fun b => f b = f a)

theorem mem_profileFiber {f : α → β} {a b : α} :
    b ∈ profileFiber s f a ↔ b ∈ s ∧ f b = f a := mem_filter

def crossIncident (s : Finset α) (f : α → β) (R : α → α → Prop) (a : α) : Prop :=
  ∃ b ∈ s, f a ≠ f b ∧ ∀ i ∈ profileFiber s f a, ∀ j ∈ profileFiber s f b, R i j

theorem cliqueHeight_mono {s t : Finset α} (hst : s ⊆ t) (R : α → α → Prop) :
    cliqueHeight s R ≤ cliqueHeight t R := by
  apply sup_mono
  intro C hC
  obtain ⟨hsub, hpair⟩ := Poset.mem_chains.mp hC
  exact Poset.mem_chains.mpr ⟨hsub.trans hst, hpair⟩

theorem bandPotential_mono {s t : Finset α} (hst : s ⊆ t) (I : Finset ι) (R : ι → α → α → Prop) :
    bandPotential s I R ≤ bandPotential t I R :=
  sum_le_sum (fun r _ => cliqueHeight_mono hst (R r))

theorem cliqueHeight_succ_le_of_incident (f : α → β) (R : α → α → Prop) {a : α}
    (h : crossIncident s f R a) :
    cliqueHeight (profileFiber s f a) R + 1 ≤ cliqueHeight s R := by
  obtain ⟨b, hb, hbfa, hCross⟩ := h
  obtain ⟨C,hC,hmax⟩ := exists_mem_eq_sup (Poset.chains (profileFiber s f a) R)
    ⟨∅, Poset.empty_mem_chains⟩ card
  obtain ⟨hsub,hpair⟩ := Poset.mem_chains.mp hC
  have hbC : b ∉ C := fun hbC => hbfa (mem_filter.mp (hsub hbC)).2.symm
  have hNew : insert b C ∈ Poset.chains s R := by
    apply Poset.mem_chains.mpr
    refine ⟨insert_subset hb (hsub.trans (filter_subset _ _)), ?_⟩
    intro i hi j hj hne
    rcases mem_insert.mp hi with hi | hi
    · subst i
      rcases mem_insert.mp hj with hj | hj
      · exact (hne hj.symm).elim
      · exact Or.inr (hCross j (hsub hj) b (mem_filter.mpr ⟨hb,rfl⟩))
    · rcases mem_insert.mp hj with hj | hj
      · subst j
        exact Or.inl (hCross i (hsub hi) b (mem_filter.mpr ⟨hb,rfl⟩))
      · exact hpair hi hj hne
  unfold cliqueHeight
  rw [hmax, ← card_insert_of_notMem hbC]
  exact Finset.le_sup hNew

theorem bandPotential_drop_le (I : Finset ι) (R : ι → α → α → Prop) (f : α → β) (a : α) :
    ((I.filter (fun r => crossIncident s f (R r) a)).card : ℝ) ≤
      (bandPotential s I R : ℝ) - bandPotential (profileFiber s f a) I R := by
  have hpoint : ∀ r ∈ I, (if crossIncident s f (R r) a then (1 : ℝ) else 0) ≤
      (cliqueHeight s (R r) : ℝ) - cliqueHeight (profileFiber s f a) (R r) := by
    intro r hr
    by_cases h : crossIncident s f (R r) a
    · have hh : (cliqueHeight (profileFiber s f a) (R r) : ℝ) + 1 ≤
          cliqueHeight s (R r) := by exact_mod_cast cliqueHeight_succ_le_of_incident f (R r) h
      rw [ite_eq_left h]
      linarith
    · have hh : (cliqueHeight (profileFiber s f a) (R r) : ℝ) ≤
          cliqueHeight s (R r) := by exact_mod_cast cliqueHeight_mono (filter_subset _ _) (R r)
      rw [ite_eq_right h]
      linarith
  simpa [bandPotential, Nat.cast_sum, sum_sub_distrib, ← sum_filter] using sum_le_sum hpoint

theorem incidenceMass_eq (I : Finset ι) (R : ι → α → α → Prop) (f : α → β) :
    (∑ r ∈ I, ∑ a ∈ s.filter (fun a => crossIncident s f (R r) a), π a) =
      ∑ a ∈ s, π a * ((I.filter (fun r => crossIncident s f (R r) a)).card : ℝ) := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter]
  simp [mul_comm]

theorem sparse_drop_bound (hπ : IsLaw s π) (I : Finset ι) (R : ι → α → α → Prop) (f : α → β)
    (Bad : α → α → Prop) (hBad : pairMass s π Bad ≤ 1/8)
    (hAtom : ∀ a ∈ s, π a ≤ 1/4) {η : ℝ} (hη : 0 < η)
    (hSmall : ∀ r ∈ I, pairMass s π (R r) ≤ η)
    (hUnique : ∀ x ∈ s, ∀ y ∈ s, ∀ r ∈ I, ∀ t ∈ I, R r x y → R t x y → r = t)
    (hCover : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Bad x y → ∃ r ∈ I,
      R r x y ∧ R r y x ∧ crossIncident s f (R r) x ∧ crossIncident s f (R r) y) :
    1 / (16 * Real.sqrt η) ≤
      ∑ a ∈ s, π a * ((bandPotential s I R : ℝ) - bandPotential (profileFiber s f a) I R) := by
  let d := 4 * Real.sqrt η
  have hd : 0 < d := mul_pos (by norm_num) (Real.sqrt_pos.2 hη)
  let Hi := fun x y => ∃ r ∈ I, d < degreeMass s π (R r) x ∧ d < degreeMass s π (R r) y
  let Lo := fun r x y => crossIncident s f (R r) x ∧ degreeMass s π (R r) x ≤ d ∧ R r x y
  let Low := fun x y => ∃ r ∈ I, Lo r x y
  have hHi : pairMass s π Hi ≤ 1/16 := by
    have hh := pairMass_any_high_degree_le hπ I R hη.le hd hSmall hUnique
    have he : d^2 = 16 * η := by
      calc
        d^2 = 16 * (Real.sqrt η)^2 := by dsimp [d]; ring
        _ = _ := by rw [Real.sq_sqrt hη.le]
    rw [he] at hh
    convert hh using 1
    field_simp [hη.ne']
  have hLow : pairMass s π Low ≤
      d * ∑ r ∈ I, ∑ x ∈ s.filter (fun x => crossIncident s f (R r) x), π x := by
    calc
      _ ≤ ∑ r ∈ I, pairMass s π (Lo r) := pairMass_exists_le hπ I Lo
      _ ≤ ∑ r ∈ I, d * ∑ x ∈ s.filter (fun x => crossIncident s f (R r) x), π x :=
        sum_le_sum (fun r _ => pairMass_low_degree_incidence hπ (R r) _ hd.le)
      _ = _ := (mul_sum _ _ _).symm
  have hM : pairMass s π (fun x y => x ≠ y) ≤
      pairMass s π Bad + (pairMass s π Hi + (pairMass s π Low + pairMass s π Low)) := by
    have hImp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Bad x y ∨ (Hi x y ∨ (Low x y ∨ Low y x)) := by
      intro x hx y hy hxy
      by_cases hb : Bad x y
      · exact Or.inl hb
      · obtain ⟨r,hr,hxy',hyx',hxI,hyI⟩ := hCover x hx y hy hxy hb
        by_cases h₁ : d < degreeMass s π (R r) x
        · by_cases h₂ : d < degreeMass s π (R r) y
          · exact Or.inr (Or.inl ⟨r,hr,h₁,h₂⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨r,hr,hyI,le_of_not_gt h₂,hyx'⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨r,hr,hxI,le_of_not_gt h₁,hxy'⟩))
    refine (pairMass_mono hπ hImp).trans ((pairMass_or_le hπ Bad _).trans ?_)
    apply add_le_add_right
    refine (pairMass_or_le hπ Hi _).trans ?_
    apply add_le_add_right
    exact (pairMass_or_le hπ Low (fun x y => Low y x)).trans_eq (by rw [pairMass_swap Low])
  let E := ∑ a ∈ s, π a * ((bandPotential s I R : ℝ) - bandPotential (profileFiber s f a) I R)
  have hE : ∑ r ∈ I, ∑ x ∈ s.filter (fun x => crossIncident s f (R r) x), π x ≤ E := by
    rw [incidenceMass_eq]
    exact sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (bandPotential_drop_le I R f a) (hπ.pos a ha).le)
  have hmass := pairMass_distinct_ge hπ hAtom
  have hbound := mul_le_mul_of_nonneg_left hE hd.le
  have hfinal : 1/2 ≤ 2*d*E := by linarith
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hη))).mpr
  change 1 ≤ E * (16 * Real.sqrt η)
  dsimp [d] at hfinal
  linarith

end Erdos838.Poset
