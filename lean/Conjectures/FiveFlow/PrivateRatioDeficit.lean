import Mathlib

theorem Conjectures.FiveFlow.PrivateRatioDeficit : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Mix : (E → K) → (E → K) → K → (E → K) := fun f g a e => f e + a * g e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Ratios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → ∀ a : K, a ≠ 0 → (Zeros (Mix f g a)).Nonempty
    let IsolatedRatios : Prop := ∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → 10 ≤ Fintype.card E + ((Finset.univ.erase (0 : K)).filter (fun a => (Zeros (Mix f g a)).card = 1)).card
    (¬ Full t h → Ratios ∧ IsolatedRatios)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro V E _ _ _ _ t h
  dsimp only
  intro hno
  have hRat : ∀ d b, d ≠ b → ∀ (f g : E → ZMod 5),
      ((∀ v, (∑ e, ((if t e = v then f e else 0) - if h e = v then f e else 0)) = 0) ∧ ∀ e, f e = 0 ↔ e = d) →
      ((∀ v, (∑ e, ((if t e = v then g e else 0) - if h e = v then g e else 0)) = 0) ∧ ∀ e, g e = 0 ↔ e = b) →
      ∀ a : ZMod 5, a ≠ 0 → (Finset.univ.filter (fun e => f e + a * g e = 0)).Nonempty := by
    intro d b _ f g hf hg a _
    by_contra hempty
    apply hno
    refine ⟨fun e => f e + a * g e, ?_, ?_⟩
    · intro v
      have hterm : ∀ e,
          ((if t e = v then f e + a * g e else 0) - if h e = v then f e + a * g e else 0) =
          ((if t e = v then f e else 0) - if h e = v then f e else 0) +
          a * ((if t e = v then g e else 0) - if h e = v then g e else 0) := by
        intro e
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf.1 v, hg.1 v, mul_zero, add_zero]
    · intro e hzero
      exact hempty ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hzero⟩⟩
  refine ⟨hRat, ?_⟩
  intro d b hdb f g hf hg
  let Z : ZMod 5 → Finset E := fun a => Finset.univ.filter (fun e => f e + a * g e = 0)
  have hdisj : ∀ a c : ZMod 5, a ≠ c → Disjoint (Z a) (Z c) := by
    intro a c hac
    rw [Finset.disjoint_left]
    intro e ha hc
    have h1 : f e + a * g e = 0 := (Finset.mem_filter.mp ha).2
    have h2 : f e + c * g e = 0 := (Finset.mem_filter.mp hc).2
    have h3 : (a - c) * g e = 0 := by linear_combination h1 - h2
    have hge : g e = 0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hac)
    have heb : e = b := (hg.2 e).mp hge
    have hfe : f e = 0 := by rw [hge, mul_zero, add_zero] at h1; exact h1
    have hed : e = d := (hf.2 e).mp hfe
    exact hdb (hed.symm.trans heb)
  have hunion : (Finset.univ.erase (0 : ZMod 5)).biUnion Z = Finset.univ \ ({d, b} : Finset E) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
      true_and, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, Z]
    constructor
    · rintro ⟨a, ha0, hzero⟩
      constructor
      · intro hed
        subst hed
        have hfd : f e = 0 := (hf.2 e).mpr rfl
        rw [hfd, zero_add] at hzero
        have hgd : g e = 0 := (mul_eq_zero.mp hzero).resolve_left ha0
        exact hdb ((hg.2 e).mp hgd)
      · intro heb
        subst heb
        have hgb : g e = 0 := (hg.2 e).mpr rfl
        rw [hgb, mul_zero, add_zero] at hzero
        exact hdb ((hf.2 e).mp hzero).symm
    · rintro ⟨hed, heb⟩
      have hfe : f e ≠ 0 := mt (hf.2 e).mp hed
      have hge : g e ≠ 0 := mt (hg.2 e).mp heb
      refine ⟨-(f e) * (g e)⁻¹, mul_ne_zero (neg_ne_zero.mpr hfe) (inv_ne_zero hge), ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ hge, mul_one, add_neg_cancel]
  have hpart : (∑ a ∈ Finset.univ.erase (0 : ZMod 5), (Z a).card) + 2 = Fintype.card E := by
    have hcard_u : ((Finset.univ.erase (0 : ZMod 5)).biUnion Z).card =
        ∑ a ∈ Finset.univ.erase (0 : ZMod 5), (Z a).card :=
      Finset.card_biUnion (fun a _ c _ hac => hdisj a c hac)
    have hpair : ({d, b} : Finset E).card = 2 := Finset.card_pair hdb
    have htot := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({d, b} : Finset E))
    rw [← hcard_u, hunion, ← hpair]
    simpa [Finset.card_univ] using htot
  have hcard4 : (Finset.univ.erase (0 : ZMod 5)).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have h8 : 8 ≤ (∑ a ∈ Finset.univ.erase (0 : ZMod 5), (Z a).card) +
      ((Finset.univ.erase (0 : ZMod 5)).filter (fun a => (Z a).card = 1)).card := by
    have hfilt : ((Finset.univ.erase (0 : ZMod 5)).filter (fun a => (Z a).card = 1)).card =
        ∑ a ∈ Finset.univ.erase (0 : ZMod 5), if (Z a).card = 1 then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hfilt, ← Finset.sum_add_distrib]
    calc
      8 = ∑ _a ∈ Finset.univ.erase (0 : ZMod 5), 2 := by
        rw [Finset.sum_const, hcard4]; rfl
      _ ≤ ∑ a ∈ Finset.univ.erase (0 : ZMod 5), ((Z a).card + if (Z a).card = 1 then 1 else 0) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have hpos : 1 ≤ (Z a).card := Finset.card_pos.mpr (hRat d b hdb f g hf hg a ha0)
        by_cases h1 : (Z a).card = 1
        · simp [h1]
        · simp [h1]
          omega
  change 10 ≤ Fintype.card E + ((Finset.univ.erase (0 : ZMod 5)).filter (fun a => (Z a).card = 1)).card
  omega
