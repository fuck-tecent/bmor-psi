import Mathlib

theorem Conjectures.FiveFlow.PrivateRatioPartition : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Mix : (E → K) → (E → K) → K → (E → K) := fun f g a e => f e + a * g e
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    (∀ d b, d ≠ b → ∀ f g, Private d f → Private b g → (∀ a c : K, a ≠ c → Disjoint (Zeros (Mix f g a)) (Zeros (Mix f g c))) ∧ (∑ a ∈ Finset.univ.erase (0 : K), (Zeros (Mix f g a)).card) + 2 = Fintype.card E)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro V E _ _ _ _ t h
  dsimp only
  intro d b hdb f g hf hg
  have hdisj : ∀ a c : ZMod 5, a ≠ c →
      Disjoint (Finset.univ.filter (fun e => f e + a * g e = 0))
               (Finset.univ.filter (fun e => f e + c * g e = 0)) := by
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
  refine ⟨hdisj, ?_⟩
  let Z : ZMod 5 → Finset E := fun a => Finset.univ.filter (fun e => f e + a * g e = 0)
  have hcard_union :
      ((Finset.univ.erase (0 : ZMod 5)).biUnion Z).card =
        ∑ a ∈ Finset.univ.erase (0 : ZMod 5), (Z a).card :=
    Finset.card_biUnion (fun a _ c _ hac => hdisj a c hac)
  have hunion_eq : (Finset.univ.erase (0 : ZMod 5)).biUnion Z = Finset.univ \ ({d, b} : Finset E) := by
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
  have hpair : ({d, b} : Finset E).card = 2 := Finset.card_pair hdb
  have hsub : ({d, b} : Finset E) ⊆ Finset.univ := Finset.subset_univ _
  have htot := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hcard_union, hunion_eq, ← hpair]
  simpa [Finset.card_univ] using htot
