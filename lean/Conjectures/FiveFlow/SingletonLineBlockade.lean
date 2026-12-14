import Mathlib

theorem Conjectures.FiveFlow.SingletonLineBlockade : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Bad : (E → K) → (E → ℤ) → Finset K := fun f u => Finset.univ.filter (fun a => (Zeros (Line f u a)).Nonempty)
    let Rich : (E → K) → (E → ℤ) → Prop := fun f u => ∀ a, (Zeros (Line f u a)).card ≠ 1
    let BaseLine : E → (E → ℤ) → (E → K) → Prop := fun d u f => Circ t h f ∧ f d = 0 ∧ ∀ e, u e = 0 → f e ≠ 0
    (Stuck → ∀ d u f, Cycle d u → BaseLine d u f → (Bad f u).card < 5 → Rich f u)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Long Circ Arc Reach Private Safe Free Zeros Stuck
    Cycle Line Bad Rich BaseLine
  have circLine : ∀ g w a, Circ t h g → (∀ x, ZI t h w x = 0) →
      Circ t h (Line g w a) := by
    intro g w a hg hw x
    have eq : BI t h (Line g w a) x = BI t h g x + a * (ZI t h w x : K) := by
      dsimp only [BI, Line, ZI]
      rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases ht : t l = x <;> by_cases hh : h l = x <;>
        simp [ht, hh]
      ring
    rw [eq, hg x, hw x, Int.cast_zero, mul_zero, add_zero]
  have cut : ∀ (w : E → ℤ) (S : Finset V), (∀ x, ZI t h w x = 0) →
      (∑ l, ((if t l ∈ S then w l else 0) - (if h l ∈ S then w l else 0))) = 0 := by
    intro w S hw
    have heq : (∑ x ∈ S, ZI t h w x) = 0 := by simp [hw]
    dsimp only [ZI] at heq
    rw [Finset.sum_comm] at heq
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq] at heq
    rw [Finset.sum_sub_distrib]
    exact heq
  have normalize : ∀ (u : E → ℤ) (e : E), (∀ x, ZI t h u x = 0) →
      (∀ l, |u l| ≤ 1) → u e ≠ 0 → ∀ a : K, a ≠ 0 →
      ∃ (w : E → ℤ) (r : K), r ≠ 0 ∧ w e = 1 ∧ (∀ x, ZI t h w x = 0) ∧
        (∀ l, w l = 0 ∨ w l = 1 ∨ w l = -1) ∧ ∀ l, r * (w l : K) = a * (u l : K) := by
    intro u e hu hb he a ha
    have sign : ∀ l, u l = 0 ∨ u l = 1 ∨ u l = -1 := by
      intro l
      have hs := abs_le.mp (hb l)
      omega
    rcases (sign e).resolve_left he with hp | hm
    · exact ⟨u, a, ha, hp, hu, sign, fun _ => rfl⟩
    · refine ⟨fun l => -u l, -a, neg_ne_zero.mpr ha, by simp [hm], ?_, ?_, ?_⟩
      · intro x
        have eq : ZI t h (fun l => -u l) x = - ZI t h u x := by
          dsimp only [ZI]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro l _
          by_cases ht : t l = x <;> by_cases hh : h l = x <;> simp [ht, hh]
        rw [eq, hu, neg_zero]
      · intro l
        rcases sign l with hz | hz | hz <;> simp [hz]
      · intro l
        simp
  intro stuck d u f cycle base bad a hone
  have hbad : (Bad f u).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, show Fintype.card K = 5 from ZMod.card 5]
    exact bad
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have full : ∀ l, Line f u b l ≠ 0 := by
    intro l hl
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩⟩)
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hone
  let g := Line f u a
  have hp : Private e g := by
    refine ⟨circLine f u a base.1 cycle.2.2, ?_⟩
    intro l
    have iff : l ∈ Zeros (Line f u a) ↔ g l = 0 := by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    rw [he, Finset.mem_singleton] at iff
    exact iff.symm
  have hz := (hp.2 e).mpr rfl
  have hue : u e ≠ 0 := by
    intro h0
    apply base.2.2 e h0
    simpa [g, Line, h0] using hz
  have heel : e ∈ Long t h := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hloop => hue ((cycle.2.1 e).2 hloop)⟩
  have hba : b - a ≠ 0 := by
    intro h0
    exact full e (by rw [sub_eq_zero.mp h0]; exact hz)
  obtain ⟨w, r, hr, hwe, hwc, hsign, hw⟩ :=
    normalize u e cycle.2.2 (fun l => (cycle.2.1 l).1) hue (b-a) hba
  have full' : ∀ l, g l + r * (w l : K) ≠ 0 := by
    intro l
    rw [hw]
    have eq : g l + (b-a) * (u l : K) = Line f u b l := by
      dsimp only [g, Line]
      ring
    rw [eq]
    exact full l
  let S := Finset.univ.filter (Free e g r (h e))
  have ht : t e ∉ S := fun hmem => stuck e heel g hp r hr (Finset.mem_filter.mp hmem).2
  have hh : h e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  let flux : E → ℤ := fun l => (if t l ∈ S then w l else 0) - (if h l ∈ S then w l else 0)
  have neg : flux e < 0 := by simp [flux, ht, hh, hwe]
  have nonpos : ∀ l, flux l ≤ 0 := by
    intro l
    by_cases heq : l = e
    · rw [heq]; exact neg.le
    rcases hsign l with hz' | hp' | hm'
    · simp [flux, hz']
    · have safe : Safe e g r l := ⟨heq, by simpa [hp'] using full' l⟩
      have go : t l ∈ S → h l ∈ S := by
        intro htl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail
          (Finset.mem_filter.mp htl).2 ⟨l, .inl ⟨safe, rfl, rfl⟩⟩⟩
      by_cases cht : t l ∈ S
      · simp [flux, cht, go cht]
      · by_cases chh : h l ∈ S <;> simp [flux, hp', cht, chh]
    · have safe : Safe e g (-r) l := ⟨heq, by simpa [hm', sub_eq_add_neg] using full' l⟩
      have go : h l ∈ S → t l ∈ S := by
        intro hhl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail
          (Finset.mem_filter.mp hhl).2 ⟨l, .inr ⟨safe, rfl, rfl⟩⟩⟩
      by_cases chh : h l ∈ S
      · simp [flux, chh, go chh]
      · by_cases cht : t l ∈ S <;> simp [flux, hm', cht, chh]
  have hneg : (∑ l, flux l) < 0 :=
    Finset.sum_neg' (fun l _ => nonpos l) ⟨e, Finset.mem_univ _, neg⟩
  exact (ne_of_lt hneg) (cut w S hwc)
