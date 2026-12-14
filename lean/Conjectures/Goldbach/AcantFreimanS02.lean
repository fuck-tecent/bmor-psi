import Mathlib

private lemma strictMono_eq_of_image_eq {n : ℕ} {f g : Fin n → ℤ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) :
    ∀ j : Fin n, f j = g j := by
  intro j
  rcases j with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmem_g : f ⟨m, hm⟩ ∈ Finset.univ.image g := by
      rw [← him]
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem_g with ⟨k, _, hgk⟩
    have hmem_f : g ⟨m, hm⟩ ∈ Finset.univ.image f := by
      rw [him]
      exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem_f with ⟨l, _, hfl⟩
    have hkm : m ≤ k.1 := by
      by_contra hlt
      have hklt : k.1 < m := by omega
      have heq : f k = g k := ih k.1 hklt k.2
      have hlt_f : f k < f ⟨m, hm⟩ := hf (show k < ⟨m, hm⟩ from hklt)
      omega
    have hlm : m ≤ l.1 := by
      by_contra hlt
      have hllt : l.1 < m := by omega
      have heq : f l = g l := ih l.1 hllt l.2
      have hlt_g : g l < g ⟨m, hm⟩ := hg (show l < ⟨m, hm⟩ from hllt)
      omega
    have hle1 : g ⟨m, hm⟩ ≤ g k := hg.monotone (show (⟨m, hm⟩ : Fin n) ≤ k from hkm)
    have hle2 : f ⟨m, hm⟩ ≤ f l := hf.monotone (show (⟨m, hm⟩ : Fin n) ≤ l from hlm)
    omega

theorem Conjectures.Goldbach.AcantFreimanS02 : (by
  classical
  exact ∀ A : Finset ℤ, 2 ≤ A.card → ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1-x.2))).card = 2*A.card-1 → ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range A.card).image (fun i => a+(i:ℤ)*d)) := by
  classical
  intro A hA hcard
  let D : Finset ℤ := ((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1 - x.2)
  change D.card = 2 * A.card - 1 at hcard
  let e : Fin A.card ↪o ℤ := A.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin A.card, e i ∈ A := fun i => Finset.orderEmbOfFin_mem A rfl i
  have hmem_D : ∀ i j : Fin A.card, e i - e j ∈ D := fun i j =>
    Finset.mem_image.mpr ⟨(e i, e j), Finset.mem_product.mpr ⟨he_mem i, he_mem j⟩, rfl⟩
  let f : Fin A.card → ℤ := fun j => e j - e ⟨0, by omega⟩
  let g : Fin A.card → ℤ := fun j =>
    if h : j.1 + 1 < A.card then
      e ⟨j.1 + 1, h⟩ - e ⟨1, by omega⟩
    else
      e ⟨A.card - 1, by omega⟩ - e ⟨0, by omega⟩
  let neg : Fin (A.card - 1) → ℤ := fun i =>
    e ⟨i.1, by omega⟩ - e ⟨A.card - 1, by omega⟩
  have hf_mono : StrictMono f := by
    intro i j hij
    have hlt : e i < e j := e.strictMono hij
    dsimp only [f]
    linarith
  have hg_mono : StrictMono g := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    have hi1 : i.1 + 1 < A.card := by omega
    dsimp only [g]
    rw [dif_pos hi1]
    by_cases hj1 : j.1 + 1 < A.card
    · rw [dif_pos hj1]
      have hlt : e ⟨i.1 + 1, hi1⟩ < e ⟨j.1 + 1, hj1⟩ :=
        e.strictMono (show (⟨i.1 + 1, hi1⟩ : Fin A.card) < ⟨j.1 + 1, hj1⟩ from by
          show i.1 + 1 < j.1 + 1; omega)
      linarith
    · rw [dif_neg hj1]
      have hle : e ⟨i.1 + 1, hi1⟩ ≤ e ⟨A.card - 1, by omega⟩ :=
        e.monotone (show (⟨i.1 + 1, hi1⟩ : Fin A.card) ≤ ⟨A.card - 1, by omega⟩ from by
          show i.1 + 1 ≤ A.card - 1; omega)
      have h01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
        e.strictMono (show (⟨0, by omega⟩ : Fin A.card) < ⟨1, by omega⟩ from by
          show 0 < 1; omega)
      linarith
  have hneg_mono : StrictMono neg := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    have hlt : e ⟨i.1, by omega⟩ < e ⟨j.1, by omega⟩ :=
      e.strictMono (show (⟨i.1, by omega⟩ : Fin A.card) < ⟨j.1, by omega⟩ from hij')
    dsimp only [neg]
    linarith
  have hpart : D = D.filter (fun z => 0 ≤ z) ∪ D.filter (fun z => z < 0) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      by_cases h0 : 0 ≤ z
      · exact Or.inl ⟨hz, h0⟩
      · exact Or.inr ⟨hz, by omega⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj_pn : Disjoint (D.filter (fun z => 0 ≤ z)) (D.filter (fun z => z < 0)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hcard_sum :
      D.card = (D.filter (fun z => 0 ≤ z)).card + (D.filter (fun z => z < 0)).card := by
    calc
      D.card = (D.filter (fun z => 0 ≤ z) ∪ D.filter (fun z => z < 0)).card :=
        congrArg Finset.card hpart
      _ = (D.filter (fun z => 0 ≤ z)).card + (D.filter (fun z => z < 0)).card :=
        Finset.card_union_of_disjoint hdisj_pn
  have hneg_sub : Finset.univ.image neg ⊆ D.filter (fun z => z < 0) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨hmem_D ⟨i.1, by omega⟩ ⟨A.card - 1, by omega⟩, ?_⟩
    have hlt : e ⟨i.1, by omega⟩ < e ⟨A.card - 1, by omega⟩ :=
      e.strictMono (show (⟨i.1, by omega⟩ : Fin A.card) < ⟨A.card - 1, by omega⟩ from by
        show i.1 < A.card - 1; omega)
    dsimp only [neg]
    linarith
  have hneg_card : A.card - 1 ≤ (D.filter (fun z => z < 0)).card := by
    calc
      A.card - 1 = (Finset.univ.image neg).card := by
        simp [Finset.card_image_of_injective _ hneg_mono.injective]
      _ ≤ (D.filter (fun z => z < 0)).card := Finset.card_le_card hneg_sub
  have hnonneg_le : (D.filter (fun z => 0 ≤ z)).card ≤ A.card := by omega
  have hf_sub : Finset.univ.image f ⊆ D.filter (fun z => 0 ≤ z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨hmem_D j ⟨0, by omega⟩, ?_⟩
    have hle : e ⟨0, by omega⟩ ≤ e j :=
      e.monotone (show (⟨0, by omega⟩ : Fin A.card) ≤ j from by
        show 0 ≤ j.1; omega)
    dsimp only [f]
    linarith
  have hg_sub : Finset.univ.image g ⊆ D.filter (fun z => 0 ≤ z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    dsimp only [g]
    by_cases hj1 : j.1 + 1 < A.card
    · rw [dif_pos hj1]
      refine Finset.mem_filter.mpr ⟨hmem_D ⟨j.1 + 1, hj1⟩ ⟨1, by omega⟩, ?_⟩
      have hle : e ⟨1, by omega⟩ ≤ e ⟨j.1 + 1, hj1⟩ :=
        e.monotone (show (⟨1, by omega⟩ : Fin A.card) ≤ ⟨j.1 + 1, hj1⟩ from by
          show 1 ≤ j.1 + 1; omega)
      linarith
    · rw [dif_neg hj1]
      refine Finset.mem_filter.mpr ⟨hmem_D ⟨A.card - 1, by omega⟩ ⟨0, by omega⟩, ?_⟩
      have hle : e ⟨0, by omega⟩ ≤ e ⟨A.card - 1, by omega⟩ :=
        e.monotone (show (⟨0, by omega⟩ : Fin A.card) ≤ ⟨A.card - 1, by omega⟩ from by
          show 0 ≤ A.card - 1; omega)
      linarith
  have hf_card : (Finset.univ.image f).card = A.card := by
    simp [Finset.card_image_of_injective _ hf_mono.injective]
  have hg_card : (Finset.univ.image g).card = A.card := by
    simp [Finset.card_image_of_injective _ hg_mono.injective]
  have hf_eq : Finset.univ.image f = D.filter (fun z => 0 ≤ z) :=
    Finset.eq_of_subset_of_card_le hf_sub (by omega)
  have hg_eq : Finset.univ.image g = D.filter (fun z => 0 ≤ z) :=
    Finset.eq_of_subset_of_card_le hg_sub (by omega)
  have hfg : ∀ j : Fin A.card, f j = g j :=
    strictMono_eq_of_image_eq hf_mono hg_mono (hf_eq.trans hg_eq.symm)
  let a : ℤ := e ⟨0, by omega⟩
  let d : ℤ := e ⟨1, by omega⟩ - e ⟨0, by omega⟩
  have hd : d ≠ 0 := by
    have h01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
      e.strictMono (show (⟨0, by omega⟩ : Fin A.card) < ⟨1, by omega⟩ from by
        show 0 < 1; omega)
    dsimp only [d]
    omega
  have he_ap : ∀ i (hi : i < A.card), e ⟨i, hi⟩ = a + (i : ℤ) * d := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp [a]
    | succ i ih =>
      intro hi
      have hstep := hfg ⟨i, by omega⟩
      dsimp only [f, g] at hstep
      rw [dif_pos hi] at hstep
      have hih := ih (by omega)
      have heq_step : e ⟨i + 1, hi⟩ = e ⟨i, by omega⟩ + d := by
        dsimp only [d]
        linarith
      rw [heq_step, hih]
      push_cast
      ring
  refine ⟨a, d, hd, ?_⟩
  have hrange : (Finset.range A.card).image (fun i => a + (i : ℤ) * d) =
      (Finset.range A.card).image (fun i : ℕ => a + (i : ℤ) * d) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Bind.bind, Pure.pure, Finset.mem_sup,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(i : ℤ), ⟨i, hi, rfl⟩, rfl⟩
  rw [hrange]
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin A rfl]
      exact hz
    rcases hz' with ⟨⟨i, hi⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, (he_ap i hi).symm⟩
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    have hi' : i < A.card := Finset.mem_range.mp hi
    rw [← he_ap i hi']
    exact he_mem ⟨i, hi'⟩
