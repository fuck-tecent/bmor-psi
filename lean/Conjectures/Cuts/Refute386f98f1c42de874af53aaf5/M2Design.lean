import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design.ProjPlane
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design.Perron

/-!
# Module M2: PG(2, 64) + Fano Plane Two-Part Design and Perron Decay

Owner: Builder A.
Imports: ONLY `Core` and private helpers `M2Design.ProjPlane`, `M2Design.Perron`.
Provides:
- `fanoPG64Design : TwoPartDesign` with `q = 64`, `v = 4161`, `|T| = 4168`, `|S| = 2084`,
  `dMin = 65`, `dMax = 72`, `pMin = 65 / (3 * 4161)`, `wMin = 1 / 65`,
  Perron bound `ρ₀ = 124 / 125`, `δ = -Real.log (124 / 125) / 4`, and `h0 = 3102`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section DesignConstruction

/-- Multiplicity per line in part `A` at scale `r`: `m_r = 4 * 4161 * (r + 1) + 1`. -/
def mA (r : ℕ) : ℕ := 4 * 4161 * (r + 1) + 1

/-- Multiplicity per line in part `B` at scale `r`: `m_r - 1 = 4 * 4161 * (r + 1)`. -/
def mB (r : ℕ) : ℕ := 4 * 4161 * (r + 1)

/-- Block length per Fano complement: `65 * (r + 1)`. -/
def bLen (r : ℕ) : ℕ := 65 * (r + 1)

/-- Vertex set of part `A` at scale `r`. -/
abbrev DesignVA (r : ℕ) : Type := Pt64 × Fin (mA r)

/-- Vertex set of part `B` at scale `r`. -/
abbrev DesignVB (r : ℕ) : Type := Pt64 × Fin (mB r)

/-- Distinguished root line `ℓ₀` in `PG(2, 64)`. -/
noncomputable def line0 : Pt64 := pt64Equiv.symm ⟨0, by omega⟩

/-- The `16 = q / 4` boosted lines `ℓ₁, ..., ℓ₁₆` in `PG(2, 64)`. -/
noncomputable def isBoostLine (ℓ : Pt64) : Bool :=
  decide (1 ≤ (pt64Equiv ℓ).1 ∧ (pt64Equiv ℓ).1 ≤ 16)

lemma isBoostLine_line0 : isBoostLine line0 = false := by
  simp [isBoostLine, line0]

lemma card_boostLines :
    (Finset.univ.filter (fun ℓ : Pt64 => isBoostLine ℓ = true)).card = 16 := by
  have heq : Finset.univ.filter (fun ℓ : Pt64 => isBoostLine ℓ = true) =
      Finset.univ.image (fun k : Fin 16 => pt64Equiv.symm ⟨k.1 + 1, by omega⟩) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBoostLine, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨(pt64Equiv ℓ).1 - 1, by omega⟩, ?_⟩
      apply pt64Equiv.injective
      rw [pt64Equiv.apply_symm_apply]
      ext
      change (pt64Equiv ℓ).1 - 1 + 1 = (pt64Equiv ℓ).1
      omega
    · rintro ⟨k, rfl⟩
      rw [pt64Equiv.apply_symm_apply]
      change 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 16
      omega
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by
    have h1 := pt64Equiv.symm.injective h
    ext
    have h2 : a.1 + 1 = b.1 + 1 := congrArg Fin.val h1
    omega), Finset.card_univ, Fintype.card_fin]

/-- Block extra-letter assignment: places 7 consecutive blocks of length `blkSize`
    starting at index `offset`, assigning `fanoComp 0, ..., fanoComp 6`, and `∅` outside. -/
def blockExtra (blkSize offset j : ℕ) : Finset (Fin 7) :=
  if h : offset ≤ j ∧ j - offset < 7 * blkSize ∧ 0 < blkSize then
    fanoComp ⟨(j - offset) / blkSize, by
      have hlt : j - offset < blkSize * 7 := by linarith [h.2.1]
      exact Nat.div_lt_of_lt_mul hlt⟩
  else
    ∅

lemma card_blockExtra_le (blkSize offset j : ℕ) : (blockExtra blkSize offset j).card ≤ 4 := by
  unfold blockExtra
  split_ifs
  · rw [card_fanoComp]
  · simp

lemma blockExtra_eq_empty_or_fano (blkSize offset j : ℕ) :
    blockExtra blkSize offset j = ∅ ∨ ∃ i : Fin 7, blockExtra blkSize offset j = fanoComp i := by
  unfold blockExtra
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- Generic block-counting lemma on `Fin M` for any predicate `Q` on Fano indices `Fin 7`. -/
lemma card_filter_blockExtra_pred {M blkSize offset : ℕ}
    (hpos : 0 < blkSize) (hfit : offset + 7 * blkSize ≤ M)
    (Q : Fin 7 → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun j : Fin M =>
      ∃ h : offset ≤ j.1 ∧ j.1 - offset < 7 * blkSize,
        Q ⟨(j.1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩)).card =
      (Finset.univ.filter Q).card * blkSize := by
  let f : Fin 7 × Fin blkSize → Fin M :=
    fun p => ⟨offset + p.1.1 * blkSize + p.2.1, by
      have h1 : p.1.1 * blkSize + p.2.1 < 7 * blkSize := by
        have hlt : p.1.1 ≤ 6 := by omega
        have hmul : p.1.1 * blkSize ≤ 6 * blkSize := Nat.mul_le_mul_right blkSize hlt
        omega
      omega⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i1, t1⟩ ⟨i2, t2⟩ h
    have hv : offset + i1.1 * blkSize + t1.1 = offset + i2.1 * blkSize + t2.1 :=
      congrArg Fin.val h
    have heq : i1.1 * blkSize + t1.1 = i2.1 * blkSize + t2.1 := by omega
    have hq : (i1.1 * blkSize + t1.1) / blkSize = (i2.1 * blkSize + t2.1) / blkSize :=
      congrArg (· / blkSize) heq
    rw [mul_comm i1.1 blkSize, mul_comm i2.1 blkSize,
      Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt t1.2, Nat.div_eq_of_lt t2.2, add_zero, add_zero] at hq
    have ht : t1.1 = t2.1 := by rw [hq] at heq; omega
    exact Prod.ext (Fin.ext hq) (Fin.ext ht)
  have himg : Finset.univ.filter (fun j : Fin M =>
      ∃ h : offset ≤ j.1 ∧ j.1 - offset < 7 * blkSize,
        Q ⟨(j.1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩) =
      ((Finset.univ.filter Q) ×ˢ (Finset.univ : Finset (Fin blkSize))).image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, hQ⟩
      let q : Fin 7 := ⟨(j.1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩
      let r : Fin blkSize := ⟨(j.1 - offset) % blkSize, Nat.mod_lt _ hpos⟩
      refine ⟨(q, r), hQ, ?_⟩
      ext
      change offset + ((j.1 - offset) / blkSize) * blkSize + (j.1 - offset) % blkSize = j.1
      have hdiv := Nat.div_add_mod (j.1 - offset) blkSize
      rw [mul_comm] at hdiv
      omega
    · rintro ⟨⟨i, t⟩, hQi, rfl⟩
      have hsub : (f (i, t)).1 - offset = i.1 * blkSize + t.1 := by
        change (offset + i.1 * blkSize + t.1) - offset = i.1 * blkSize + t.1
        omega
      have h1 : offset ≤ (f (i, t)).1 := by
        change offset ≤ offset + i.1 * blkSize + t.1
        omega
      have h2 : (f (i, t)).1 - offset < 7 * blkSize := by
        rw [hsub]
        have hlt : i.1 ≤ 6 := by omega
        have hmul : i.1 * blkSize ≤ 6 * blkSize := Nat.mul_le_mul_right blkSize hlt
        omega
      refine ⟨⟨h1, h2⟩, ?_⟩
      have hidx : (⟨((f (i, t)).1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 7) = i := by
        apply Fin.ext
        change ((f (i, t)).1 - offset) / blkSize = i.1
        rw [hsub, mul_comm i.1 blkSize, Nat.mul_add_div hpos, Nat.div_eq_of_lt t.2, add_zero]
      rw [hidx]
      exact hQi
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]

lemma card_filter_mem_blockExtra {M blkSize offset : ℕ}
    (hpos : 0 < blkSize) (hfit : offset + 7 * blkSize ≤ M) (e : Fin 7) :
    (Finset.univ.filter (fun j : Fin M => e ∈ blockExtra blkSize offset j.1)).card = 4 * blkSize := by
  have heq : Finset.univ.filter (fun j : Fin M => e ∈ blockExtra blkSize offset j.1) =
      Finset.univ.filter (fun j : Fin M =>
        ∃ h : offset ≤ j.1 ∧ j.1 - offset < 7 * blkSize,
          e ∈ fanoComp ⟨(j.1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold blockExtra
    split_ifs with h
    · exact ⟨fun hm => ⟨⟨h.1, h.2.1⟩, hm⟩, fun ⟨_, hm⟩ => hm⟩
    · constructor
      · intro hm; simp at hm
      · rintro ⟨⟨h1, h2⟩, _⟩; exact False.elim (h ⟨h1, h2, hpos⟩)
  rw [heq, card_filter_blockExtra_pred hpos hfit (fun i => e ∈ fanoComp i),
    card_fanoComp_containing]

lemma card_filter_mem_blockExtra_pair {M blkSize offset : ℕ}
    (hpos : 0 < blkSize) (hfit : offset + 7 * blkSize ≤ M) {e₁ e₂ : Fin 7} (hne : e₁ ≠ e₂) :
    (Finset.univ.filter (fun j : Fin M =>
      e₁ ∈ blockExtra blkSize offset j.1 ∧ e₂ ∈ blockExtra blkSize offset j.1)).card =
      2 * blkSize := by
  have heq : Finset.univ.filter (fun j : Fin M =>
        e₁ ∈ blockExtra blkSize offset j.1 ∧ e₂ ∈ blockExtra blkSize offset j.1) =
      Finset.univ.filter (fun j : Fin M =>
        ∃ h : offset ≤ j.1 ∧ j.1 - offset < 7 * blkSize,
          e₁ ∈ fanoComp ⟨(j.1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
          e₂ ∈ fanoComp ⟨(j.1 - offset) / blkSize, Nat.div_lt_of_lt_mul (by omega)⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold blockExtra
    split_ifs with h
    · exact ⟨fun hm => ⟨⟨h.1, h.2.1⟩, hm⟩, fun ⟨_, hm⟩ => hm⟩
    · constructor
      · intro hm; simp at hm
      · rintro ⟨⟨h1, h2⟩, _⟩; exact False.elim (h ⟨h1, h2, hpos⟩)
  rw [heq, card_filter_blockExtra_pred hpos hfit (fun i => e₁ ∈ fanoComp i ∧ e₂ ∈ fanoComp i),
    card_fanoComp_containing_pair hne]

/-- Extra-letter set at vertex `x ∈ VA r`. -/
noncomputable def extraA (r : ℕ) (x : DesignVA r) : Finset (Fin 7) :=
  if x.1 = line0 then
    if x.2.1 = 0 then Finset.univ else blockExtra (bLen r) 1 x.2.1
  else if isBoostLine x.1 then
    blockExtra (bLen r + 1) 0 x.2.1
  else
    blockExtra (bLen r) 0 x.2.1

/-- Extra-letter set at vertex `y ∈ VB r`. -/
def extraB (r : ℕ) (y : DesignVB r) : Finset (Fin 7) :=
  blockExtra (bLen r) 0 y.2.1

/-- Distinguished roots `xA r` and `xB r`. -/
noncomputable def rootA (r : ℕ) : DesignVA r := (line0, ⟨0, by unfold mA; omega⟩)
noncomputable def rootB (r : ℕ) : DesignVB r := (line0, ⟨0, by unfold mB; omega⟩)

lemma extraA_rootA (r : ℕ) : extraA r (rootA r) = Finset.univ := by
  simp [extraA, rootA]

lemma extraA_eq_empty_or_fano_of_ne {r : ℕ} {x : DesignVA r} (hne : x ≠ rootA r) :
    extraA r x = ∅ ∨ ∃ i : Fin 7, extraA r x = fanoComp i := by
  unfold extraA
  split_ifs with h1 h2 h3
  · exfalso
    apply hne
    rcases x with ⟨ℓ, j⟩
    simp only at h1 h2
    subst h1
    exact Prod.ext rfl (Fin.ext h2)
  · exact blockExtra_eq_empty_or_fano _ _ _
  · exact blockExtra_eq_empty_or_fano _ _ _
  · exact blockExtra_eq_empty_or_fano _ _ _

lemma extraB_eq_empty_or_fano (r : ℕ) (y : DesignVB r) :
    extraB r y = ∅ ∨ ∃ i : Fin 7, extraB r y = fanoComp i :=
  blockExtra_eq_empty_or_fano _ _ _

lemma even_card_inter_of_empty_or_fano {E₁ E₂ : Finset (Fin 7)}
    (h1 : E₁ = ∅ ∨ (∃ i : Fin 7, E₁ = fanoComp i) ∨ E₁ = Finset.univ)
    (h2 : E₂ = ∅ ∨ ∃ j : Fin 7, E₂ = fanoComp j) :
    Even (E₁ ∩ E₂).card := by
  rcases h2 with rfl | ⟨j, rfl⟩
  · simp
  · rcases h1 with rfl | ⟨i, rfl⟩ | rfl
    · simp
    · exact even_card_fanoComp_inter i j
    · rw [Finset.univ_inter]
      exact even_card_fanoComp j

/-- Ordinary signed letters of line `ℓ`. -/
noncomputable def ordLink (ℓ : Pt64) : Finset (SignedLetter DesignS) :=
  (pgLine ℓ).image (fun p => letterEquiv.symm (Sum.inl p))

/-- Extra signed letters corresponding to `E ⊆ Fin 7`. -/
noncomputable def extraLink (E : Finset (Fin 7)) : Finset (SignedLetter DesignS) :=
  E.image (fun e => letterEquiv.symm (Sum.inr e))

lemma disjoint_ordLink_extraLink (ℓ : Pt64) (E : Finset (Fin 7)) :
    Disjoint (ordLink ℓ) (extraLink E) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [ordLink, extraLink, Finset.mem_image] at ht1 ht2
  rcases ht1 with ⟨p, _, rfl⟩
  rcases ht2 with ⟨e, _, heq⟩
  have h := letterEquiv.symm.injective heq
  cases h

lemma card_ordLink (ℓ : Pt64) : (ordLink ℓ).card = 65 := by
  unfold ordLink
  rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (letterEquiv.symm.injective h)),
    card_pgLine64]

lemma card_extraLink (E : Finset (Fin 7)) : (extraLink E).card = E.card := by
  unfold extraLink
  rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (letterEquiv.symm.injective h))]

lemma card_ordLink_union_extraLink (ℓ : Pt64) (E : Finset (Fin 7)) :
    (ordLink ℓ ∪ extraLink E).card = 65 + E.card := by
  rw [Finset.card_union_of_disjoint (disjoint_ordLink_extraLink ℓ E), card_ordLink, card_extraLink]

lemma card_inter_links (ℓ₁ ℓ₂ : Pt64) (E₁ E₂ : Finset (Fin 7)) :
    ((ordLink ℓ₁ ∪ extraLink E₁) ∩ (ordLink ℓ₂ ∪ extraLink E₂)).card =
      (pgLine ℓ₁ ∩ pgLine ℓ₂).card + (E₁ ∩ E₂).card := by
  have heq : (ordLink ℓ₁ ∪ extraLink E₁) ∩ (ordLink ℓ₂ ∪ extraLink E₂) =
      ((pgLine ℓ₁ ∩ pgLine ℓ₂).image (fun p => letterEquiv.symm (Sum.inl p))) ∪
      ((E₁ ∩ E₂).image (fun e => letterEquiv.symm (Sum.inr e))) := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_union, ordLink, extraLink, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩ | ⟨e, he, rfl⟩, ⟨p', hp', hpp⟩ | ⟨e', he', hee⟩⟩
      · left; exact ⟨p, ⟨hp, by cases Sum.inl.inj (letterEquiv.symm.injective hpp); exact hp'⟩, rfl⟩
      · cases letterEquiv.symm.injective hee
      · cases letterEquiv.symm.injective hpp
      · right; exact ⟨e, ⟨he, by cases Sum.inr.inj (letterEquiv.symm.injective hee); exact he'⟩, rfl⟩
    · rintro (⟨p, ⟨hp1, hp2⟩, rfl⟩ | ⟨e, ⟨he1, he2⟩, rfl⟩)
      · exact ⟨Or.inl ⟨p, hp1, rfl⟩, Or.inl ⟨p, hp2, rfl⟩⟩
      · exact ⟨Or.inr ⟨e, he1, rfl⟩, Or.inr ⟨e, he2, rfl⟩⟩
  have hdisj : Disjoint
      ((pgLine ℓ₁ ∩ pgLine ℓ₂).image (fun p => letterEquiv.symm (Sum.inl p)))
      ((E₁ ∩ E₂).image (fun e => letterEquiv.symm (Sum.inr e))) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_image] at ht1 ht2
    rcases ht1 with ⟨p, _, rfl⟩
    rcases ht2 with ⟨e, _, heq'⟩
    cases letterEquiv.symm.injective heq'
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (letterEquiv.symm.injective h)),
    Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (letterEquiv.symm.injective h))]

lemma mem_link_inl (ℓ : Pt64) (E : Finset (Fin 7)) (p : Pt64) :
    letterEquiv.symm (Sum.inl p) ∈ ordLink ℓ ∪ extraLink E ↔ p ∈ pgLine ℓ := by
  simp only [Finset.mem_union, ordLink, extraLink, Finset.mem_image]
  constructor
  · rintro (⟨p', hp', h⟩ | ⟨e, _, h⟩)
    · cases Sum.inl.inj (letterEquiv.symm.injective h); exact hp'
    · cases letterEquiv.symm.injective h
  · intro hp
    exact Or.inl ⟨p, hp, rfl⟩

lemma mem_link_inr (ℓ : Pt64) (E : Finset (Fin 7)) (e : Fin 7) :
    letterEquiv.symm (Sum.inr e) ∈ ordLink ℓ ∪ extraLink E ↔ e ∈ E := by
  simp only [Finset.mem_union, ordLink, extraLink, Finset.mem_image]
  constructor
  · rintro (⟨p, _, h⟩ | ⟨e', he', h⟩)
    · cases letterEquiv.symm.injective h
    · cases Sum.inr.inj (letterEquiv.symm.injective h); exact he'
  · intro he
    exact Or.inr ⟨e, he, rfl⟩

/-- Links of vertices in parts `A` and `B`. -/
noncomputable def designLinkA (r : ℕ) (x : DesignVA r) : Finset (SignedLetter DesignS) :=
  ordLink x.1 ∪ extraLink (extraA r x)

noncomputable def designLinkB (r : ℕ) (y : DesignVB r) : Finset (SignedLetter DesignS) :=
  ordLink y.1 ∪ extraLink (extraB r y)

@[simp]
lemma mem_designLinkA_inl (r : ℕ) (x : DesignVA r) (p : Pt64) :
    letterEquiv.symm (Sum.inl p) ∈ designLinkA r x ↔ p ∈ pgLine x.1 :=
  mem_link_inl x.1 (extraA r x) p

@[simp]
lemma mem_designLinkA_inr (r : ℕ) (x : DesignVA r) (e : Fin 7) :
    letterEquiv.symm (Sum.inr e) ∈ designLinkA r x ↔ e ∈ extraA r x :=
  mem_link_inr x.1 (extraA r x) e

@[simp]
lemma mem_designLinkB_inl (r : ℕ) (y : DesignVB r) (p : Pt64) :
    letterEquiv.symm (Sum.inl p) ∈ designLinkB r y ↔ p ∈ pgLine y.1 :=
  mem_link_inl y.1 (extraB r y) p

@[simp]
lemma mem_designLinkB_inr (r : ℕ) (y : DesignVB r) (e : Fin 7) :
    letterEquiv.symm (Sum.inr e) ∈ designLinkB r y ↔ e ∈ extraB r y :=
  mem_link_inr y.1 (extraB r y) e

/-- Helper: cardinality of a filtered product `α × β` as a sum over `α`. -/
lemma card_filter_prod_univ {α β : Type} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : α, (Finset.univ.filter (fun b : β => P (a, b))).card := by
  rw [Finset.card_filter]
  simp_rw [Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- Fiber count of extra letter `e` in `A` at a fixed line `ℓ`. -/
lemma card_extraA_at_line (r : ℕ) (ℓ : Pt64) (e : Fin 7) :
    (Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j))).card =
      if ℓ = line0 then 4 * bLen r + 1
      else if isBoostLine ℓ then 4 * (bLen r + 1)
      else 4 * bLen r := by
  have hbpos : 0 < bLen r := by unfold bLen; omega
  have hbpos1 : 0 < bLen r + 1 := by omega
  have hfit1 : 1 + 7 * bLen r ≤ mA r := by unfold bLen mA; omega
  have hfitB : 0 + 7 * (bLen r + 1) ≤ mA r := by unfold bLen mA; omega
  have hfit0 : 0 + 7 * bLen r ≤ mA r := by unfold bLen mA; omega
  by_cases h0 : ℓ = line0
  · simp only [h0, ↓reduceIte]
    let j0 : Fin (mA r) := ⟨0, by unfold mA; omega⟩
    have hj0_val : j0.1 = 0 := rfl
    have hsplit : Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (line0, j)) =
        insert j0 (Finset.univ.filter (fun j : Fin (mA r) => e ∈ blockExtra (bLen r) 1 j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, extraA,
        ↓reduceIte]
      by_cases hj : j.1 = 0
      · have hj0 : j = j0 := Fin.ext hj
        simp [hj0, hj0_val]
      · have hjne : j ≠ j0 := fun h => hj (congrArg Fin.val h)
        simp [hj, hjne]
    have hnotmem : j0 ∉ Finset.univ.filter (fun j : Fin (mA r) => e ∈ blockExtra (bLen r) 1 j.1) := by
      rw [Finset.mem_filter]
      rintro ⟨_, hm⟩
      unfold blockExtra at hm
      simp [j0] at hm
    rw [hsplit, Finset.card_insert_of_notMem hnotmem,
      card_filter_mem_blockExtra hbpos hfit1 e, add_comm]
  · simp only [h0, ↓reduceIte]
    by_cases hB : isBoostLine ℓ = true
    · simp only [hB, ↓reduceIte]
      have heq : Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j)) =
          Finset.univ.filter (fun j : Fin (mA r) => e ∈ blockExtra (bLen r + 1) 0 j.1) := by
        ext j; simp [extraA, h0, hB]
      rw [heq, card_filter_mem_blockExtra hbpos1 hfitB e]
    · simp only [hB, Bool.false_eq_true, ↓reduceIte]
      have heq : Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j)) =
          Finset.univ.filter (fun j : Fin (mA r) => e ∈ blockExtra (bLen r) 0 j.1) := by
        ext j; simp [extraA, h0, hB]
      rw [heq, card_filter_mem_blockExtra hbpos hfit0 e]

/-- Pair fiber count of distinct extra letters `e₁ ≠ e₂` in `A` at a fixed line `ℓ`. -/
lemma card_extraA_pair_at_line (r : ℕ) (ℓ : Pt64) {e₁ e₂ : Fin 7} (hne : e₁ ≠ e₂) :
    (Finset.univ.filter (fun j : Fin (mA r) => e₁ ∈ extraA r (ℓ, j) ∧ e₂ ∈ extraA r (ℓ, j))).card =
      if ℓ = line0 then 2 * bLen r + 1
      else if isBoostLine ℓ then 2 * (bLen r + 1)
      else 2 * bLen r := by
  have hbpos : 0 < bLen r := by unfold bLen; omega
  have hbpos1 : 0 < bLen r + 1 := by omega
  have hfit1 : 1 + 7 * bLen r ≤ mA r := by unfold bLen mA; omega
  have hfitB : 0 + 7 * (bLen r + 1) ≤ mA r := by unfold bLen mA; omega
  have hfit0 : 0 + 7 * bLen r ≤ mA r := by unfold bLen mA; omega
  by_cases h0 : ℓ = line0
  · simp only [h0, ↓reduceIte]
    let j0 : Fin (mA r) := ⟨0, by unfold mA; omega⟩
    have hj0_val : j0.1 = 0 := rfl
    have hsplit : Finset.univ.filter (fun j : Fin (mA r) =>
          e₁ ∈ extraA r (line0, j) ∧ e₂ ∈ extraA r (line0, j)) =
        insert j0 (Finset.univ.filter (fun j : Fin (mA r) =>
          e₁ ∈ blockExtra (bLen r) 1 j.1 ∧ e₂ ∈ blockExtra (bLen r) 1 j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, extraA,
        ↓reduceIte]
      by_cases hj : j.1 = 0
      · have hj0 : j = j0 := Fin.ext hj
        simp [hj0, hj0_val]
      · have hjne : j ≠ j0 := fun h => hj (congrArg Fin.val h)
        simp [hj, hjne]
    have hnotmem : j0 ∉ Finset.univ.filter (fun j : Fin (mA r) =>
        e₁ ∈ blockExtra (bLen r) 1 j.1 ∧ e₂ ∈ blockExtra (bLen r) 1 j.1) := by
      rw [Finset.mem_filter]
      rintro ⟨_, hm, _⟩
      unfold blockExtra at hm
      simp [j0] at hm
    rw [hsplit, Finset.card_insert_of_notMem hnotmem,
      card_filter_mem_blockExtra_pair hbpos hfit1 hne, add_comm]
  · simp only [h0, ↓reduceIte]
    by_cases hB : isBoostLine ℓ = true
    · simp only [hB, ↓reduceIte]
      have heq : Finset.univ.filter (fun j : Fin (mA r) => e₁ ∈ extraA r (ℓ, j) ∧ e₂ ∈ extraA r (ℓ, j)) =
          Finset.univ.filter (fun j : Fin (mA r) =>
            e₁ ∈ blockExtra (bLen r + 1) 0 j.1 ∧ e₂ ∈ blockExtra (bLen r + 1) 0 j.1) := by
        ext j; simp [extraA, h0, hB]
      rw [heq, card_filter_mem_blockExtra_pair hbpos1 hfitB hne]
    · simp only [hB, Bool.false_eq_true, ↓reduceIte]
      have heq : Finset.univ.filter (fun j : Fin (mA r) => e₁ ∈ extraA r (ℓ, j) ∧ e₂ ∈ extraA r (ℓ, j)) =
          Finset.univ.filter (fun j : Fin (mA r) =>
            e₁ ∈ blockExtra (bLen r) 0 j.1 ∧ e₂ ∈ blockExtra (bLen r) 0 j.1) := by
        ext j; simp [extraA, h0, hB]
      rw [heq, card_filter_mem_blockExtra_pair hbpos hfit0 hne]

/-- Exact vertex count for EVERY signed letter `t` in `VA r`: always `65 * mA r`! -/
lemma card_VA_with_letter (r : ℕ) (t : SignedLetter DesignS) :
    (Finset.univ.filter (fun x : DesignVA r => t ∈ designLinkA r x)).card = 65 * mA r := by
  have ht : t = letterEquiv.symm (letterEquiv t) := (letterEquiv.symm_apply_apply t).symm
  rw [ht]
  cases h : letterEquiv t with
  | inl p =>
    rw [card_filter_prod_univ]
    have hinner : ∀ ℓ : Pt64,
        (Finset.univ.filter (fun j : Fin (mA r) =>
          letterEquiv.symm (Sum.inl p) ∈ designLinkA r (ℓ, j))).card =
          if p ∈ pgLine ℓ then mA r else 0 := by
      intro ℓ
      simp only [mem_designLinkA_inl]
      split_ifs with hp
      · simp [hp]
      · simp [hp]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      card_lines_through64]
  | inr e =>
    rw [card_filter_prod_univ]
    have hinner : ∀ ℓ : Pt64,
        (Finset.univ.filter (fun j : Fin (mA r) =>
          letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j))).card =
          4 * bLen r + (if ℓ = line0 then 1 else 0) + (if isBoostLine ℓ = true then 4 else 0) := by
      intro ℓ
      have h1 : Finset.univ.filter (fun j : Fin (mA r) =>
            letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j)) =
          Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j)) := by
        ext j; simp
      rw [h1, card_extraA_at_line]
      by_cases h0 : ℓ = line0
      · subst h0; simp [isBoostLine_line0]
      · by_cases hB : isBoostLine ℓ = true
        · simp [h0, hB]; omega
        · simp [h0, hB]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_Pt64]
    have hsum0 : (∑ ℓ : Pt64, if ℓ = line0 then 1 else 0) = 1 := by simp
    have hsumB : (∑ ℓ : Pt64, if isBoostLine ℓ = true then 4 else 0) = 64 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
        card_boostLines]
    rw [hsum0, hsumB]
    unfold bLen mA
    omega

/-- Exact vertex count for EVERY signed letter `t` in `VB r`: always `65 * mB r`! -/
lemma card_VB_with_letter (r : ℕ) (t : SignedLetter DesignS) :
    (Finset.univ.filter (fun y : DesignVB r => t ∈ designLinkB r y)).card = 65 * mB r := by
  have ht : t = letterEquiv.symm (letterEquiv t) := (letterEquiv.symm_apply_apply t).symm
  rw [ht]
  cases h : letterEquiv t with
  | inl p =>
    rw [card_filter_prod_univ]
    have hinner : ∀ ℓ : Pt64,
        (Finset.univ.filter (fun j : Fin (mB r) =>
          letterEquiv.symm (Sum.inl p) ∈ designLinkB r (ℓ, j))).card =
          if p ∈ pgLine ℓ then mB r else 0 := by
      intro ℓ
      simp only [mem_designLinkB_inl]
      split_ifs with hp <;> simp [hp]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      card_lines_through64]
  | inr e =>
    rw [card_filter_prod_univ]
    have hbpos : 0 < bLen r := by unfold bLen; omega
    have hfit0 : 0 + 7 * bLen r ≤ mB r := by unfold bLen mB; omega
    have hinner : ∀ ℓ : Pt64,
        (Finset.univ.filter (fun j : Fin (mB r) =>
          letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j))).card = 4 * bLen r := by
      intro ℓ
      have h1 : Finset.univ.filter (fun j : Fin (mB r) =>
            letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j)) =
          Finset.univ.filter (fun j : Fin (mB r) => e ∈ blockExtra (bLen r) 0 j.1) := by
        ext j; simp [extraB]
      rw [h1, card_filter_mem_blockExtra hbpos hfit0 e]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_Pt64]
    unfold bLen mB
    omega

/-- Pair-count bound in `VA r` matching `turnA`. -/
lemma design_turnA (r : ℕ) (a b : SignedLetter DesignS) (hne : b ≠ invLetter a) :
    ((Finset.univ.filter (fun x : DesignVA r =>
        invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card : ℝ) ≤
      ((Finset.univ.filter (fun x : DesignVA r => a ∈ designLinkA r x)).card : ℝ) *
        (1 + 1 / (4 * ((r : ℝ) + 1))) * designWMat a b := by
  rw [card_VA_with_letter]
  have ha_eq : invLetter a = letterEquiv.symm (letterEquiv (invLetter a)) :=
    (letterEquiv.symm_apply_apply _).symm
  have hb_eq : b = letterEquiv.symm (letterEquiv b) :=
    (letterEquiv.symm_apply_apply _).symm
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hfac_ge1 : (1 : ℝ) ≤ 1 + 1 / (4 * ((r : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ 1 / (4 * ((r : ℝ) + 1)) := by positivity
    linarith
  have hw : designWMat a b =
      match isExtra (invLetter a), isExtra b with
      | false, false => (1 : ℝ) / 65
      | true, true => (1 : ℝ) / 2
      | _, _ => (65 : ℝ) / 4161 := by
    unfold designWMat
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]
    rfl
  rw [hw, ← isExtra_letterEquiv_isRight (invLetter a), ← isExtra_letterEquiv_isRight b]
  cases hA : letterEquiv (invLetter a) with
  | inl p₁ =>
    cases hB : letterEquiv b with
    | inl p₂ =>
      -- Both ordinary (`p₁ ≠ p₂`)
      have hp_ne : p₁ ≠ p₂ := by
        intro heq
        apply hne
        apply letterEquiv.injective
        rw [hA, hB, heq]
      have hcnt : (Finset.univ.filter (fun x : DesignVA r =>
          invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card = mA r := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mA r) =>
              letterEquiv.symm (Sum.inl p₁) ∈ designLinkA r (ℓ, j) ∧
              letterEquiv.symm (Sum.inl p₂) ∈ designLinkA r (ℓ, j))).card =
              if p₁ ∈ pgLine ℓ ∧ p₂ ∈ pgLine ℓ then mA r else 0 := by
          intro ℓ
          simp only [mem_designLinkA_inl]
          split_ifs with hp <;> simp [hp]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          card_lines_through64_pair hp_ne, one_mul]
      rw [hcnt]
      simp only [Sum.isRight_inl, Nat.cast_mul, Nat.cast_ofNat]
      have hm_nonneg : (0 : ℝ) ≤ (mA r : ℝ) := Nat.cast_nonneg _
      have h1 : (65 : ℝ) * (mA r : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((1 : ℝ) / 65) =
          (mA r : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) := by ring
      rw [h1]
      exact le_mul_of_one_le_right hm_nonneg hfac_ge1
    | inr e =>
      -- `invLetter a` ordinary `p₁`, `b` extra `e`
      have hcnt_le : (Finset.univ.filter (fun x : DesignVA r =>
          invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card ≤
          65 * (4 * bLen r) + 65 := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mA r) =>
              letterEquiv.symm (Sum.inl p₁) ∈ designLinkA r (ℓ, j) ∧
              letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j))).card ≤
              (if p₁ ∈ pgLine ℓ then 4 * bLen r else 0) +
              (if ℓ = line0 then 1 else 0) +
              (if isBoostLine ℓ = true then 4 else 0) := by
          intro ℓ
          by_cases hp : p₁ ∈ pgLine ℓ
          · have heq : Finset.univ.filter (fun j : Fin (mA r) =>
                letterEquiv.symm (Sum.inl p₁) ∈ designLinkA r (ℓ, j) ∧
                letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j)) =
                Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j)) := by
              ext j; simp [hp]
            rw [heq, card_extraA_at_line]
            simp only [hp, ↓reduceIte]
            by_cases h0 : ℓ = line0
            · subst h0; simp [isBoostLine_line0]
            · by_cases hBo : isBoostLine ℓ = true
              · simp [h0, hBo]; omega
              · simp [h0, hBo]
          · have hemp : Finset.univ.filter (fun j : Fin (mA r) =>
                letterEquiv.symm (Sum.inl p₁) ∈ designLinkA r (ℓ, j) ∧
                letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j)) = ∅ := by
              ext j; simp [hp]
            rw [hemp, Finset.card_empty]
            exact Nat.zero_le _
        have hsum_le := Finset.sum_le_sum (fun ℓ (_ : ℓ ∈ Finset.univ) => hinner ℓ)
        refine le_trans hsum_le ?_
        simp only [Finset.sum_add_distrib]
        have h1 : (∑ ℓ : Pt64, if p₁ ∈ pgLine ℓ then 4 * bLen r else 0) = 65 * (4 * bLen r) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            card_lines_through64]
        have h2 : (∑ ℓ : Pt64, if ℓ = line0 then 1 else 0) = 1 := by simp
        have h3 : (∑ ℓ : Pt64, if isBoostLine ℓ = true then 4 else 0) = 64 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            card_boostLines]
        rw [h1, h2, h3]
      have hcnt_r : ((Finset.univ.filter (fun x : DesignVA r =>
          invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card : ℝ) ≤
          65 * (4 * (65 * ((r : ℝ) + 1)) + 1) := by
        have hcast : ((Finset.univ.filter (fun x : DesignVA r =>
            invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card : ℝ) ≤
            ((65 * (4 * bLen r) + 65 : ℕ) : ℝ) := by exact_mod_cast hcnt_le
        refine le_trans hcast ?_
        unfold bLen
        push_cast
        linarith
      simp only [Sum.isRight_inl, Sum.isRight_inr]
      refine le_trans hcnt_r ?_
      have hmA_cast : ((65 * mA r : ℕ) : ℝ) = 65 * (4 * 4161 * ((r : ℝ) + 1) + 1) := by
        unfold mA; push_cast; ring
      rw [hmA_cast]
      have hden : (0 : ℝ) < 4 * 4161 * ((r : ℝ) + 1) := by positivity
      have hdiff :
          65 * (4 * 4161 * ((r : ℝ) + 1) + 1) * (1 + 1 / (4 * ((r : ℝ) + 1))) * (65 / 4161) -
            65 * (4 * (65 * ((r : ℝ) + 1)) + 1) =
          (65 * (4 * 4161 * 64 * ((r : ℝ) + 1) + 65 * 4 * ((r : ℝ) + 1) + 65)) /
            (4 * 4161 * ((r : ℝ) + 1)) := by
        field_simp [ne_of_gt hr_pos]
        ring
      have hpos_num : (0 : ℝ) ≤ 65 * (4 * 4161 * 64 * ((r : ℝ) + 1) + 65 * 4 * ((r : ℝ) + 1) + 65) := by
        positivity
      have hnonneg : (0 : ℝ) ≤
          65 * (4 * 4161 * ((r : ℝ) + 1) + 1) * (1 + 1 / (4 * ((r : ℝ) + 1))) * (65 / 4161) -
            65 * (4 * (65 * ((r : ℝ) + 1)) + 1) := by
        rw [hdiff]
        exact div_nonneg hpos_num (le_of_lt hden)
      linarith
  | inr e =>
    cases hB : letterEquiv b with
    | inl p₂ =>
      -- `invLetter a` extra `e`, `b` ordinary `p₂` (symmetric!)
      have hcnt_le : (Finset.univ.filter (fun x : DesignVA r =>
          invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card ≤
          65 * (4 * bLen r) + 65 := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mA r) =>
              letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j) ∧
              letterEquiv.symm (Sum.inl p₂) ∈ designLinkA r (ℓ, j))).card ≤
              (if p₂ ∈ pgLine ℓ then 4 * bLen r else 0) +
              (if ℓ = line0 then 1 else 0) +
              (if isBoostLine ℓ = true then 4 else 0) := by
          intro ℓ
          by_cases hp : p₂ ∈ pgLine ℓ
          · have heq : Finset.univ.filter (fun j : Fin (mA r) =>
                letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j) ∧
                letterEquiv.symm (Sum.inl p₂) ∈ designLinkA r (ℓ, j)) =
                Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j)) := by
              ext j; simp [hp]
            rw [heq, card_extraA_at_line]
            simp only [hp, ↓reduceIte]
            by_cases h0 : ℓ = line0
            · subst h0; simp [isBoostLine_line0]
            · by_cases hBo : isBoostLine ℓ = true
              · simp [h0, hBo]; omega
              · simp [h0, hBo]
          · have hemp : Finset.univ.filter (fun j : Fin (mA r) =>
                letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j) ∧
                letterEquiv.symm (Sum.inl p₂) ∈ designLinkA r (ℓ, j)) = ∅ := by
              ext j; simp [hp]
            rw [hemp, Finset.card_empty]
            exact Nat.zero_le _
        have hsum_le := Finset.sum_le_sum (fun ℓ (_ : ℓ ∈ Finset.univ) => hinner ℓ)
        refine le_trans hsum_le ?_
        simp only [Finset.sum_add_distrib]
        have h1 : (∑ ℓ : Pt64, if p₂ ∈ pgLine ℓ then 4 * bLen r else 0) = 65 * (4 * bLen r) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            card_lines_through64]
        have h2 : (∑ ℓ : Pt64, if ℓ = line0 then 1 else 0) = 1 := by simp
        have h3 : (∑ ℓ : Pt64, if isBoostLine ℓ = true then 4 else 0) = 64 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            card_boostLines]
        rw [h1, h2, h3]
      have hcnt_r : ((Finset.univ.filter (fun x : DesignVA r =>
          invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card : ℝ) ≤
          65 * (4 * (65 * ((r : ℝ) + 1)) + 1) := by
        have hcast : ((Finset.univ.filter (fun x : DesignVA r =>
            invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card : ℝ) ≤
            ((65 * (4 * bLen r) + 65 : ℕ) : ℝ) := by exact_mod_cast hcnt_le
        refine le_trans hcast ?_
        unfold bLen
        push_cast
        linarith
      simp only [Sum.isRight_inr, Sum.isRight_inl]
      refine le_trans hcnt_r ?_
      have hmA_cast : ((65 * mA r : ℕ) : ℝ) = 65 * (4 * 4161 * ((r : ℝ) + 1) + 1) := by
        unfold mA; push_cast; ring
      rw [hmA_cast]
      have hden : (0 : ℝ) < 4 * 4161 * ((r : ℝ) + 1) := by positivity
      have hdiff :
          65 * (4 * 4161 * ((r : ℝ) + 1) + 1) * (1 + 1 / (4 * ((r : ℝ) + 1))) * (65 / 4161) -
            65 * (4 * (65 * ((r : ℝ) + 1)) + 1) =
          (65 * (4 * 4161 * 64 * ((r : ℝ) + 1) + 65 * 4 * ((r : ℝ) + 1) + 65)) /
            (4 * 4161 * ((r : ℝ) + 1)) := by
        field_simp [ne_of_gt hr_pos]
        ring
      have hpos_num : (0 : ℝ) ≤ 65 * (4 * 4161 * 64 * ((r : ℝ) + 1) + 65 * 4 * ((r : ℝ) + 1) + 65) := by
        positivity
      have hnonneg : (0 : ℝ) ≤
          65 * (4 * 4161 * ((r : ℝ) + 1) + 1) * (1 + 1 / (4 * ((r : ℝ) + 1))) * (65 / 4161) -
            65 * (4 * (65 * ((r : ℝ) + 1)) + 1) := by
        rw [hdiff]
        exact div_nonneg hpos_num (le_of_lt hden)
      linarith
    | inr e₂ =>
      -- Both extra (`e ≠ e₂`)
      have he_ne : e ≠ e₂ := by
        intro heq
        apply hne
        apply letterEquiv.injective
        rw [hA, hB, heq]
      have hcnt : (Finset.univ.filter (fun x : DesignVA r =>
          invLetter a ∈ designLinkA r x ∧ b ∈ designLinkA r x)).card =
          4161 * (2 * bLen r) + 33 := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mA r) =>
              letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j) ∧
              letterEquiv.symm (Sum.inr e₂) ∈ designLinkA r (ℓ, j))).card =
              2 * bLen r + (if ℓ = line0 then 1 else 0) + (if isBoostLine ℓ = true then 2 else 0) := by
          intro ℓ
          have h1 : Finset.univ.filter (fun j : Fin (mA r) =>
                letterEquiv.symm (Sum.inr e) ∈ designLinkA r (ℓ, j) ∧
                letterEquiv.symm (Sum.inr e₂) ∈ designLinkA r (ℓ, j)) =
              Finset.univ.filter (fun j : Fin (mA r) => e ∈ extraA r (ℓ, j) ∧ e₂ ∈ extraA r (ℓ, j)) := by
            ext j; simp
          rw [h1, card_extraA_pair_at_line r ℓ he_ne]
          by_cases h0 : ℓ = line0
          · subst h0; simp [isBoostLine_line0]
          · by_cases hBo : isBoostLine ℓ = true
            · simp [h0, hBo]; omega
            · simp [h0, hBo]
        simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          card_Pt64]
        have hsum0 : (∑ ℓ : Pt64, if ℓ = line0 then 1 else 0) = 1 := by simp
        have hsumB : (∑ ℓ : Pt64, if isBoostLine ℓ = true then 2 else 0) = 32 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            card_boostLines]
        rw [hsum0, hsumB]
      rw [hcnt]
      simp only [Sum.isRight_inr]
      have hlhs_cast : ((4161 * (2 * bLen r) + 33 : ℕ) : ℝ) =
          4161 * (2 * 65 * ((r : ℝ) + 1)) + 33 := by
        unfold bLen; push_cast; ring
      have hrhs_cast : ((65 * mA r : ℕ) : ℝ) = 65 * (4 * 4161 * ((r : ℝ) + 1) + 1) := by
        unfold mA; push_cast; ring
      rw [hlhs_cast, hrhs_cast]
      have hden : (0 : ℝ) < 8 * ((r : ℝ) + 1) := by positivity
      have hdiff :
          65 * (4 * 4161 * ((r : ℝ) + 1) + 1) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((1 : ℝ) / 2) -
            (4161 * (2 * 65 * ((r : ℝ) + 1)) + 33) =
          ((65 * 4 * 4161 - 4) * ((r : ℝ) + 1) + 65) / (8 * ((r : ℝ) + 1)) := by
        field_simp [ne_of_gt hr_pos]
        ring
      have hpos_num : (0 : ℝ) ≤ (65 * 4 * 4161 - 4) * ((r : ℝ) + 1) + 65 := by
        have : (0 : ℝ) < (r : ℝ) + 1 := hr_pos
        linarith
      have hnonneg : (0 : ℝ) ≤
          65 * (4 * 4161 * ((r : ℝ) + 1) + 1) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((1 : ℝ) / 2) -
            (4161 * (2 * 65 * ((r : ℝ) + 1)) + 33) := by
        rw [hdiff]
        exact div_nonneg hpos_num (le_of_lt hden)
      linarith

/-- Pair-count bound in `VB r` matching `turnB` (holds with exact equality before the `1 + 1/(4(r+1))` factor). -/
lemma design_turnB (r : ℕ) (a b : SignedLetter DesignS) (hne : b ≠ invLetter a) :
    ((Finset.univ.filter (fun y : DesignVB r =>
        invLetter a ∈ designLinkB r y ∧ b ∈ designLinkB r y)).card : ℝ) ≤
      ((Finset.univ.filter (fun y : DesignVB r => a ∈ designLinkB r y)).card : ℝ) *
        (1 + 1 / (4 * ((r : ℝ) + 1))) * designWMat a b := by
  rw [card_VB_with_letter]
  have ha_eq : invLetter a = letterEquiv.symm (letterEquiv (invLetter a)) :=
    (letterEquiv.symm_apply_apply _).symm
  have hb_eq : b = letterEquiv.symm (letterEquiv b) :=
    (letterEquiv.symm_apply_apply _).symm
  have hbpos : 0 < bLen r := by unfold bLen; omega
  have hfit0 : 0 + 7 * bLen r ≤ mB r := by unfold bLen mB; omega
  have hfac_ge1 : (1 : ℝ) ≤ 1 + 1 / (4 * ((r : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ 1 / (4 * ((r : ℝ) + 1)) := by positivity
    linarith
  have hw : designWMat a b =
      match isExtra (invLetter a), isExtra b with
      | false, false => (1 : ℝ) / 65
      | true, true => (1 : ℝ) / 2
      | _, _ => (65 : ℝ) / 4161 := by
    unfold designWMat
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]
    rfl
  rw [hw, ← isExtra_letterEquiv_isRight (invLetter a), ← isExtra_letterEquiv_isRight b]
  cases hA : letterEquiv (invLetter a) with
  | inl p₁ =>
    cases hB : letterEquiv b with
    | inl p₂ =>
      have hp_ne : p₁ ≠ p₂ := by
        intro heq; apply hne; apply letterEquiv.injective; rw [hA, hB, heq]
      have hcnt : (Finset.univ.filter (fun y : DesignVB r =>
          invLetter a ∈ designLinkB r y ∧ b ∈ designLinkB r y)).card = mB r := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mB r) =>
              letterEquiv.symm (Sum.inl p₁) ∈ designLinkB r (ℓ, j) ∧
              letterEquiv.symm (Sum.inl p₂) ∈ designLinkB r (ℓ, j))).card =
              if p₁ ∈ pgLine ℓ ∧ p₂ ∈ pgLine ℓ then mB r else 0 := by
          intro ℓ; simp only [mem_designLinkB_inl]; split_ifs with hp <;> simp [hp]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          card_lines_through64_pair hp_ne, one_mul]
      rw [hcnt]
      simp only [Sum.isRight_inl, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (65 : ℝ) * (mB r : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((1 : ℝ) / 65) =
          (mB r : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) := by ring
      rw [h1]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hfac_ge1
    | inr e =>
      have hcnt : (Finset.univ.filter (fun y : DesignVB r =>
          invLetter a ∈ designLinkB r y ∧ b ∈ designLinkB r y)).card = 65 * (4 * bLen r) := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mB r) =>
              letterEquiv.symm (Sum.inl p₁) ∈ designLinkB r (ℓ, j) ∧
              letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j))).card =
              if p₁ ∈ pgLine ℓ then 4 * bLen r else 0 := by
          intro ℓ
          by_cases hp : p₁ ∈ pgLine ℓ
          · simp only [hp, ↓reduceIte]
            have heq : Finset.univ.filter (fun j : Fin (mB r) =>
                letterEquiv.symm (Sum.inl p₁) ∈ designLinkB r (ℓ, j) ∧
                letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j)) =
                Finset.univ.filter (fun j : Fin (mB r) => e ∈ blockExtra (bLen r) 0 j.1) := by
              ext j; simp [extraB, hp]
            rw [heq, card_filter_mem_blockExtra hbpos hfit0 e]
          · simp only [hp, ↓reduceIte]
            have hemp : Finset.univ.filter (fun j : Fin (mB r) =>
                letterEquiv.symm (Sum.inl p₁) ∈ designLinkB r (ℓ, j) ∧
                letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j)) = ∅ := by
              ext j; simp [hp]
            rw [hemp, Finset.card_empty]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          card_lines_through64]
      rw [hcnt]
      simp only [Sum.isRight_inl, Sum.isRight_inr]
      have hbase : ((65 * (4 * bLen r) : ℕ) : ℝ) = ((65 * mB r : ℕ) : ℝ) * ((65 : ℝ) / 4161) := by
        unfold bLen mB; push_cast; ring
      rw [hbase]
      have hrearr : ((65 * mB r : ℕ) : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((65 : ℝ) / 4161) =
          (((65 * mB r : ℕ) : ℝ) * ((65 : ℝ) / 4161)) * (1 + 1 / (4 * ((r : ℝ) + 1))) := by ring
      rw [hrearr]
      exact le_mul_of_one_le_right (by positivity) hfac_ge1
  | inr e =>
    cases hB : letterEquiv b with
    | inl p₂ =>
      have hcnt : (Finset.univ.filter (fun y : DesignVB r =>
          invLetter a ∈ designLinkB r y ∧ b ∈ designLinkB r y)).card = 65 * (4 * bLen r) := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mB r) =>
              letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j) ∧
              letterEquiv.symm (Sum.inl p₂) ∈ designLinkB r (ℓ, j))).card =
              if p₂ ∈ pgLine ℓ then 4 * bLen r else 0 := by
          intro ℓ
          by_cases hp : p₂ ∈ pgLine ℓ
          · simp only [hp, ↓reduceIte]
            have heq : Finset.univ.filter (fun j : Fin (mB r) =>
                letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j) ∧
                letterEquiv.symm (Sum.inl p₂) ∈ designLinkB r (ℓ, j)) =
                Finset.univ.filter (fun j : Fin (mB r) => e ∈ blockExtra (bLen r) 0 j.1) := by
              ext j; simp [extraB, hp]
            rw [heq, card_filter_mem_blockExtra hbpos hfit0 e]
          · simp only [hp, ↓reduceIte]
            have hemp : Finset.univ.filter (fun j : Fin (mB r) =>
                letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j) ∧
                letterEquiv.symm (Sum.inl p₂) ∈ designLinkB r (ℓ, j)) = ∅ := by
              ext j; simp [hp]
            rw [hemp, Finset.card_empty]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          card_lines_through64]
      rw [hcnt]
      simp only [Sum.isRight_inr, Sum.isRight_inl]
      have hbase : ((65 * (4 * bLen r) : ℕ) : ℝ) = ((65 * mB r : ℕ) : ℝ) * ((65 : ℝ) / 4161) := by
        unfold bLen mB; push_cast; ring
      rw [hbase]
      have hrearr : ((65 * mB r : ℕ) : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((65 : ℝ) / 4161) =
          (((65 * mB r : ℕ) : ℝ) * ((65 : ℝ) / 4161)) * (1 + 1 / (4 * ((r : ℝ) + 1))) := by ring
      rw [hrearr]
      exact le_mul_of_one_le_right (by positivity) hfac_ge1
    | inr e₂ =>
      have he_ne : e ≠ e₂ := by
        intro heq; apply hne; apply letterEquiv.injective; rw [hA, hB, heq]
      have hcnt : (Finset.univ.filter (fun y : DesignVB r =>
          invLetter a ∈ designLinkB r y ∧ b ∈ designLinkB r y)).card = 4161 * (2 * bLen r) := by
        rw [ha_eq, hb_eq, hA, hB, card_filter_prod_univ]
        have hinner : ∀ ℓ : Pt64,
            (Finset.univ.filter (fun j : Fin (mB r) =>
              letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j) ∧
              letterEquiv.symm (Sum.inr e₂) ∈ designLinkB r (ℓ, j))).card = 2 * bLen r := by
          intro ℓ
          have heq : Finset.univ.filter (fun j : Fin (mB r) =>
              letterEquiv.symm (Sum.inr e) ∈ designLinkB r (ℓ, j) ∧
              letterEquiv.symm (Sum.inr e₂) ∈ designLinkB r (ℓ, j)) =
              Finset.univ.filter (fun j : Fin (mB r) =>
                e ∈ blockExtra (bLen r) 0 j.1 ∧ e₂ ∈ blockExtra (bLen r) 0 j.1) := by
            ext j; simp [extraB]
          rw [heq, card_filter_mem_blockExtra_pair hbpos hfit0 he_ne]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_Pt64]
      rw [hcnt]
      simp only [Sum.isRight_inr]
      have hbase : ((4161 * (2 * bLen r) : ℕ) : ℝ) = ((65 * mB r : ℕ) : ℝ) * ((1 : ℝ) / 2) := by
        unfold bLen mB; push_cast; ring
      rw [hbase]
      have hrearr : ((65 * mB r : ℕ) : ℝ) * (1 + 1 / (4 * ((r : ℝ) + 1))) * ((1 : ℝ) / 2) =
          (((65 * mB r : ℕ) : ℝ) * ((1 : ℝ) / 2)) * (1 + 1 / (4 * ((r : ℝ) + 1))) := by ring
      rw [hrearr]
      exact le_mul_of_one_le_right (by positivity) hfac_ge1

end DesignConstruction

/-- Concrete two-part finite-geometry design built from `PG(2, 64)` and the
    7 extra Fano letters, with `m_r = 4 * v * (r + 1) + 1`. -/
noncomputable def fanoPG64DesignConcrete : TwoPartDesign where
  S := DesignS
  finS := inferInstance
  decS := inferInstance
  nonemptyS := ⟨⟨0, by omega⟩⟩
  dMin := 65
  dMax := 72
  hdMin := by omega
  hdLe := by omega
  pMin := (65 : ℝ) / (3 * 4161)
  hpMin_pos := by norm_num
  hpMin_le_one := by norm_num
  wMat := designWMat
  wMat_nonneg := designWMat_nonneg
  wMat_le_one := designWMat_le_one
  wMat_inv_zero := designWMat_inv_zero
  wMin := (1 : ℝ) / 65
  hwMin_pos := by norm_num
  hwMin_le := fun _ _ hne => designWMat_ge_wMin hne
  δ := designDelta
  hδ_pos := designDelta_pos
  h0 := 3102
  wordWeight_sq_sum_le := wordWeight_sq_sum_le_design
  VA := DesignVA
  finVA := fun _ => inferInstance
  decVA := fun _ => inferInstance
  VB := DesignVB
  finVB := fun _ => inferInstance
  decVB := fun _ => inferInstance
  linkA := designLinkA
  linkB := designLinkB
  xA := rootA
  xB := rootB
  degA := fun r x => by
    rw [designLinkA, card_ordLink_union_extraLink]
    have hle : (extraA r x).card ≤ 7 := by
      calc (extraA r x).card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ _
        _ = 7 := by simp
    omega
  degB := fun r y => by
    rw [designLinkB, card_ordLink_union_extraLink]
    have hle : (extraB r y).card ≤ 4 := card_blockExtra_le _ _ _
    omega
  balancedA := fun r t => by
    rw [card_VA_with_letter, card_VA_with_letter]
  balancedB := fun r t => by
    rw [card_VB_with_letter, card_VB_with_letter]
  pMinA := fun r t => by
    rw [card_VA_with_letter]
    have hcardA : Fintype.card (DesignVA r) = 4161 * mA r := by
      rw [Fintype.card_prod, card_Pt64, Fintype.card_fin]
    have hcardB : Fintype.card (DesignVB r) = 4161 * mB r := by
      rw [Fintype.card_prod, card_Pt64, Fintype.card_fin]
    rw [hcardA, hcardB]
    unfold mA mB
    push_cast
    linarith
  pMinB := fun r t => by
    rw [card_VB_with_letter]
    have hcardA : Fintype.card (DesignVA r) = 4161 * mA r := by
      rw [Fintype.card_prod, card_Pt64, Fintype.card_fin]
    have hcardB : Fintype.card (DesignVB r) = 4161 * mB r := by
      rw [Fintype.card_prod, card_Pt64, Fintype.card_fin]
    rw [hcardA, hcardB]
    unfold mA mB
    push_cast
    linarith
  turnA := design_turnA
  turnB := design_turnB
  even_xA := fun r => by
    rw [designLinkA, extraA_rootA, card_ordLink_union_extraLink, Finset.card_univ, Fintype.card_fin]
    exact ⟨36, by norm_num⟩
  odd_AA := fun r x x' hne => by
    rw [designLinkA, designLinkA, card_inter_links]
    have hodd : Odd (pgLine x.1 ∩ pgLine x'.1).card := odd_card_pgLine64_inter x.1 x'.1
    have hev : Even (extraA r x ∩ extraA r x').card := by
      by_cases hx : x = rootA r
      · have hx' : x' ≠ rootA r := by
          intro h; apply hne; rw [hx, h]
        rw [hx, extraA_rootA]
        exact even_card_inter_of_empty_or_fano (Or.inr (Or.inr rfl))
          (extraA_eq_empty_or_fano_of_ne hx')
      · rw [Finset.inter_comm]
        by_cases hx' : x' = rootA r
        · rw [hx', extraA_rootA]
          exact even_card_inter_of_empty_or_fano (Or.inr (Or.inr rfl))
            (extraA_eq_empty_or_fano_of_ne hx)
        · rcases extraA_eq_empty_or_fano_of_ne hx' with h1 | h1
          · exact even_card_inter_of_empty_or_fano (Or.inl h1) (extraA_eq_empty_or_fano_of_ne hx)
          · exact even_card_inter_of_empty_or_fano (Or.inr (Or.inl h1))
              (extraA_eq_empty_or_fano_of_ne hx)
    exact Odd.add_even hodd hev
  odd_AB := fun r x y => by
    rw [designLinkA, designLinkB, card_inter_links]
    have hodd : Odd (pgLine x.1 ∩ pgLine y.1).card := odd_card_pgLine64_inter x.1 y.1
    have hev : Even (extraA r x ∩ extraB r y).card := by
      by_cases hx : x = rootA r
      · rw [hx, extraA_rootA]
        exact even_card_inter_of_empty_or_fano (Or.inr (Or.inr rfl)) (extraB_eq_empty_or_fano r y)
      · rcases extraA_eq_empty_or_fano_of_ne hx with h1 | h1
        · exact even_card_inter_of_empty_or_fano (Or.inl h1) (extraB_eq_empty_or_fano r y)
        · exact even_card_inter_of_empty_or_fano (Or.inr (Or.inl h1)) (extraB_eq_empty_or_fano r y)
    exact Odd.add_even hodd hev
  hn_tendsto := fun N => ⟨N, fun r hr => by
    have hcardA : Fintype.card (DesignVA r) = 4161 * mA r := by
      rw [Fintype.card_prod, card_Pt64, Fintype.card_fin]
    have hcardB : Fintype.card (DesignVB r) = 4161 * mB r := by
      rw [Fintype.card_prod, card_Pt64, Fintype.card_fin]
    rw [hcardA, hcardB]
    unfold mA mB
    omega⟩

/-- Existence of a two-part finite-geometry design (witnessed by `fanoPG64DesignConcrete`). -/
private lemma nonempty_fanoPG64Design : Nonempty TwoPartDesign :=
  ⟨fanoPG64DesignConcrete⟩

/-- Frozen public two-part design extracted via `Classical.choice` so downstream consumers
    never trigger kernel reduction of large `Finset.univ` enumerations during unification. -/
noncomputable def fanoPG64Design : TwoPartDesign :=
  Classical.choice nonempty_fanoPG64Design

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design
