import Mathlib

/-!
# Erdős 616 — a strict saving in the transversal bound

Suppose there are counterexamples arbitrarily close to the ratio 1/5.
The normalization t is an integer strictly below the transversal number.
A finite covering and loss estimate forces a pair of edges whose intersection
has size asymptotic to t. A packing argument for such a pair controls
overlap with any prescribed test set outside the pair.

Take an ultralimit of normalized counting contents. Points in our set
representation avoid all negligible events. Consequently equality modulo
negligible error becomes equality of sets. A triangle of edges then forces
a core of mass two. Every half of a core extends to a new core, and all
halves have a common extension. This implies that every mass-two part of
a certain mass-three set is a core. Four suitably chosen edges now have
union of mass at most 44/3, contradicting the lower bound 15. To use the
local hypothesis we avoid the entire triple intersection at the finite
stage, before passing to the limit.

Problem and background on the Erdős–Hajnal–Tuza bound:
https://www.erdosproblems.com/616
-/

section
namespace E616

/-- An r-uniform family satisfying the local condition of #616 and having
transversal number strictly greater than t. -/
structure Graph (n r t : ℕ) where
  H : Finset (Finset (Fin n))
  uniform : ∀ e ∈ H, e.card = r
  hlocal : ∀ S : Finset (Fin n), S.card ≤ 3 * r - 3 →
    ∃ T : Finset (Fin n), T.card ≤ 1 ∧
      ∀ e ∈ H.filter (fun e => e ⊆ S), ∃ v ∈ T, v ∈ e
  hr : 3 ≤ r
  ht : 1 ≤ t
  avoid : ∀ T : Finset (Fin n), T.card ≤ t → ∃ e ∈ H, Disjoint T e

end E616
end

section
namespace E616
namespace Graph

variable {n r t : ℕ} (G : Graph n r t)
variable {A B C D : Finset (Fin n)}

/-- On a small union containing at least one edge, the local transversal
provides a vertex common to every edge contained in that union. -/
private theorem common {U : Finset (Fin n)} (hA : A ∈ G.H) (ha : A ⊆ U)
    (hu : U.card ≤ 3 * r - 3) :
    ∃ v, ∀ e ∈ G.H, e ⊆ U → v ∈ e := by
  obtain ⟨T, ht, hT⟩ := G.hlocal U hu
  obtain ⟨v, hv, _⟩ := hT A (Finset.mem_filter.mpr ⟨hA, ha⟩)
  refine ⟨v, ?_⟩
  intro e he heu
  obtain ⟨w, hw, hwe⟩ := hT e (Finset.mem_filter.mpr ⟨he, heu⟩)
  have hvw : v = w := Finset.card_le_one.mp ht v hv w hw
  exact hvw.symm ▸ hwe

theorem four_union (hA : A ∈ G.H) (hB : B ∈ G.H) (hC : C ∈ G.H) (hD : D ∈ G.H)
    (h : A ∩ B ∩ C ∩ D = ∅) : 3*r - 2 ≤ (A ∪ B ∪ C ∪ D).card := by
  by_contra hsmall
  have hu : (A ∪ B ∪ C ∪ D).card ≤ 3*r - 3 := by omega
  obtain ⟨v, hv⟩ := G.common hA (by intro x hx; simp [hx]) hu
  have ha := hv A hA (by intro x hx; simp [hx])
  have hb := hv B hB (by intro x hx; simp [hx])
  have hc := hv C hC (by intro x hx; simp [hx])
  have hd := hv D hD (by intro x hx; simp [hx])
  have : v ∈ A ∩ B ∩ C ∩ D := by simp [ha, hb, hc, hd]
  rw [h] at this
  exact Finset.notMem_empty v this

private theorem meet (hA : A ∈ G.H) (hB : B ∈ G.H) : 1 ≤ (A ∩ B).card := by
  have hr := G.hr
  have h := Finset.card_union_add_card_inter A B
  rw [G.uniform A hA, G.uniform B hB] at h
  have hu : (A ∪ B).card ≤ 3*r - 3 := by omega
  obtain ⟨v, hv⟩ := G.common hA (by intro x hx; simp [hx]) hu
  exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
    ⟨hv A hA (by intro x hx; simp [hx]), hv B hB (by intro x hx; simp [hx])⟩⟩

/-- The contribution to the loss from adding C to A and B. -/
private theorem loss_id (A B C : Finset (Fin n)) :
    (C ∩ (A ∪ B)).card + (A ∩ B ∩ C).card = (A ∩ C).card + (B ∩ C).card := by
  have h₁ : C ∩ (A ∪ B) = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have h₂ : A ∩ B ∩ C = (A ∩ C) ∩ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h₁, h₂, Finset.card_union_add_card_inter]

theorem triple (hA : A ∈ G.H) (hB : B ∈ G.H) (hC : C ∈ G.H) :
    (A ∩ B ∩ C).Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have h₁ := G.meet hA hB
  have h₂ := G.meet hA hC
  have h₃ := G.meet hB hC
  have h₄ := loss_id A B C
  rw [he, Finset.card_empty] at h₄
  have h₅ := Finset.card_union_add_card_inter A B
  have h₆ := Finset.card_union_add_card_inter C (A ∪ B)
  rw [G.uniform A hA, G.uniform B hB] at h₅
  rw [G.uniform C hC] at h₆
  have hu : (C ∪ (A ∪ B)).card ≤ 3*r - 3 := by omega
  obtain ⟨v, hv⟩ := G.common hC (by intro x hx; simp [hx]) hu
  apply h
  refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact hv A hA (by intro x hx; simp [hx])
  · exact hv B hB (by intro x hx; simp [hx])
  · exact hv C hC (by intro x hx; simp [hx])

theorem pair (hA : A ∈ G.H) (hB : B ∈ G.H) : t+1 ≤ (A ∩ B).card := by
  by_contra h
  obtain ⟨C, hC, hc⟩ := G.avoid (A ∩ B) (by omega)
  obtain ⟨v, hv⟩ := G.triple hA hB hC
  exact Finset.disjoint_left.mp hc (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

private theorem remaining {T : Finset (Fin n)} (hT : T ⊆ A ∩ B) (hsize : T.card = t)
    (hdis : Disjoint T D) :
    (A ∩ B ∩ D).card + t ≤ (A ∩ B).card := by
  have hsub : A ∩ B ∩ D ⊆ (A ∩ B) \ T := by
    intro v hv
    obtain ⟨hvab, hvd⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hvab, fun hvt => Finset.disjoint_left.mp hdis hvt hvd⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_sdiff_add_card_eq_card hT
  omega

/-- Losing t points of AB forces extra overlap with A ∪ B. -/
private theorem overlap {T : Finset (Fin n)} (hT : T ⊆ A ∩ B) (hsize : T.card = t)
    (hdis : Disjoint T D) :
    (A ∩ D).card + (B ∩ D).card + t ≤ (A ∩ B).card + (D ∩ (A ∪ B)).card := by
  have h₁ := remaining hT hsize hdis
  have h₂ := loss_id A B D
  omega

/-- Keeping the +1 for both pairs involving D saves two more vertices. -/
theorem triple_loss (hA : A ∈ G.H) (hB : B ∈ G.H) (hC : C ∈ G.H)
    (h : (A ∩ B ∩ C).card ≤ t) : (C ∩ (A ∪ B)).card + 3*t ≤ r := by
  have hs : A ∩ B ∩ C ⊆ A ∩ B := fun _ hx => (Finset.mem_inter.mp hx).1
  obtain ⟨T, hct, htab, ht⟩ := Finset.exists_subsuperset_card_eq hs h
    (Nat.le_of_succ_le (G.pair hA hB))
  obtain ⟨D, hD, hdis⟩ := G.avoid T ht.le
  have hempty : A ∩ B ∩ C ∩ D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    exact Finset.disjoint_left.mp hdis (hct hv₁) hv₂
  have h₀ := G.four_union hA hB hC hD hempty
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  have h₃ := Finset.card_union_add_card_inter (A ∪ B ∪ C) D
  rw [G.uniform A hA, G.uniform B hB] at h₁
  rw [G.uniform C hC, Finset.inter_comm (A ∪ B) C] at h₂
  rw [G.uniform D hD] at h₃
  have h₄ := overlap htab ht hdis
  have h₅ := G.pair hA hD
  have h₆ := G.pair hB hD
  have h₇ : (D ∩ (A ∪ B)).card ≤ ((A ∪ B ∪ C) ∩ D).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvd, hvab⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hvab), hvd⟩
  omega

/-- Section 1, inequality (1), without normalization. -/
theorem triple_bound (hA : A ∈ G.H) (hB : B ∈ G.H) (hC : C ∈ G.H)
    (h : (A ∩ B ∩ C).card ≤ t) : (C ∩ (A ∪ B)).card ≤ r+2 - 3*t := by
  have hh := G.triple_loss hA hB hC h
  omega

/-- A pair with d close to t extends to a triangle. These bounds have
no natural-number subtractions, for use when taking normalized limits. -/
theorem triangle_completion (hA : A ∈ G.H) (hB : B ∈ G.H)
    (h : (A ∩ B).card ≤ 2*t) :
    ∃ C ∈ G.H, (A ∩ B ∩ C).card + t ≤ (A ∩ B).card ∧
      (A ∩ C).card + 5*t + 1 ≤ r + (A ∩ B).card ∧
      (B ∩ C).card + 5*t + 1 ≤ r + (A ∩ B).card := by
  obtain ⟨T, _, htab, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset (A ∩ B))
    (by simp) (Nat.le_of_succ_le (G.pair hA hB))
  obtain ⟨C, hC, hdis⟩ := G.avoid T ht.le
  have h₀ := remaining htab ht hdis
  have h₁ := G.triple_loss hA hB hC (by omega)
  have h₂ := G.pair hA hC
  have h₃ := G.pair hB hC
  have h₄ := loss_id A B C
  exact ⟨C, hC, h₀, by omega, by omega⟩

private theorem min_pair :
    ∃ A ∈ G.H, ∃ B ∈ G.H,
      ∀ E ∈ G.H, ∀ F ∈ G.H, (A ∩ B).card ≤ (E ∩ F).card := by
  classical
  obtain ⟨A, hA, _⟩ := G.avoid ∅ (by simp)
  have h : ∃ d, ∃ E ∈ G.H, ∃ F ∈ G.H, (E ∩ F).card = d :=
    ⟨_, A, hA, A, hA, rfl⟩
  obtain ⟨E, he, F, hf, hef⟩ := Nat.find_spec h
  refine ⟨E, he, F, hf, ?_⟩
  intro E' he' F' hf'
  rw [hef]
  exact Nat.find_min' h ⟨E', he', F', hf', rfl⟩

/-- Remove t points from K, giving priority to the remaining points S. -/
private theorem take_block {K S : Finset (Fin n)} {m : ℕ}
    (hsk : S ⊆ K) (htk : t ≤ K.card) (hs : S.card ≤ (m+1)*t) :
    ∃ T ⊆ K, T.card = t ∧ (S \ T).card ≤ m*t := by
  by_cases h : S.card ≤ t
  · obtain ⟨T, hst, htk', ht⟩ := Finset.exists_subsuperset_card_eq hsk h htk
    refine ⟨T, htk', ht, ?_⟩
    have he : S \ T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvs, hvt⟩ := Finset.mem_sdiff.mp hv
      exact hvt (hst hvs)
    simp [he]
  · obtain ⟨T, _, hts, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset S)
      (n := t) (by simp) (by omega)
    refine ⟨T, fun _ hx => hsk (hts hx), ht, ?_⟩
    have hh := Finset.card_sdiff_add_card_eq_card hts
    rw [Nat.succ_mul] at hs
    omega

/-- S still contains every common point of the edges already inside U.
With m further avoiding edges we can eliminate S. Each such edge costs
at most r − (d+t) extra vertices, where d is the least pair intersection. -/
private theorem cut_bound (hA : A ∈ G.H) (hB : B ∈ G.H)
    (hmin : ∀ E ∈ G.H, ∀ F ∈ G.H, (A ∩ B).card ≤ (E ∩ F).card)
    (m : ℕ) {U S : Finset (Fin n)} (hu : A ∪ B ⊆ U) (hs : S ⊆ A ∩ B)
    (hsize : S.card ≤ m*t)
    (hleft : ∀ v, (∀ E ∈ G.H, E ⊆ U → v ∈ E) → v ∈ S) :
    3*r + m*((A ∩ B).card + t) ≤ U.card + m*r + 2 := by
  induction m generalizing U S with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hsize ⊢
    by_contra h
    have hus : U.card ≤ 3*r - 3 := by omega
    have ha : A ⊆ U := fun _ hx => hu (Finset.mem_union.mpr (Or.inl hx))
    obtain ⟨v, hv⟩ := G.common hA ha hus
    have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨v, hleft v hv⟩)
    omega
  | succ m ih =>
    obtain ⟨T, htab, ht, hst⟩ := take_block hs (Nat.le_of_succ_le (G.pair hA hB)) hsize
    obtain ⟨D, hD, hdis⟩ := G.avoid T ht.le
    have hu' : A ∪ B ⊆ U ∪ D := fun _ hx => Finset.mem_union.mpr (Or.inl (hu hx))
    have hs' : S \ T ⊆ A ∩ B := fun _ hx => hs (Finset.mem_sdiff.mp hx).1
    have hleft' : ∀ v, (∀ E ∈ G.H, E ⊆ U ∪ D → v ∈ E) → v ∈ S \ T := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨hleft v ?_, ?_⟩
      · intro E he heu
        exact hv E he (fun _ hx => Finset.mem_union.mpr (Or.inl (heu hx)))
      · intro hvt
        exact Finset.disjoint_left.mp hdis hvt
          (hv D hD (fun _ hx => Finset.mem_union.mpr (Or.inr hx)))
    have hrec := ih hu' hs' hst hleft'
    have h₁ := overlap htab ht hdis
    have h₂ := hmin A hA D hD
    have h₃ := hmin B hB D hD
    have h₄ : (D ∩ (A ∪ B)).card ≤ (U ∩ D).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hvd, hvab⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨hu hvab, hvd⟩
    have h₅ := Finset.card_union_add_card_inter U D
    rw [G.uniform D hD] at h₅
    rw [Nat.succ_mul m, Nat.succ_mul m]
    omega

/-- For at least three avoiding edges, write m = 3 + k. To keep the
arithmetic linear it suffices to bound k(d+t) from below by 3kt. -/
private theorem many_blocks {d m : ℕ} (hm : 3 ≤ m)
    (hprev : ∀ j < m, j*t < d)
    (hloss : 3*r + m*(d+t) + d ≤ 2*r + m*r + 2) : 11*t < 2*r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  have hd := hprev (2+k) (by omega)
  rw [Nat.add_mul 2 k] at hd
  rw [Nat.add_mul 3 k, Nat.add_mul 3 k] at hloss
  by_contra h
  have h₁ := Nat.mul_le_mul_left k (show 2*r ≤ 11*t by omega)
  rw [Nat.mul_left_comm k 2, Nat.mul_left_comm k 11] at h₁
  have h₂ := Nat.mul_le_mul_left k (show 3*t ≤ d+t by omega)
  rw [Nat.mul_left_comm k 3] at h₂
  omega

/-- Count the loss for a least pair, using the least m with d ≤ mt. -/
theorem pair_or_large :
    (∃ A ∈ G.H, ∃ B ∈ G.H, 3*(A ∩ B).card + 2*t ≤ r+2) ∨ 11*t < 2*r := by
  obtain ⟨A, hA, B, hB, hmin⟩ := G.min_pair
  have hp := G.pair hA hB
  have hex : ∃ m : ℕ, (A ∩ B).card ≤ m*t := by
    refine ⟨(A ∩ B).card, ?_⟩
    simpa using Nat.mul_le_mul_left (A ∩ B).card G.ht
  let m := Nat.find hex
  have hm : (A ∩ B).card ≤ m*t := Nat.find_spec hex
  have hprev : ∀ j < m, j*t < (A ∩ B).card := by
    intro j hj
    exact Nat.lt_of_not_ge (Nat.find_min hex hj)
  have hleft : ∀ v, (∀ E ∈ G.H, E ⊆ A ∪ B → v ∈ E) → v ∈ A ∩ B := by
    intro v hv
    exact Finset.mem_inter.mpr
      ⟨hv A hA (by intro x hx; simp [hx]), hv B hB (by intro x hx; simp [hx])⟩
  have hcut := G.cut_bound hA hB hmin m (U := A ∪ B) (S := A ∩ B)
    (fun _ hx => hx) (fun _ hx => hx) hm hleft
  have hab := Finset.card_union_add_card_inter A B
  rw [G.uniform A hA, G.uniform B hB] at hab
  have hloss : 3*r + m*((A ∩ B).card + t) + (A ∩ B).card ≤ 2*r + m*r + 2 := by
    omega
  by_cases hm₃ : 3 ≤ m
  · exact Or.inr (many_blocks hm₃ hprev hloss)
  have hm₂ : m = 2 := by
    by_contra h
    have h₁ := Nat.mul_le_mul_right t (show m ≤ 1 by omega)
    rw [Nat.one_mul] at h₁
    omega
  rw [hm₂] at hloss
  exact Or.inl ⟨A, hA, B, hB, by omega⟩

include G in
theorem r_lower : 5*t+1 ≤ r := by
  rcases G.pair_or_large with ⟨A, hA, B, hB, h⟩ | h
  · have hp := G.pair hA hB
    omega
  · omega

theorem near_pair (h : 2*r ≤ 11*t - 2) :
    ∃ A ∈ G.H, ∃ B ∈ G.H, 3*(A ∩ B).card + 2*t ≤ r+2 := by
  exact G.pair_or_large.resolve_right (by omega)

end Graph
end E616
end

section
/-! Greedy packing outside the union of two edges.
The selected edge minimizes its overlap with a prescribed test set among
edges with small trace on the pair. The estimate holds for all packing
lengths for which there is room on the pair. -/

namespace E616.Graph

variable {n r t : ℕ} (G : Graph n r t) {A B D E : Finset (Fin n)}

private theorem extend_trace (hA : A ∈ G.H) (hB : B ∈ G.H)
    {P : Finset (Fin n)} (hP : P ⊆ A ∩ B) (hpt : P.card ≤ t) :
    ∃ D ∈ G.H, (A ∩ B ∩ D).card ≤ (A ∩ B).card - t ∧ Disjoint P D := by
  obtain ⟨T, hp, hT, he⟩ := Finset.exists_subsuperset_card_eq hP hpt
    (Nat.le_of_succ_le (G.pair hA hB))
  obtain ⟨D, hd, dis⟩ := G.avoid T he.le
  have hs : A ∩ B ∩ D ⊆ (A ∩ B) \ T := by
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hv₁, fun h => Finset.disjoint_left.mp dis h hv₂⟩
  refine ⟨D, hd, ?_, Disjoint.mono_left hp dis⟩
  have h := Finset.card_le_card hs
  have h' := Finset.card_sdiff_add_card_eq_card hT
  omega

private theorem trace_cost (hA : A ∈ G.H) (hB : B ∈ G.H)
    (hD : D ∈ G.H) {δ : ℕ} (hd : (A ∩ B ∩ D).card ≤ δ) :
    2*t ≤ ((A ∪ B) ∩ D).card + δ := by
  have h₁ := G.pair hA hD
  have h₂ := G.pair hB hD
  have h₃ := Finset.card_union_add_card_inter (A ∩ D) (B ∩ D)
  have hs : (A ∩ D) ∪ (B ∩ D) = (A ∪ B) ∩ D := by
    ext
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have ht : (A ∩ D) ∩ (B ∩ D) = A ∩ B ∩ D := by
    ext
    simp only [Finset.mem_inter]
    tauto
  rw [hs, ht] at h₃
  omega

private theorem outside_overlap (hA : A ∈ G.H) (hB : B ∈ G.H)
    (hD : D ∈ G.H) (hE : E ∈ G.H) {δ : ℕ}
    (hd : (A ∩ B ∩ D).card ≤ δ) (he : (A ∩ B ∩ E).card ≤ δ)
    (dis : Disjoint (A ∩ B ∩ D) E) (F : Finset (Fin n)) :
    (((F \ (A ∪ B)) ∩ D) ∩ E).card ≤ r+2+2*δ - 5*t := by
  have hempty : A ∩ B ∩ D ∩ E = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp dis
  have hu := G.four_union hA hB hD hE hempty
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) D
  have h₃ := Finset.card_union_add_card_inter (A ∪ B ∪ D) E
  rw [G.uniform A hA, G.uniform B hB] at h₁
  rw [G.uniform D hD] at h₂
  rw [G.uniform E hE] at h₃
  let X := (A ∪ B) ∩ E
  let Y := ((F \ (A ∪ B)) ∩ D) ∩ E
  have hxy : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v h hx
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).2
      (Finset.mem_inter.mp h).1
  have hsub : X ∪ Y ⊆ (A ∪ B ∪ D) ∩ E := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hv₁), hv₂⟩
    · obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hv₁).2), hv₂⟩
  have hxy' := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hxy] at hxy'
  have hp := G.pair hA hB
  have hx := G.trace_cost hA hB hD hd
  have hy := G.trace_cost hA hB hE he
  dsimp [X, Y] at hxy'
  omega

/-- Keep the union of the portions inside the test set, along with a
uniform bound on its overlap with the next admissible edge. -/
private theorem pack (hA : A ∈ G.H) (hB : B ∈ G.H)
    (F : Finset (Fin n)) {b δ ε : ℕ}
    (hδ : δ = (A ∩ B).card - t) (hε : ε = r+2+2*δ - 5*t)
    (hb : ∀ D ∈ G.H, (A ∩ B ∩ D).card ≤ δ → b ≤ ((F \ (A ∪ B)) ∩ D).card)
    (k : ℕ) (hk : k*δ ≤ t) :
    ∃ P Q : Finset (Fin n), P ⊆ A ∩ B ∧ P.card ≤ k*δ ∧ Q ⊆ F ∧
      k*b ≤ Q.card + k*k*ε ∧
      ∀ E ∈ G.H, (A ∩ B ∩ E).card ≤ δ → Disjoint P E → (Q ∩ E).card ≤ k*ε := by
  induction k with
  | zero => exact ⟨∅, ∅, by simp⟩
  | succ k ih =>
    obtain ⟨P, Q, hp, hpc, hq, hqc, hover⟩ := ih
      ((Nat.mul_le_mul_right δ (Nat.le_succ k)).trans hk)
    obtain ⟨D, hD, hd, hd'⟩ := G.extend_trace hA hB hp
      (hpc.trans ((Nat.mul_le_mul_right δ (Nat.le_succ k)).trans hk))
    rw [← hδ] at hd
    let W := (F \ (A ∪ B)) ∩ D
    refine ⟨P ∪ (A ∩ B ∩ D), Q ∪ W, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_subset hp Finset.inter_subset_left
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hpc hd)
    · exact Finset.union_subset hq (fun _ h =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1)
    · have hw : b ≤ W.card := hb D hD hd
      have hqD := hover D hD hd hd'
      have hsub : Q ∩ W ⊆ Q ∩ D := fun _ h =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).2⟩
      have hw' := (Finset.card_le_card hsub).trans hqD
      have hu := Finset.card_union_add_card_inter Q W
      rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.succ_mul]
      omega
    · intro E hE he hdis
      have ds : Disjoint P E :=
        Disjoint.mono_left (Finset.subset_union_left) hdis
      have ds' : Disjoint (A ∩ B ∩ D) E :=
        Disjoint.mono_left (Finset.subset_union_right) hdis
      have he' : (W ∩ E).card ≤ ε := hε.symm ▸ G.outside_overlap hA hB hD hE hd he ds' F
      have hsub : (Q ∪ W) ∩ E ⊆ (Q ∩ E) ∪ (W ∩ E) := by
        intro v h
        obtain ⟨hv, hee⟩ := Finset.mem_inter.mp h
        exact Finset.mem_union.mpr ((Finset.mem_union.mp hv).imp
          (fun hq' => Finset.mem_inter.mpr ⟨hq', hee⟩)
          (fun hw' => Finset.mem_inter.mpr ⟨hw', hee⟩))
      rw [Nat.succ_mul]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (hover E hE he ds) he'))

theorem petals (hA : A ∈ G.H) (hB : B ∈ G.H) (F : Finset (Fin n)) :
    ∃ D ∈ G.H, (A ∩ B ∩ D).card ≤ (A ∩ B).card - t ∧
      ∀ k : ℕ, k*((A ∩ B).card - t) ≤ t →
      k*((F \ (A ∪ B)) ∩ D).card ≤ F.card + k*k*(r+2+2*((A ∩ B).card - t) - 5*t) := by
  let δ := (A ∩ B).card - t
  let L := G.H.filter (fun D => (A ∩ B ∩ D).card ≤ δ)
  obtain ⟨C, hc, hct, _⟩ := G.extend_trace hA hB (Finset.empty_subset _) (by simp)
  have hL : L.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hc, hct⟩⟩
  obtain ⟨D, hd, hmin⟩ := Finset.exists_min_image L
    (fun E => ((F \ (A ∪ B)) ∩ E).card) hL
  obtain ⟨hD, htD⟩ := Finset.mem_filter.mp hd
  refine ⟨D, hD, htD, ?_⟩
  intro k hk
  obtain ⟨_, Q, _, _, hq, hqc, _⟩ := G.pack hA hB F (δ := δ) rfl rfl
    (fun E hE htrace => hmin E (Finset.mem_filter.mpr ⟨hE, htrace⟩)) k hk
  exact hqc.trans (Nat.add_le_add_right (Finset.card_le_card hq) _)

end E616.Graph
end

section
/-! A sequence witnessing failure of the strict saving. The normalization
uses an integer strictly below the transversal number, so no extremizer
or attainment for an unbounded collection of ground sets is needed. -/

namespace E616
open Filter Topology

noncomputable def bound (r : ℕ) : ℕ :=
  sInf {b : ℕ | ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = r) →
    (∀ S : Finset (Fin n), S.card ≤ 3 * r - 3 →
      ∃ T : Finset (Fin n), T.card ≤ 1 ∧
        ∀ e ∈ H.filter (fun e => e ⊆ S), ∃ v ∈ T, v ∈ e) →
    ∃ T : Finset (Fin n), T.card ≤ b ∧ ∀ e ∈ H, ∃ v ∈ T, v ∈ e}

def Saving : Prop :=
  ∃ c : ℝ, c < 1 / 5 ∧ ∀ᶠ r : ℕ in atTop, (bound r : ℝ) ≤ c * (r : ℝ)

theorem graph_of_lt {r t : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) (hlt : t < bound r) :
    ∃ n, Nonempty (Graph n r t) := by
  classical
  by_contra h
  apply hlt.not_ge
  apply Nat.sInf_le
  intro n H hcard hlocal
  by_contra hfail
  apply h
  refine ⟨n, ⟨⟨H, hcard, hlocal, hr, ht, ?_⟩⟩⟩
  intro T hT
  by_contra ha
  apply hfail
  refine ⟨T, hT, ?_⟩
  intro e he
  by_contra hnone
  exact ha ⟨e, he, Finset.disjoint_left.mpr (fun v hv he' => hnone ⟨v, hv, he'⟩)⟩

theorem near_graph (h : ¬ Saving) (N : ℕ) (hN : 32 ≤ N) :
    ∃ n r t, Nonempty (Graph n r t) ∧ N ≤ t ∧ 5*t ≤ r ∧
      2*r ≤ 11*t-2 ∧ (r : ℝ) / t ≤ 5 + 7 / (N : ℝ) := by
  let c : ℝ := (N : ℝ) / (5*N+1)
  have hc : c < 1 / 5 := by
    unfold c
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hf : ∃ᶠ r : ℕ in atTop, c * r < (bound r : ℝ) := by
    by_contra h'
    apply h
    exact ⟨c, hc, by simpa only [not_frequently, not_lt] using h'⟩
  obtain ⟨r, hr, hb⟩ := frequently_atTop.mp hf (6*N)
  let t := r*N / (5*N+1)
  have h₁ : t * (5*N+1) ≤ r*N := Nat.div_mul_le_self _ _
  have h₂ : r*N < (t+1) * (5*N+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 5*N+1)).mp (Nat.lt_succ_self t)
  have hNt : N ≤ t := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 5*N+1)).mpr
    rw [Nat.mul_comm N]
    exact Nat.mul_le_mul_right N (by omega)
  have hlow : 5*t ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < N)
    nlinarith
  have hhigh : r*N ≤ 5*t*N + 7*t := by nlinarith
  have hclose : 2*r ≤ 11*t-2 := by
    by_contra! hx
    have ht : 11*t < 2*r+2 := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < N)
    have ha := Nat.mul_le_mul_left t hN
    nlinarith
  have hb' : (t : ℝ) ≤ c * r := by
    unfold c
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [mul_comm (N : ℝ) (r : ℝ)]
    exact_mod_cast h₁
  have hb'' : t < bound r := by exact_mod_cast hb'.trans_lt hb
  obtain ⟨n, G⟩ := graph_of_lt (by omega) (by omega) hb''
  refine ⟨n, r, t, G, hNt, hlow, hclose, ?_⟩
  have hNt' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have h' : (r : ℝ) * N ≤ 5*(t : ℝ)*N + 7*t := by exact_mod_cast hhigh
  field_simp
  linarith

structure Series where
  n : ℕ → ℕ
  r : ℕ → ℕ
  t : ℕ → ℕ
  graph : ∀ i, Graph (n i) (r i) (t i)
  grows : Tendsto t atTop atTop
  low : ∀ i, 5*t i ≤ r i
  near : ∀ i, 2*r i ≤ 11*t i-2
  ratio : Tendsto (fun i => (r i : ℝ) / t i) atTop (𝓝 5)

theorem series_of_failure (h : ¬ Saving) : Nonempty Series := by
  choose n r t hG hge hlo hhi hlim using fun i : ℕ => near_graph h (i+32) (by omega)
  refine ⟨⟨n, r, t, fun i => (hG i).some, ?_, hlo, hhi, ?_⟩⟩
  · exact tendsto_atTop_mono (fun i => (Nat.le_add_right i 32).trans (hge i)) tendsto_id
  · have ht : Tendsto (fun i : ℕ => ((i+32 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 32)
    have hu : Tendsto (fun i : ℕ => 5 + 7 / ((i+32 : ℕ) : ℝ)) atTop (𝓝 5) := by
      simpa using (tendsto_const_nhds (x := (5:ℝ))).add (tendsto_const_nhds.div_atTop ht
        (a := (7 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ hlim
    intro i
    apply (le_div_iff₀ (by exact_mod_cast (hG i).some.ht : 0 < (t i : ℝ))).mpr
    change (5 : ℝ) * (t i : ℝ) ≤ r i
    exact_mod_cast hlo i

end E616
end

section
/-! An atomless, strictly positive, finitely additive content and the
incidence constraints inherited from a sequence of finite families. -/

namespace E616

structure Content (α : Type) where
  good : Set α → Prop
  mass : Set α → ℝ
  empty : good ∅
  union : ∀ {X Y}, good X → good Y → good (X ∪ Y)
  inter : ∀ {X Y}, good X → good Y → good (X ∩ Y)
  diff : ∀ {X Y}, good X → good Y → good (X \ Y)
  nonneg : ∀ {X}, good X → 0 ≤ mass X
  mono : ∀ {X Y}, good X → good Y → X ⊆ Y → mass X ≤ mass Y
  zero : ∀ {X}, good X → (mass X = 0 ↔ X = ∅)
  modular : ∀ {X Y}, good X → good Y → mass (X ∪ Y) + mass (X ∩ Y) = mass X + mass Y
  sub : ∀ {X Y}, good X → good Y → mass (X \ Y) = mass X - mass (X ∩ Y)
  split : ∀ {X} (a : ℝ), good X → 0 ≤ a → a ≤ mass X → ∃ Y, good Y ∧ Y ⊆ X ∧ mass Y = a

structure Model (α : Type) extends Content α where
  edge : Set α → Prop
  edge_good : ∀ {A}, edge A → good A
  edge_size : ∀ {A}, edge A → mass A = 5
  meet : ∀ {A B}, edge A → edge B → 1 ≤ mass (A ∩ B)
  pair : ∃ A B, edge A ∧ edge B ∧ mass (A ∩ B) = 1
  avoid : ∀ {X}, good X → mass X ≤ 1 → ∃ D, edge D ∧ Disjoint D X
  triangle : ∀ {A B C}, edge A → edge B → edge C → mass (A ∩ B ∩ C) < 1 →
    mass (C ∩ (A ∪ B)) ≤ 2
  petal : ∀ {A B F}, edge A → edge B → mass (A ∩ B) = 1 → good F →
    ∃ D, edge D ∧ D ∩ A ∩ B = ∅ ∧ D ∩ F ⊆ (A \ B) ∪ (B \ A)
  finish : ∀ {A B C R}, edge A → edge B → edge C → good R →
    mass (A ∩ B ∩ C) < 1 → mass (A ∩ B ∩ C) + mass R ≤ 1 →
    ∃ D, edge D ∧ Disjoint D R ∧ 15 ≤ mass (A ∪ B ∪ C ∪ D)

variable {α : Type}

def Model.Core (M : Model α) (S : Set α) : Prop :=
  M.good S ∧ M.mass S = 2 ∧ ∀ F, M.good F →
    ∃ D, M.edge D ∧ S ⊆ D ∧ D ∩ F ⊆ S

structure CoreLaws (M : Model α) : Prop where
  exists_core : ∃ S, M.Core S
  core_split : ∀ {S T}, M.Core S → M.good T → T ⊆ S → M.mass T = 1 →
    ∃ W, M.good W ∧ M.mass W = 1 ∧ Disjoint W S ∧ M.Core (T ∪ W) ∧ M.Core ((S \ T) ∪ W)
  core_inter : ∀ {S T}, M.Core S → M.Core T → 1 ≤ M.mass (S ∩ T)
  edge_core : ∀ {A S}, M.edge A → M.Core S → 1 ≤ M.mass (A ∩ S)

end E616
end

section
/-! The algebra of internal sets for the normalized counting limit.
A point is an ultrafilter on the disjoint union of the finite vertex sets,
avoiding every internal event of asymptotic mass zero. -/

open Filter Topology Set

namespace E616.Rep

abbrev Seq (n : ℕ → ℕ) := ∀ i, Finset (Fin (n i))
noncomputable abbrev U := (hyperfilter ℕ).toFilter

theorem U_le_atTop : U ≤ atTop := Nat.cofinite_eq_atTop ▸
  (hyperfilter_le_cofinite : (hyperfilter ℕ).toFilter ≤ cofinite)

variable {n t : ℕ → ℕ}

noncomputable def val (t : ℕ → ℕ) (x : Seq n) (i : ℕ) : ℝ :=
  ((x i).card : ℝ) / (t i : ℝ)

def negligible (t : ℕ → ℕ) (x : Seq n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, val t x i < ε

def bounded (t : ℕ → ℕ) (x : Seq n) : Prop :=
  ∃ R : ℝ, ∀ᶠ i in U, val t x i ≤ R

def event (x : Seq n) : Set (Σ i, Fin (n i)) := {z | z.2 ∈ x z.1}

variable {x y : Seq n} {a b : ℝ}

theorem val_nonneg (t : ℕ → ℕ) (x : Seq n) (i : ℕ) : 0 ≤ val t x i :=
  div_nonneg (by positivity) (by positivity)

theorem negligible_iff : negligible t x ↔ Tendsto (val t x) U (𝓝 0) := by
  constructor
  · intro h
    exact tendsto_order.2 ⟨fun _ ha => Eventually.of_forall
      fun i => ha.trans_le (val_nonneg t x i), h⟩
  · intro h
    exact (tendsto_order.1 h).2

theorem negligible_empty (t n : ℕ → ℕ) :
    negligible t (fun i => (∅ : Finset (Fin (n i)))) := by
  intro ε he
  exact Eventually.of_forall fun i => by simpa [val] using he

theorem val_union_le (t : ℕ → ℕ) (x y : Seq n) (i : ℕ) :
    val t (fun j => x j ∪ y j) i ≤ val t x i + val t y i := by
  unfold val
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le (x i) (y i))
    (by positivity)

theorem negligible.union (hx : negligible t x) (hy : negligible t y) :
    negligible t (fun i => x i ∪ y i) := by
  intro ε he
  filter_upwards [hx (ε/2) (by positivity), hy (ε/2) (by positivity)] with i hi hj
  exact (val_union_le t x y i).trans_lt (by linarith)

def conull (n t : ℕ → ℕ) : Filter (Σ i, Fin (n i)) where
  sets := {s | ∃ x : Seq n, negligible t x ∧ (event x)ᶜ ⊆ s}
  univ_sets := ⟨_, negligible_empty t n, subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨x, hx, h⟩ hst
    exact ⟨x, hx, h.trans hst⟩
  inter_sets := by
    rintro _ _ ⟨x, hx, hs⟩ ⟨y, hy, ht⟩
    refine ⟨_, hx.union hy, ?_⟩
    intro z hz
    exact ⟨hs (fun h => hz (Finset.mem_union_left _ h)),
      ht (fun h => hz (Finset.mem_union_right _ h))⟩

abbrev Point (n t : ℕ → ℕ) := {p : Ultrafilter (Σ i, Fin (n i)) //
  ∀ x : Seq n, negligible t x → event x ∉ p}

def internal (t : ℕ → ℕ) (x : Seq n) : Set (Point n t) := {p | event x ∈ p.val}

theorem internal_mono (t : ℕ → ℕ) (h : ∀ i, x i ⊆ y i) :
    internal t x ⊆ internal t y := by
  intro p hp
  exact mem_of_superset hp (fun z hz => h z.1 hz)

theorem internal_inter (t : ℕ → ℕ) (x y : Seq n) :
    internal t (fun i => x i ∩ y i) = internal t x ∩ internal t y := by
  have h : event (fun i => x i ∩ y i) = event x ∩ event y := by
    ext z
    exact Finset.mem_inter
  ext p
  change event _ ∈ p.val ↔ event x ∈ p.val ∧ event y ∈ p.val
  rw [h]
  exact (inter_mem_iff : event x ∩ event y ∈ p.val.toFilter ↔ _)

theorem internal_union (t : ℕ → ℕ) (x y : Seq n) :
    internal t (fun i => x i ∪ y i) = internal t x ∪ internal t y := by
  have h : event (fun i => x i ∪ y i) = event x ∪ event y := by
    ext z
    exact Finset.mem_union
  ext p
  change event _ ∈ p.val ↔ event x ∈ p.val ∨ event y ∈ p.val
  rw [h, Ultrafilter.union_mem_iff]

theorem internal_sdiff (t : ℕ → ℕ) (x y : Seq n) :
    internal t (fun i => x i \ y i) = internal t x \ internal t y := by
  have h : event (fun i => x i \ y i) = event x ∩ (event y)ᶜ := by
    ext z
    exact Finset.mem_sdiff
  ext p
  change event _ ∈ p.val ↔ event x ∈ p.val ∧ event y ∉ p.val
  rw [h, ← Ultrafilter.compl_mem_iff_notMem]
  exact (inter_mem_iff : event x ∩ (event y)ᶜ ∈ p.val.toFilter ↔ _)

theorem negligible.mono (hy : negligible t y) (h : ∀ i, x i ⊆ y i) :
    negligible t x := by
  intro ε he
  filter_upwards [hy ε he] with i hi
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card (h i) : ((x i).card : ℝ) ≤ (y i).card)
    (by positivity : (0 : ℝ) ≤ t i)) hi

theorem internal_eq_empty_iff : internal t x = ∅ ↔ negligible t x := by
  constructor
  · intro h
    by_contra hbig
    let F := conull n t ⊓ 𝓟 (event x)
    have : F.NeBot := by
      apply inf_principal_neBot_iff.mpr
      rintro s ⟨y, hy, hs⟩
      by_contra hempty
      apply hbig
      apply hy.mono
      intro i j hj
      by_contra hj'
      exact hempty ⟨⟨i,j⟩, hs (show (⟨i,j⟩ : Σ i, Fin (n i)) ∈ (event y)ᶜ from hj'), hj⟩
    let p := Ultrafilter.of F
    have hp : p.toFilter ≤ conull n t ⊓ 𝓟 (event x) := Ultrafilter.of_le F
    have hp' : ∀ y : Seq n, negligible t y → event y ∉ p := by
      intro y hy
      apply Ultrafilter.compl_mem_iff_notMem.mp
      exact (le_inf_iff.mp hp).1 (show (event y)ᶜ ∈ conull n t from ⟨y, hy, Subset.rfl⟩)
    have hm : (⟨p, hp'⟩ : Point n t) ∈ internal t x :=
      le_principal_iff.mp (le_inf_iff.mp hp).2
    rw [h] at hm
    exact hm
  · intro h
    exact eq_empty_of_forall_notMem fun p => p.property x h

theorem internal_empty (n t : ℕ → ℕ) :
    internal t (fun i => (∅ : Finset (Fin (n i)))) = ∅ :=
  internal_eq_empty_iff.mpr (negligible_empty t n)

theorem internal_eq_empty_iff_tendsto :
    internal t x = ∅ ↔ Tendsto (val t x) U (𝓝 0) :=
  internal_eq_empty_iff.trans negligible_iff

theorem internal_subset_iff :
    internal t x ⊆ internal t y ↔ Tendsto (val t (fun i => x i \ y i)) U (𝓝 0) := by
  rw [← internal_eq_empty_iff_tendsto, internal_sdiff, sdiff_eq_empty]

theorem internal_subset_of_eventually (h : ∀ᶠ i in U, x i ⊆ y i) :
    internal t x ⊆ internal t y := by
  rw [internal_subset_iff, ← negligible_iff]
  intro ε he
  filter_upwards [h] with i hi
  simpa [val, Finset.sdiff_eq_empty_iff_subset.mpr hi] using he

theorem internal_eq_of_eventually (h : ∀ᶠ i in U, x i = y i) :
    internal t x = internal t y :=
  Set.Subset.antisymm (internal_subset_of_eventually (h.mono fun _ he => he ▸ Subset.rfl))
    (internal_subset_of_eventually (h.mono fun _ he => he ▸ Subset.rfl))

theorem bounded_of_tendsto (h : Tendsto (val t x) U (𝓝 a)) : bounded t x :=
  ⟨a+1, ((tendsto_order.1 h).2 (a+1) (by linarith)).mono fun _ hi => hi.le⟩

theorem bounded.limit (hx : bounded t x) : ∃ a, Tendsto (val t x) U (𝓝 a) := by
  obtain ⟨R, hR⟩ := hx
  let f := Ultrafilter.map (val t x) (hyperfilter ℕ)
  have hf : f.toFilter ≤ 𝓟 (Icc 0 R) := by
    apply le_principal_iff.mpr
    change ∀ᶠ i in U, val t x i ∈ Icc 0 R
    exact hR.mono fun i hi => ⟨val_nonneg t x i, hi⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds f hf
  exact ⟨a, ha⟩

theorem bounded.mono (hy : bounded t y) (h : ∀ i, x i ⊆ y i) : bounded t x := by
  obtain ⟨R, hR⟩ := hy
  refine ⟨R, hR.mono fun i hi => le_trans ?_ hi⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (h i))
    (by positivity)

theorem bounded.union (hx : bounded t x) (hy : bounded t y) :
    bounded t (fun i => x i ∪ y i) := by
  obtain ⟨R, hR⟩ := hx
  obtain ⟨T, hT⟩ := hy
  refine ⟨R+T, ?_⟩
  filter_upwards [hR, hT] with i hi hj
  exact (val_union_le t x y i).trans (add_le_add hi hj)

theorem bounded.inter (hx : bounded t x) (y : Seq n) :
    bounded t (fun i => x i ∩ y i) :=
  hx.mono fun _ => Finset.inter_subset_left

theorem bounded.sdiff (hx : bounded t x) (y : Seq n) :
    bounded t (fun i => x i \ y i) :=
  hx.mono fun _ => Finset.sdiff_subset

theorem val_sdiff (t : ℕ → ℕ) (x y : Seq n) (i : ℕ) :
    val t (fun j => x j \ y j) i = val t x i - val t (fun j => x j ∩ y j) i := by
  rw [eq_sub_iff_add_eq]
  unfold val
  rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]

theorem val_modular (t : ℕ → ℕ) (x y : Seq n) (i : ℕ) :
    val t (fun j => x j ∪ y j) i + val t (fun j => x j ∩ y j) i =
    val t x i + val t y i := by
  unfold val
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, Finset.card_union_add_card_inter]

theorem limit_mono (hx : Tendsto (val t x) U (𝓝 a)) (hy : Tendsto (val t y) U (𝓝 b))
    (h : internal t x ⊆ internal t y) : a ≤ b := by
  have hlim := (internal_subset_iff.mp h).add hy
  rw [zero_add] at hlim
  apply le_of_tendsto_of_tendsto hx hlim
  refine Eventually.of_forall fun i => ?_
  change val t x i ≤ val t (fun j => x j \ y j) i + val t y i
  rw [val_sdiff]
  have hi : val t (fun j => x j ∩ y j) i ≤ val t y i :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := x i) (s₂ := y i)))
      (by positivity)
  linarith

theorem limit_eq (hx : Tendsto (val t x) U (𝓝 a)) (hy : Tendsto (val t y) U (𝓝 b))
    (h : internal t x = internal t y) : a = b :=
  le_antisymm (limit_mono hx hy h.subset) (limit_mono hy hx h.symm.subset)

theorem internal_eq_of_subset_limit (hy : Tendsto (val t y) U (𝓝 a))
    (hx : Tendsto (val t x) U (𝓝 a)) (h : ∀ i, y i ⊆ x i) :
    internal t y = internal t x := by
  refine Set.Subset.antisymm (internal_mono t h) (internal_subset_iff.mpr ?_)
  have hs := hx.sub hy
  rw [sub_self] at hs
  apply hs.congr'
  filter_upwards with i
  change val t x i - val t y i = val t (fun j => x j \ y j) i
  rw [val_sdiff]
  have he : (fun j => x j ∩ y j) = y := funext fun j => Finset.inter_eq_right.mpr (h j)
  rw [he]

/-- Pointwise truncation to a capacity sequence. The minimum is attained exactly,
including indices where the capacity exceeds the available cardinality. -/
theorem cut (hx : Tendsto (val t x) U (𝓝 a)) {k : ℕ → ℕ}
    (hk : Tendsto (fun i => (k i : ℝ) / t i) U (𝓝 b)) :
    ∃ y : Seq n, (∀ i, y i ⊆ x i) ∧ (∀ i, (y i).card = min (x i).card (k i)) ∧
      Tendsto (val t y) U (𝓝 (min a b)) := by
  have h (i : ℕ) : ∃ z ⊆ x i, z.card = min (x i).card (k i) := by
    exact Finset.exists_subset_card_eq (min_le_left _ _)
  choose y hsub hc using h
  refine ⟨y, hsub, hc, (hx.min hk).congr' ?_⟩
  filter_upwards with i
  change min (val t x i) ((k i : ℝ) / t i) = val t y i
  unfold val
  rw [hc, min_div_div_right (Nat.cast_nonneg (t i)), Nat.cast_min]

/-- Trimming preserves the represented set when the limiting capacity suffices. -/
theorem trim (hx : Tendsto (val t x) U (𝓝 a)) {k : ℕ → ℕ}
    (hk : Tendsto (fun i => (k i : ℝ) / t i) U (𝓝 b)) (hab : a ≤ b) :
    ∃ y : Seq n, (∀ i, y i ⊆ x i) ∧ (∀ i, (y i).card ≤ k i) ∧
      internal t y = internal t x := by
  obtain ⟨y, hs, hc, hy⟩ := cut hx hk
  rw [min_eq_left hab] at hy
  exact ⟨y, hs, fun i => (hc i).trans_le (min_le_right _ _),
    internal_eq_of_subset_limit hy hx hs⟩

theorem tendsto_floor (ht : Tendsto t U atTop) (ha : 0 ≤ a) :
    Tendsto (fun i => (⌊a * (t i : ℝ)⌋₊ : ℝ) / t i) U (𝓝 a) := by
  have ht' : Tendsto (fun i => (t i : ℝ)) U atTop := tendsto_natCast_atTop_iff.mpr ht
  have hi : Tendsto (fun i => (t i : ℝ)⁻¹) U (𝓝 0) := tendsto_inv_atTop_zero.comp ht'
  have hlo := (tendsto_const_nhds (x := a)).sub hi
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with i hti
    change a - (t i : ℝ)⁻¹ ≤ (⌊a * (t i : ℝ)⌋₊ : ℝ) / (t i : ℝ)
    rw [le_div_iff₀ hti, sub_mul, inv_mul_cancel₀ hti.ne']
    linarith [Nat.lt_floor_add_one (a * (t i : ℝ))]
  · filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with i hti
    exact (div_le_iff₀ hti).mpr (Nat.floor_le (mul_nonneg ha hti.le))

theorem split_seq (ht : Tendsto t U atTop) (hx : Tendsto (val t x) U (𝓝 b))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ y : Seq n, (∀ i, y i ⊆ x i) ∧ Tendsto (val t y) U (𝓝 a) := by
  obtain ⟨y, hs, _, hy⟩ := cut hx (k := fun i => ⌊a * (t i : ℝ)⌋₊) (tendsto_floor ht ha)
  rw [min_eq_right hab] at hy
  exact ⟨y, hs, hy⟩

/-- Only internal sets of bounded normalized size are in the content algebra.
No bound on the size of the ambient vertex sets is required. -/
def represents (A : Set (Point n t)) (a : ℝ) : Prop :=
  ∃ x : Seq n, internal t x = A ∧ Tendsto (val t x) U (𝓝 a)

noncomputable def mass (A : Set (Point n t)) : ℝ := by
  classical
  exact if h : ∃ a, represents A a then Classical.choose h else 0

variable {A : Set (Point n t)}

theorem represents.mass_eq (h : represents A a) : mass A = a := by
  classical
  have he : ∃ r, represents A r := ⟨a, h⟩
  unfold mass
  rw [dite_eq_left he]
  obtain ⟨x, hx, h₁⟩ := Classical.choose_spec he
  obtain ⟨y, hy, h₂⟩ := h
  exact limit_eq h₁ h₂ (hx.trans hy.symm)

theorem mass_eq (hx : Tendsto (val t x) U (𝓝 a)) : mass (internal t x) = a :=
  (show represents (internal t x) a from ⟨x, rfl, hx⟩).mass_eq

theorem internal_limit (hx : bounded t x) :
    Tendsto (val t x) U (𝓝 (mass (internal t x))) := by
  obtain ⟨a, ha⟩ := hx.limit
  rw [mass_eq ha]
  exact ha

def good (A : Set (Point n t)) : Prop := ∃ x : Seq n, internal t x = A ∧ bounded t x

theorem good.representative (h : good A) : represents A (mass A) := by
  obtain ⟨x, rfl, hx⟩ := h
  exact ⟨x, rfl, internal_limit hx⟩

theorem mass_modular (hx : bounded t x) (hy : bounded t y) :
    mass (internal t x ∪ internal t y) + mass (internal t x ∩ internal t y) =
      mass (internal t x) + mass (internal t y) := by
  rw [← internal_union, ← internal_inter]
  apply tendsto_nhds_unique ((internal_limit (hx.union hy)).add (internal_limit (hx.inter y)))
  exact ((internal_limit hx).add (internal_limit hy)).congr'
    (Eventually.of_forall fun i => (val_modular t x y i).symm)

theorem mass_sdiff (hx : bounded t x) (y : Seq n) :
    mass (internal t x \ internal t y) = mass (internal t x) - mass (internal t x ∩ internal t y) := by
  rw [← internal_sdiff, ← internal_inter]
  apply mass_eq
  exact ((internal_limit hx).sub (internal_limit (hx.inter y))).congr'
    (Eventually.of_forall fun i => (val_sdiff t x y i).symm)

noncomputable def content (n t : ℕ → ℕ) (ht : Tendsto t U atTop) :
    Content (Point n t) where
  good := good
  mass := mass
  empty := ⟨_, internal_empty n t, bounded_of_tendsto (negligible_iff.mp (negligible_empty t n))⟩
  union := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨_, internal_union t x y, hx.union hy⟩
  inter := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, _⟩
    exact ⟨_, internal_inter t x y, hx.inter y⟩
  diff := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, _⟩
    exact ⟨_, internal_sdiff t x y, hx.sdiff y⟩
  nonneg := by
    rintro _ ⟨x, rfl, hx⟩
    exact ge_of_tendsto (internal_limit hx) (Eventually.of_forall (val_nonneg t x))
  mono := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩ h
    exact limit_mono (internal_limit hx) (internal_limit hy) h
  zero := by
    rintro _ ⟨x, rfl, hx⟩
    rw [internal_eq_empty_iff_tendsto]
    exact ⟨fun h => h ▸ internal_limit hx, fun h => mass_eq h⟩
  modular := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact mass_modular hx hy
  sub := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, _⟩
    exact mass_sdiff hx y
  split := by
    rintro _ a ⟨x, rfl, hx⟩ ha hab
    obtain ⟨y, hs, hy⟩ := split_seq ht (internal_limit hx) ha hab
    exact ⟨internal t y, ⟨y, rfl, bounded_of_tendsto hy⟩, internal_mono t hs, mass_eq hy⟩

theorem good_iff (ht : Tendsto t U atTop) :
    (content n t ht).good A ↔
      ∃ x : Seq n, internal t x = A ∧ Tendsto (val t x) U (𝓝 ((content n t ht).mass A)) := by
  constructor
  · exact fun h => good.representative h
  · rintro ⟨x, he, hx⟩
    exact ⟨x, he, bounded_of_tendsto hx⟩

theorem good_iff_bounded (ht : Tendsto t U atTop) :
    (content n t ht).good A ↔ ∃ x : Seq n, internal t x = A ∧ bounded t x := Iff.rfl

theorem good_internal (ht : Tendsto t U atTop) (hx : Tendsto (val t x) U (𝓝 a)) :
    (content n t ht).good (internal t x) :=
  ⟨x, rfl, bounded_of_tendsto hx⟩

theorem mass_internal (ht : Tendsto t U atTop) (hx : Tendsto (val t x) U (𝓝 a)) :
    (content n t ht).mass (internal t x) = a := mass_eq hx

theorem tendsto_mass (ht : Tendsto t U atTop) (hx : bounded t x) :
    Tendsto (val t x) U (𝓝 ((content n t ht).mass (internal t x))) := internal_limit hx

/-- Every representative of a good set has bounded normalized cardinality,
even when boundedness was first verified using a different sequence. -/
theorem bounded_of_good_internal (ht : Tendsto t U atTop)
    (hg : (content n t ht).good (internal t x)) : bounded t x := by
  obtain ⟨y, he, hy⟩ := (good_iff ht).mp hg
  have h₀ := internal_subset_iff.mp he.symm.subset
  have h := (bounded_of_tendsto h₀).union (bounded_of_tendsto hy)
  apply h.mono
  intro i j hj
  by_cases hji : j ∈ y i
  · exact Finset.mem_union_right _ hji
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hji⟩)

theorem good_internal_iff (ht : Tendsto t U atTop) :
    (content n t ht).good (internal t x) ↔ bounded t x :=
  ⟨bounded_of_good_internal ht, fun hx => ⟨x, rfl, hx⟩⟩

theorem tendsto_of_good_internal (ht : Tendsto t U atTop)
    (hg : (content n t ht).good (internal t x)) :
    Tendsto (val t x) U (𝓝 ((content n t ht).mass (internal t x))) :=
  tendsto_mass ht (bounded_of_good_internal ht hg)

theorem internal_disjoint_iff :
    Disjoint (internal t x) (internal t y) ↔
      Tendsto (val t (fun i => x i ∩ y i)) U (𝓝 0) := by
  rw [← internal_eq_empty_iff_tendsto, internal_inter, Set.disjoint_iff_inter_eq_empty]

theorem internal_disjoint_of_eventually (h : ∀ᶠ i in U, Disjoint (x i) (y i)) :
    Disjoint (internal t x) (internal t y) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← internal_inter]
  apply Eq.trans _ (internal_empty n t)
  exact internal_eq_of_eventually (h.mono fun _ hi => Finset.disjoint_iff_inter_eq_empty.mp hi)

theorem trim_unit (ht : Tendsto t U atTop)
    (hx : Tendsto (val t x) U (𝓝 a)) (ha : a ≤ 1) :
    ∃ y : Seq n, (∀ i, y i ⊆ x i) ∧ (∀ i, (y i).card ≤ t i) ∧
      internal t y = internal t x := by
  refine trim hx (k := t) ?_ ha
  apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  exact (div_self (by positivity : (t i : ℝ) ≠ 0)).symm

theorem eventually_card_lt (ht : Tendsto t U atTop)
    (hx : Tendsto (val t x) U (𝓝 a)) (ha : a < 1) : ∀ᶠ i in U, (x i).card < t i := by
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hx.eventually (gt_mem_nhds ha)]
    with i hti hi
  have hpos : 0 < (t i : ℝ) := by exact_mod_cast hti
  have hlt : ((x i).card : ℝ) < t i := (div_lt_one hpos).mp hi
  exact_mod_cast hlt

/-- Subtracting a strictly subunit reservation leaves the expected capacity
even with truncated natural subtraction. -/
theorem tendsto_remaining (ht : Tendsto t U atTop)
    (hx : Tendsto (val t x) U (𝓝 a)) (ha : a < 1) :
    Tendsto (fun i => ((t i - (x i).card : ℕ) : ℝ) / t i) U (𝓝 (1 - a)) := by
  apply ((tendsto_const_nhds (x := (1 : ℝ))).sub hx).congr'
  filter_upwards [eventually_card_lt ht hx ha] with i hi
  have hpos : 0 < (t i : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hi
  have hle := hi.le
  change 1 - val t x i = ((t i - (x i).card : ℕ) : ℝ) / t i
  rw [Nat.cast_sub hle, sub_div, div_self hpos.ne']
  rfl

/-- Keep all of x and trim only y. The union fits into t eventually, and the
trimmed part has exactly the same internal set as y. -/
theorem trim_reserving (ht : Tendsto t U atTop)
    (hx : Tendsto (val t x) U (𝓝 a)) (hy : Tendsto (val t y) U (𝓝 b))
    (ha : a < 1) (hab : a + b ≤ 1) :
    ∃ z : Seq n, (∀ i, z i ⊆ y i) ∧ internal t z = internal t y ∧
      ∀ᶠ i in U, (x i ∪ z i).card ≤ t i := by
  obtain ⟨z, hs, hc, he⟩ :=
    trim hy (k := fun i => t i - (x i).card) (tendsto_remaining ht hx ha) (by linarith)
  refine ⟨z, hs, he, ?_⟩
  filter_upwards [eventually_card_lt ht hx ha] with i hi
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left (hc i) _).trans_eq
    (Nat.add_sub_of_le hi.le))

end E616.Rep
end

section
/-! Transfer of the incidence and cardinality estimates. -/

namespace E616.Series

open Filter Topology E616.Rep

variable (s : Series)

theorem growth : Tendsto s.t U atTop :=
  s.grows.mono_left U_le_atTop

theorem large : Tendsto (fun i => (s.t i : ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.comp s.growth

theorem den_pos (i : ℕ) : 0 < (s.t i : ℝ) := by
  exact_mod_cast (show 0 < s.t i from (s.graph i).ht)

theorem rank_limit : Tendsto (fun i => (s.r i : ℝ) / s.t i) U (𝓝 5) :=
  s.ratio.mono_left U_le_atTop

def edges (A : Set (Point s.n s.t)) : Prop :=
  ∃ x : Rep.Seq s.n, (∀ i, x i ∈ (s.graph i).H) ∧ internal s.t x = A

variable {x y z : Rep.Seq s.n}

theorem edge_limit (h : ∀ i, x i ∈ (s.graph i).H) :
    Tendsto (val s.t x) U (𝓝 5) := by
  apply s.rank_limit.congr'
  exact Eventually.of_forall (fun i => by simp [val, (s.graph i).uniform _ (h i)])

theorem edge_bound (h : ∀ i, x i ∈ (s.graph i).H) : bounded s.t x :=
  bounded_of_tendsto (s.edge_limit h)

theorem lower_inter (hx : ∀ i, x i ∈ (s.graph i).H) (hy : ∀ i, y i ∈ (s.graph i).H) :
    1 ≤ mass (internal s.t x ∩ internal s.t y) := by
  rw [← internal_inter]
  apply ge_of_tendsto (internal_limit ((s.edge_bound hx).inter y))
  apply Eventually.of_forall
  intro i
  apply (one_le_div (s.den_pos i)).mpr
  exact_mod_cast Nat.le_of_succ_le ((s.graph i).pair (hx i) (hy i))

theorem tight_pair : ∃ A B, s.edges A ∧ s.edges B ∧ mass (A ∩ B) = 1 := by
  choose a ha b hb h using fun i => (s.graph i).near_pair (s.near i)
  refine ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, le_antisymm ?_ (s.lower_inter ha hb)⟩
  rw [← internal_inter]
  have hm := internal_limit ((s.edge_bound ha).inter b)
  have hl := (hm.const_mul 3).add (tendsto_const_nhds (x := (2:ℝ)))
  have hr := s.rank_limit.add (s.large.const_div_atTop 2)
  have hle : 3 * mass (internal s.t (fun i => a i ∩ b i)) + 2 ≤ (5 : ℝ) + 0 := by
    apply le_of_tendsto_of_tendsto hl hr
    apply Eventually.of_forall
    intro i
    change 3 * (((a i ∩ b i).card : ℝ) / s.t i) + 2 ≤ (s.r i : ℝ) / s.t i + 2 / s.t i
    have hp := s.den_pos i
    have hi : 3 * ((a i ∩ b i).card : ℝ) + 2 * s.t i ≤ s.r i + 2 := by
      exact_mod_cast h i
    field_simp
    linarith
  linarith

theorem pick (w : Rep.Seq s.n) (h : ∀ᶠ i in U, (w i).card ≤ s.t i) :
    ∃ d : Rep.Seq s.n, (∀ i, d i ∈ (s.graph i).H) ∧
      ∀ᶠ i in U, Disjoint (d i) (w i) := by
  have hh (i : ℕ) : ∃ D ∈ (s.graph i).H, (w i).card ≤ s.t i → Disjoint D (w i) := by
    by_cases hi : (w i).card ≤ s.t i
    · obtain ⟨D, hd, hd'⟩ := (s.graph i).avoid (w i) hi
      exact ⟨D, hd, fun _ => hd'.symm⟩
    · obtain ⟨D, hd, _⟩ := (s.graph i).avoid ∅ (by simp)
      exact ⟨D, hd, fun ht => (hi ht).elim⟩
  choose d hd hd' using hh
  exact ⟨d, hd, h.mono hd'⟩

theorem avoid {W : Set (Point s.n s.t)} (hw : good W) (hm : mass W ≤ 1) :
    ∃ D, s.edges D ∧ Disjoint D W := by
  obtain ⟨w, rfl, hl⟩ := hw.representative
  obtain ⟨v, _, hv, he⟩ := trim_unit s.growth hl hm
  obtain ⟨d, hd, hd'⟩ := s.pick v (Eventually.of_forall hv)
  exact ⟨_, ⟨d, hd, rfl⟩, he ▸ internal_disjoint_of_eventually (t := s.t) hd'⟩

theorem triple_small (hx : ∀ i, x i ∈ (s.graph i).H)
    (hy : ∀ i, y i ∈ (s.graph i).H) (hz : ∀ i, z i ∈ (s.graph i).H)
    (h : mass (internal s.t x ∩ internal s.t y ∩ internal s.t z) < 1) :
    mass (internal s.t z ∩ (internal s.t x ∪ internal s.t y)) ≤ 2 := by
  rw [← internal_inter, ← internal_inter] at h
  rw [← internal_union, ← internal_inter]
  have hm := internal_limit (((s.edge_bound hx).inter y).inter z)
  have hv := internal_limit ((s.edge_bound hz).inter (fun i => x i ∪ y i))
  have hl := hv.add (tendsto_const_nhds (x := (3:ℝ)))
  have hr := s.rank_limit.add (s.large.const_div_atTop 2)
  have hh : mass (internal s.t (fun i => z i ∩ (x i ∪ y i))) + 3 ≤ (5 : ℝ) + 0 := by
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [eventually_card_lt s.growth hm h] with i hi
    have h₁ := (s.graph i).triple_bound (hx i) (hy i) (hz i) hi.le
    have h₂ := s.low i
    have h₃ : (z i ∩ (x i ∪ y i)).card + 3*s.t i ≤ s.r i+2 := by omega
    have h₄ : ((z i ∩ (x i ∪ y i)).card : ℝ) + 3*s.t i ≤ s.r i+2 := by exact_mod_cast h₃
    change ((z i ∩ (x i ∪ y i)).card : ℝ) / s.t i + 3 ≤
      (s.r i : ℝ) / s.t i + 2 / s.t i
    have hp := s.den_pos i
    field_simp
    linarith
  linarith

/-- Reserve the entire finite triple intersection first. Merely having
zero limiting mass of the fourfold intersection would be insufficient. -/
theorem last_edge (hx : ∀ i, x i ∈ (s.graph i).H)
    (hy : ∀ i, y i ∈ (s.graph i).H) (hz : ∀ i, z i ∈ (s.graph i).H)
    {R : Set (Point s.n s.t)} (hr : good R)
    (h : mass (internal s.t x ∩ internal s.t y ∩ internal s.t z) < 1)
    (ht : mass (internal s.t x ∩ internal s.t y ∩ internal s.t z) + mass R ≤ 1) :
    ∃ D, s.edges D ∧ Disjoint D R ∧
      15 ≤ mass (internal s.t x ∪ internal s.t y ∪ internal s.t z ∪ D) := by
  rw [← internal_inter, ← internal_inter] at h ht
  obtain ⟨w, rfl, hw⟩ := hr.representative
  have hm := internal_limit (((s.edge_bound hx).inter y).inter z)
  obtain ⟨v, _, he, hsmall⟩ := trim_reserving s.growth hm hw h ht
  obtain ⟨d, hd, hd'⟩ := s.pick _ hsmall
  refine ⟨_, ⟨d, hd, rfl⟩, ?_, ?_⟩
  · rw [← he]
    exact internal_disjoint_of_eventually (hd'.mono fun _ hi =>
      Disjoint.mono_right Finset.subset_union_right hi)
  rw [← internal_union, ← internal_union, ← internal_union]
  have hu := internal_limit ((((s.edge_bound hx).union (s.edge_bound hy)).union
    (s.edge_bound hz)).union (s.edge_bound hd))
  have hl := (s.rank_limit.const_mul 3).sub (s.large.const_div_atTop 2)
  apply le_trans (b := 3 * (5 : ℝ) - 0) (by norm_num)
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [hd'] with i hi
  have dis : Disjoint (x i ∩ y i ∩ z i) (d i) :=
    (Disjoint.mono_right Finset.subset_union_left hi).symm
  have hf := (s.graph i).four_union (hx i) (hy i) (hz i) (hd i)
    (Finset.disjoint_iff_inter_eq_empty.mp dis)
  have hf' : 3 * s.r i ≤ (x i ∪ y i ∪ z i ∪ d i).card + 2 := by omega
  have hf'' : 3 * (s.r i : ℝ) ≤ ((x i ∪ y i ∪ z i ∪ d i).card : ℝ) + 2 :=
    by exact_mod_cast hf'
  change 3 * ((s.r i : ℝ) / s.t i) - 2 / s.t i ≤
    ((x i ∪ y i ∪ z i ∪ d i).card : ℝ) / s.t i
  have hp := s.den_pos i
  field_simp
  linarith

end E616.Series
end

section
/-! The packing bound gives an edge which misses a prescribed bounded test
set outside the symmetric difference. This lets the limiting proof use
actual sets and exact equalities throughout. -/

namespace E616.Series

open Filter Topology E616.Rep

variable (s : Series) {x y : Rep.Seq s.n}

private theorem excess_limit (hx : ∀ i, x i ∈ (s.graph i).H)
    (hy : ∀ i, y i ∈ (s.graph i).H)
    (h : mass (internal s.t x ∩ internal s.t y) = 1) :
    Tendsto (fun i => (((x i ∩ y i).card - s.t i : ℕ) : ℝ) / s.t i) U (𝓝 0) := by
  rw [← internal_inter] at h
  have hl := internal_limit ((s.edge_bound hx).inter y)
  rw [h] at hl
  have hz := hl.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [sub_self] at hz
  apply hz.congr'
  apply Eventually.of_forall
  intro i
  have hle := Nat.le_of_succ_le ((s.graph i).pair (hx i) (hy i))
  change val s.t (fun i => x i ∩ y i) i - 1 =
    (((x i ∩ y i).card - s.t i : ℕ) : ℝ) / s.t i
  rw [Nat.cast_sub hle, sub_div, div_self (s.den_pos i).ne']
  rfl

private theorem error_limit {δ : ℕ → ℕ}
    (hd : Tendsto (fun i => (δ i : ℝ) / s.t i) U (𝓝 0)) :
    Tendsto (fun i => ((s.r i+2+2*δ i - 5*s.t i : ℕ) : ℝ) / s.t i) U (𝓝 0) := by
  have hh := ((s.rank_limit.add (s.large.const_div_atTop 2)).add
    (hd.const_mul 2)).sub (tendsto_const_nhds (x := (5:ℝ)))
  norm_num only [add_zero, mul_zero, sub_self] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro i
  have hlow := s.low i
  have hp := s.den_pos i
  dsimp only
  rw [Nat.cast_sub (by omega : 5*s.t i ≤ s.r i + 2 + 2*δ i)]
  push_cast
  field_simp

private theorem long_enough {δ : ℕ → ℕ}
    (hd : Tendsto (fun i => (δ i : ℝ) / s.t i) U (𝓝 0)) (k : ℕ) :
    ∀ᶠ i in U, k * δ i ≤ s.t i := by
  have hh := hd.const_mul (k : ℝ)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with i hi
  change (k : ℝ) * ((δ i : ℝ) / s.t i) < 1 at hi
  rw [← mul_div_assoc, div_lt_one (s.den_pos i)] at hi
  exact_mod_cast hi.le

/-- For any fixed packing length, all errors vanish and the test set
bounds the sum of the contributions of the packed edges. -/
private theorem outside_null {δ : ℕ → ℕ}
    (hd : Tendsto (fun i => (δ i : ℝ) / s.t i) U (𝓝 0))
    {w f : Rep.Seq s.n} (hw : bounded s.t w) (hf : bounded s.t f)
    (h : ∀ i k : ℕ, k*δ i ≤ s.t i →
      k*(w i).card ≤ (f i).card + k*k*(s.r i+2+2*δ i - 5*s.t i)) :
    internal s.t w = ∅ := by
  have hl := internal_limit hw
  have hm := internal_limit hf
  have he := s.error_limit hd
  have hle (k : ℕ) : (k : ℝ) * mass (internal s.t w) ≤ mass (internal s.t f) := by
    have hl' := hl.const_mul (k : ℝ)
    have hr' := hm.add (he.const_mul ((k : ℝ)*k))
    rw [mul_zero, add_zero] at hr'
    apply le_of_tendsto_of_tendsto hl' hr'
    filter_upwards [s.long_enough hd k] with i hi
    change k * (((w i).card : ℝ) / s.t i) ≤ ((f i).card : ℝ) / s.t i +
      ((k:ℝ)*k) * (((s.r i+2+2*δ i - 5*s.t i : ℕ) : ℝ) / s.t i)
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h i k hi) (s.den_pos i).le
  have hz : mass (internal s.t w) = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto hl (Eventually.of_forall (val_nonneg _ _)))
    by_contra! hp
    obtain ⟨k, hk⟩ := exists_nat_gt (mass (internal s.t f) / mass (internal s.t w))
    exact (hle k).not_gt ((div_lt_iff₀ hp).mp hk)
  rw [hz] at hl
  exact internal_eq_empty_iff_tendsto.mpr hl

theorem petal (hx : ∀ i, x i ∈ (s.graph i).H)
    (hy : ∀ i, y i ∈ (s.graph i).H)
    (h : mass (internal s.t x ∩ internal s.t y) = 1)
    {F : Set (Point s.n s.t)} (hF : good F) :
    ∃ D, s.edges D ∧ D ∩ internal s.t x ∩ internal s.t y = ∅ ∧
      D ∩ F ⊆ (internal s.t x \ internal s.t y) ∪ (internal s.t y \ internal s.t x) := by
  obtain ⟨f, rfl, hf⟩ := hF
  choose d hd hs hb using fun i => (s.graph i).petals (hx i) (hy i) (f i)
  have he := s.excess_limit hx hy h
  have hin : internal s.t (fun i => x i ∩ y i ∩ d i) = ∅ := by
    apply internal_eq_empty_iff.mpr
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hs i)
      (s.den_pos i).le) hi
  have hout := s.outside_null he ((hf.sdiff (fun i => x i ∪ y i)).inter d) hf hb
  rw [internal_inter, internal_inter] at hin
  rw [internal_inter, internal_sdiff, internal_union] at hout
  refine ⟨_, ⟨d, hd, rfl⟩, ?_, ?_⟩
  · tauto_set
  · tauto_set

noncomputable def model : Model (Point s.n s.t) where
  toContent := content s.n s.t s.growth
  edge := s.edges
  edge_good := by
    rintro _ ⟨x, hx, rfl⟩
    exact good_internal s.growth (s.edge_limit hx)
  edge_size := by
    rintro _ ⟨x, hx, rfl⟩
    exact mass_eq (s.edge_limit hx)
  meet := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact s.lower_inter hx hy
  pair := s.tight_pair
  avoid := s.avoid
  triangle := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact s.triple_small hx hy hz
  petal := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact fun h hf => s.petal hx hy h hf
  finish := by
    rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact fun hr h ht => s.last_edge hx hy hz hr h ht

end E616.Series
end

section
/-!
Sections 2 and 3. Strict positivity turns tight inclusions into set equalities.
The petal property lets us work with two fixed representatives and one variable
representative, chosen after the bounded test set.
-/

namespace E616
open Set

variable {α : Type} (M : Model α)

theorem edge_core {A S : Set α} (hA : M.edge A) (hS : M.Core S) :
    1 ≤ M.mass (A ∩ S) := by
  obtain ⟨D, hD, _, hDA⟩ := hS.2.2 A (M.edge_good hA)
  exact (M.meet hD hA).trans (M.mono (M.inter (M.edge_good hD) (M.edge_good hA))
    (M.inter (M.edge_good hA) hS.1) fun _ hx => ⟨hx.2, hDA hx⟩)

theorem core_inter {S T : Set α} (hS : M.Core S) (hT : M.Core T) :
    1 ≤ M.mass (S ∩ T) := by
  obtain ⟨D, hD, _, hDT⟩ := hS.2.2 T hT.1
  exact (edge_core M hD hT).trans (M.mono (M.inter (M.edge_good hD) hT.1)
    (M.inter hS.1 hT.1) fun _ hx => ⟨hDT hx, hx.2⟩)

private theorem tri_tight {U V : Set α} (hu : M.good U) (hv : M.good V)
    (huv : U ⊆ V) (hle : M.mass V ≤ M.mass U) : U = V := by
  have hi : V ∩ U = U := inter_eq_self_of_subset_right huv
  have he : V \ U = ∅ := (M.zero (M.diff hv hu)).mp (by
    rw [M.sub hv hu, hi]
    exact sub_eq_zero.mpr (le_antisymm hle (M.mono hu hv huv)))
  exact Subset.antisymm huv (sdiff_eq_empty.mp he)

private theorem tri_add {U V : Set α} (hu : M.good U) (hv : M.good V)
    (hd : Disjoint U V) : M.mass (U ∪ V) = M.mass U + M.mass V := by
  have h := M.modular hu hv
  rw [(M.zero (M.inter hu hv)).mpr (disjoint_iff_inter_eq_empty.mp hd), add_zero] at h
  exact h

private theorem tri_bound {U V W : Set α} (hu : M.good U) (hv : M.good V)
    (hw : M.good W) (hd : Disjoint U V) (huv : U ∪ V ⊆ W)
    (lv : 1 ≤ M.mass V) (bw : M.mass W ≤ 2) : M.mass U ≤ 1 := by
  have h := M.mono (M.union hu hv) hw huv
  rw [tri_add M hu hv hd] at h
  linarith only [lv, bw, h]

private theorem tri_fill {U V W : Set α} (hu : M.good U) (hv : M.good V)
    (hw : M.good W) (hd : Disjoint U V) (huv : U ∪ V ⊆ W)
    (lu : 1 ≤ M.mass U) (lv : 1 ≤ M.mass V) (bw : M.mass W ≤ 2) :
    M.mass U = 1 ∧ M.mass V = 1 ∧ M.mass (U ∪ V) = 2 ∧ U ∪ V = W := by
  have h := M.mono (M.union hu hv) hw huv
  have ha := tri_add M hu hv hd
  refine ⟨?_, ?_, ?_, tri_tight M (M.union hu hv) hw huv ?_⟩ <;>
    linarith only [lu, lv, bw, h, ha]

private theorem tri_small {A B C : Set α} (ha : M.edge A) (hb : M.edge B)
    (hc : M.edge C) (he : A ∩ B ∩ C = ∅) : M.mass (C ∩ (A ∪ B)) ≤ 2 := by
  apply M.triangle ha hb hc
  rw [(M.zero (M.inter (M.inter (M.edge_good ha) (M.edge_good hb)) (M.edge_good hc))).mpr he]
  exact zero_lt_one

private theorem tri_pairs {A B C : Set α} (ha : M.edge A) (hb : M.edge B)
    (hc : M.edge C) (he : A ∩ B ∩ C = ∅) : M.mass (A ∩ C) = 1 ∧ M.mass (B ∩ C) = 1 := by
  have ga := M.edge_good ha
  have gb := M.edge_good hb
  have gc := M.edge_good hc
  have hd : Disjoint (A ∩ C) (B ∩ C) := by
    rw [disjoint_iff_inter_eq_empty]
    grind
  obtain ⟨hu, hv, _⟩ := tri_fill M (M.inter ga gc) (M.inter gb gc)
    (M.inter gc (M.union ga gb)) hd (by grind)
    (M.meet ha hc) (M.meet hb hc) (tri_small M ha hb hc he)
  exact ⟨hu, hv⟩

/-- For every test set we can force the trace of an edge into this region. -/
private def TriRegion (R : Set α) : Prop :=
  M.good R ∧ ∀ F, M.good F → ∃ D, M.edge D ∧ M.mass (D ∩ R) ≤ 2 ∧ D ∩ F ⊆ R

private theorem tri_region {A B : Set α} (ha : M.edge A) (hb : M.edge B)
    (hab : M.mass (A ∩ B) = 1) : TriRegion M ((A \ B) ∪ (B \ A)) := by
  have ga := M.edge_good ha
  have gb := M.edge_good hb
  have gr := M.union (M.diff ga gb) (M.diff gb ga)
  refine ⟨gr, fun F gf => ?_⟩
  obtain ⟨D, hd, he, hf⟩ := M.petal ha hb hab gf
  have gd := M.edge_good hd
  refine ⟨D, hd, ?_, hf⟩
  exact (M.mono (M.inter gd gr) (M.inter gd (M.union ga gb)) (by grind)).trans
    (tri_small M ha hb hd (by grind))

/-- Representatives in the second and third regions use one unit each meeting
one another, outside the first region. Only one unit in each remains available
for any subsequent representative in the first region. -/
private theorem tri_reps {R P Q : Set α} (hr : M.good R)
    (hp : TriRegion M P) (hq : TriRegion M Q) (he : R ∩ P ∩ Q = ∅) :
    ∃ D E, M.edge D ∧ M.edge E ∧ Disjoint (D ∩ R) (E ∩ R) ∧
      M.mass (D ∩ R) ≤ 1 ∧ M.mass (E ∩ R) ≤ 1 := by
  obtain ⟨D, hd, bd, sd⟩ := hp.2 _ (M.union hr hq.1)
  have gd := M.edge_good hd
  obtain ⟨E, hf, bf, sf⟩ := hq.2 _ (M.union hr gd)
  have gf := M.edge_good hf
  have d0 : Disjoint (D ∩ R) (E ∩ R) := by
    rw [disjoint_iff_inter_eq_empty]
    grind
  have d1 : Disjoint (D ∩ R) (D ∩ E) := by
    rw [disjoint_iff_inter_eq_empty]
    grind
  have d2 : Disjoint (E ∩ R) (D ∩ E) := by
    rw [disjoint_iff_inter_eq_empty]
    grind
  exact ⟨D, E, hd, hf, d0,
    tri_bound M (M.inter gd hr) (M.inter gd gf) (M.inter gd hp.1) d1
      (by grind) (M.meet hd hf) bd,
    tri_bound M (M.inter gf hr) (M.inter gd gf) (M.inter gf hq.1) d2
      (by grind) (M.meet hd hf) bf⟩

private theorem tri_core {R P Q : Set α} (hr : TriRegion M R)
    (hp : TriRegion M P) (hq : TriRegion M Q) (he : R ∩ P ∩ Q = ∅) :
    ∃ S, M.Core S := by
  obtain ⟨D, E, hd, hf, d0, bd, bf⟩ := tri_reps M hr.1 hp hq he
  have gd := M.edge_good hd
  have gf := M.edge_good hf
  have gdr := M.inter gd hr.1
  have gfr := M.inter gf hr.1
  have chooseEdge : ∀ F, M.good F → ∃ H, M.edge H ∧
      M.mass ((D ∩ R) ∪ (E ∩ R)) = 2 ∧
      (D ∩ R) ∪ (E ∩ R) = H ∩ R ∧ H ∩ F ⊆ R := by
    intro F gF
    obtain ⟨H, hh, bh, sh⟩ := hr.2 _ (M.union gF (M.union gd gf))
    have gh := M.edge_good hh
    have ed : D ∩ H = D ∩ R := tri_tight M (M.inter gd gh) gdr (by grind)
      (bd.trans (M.meet hd hh))
    have ef : E ∩ H = E ∩ R := tri_tight M (M.inter gf gh) gfr (by grind)
      (bf.trans (M.meet hf hh))
    have ld := M.meet hd hh
    have lf := M.meet hf hh
    rw [ed] at ld
    rw [ef] at lf
    obtain ⟨_, _, h2, eq⟩ := tri_fill M gdr gfr (M.inter gh hr.1) d0
      (by grind) ld lf bh
    exact ⟨H, hh, h2, eq, fun _ hx => sh ⟨hx.1, Or.inl hx.2⟩⟩
  obtain ⟨_, _, h2, _⟩ := chooseEdge R hr.1
  refine ⟨_, M.union gdr gfr, h2, fun F gF => ?_⟩
  obtain ⟨H, hh, _, eq, sh⟩ := chooseEdge F gF
  exact ⟨H, hh, eq.subset.trans inter_subset_left,
    fun _ hx => eq.symm.subset ⟨hx.1, sh hx⟩⟩

theorem exists_core : ∃ S, M.Core S := by
  obtain ⟨A, B, ha, hb, ab⟩ := M.pair
  obtain ⟨C, hc, hd⟩ := M.avoid (M.inter (M.edge_good ha) (M.edge_good hb)) ab.le
  have he := disjoint_iff_inter_eq_empty.mp hd.symm
  obtain ⟨ac, bc⟩ := tri_pairs M ha hb hc he
  exact tri_core M (tri_region M ha hb ab) (tri_region M ha hc ac)
    (tri_region M hb hc bc) (by grind)

/-- With the core split across the two traces on A, the third unit B ∩ C
extends the half A ∩ C. The other extension follows by swapping B and C. -/
private theorem tri_extend {A B C S : Set α} (ha : M.edge A) (hb : M.edge B)
    (hc : M.edge C) (hs : M.Core S) (hab : M.mass (A ∩ B) = 1)
    (he : A ∩ B ∩ C = ∅) (cover : S = (A ∩ B) ∪ (A ∩ C)) :
    M.Core ((A ∩ C) ∪ (B ∩ C)) := by
  have ga := M.edge_good ha
  have gb := M.edge_good hb
  have gc := M.edge_good hc
  have gac := M.inter ga gc
  have gbc := M.inter gb gc
  obtain ⟨ac, bc⟩ := tri_pairs M ha hb hc he
  have dis : Disjoint (A ∩ C) (B ∩ C) := by
    rw [disjoint_iff_inter_eq_empty]
    grind
  have h2 : M.mass ((A ∩ C) ∪ (B ∩ C)) = 2 := by
    rw [tri_add M gac gbc dis, ac, bc]
    norm_num
  refine ⟨M.union gac gbc, h2, fun F gF => ?_⟩
  obtain ⟨E, hf, ef, sf⟩ := M.petal ha hc ac gb
  have gf := M.edge_good hf
  obtain ⟨D, hd, ed, sd⟩ := M.petal ha hb hab (M.union gF gf)
  have gd := M.edge_good hd
  have de : A ∩ B ∩ D = ∅ := by grind
  have subDS : D ∩ S ⊆ A ∩ C := by
    intro x hx
    rcases cover.subset hx.2 with ab | ac'
    · have hem : x ∈ D ∩ A ∩ B := ⟨⟨hx.1, ab.1⟩, ab.2⟩
      rw [ed] at hem
      exact False.elim hem
    · exact ac'
  have ds : D ∩ S = A ∩ C :=
    tri_tight M (M.inter gd hs.1) gac subDS (ac.le.trans (edge_core M hd hs))
  have ad := (tri_pairs M ha hb hd de).1
  have da : A ∩ C = A ∩ D :=
    tri_tight M gac (M.inter ga gd) (by grind) (ad.le.trans ac.ge)
  -- The common part inside A would lie in E ∩ A ∩ C.
  have subDE : D ∩ E ⊆ B ∩ C := by
    intro x hx
    have na : x ∉ A := by
      intro xa
      have xc : x ∈ A ∩ C := da.symm.subset ⟨xa, hx.1⟩
      have hem : x ∈ E ∩ A ∩ C := ⟨⟨hx.2, xa⟩, xc.2⟩
      rw [ef] at hem
      exact hem
    rcases sd ⟨hx.1, Or.inr hx.2⟩ with ax | bx
    · exact False.elim (na ax.1)
    rcases sf ⟨hx.2, bx.1⟩ with ax | cx
    · exact False.elim (na ax.1)
    exact ⟨bx.1, cx.1⟩
  have db : D ∩ E = B ∩ C :=
    tri_tight M (M.inter gd gf) gbc subDE (bc.le.trans (M.meet hd hf))
  have fill : (A ∩ C) ∪ (B ∩ C) = D ∩ (A ∪ B) :=
    tri_tight M (M.union gac gbc) (M.inter gd (M.union ga gb))
      (by grind) ((tri_small M ha hb hd de).trans h2.ge)
  refine ⟨D, hd, fill.subset.trans inter_subset_left, ?_⟩
  intro x hx
  apply fill.symm.subset
  refine ⟨hx.1, ?_⟩
  rcases sd ⟨hx.1, Or.inl hx.2⟩ with ax | bx
  · exact Or.inl ax.1
  · exact Or.inr bx.1

theorem core_split {S T : Set α} (hs : M.Core S) (gt : M.good T)
    (ts : T ⊆ S) (mt : M.mass T = 1) :
    ∃ W, M.good W ∧ M.mass W = 1 ∧ Disjoint W S ∧ M.Core (T ∪ W) ∧
      M.Core ((S \ T) ∪ W) := by
  have gs := hs.1
  have gu := M.diff gs gt
  have mu : M.mass (S \ T) = 1 := by
    rw [M.sub gs gt, inter_eq_self_of_subset_right ts, hs.2.1, mt]
    norm_num
  obtain ⟨B, hb, hd⟩ := M.avoid gu mu.le
  have gb := M.edge_good hb
  have he := disjoint_iff_inter_eq_empty.mp hd
  have bt : B ∩ S = T :=
    tri_tight M (M.inter gb gs) gt (by grind) (mt.le.trans (edge_core M hb hs))
  obtain ⟨A, ha, sa, sub⟩ := hs.2.2 B gb
  have ga := M.edge_good ha
  have ab : A ∩ B = T := by grind
  have mab : M.mass (A ∩ B) = 1 := ab ▸ mt
  obtain ⟨C, hc, hd'⟩ := M.avoid gt mt.le
  have gc := M.edge_good hc
  have hct := disjoint_iff_inter_eq_empty.mp hd'
  have e : A ∩ B ∩ C = ∅ := by grind
  obtain ⟨mac, mbc⟩ := tri_pairs M ha hb hc e
  have cs : C ∩ S = S \ T :=
    tri_tight M (M.inter gc gs) gu (by grind) (mu.le.trans (edge_core M hc hs))
  have ac : S \ T = A ∩ C :=
    tri_tight M gu (M.inter ga gc) (by grind) (mac.le.trans mu.ge)
  have cover : S = (A ∩ B) ∪ (A ∩ C) := by grind
  have hy := tri_extend M ha hb hc hs mab e cover
  have hx := tri_extend M ha hc hb hs mac (by grind) (by grind)
  rw [ab, inter_comm C B] at hx
  rw [← ac] at hy
  refine ⟨B ∩ C, M.inter gb gc, mbc, ?_, hx, hy⟩
  rw [disjoint_iff_inter_eq_empty]
  grind

theorem coreLaws : CoreLaws M where
  exists_core := exists_core M
  core_split := core_split M
  core_inter := core_inter M
  edge_core := edge_core M

end E616
end

section
/-! All halves of a core have the same extension. The resulting family
of cores in a set of mass three contradicts the four-edge condition. -/

namespace E616
namespace Extensions

open Set

variable {α : Type} {M : Model α}
variable {A B C S T U W H V P Y R K D F : Set α}

private lemma empty_mass (M : Model α) : M.mass ∅ = 0 :=
  (M.zero M.empty).mpr rfl

private lemma add (a : M.good A) (b : M.good B) (d : A ∩ B = ∅) :
    M.mass (A ∪ B) = M.mass A + M.mass B := by
  have h := M.modular a b
  rwa [d, empty_mass, add_zero] at h

private lemma minus (a : M.good A) (b : M.good B) (ba : B ⊆ A) :
    M.mass (A \ B) = M.mass A - M.mass B := by
  rw [M.sub a b, inter_eq_self_of_subset_right ba]

private lemma fill (a : M.good A) (b : M.good B) (sub : A ⊆ B)
    (h : M.mass B ≤ M.mass A) : A = B := by
  have he : B \ A = ∅ := (M.zero (M.diff b a)).mp (by
    rw [minus b a sub]
    linarith [M.mono a b sub])
  tauto_set

private def Half (M : Model α) (S T : Set α) : Prop :=
  M.good T ∧ T ⊆ S ∧ M.mass T = 1

private def Extension (M : Model α) (S T W : Set α) : Prop :=
  M.good W ∧ M.mass W = 1 ∧ W ∩ S = ∅ ∧ M.Core (T ∪ W) ∧ M.Core ((S \ T) ∪ W)

private lemma extend_half (h : CoreLaws M) (s : M.Core S) (t : Half M S T) :
    ∃ W, Extension M S T W := by
  obtain ⟨W,w,mw,d,tw,tw'⟩ := h.core_split s t.1 t.2.1 t.2.2
  exact ⟨W,w,mw,Set.disjoint_iff_inter_eq_empty.mp d,tw,tw'⟩

private lemma other (s : M.Core S) (t : Half M S T) : Half M S (S \ T) :=
  ⟨M.diff s.1 t.1,sdiff_subset, by rw [minus s.1 t.1 t.2.1,s.2.1,t.2.2]; norm_num⟩

private lemma swap (t : Half M S T) (w : Extension M S T W) :
    Extension M S (S \ T) W := by
  have ts := t.2.1
  exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.2,by
    rw [show S \ (S \ T) = T by tauto_set]
    exact w.2.2.2.1⟩

-- The two cross-intersections lie in V ∪ H, and their common part
-- lies in V ∩ H. Modularity forces equality for their union.
private lemma cross_equal (h : CoreLaws M) (_s : M.Core S)
    (t : Half M S T) (u : Half M S U) (w : Extension M S T W) (g : Extension M S U H)
    (p : Half M (T ∪ W) P) (v : Extension M (T ∪ W) P V)
    (pt : P ∩ T = U ∩ T) : H \ W = V \ S := by
  let A := (P ∪ V) ∩ ((S \ U) ∪ H)
  let B := (((T ∪ W) \ P) ∪ V) ∩ (U ∪ H)
  have a : M.good A := M.inter v.2.2.2.1.1 g.2.2.2.2.1
  have b : M.good B := M.inter v.2.2.2.2.1 g.2.2.2.1.1
  have ma : 1 ≤ M.mass A := h.core_inter v.2.2.2.1 g.2.2.2.2
  have mb : 1 ≤ M.mass B := h.core_inter v.2.2.2.2 g.2.2.2.1
  have us := u.2.1
  have ts := t.2.1
  have pb := p.2.1
  have ws := w.2.2.1
  have sub : A ∪ B ⊆ V ∪ H := by
    intro x hx
    unfold A B at hx
    simp only [Set.ext_iff, Set.subset_def, mem_inter_iff, mem_union, mem_sdiff,
      mem_empty_iff_false] at us pb ws pt hx ⊢
    specialize us x
    specialize pb x
    specialize ws x
    specialize pt x
    grind only
  have common : A ∩ B ⊆ V ∩ H := by
    intro x hx
    unfold A B at hx
    simp only [mem_union, mem_inter_iff, mem_sdiff] at hx ⊢
    grind only
  have le := M.mono (M.inter a b) (M.inter v.1 g.1) common
  have eq := fill (M.union a b) (M.union v.1 g.1) sub (by
    linarith only [le,ma,mb,M.modular a b,M.modular v.1 g.1,v.2.1,g.2.1])
  have gs := g.2.2.1
  have vb := v.2.2.1
  ext x
  unfold A B at eq
  simp only [Set.ext_iff, Set.subset_def, mem_inter_iff, mem_union, mem_sdiff,
    mem_empty_iff_false] at eq gs vb us ts pb ⊢
  specialize eq x
  specialize gs x
  specialize vb x
  specialize us x
  specialize ts x
  specialize pb x
  grind only

-- A switch in the half lying outside T does not change the gained part.
private lemma switch (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (u : Half M S U) (g : Extension M S U H)
    (a : Half M S A) (b : Extension M S A B) (hu : U ∩ T = A ∩ T) :
    H \ W = B \ W := by
  have jt := M.inter u.1 t.1
  have j1 := M.mono jt t.1 inter_subset_right
  obtain ⟨Y,y,yw,ym⟩ := M.split (1 - M.mass (U ∩ T)) w.1
    (by linarith [t.2.2]) (by linarith [w.2.1, M.nonneg jt])
  have ts := t.2.1
  have ws := w.2.2.1
  let P := (U ∩ T) ∪ Y
  have p : Half M (T ∪ W) P := by
    refine ⟨M.union jt y, union_subset_union inter_subset_right yw, ?_⟩
    unfold P
    rw [add jt y (by tauto_set), ym]
    ring
  obtain ⟨V,v⟩ := extend_half h w.2.2.2.1 p
  have pt : P ∩ T = U ∩ T := by unfold P; tauto_set
  exact (cross_equal h s t u w g p v pt).trans (cross_equal h s t a w b p v (pt.trans hu)).symm

private lemma middle (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (u : Half M S U) (g : Extension M S U H)
    (a : Half M S A) (b : Extension M S A B)
    (hu : M.mass (U ∩ T) = 1/2) (ha : M.mass (A ∩ T) = 1/2) :
    H \ W = B \ W := by
  have us := u.2.1
  have ts := t.2.1
  have asub := a.2.1
  let C := (U ∩ T) ∪ (A \ T)
  have c : Half M S C := by
    have i := M.inter u.1 t.1
    have j := M.diff a.1 t.1
    refine ⟨M.union i j,by unfold C; tauto_set,?_⟩
    unfold C
    rw [add i j (by tauto_set), M.sub a.1 t.1, hu, ha, a.2.2]
    norm_num
  obtain ⟨D,d⟩ := extend_half h s c
  exact (switch h s t w u g c d (by unfold C; tauto_set)).trans
    (switch h s (other s t) (swap t w) c d a b (by unfold C; tauto_set))

-- Split each of finitely many traces exactly in half by refining one cut at a time.
private lemma bisect (M : Model α) (L : List (Set α))
    (lg : ∀ T ∈ L, M.good T) (a : M.good A) :
    ∃ D, M.good D ∧ D ⊆ A ∧ M.mass D = M.mass A / 2 ∧
      ∀ T ∈ L, M.mass (D ∩ T) = M.mass (A ∩ T) / 2 := by
  induction L generalizing A with
  | nil =>
    obtain ⟨D,d,da,dm⟩ := M.split (M.mass A / 2) a (by linarith [M.nonneg a])
      (by linarith [M.nonneg a])
    exact ⟨D,d,da,dm,by simp⟩
  | cons T L ih =>
    have t := lg T (by simp)
    have rest : ∀ Z ∈ L, M.good Z := fun Z hz => lg Z (List.mem_cons_of_mem T hz)
    obtain ⟨B,b,bi,bm,bt⟩ := ih rest (M.inter a t)
    obtain ⟨C,c,ci,cm,ct⟩ := ih rest (M.diff a t)
    refine ⟨B ∪ C,M.union b c,by tauto_set,?_,?_⟩
    · rw [add b c (by tauto_set), bm, cm, M.sub a t]
      ring
    · intro Z hz
      rcases List.mem_cons.mp hz with heq | hz
      · subst Z
        rw [show (B ∪ C) ∩ T = B by tauto_set]
        exact bm
      · have z := rest Z hz
        rw [show (B ∪ C) ∩ Z = (B ∩ Z) ∪ (C ∩ Z) by tauto_set,
          add (M.inter b z) (M.inter c z) (by tauto_set), bt Z hz, ct Z hz]
        have combine := add (M.inter (M.inter a t) z) (M.inter (M.diff a t) z)
          (by tauto_set)
        rw [show A ∩ T ∩ Z ∪ (A \ T) ∩ Z = A ∩ Z by tauto_set] at combine
        linarith

private lemma common_half (s : M.Core S) (L : List (Set α)) (lh : ∀ T ∈ L, Half M S T) :
    ∃ V, Half M S V ∧ ∀ T ∈ L, M.mass (V ∩ T) = 1/2 := by
  obtain ⟨V,v,vs,mv,bv⟩ := bisect M L (fun T it => (lh T it).1) s.1
  refine ⟨V,⟨v,vs,by rw [mv,s.2.1]; norm_num⟩,?_⟩
  intro T it
  rw [bv T it, inter_eq_self_of_subset_right (lh T it).2.1, (lh T it).2.2]

-- Each new half adds a disjoint piece of the same mass inside W.
-- All future extensions still have to contain the accumulated pieces.
private lemma pack (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (u : Half M S U) (g : Extension M S U H)
    (mid : M.mass (U ∩ T) = 1/2) (n : ℕ) :
    ∃ (L : List (Set α)) (R : Set α), T ∈ L ∧ (∀ A ∈ L, Half M S A) ∧
      M.good R ∧ R ⊆ W ∧ M.mass R = (n : ℝ) * M.mass (H \ W) ∧
      ∀ A B, Half M S A → Extension M S A B →
        (∀ K ∈ L, M.mass (A ∩ K) = 1/2) → R ⊆ B := by
  induction n with
  | zero =>
    refine ⟨[T],∅,by simp,?_,M.empty,empty_subset _,by simp [empty_mass],?_⟩
    · simpa using t
    · exact fun _ _ _ _ _ => empty_subset _
  | succ n ih =>
    obtain ⟨L,R,tl,lh,r,rw',rm,prop⟩ := ih
    obtain ⟨V,v,vl⟩ := common_half s L lh
    obtain ⟨Y,y⟩ := extend_half h s v
    have ry := prop V Y v y vl
    have vt := vl T tl
    have eq := middle h s t w u g v y mid vt
    have size : M.mass (W \ Y) = M.mass (H \ W) := by
      rw [eq, M.sub w.1 y.1, M.sub y.1 w.1, w.2.1, y.2.1, inter_comm Y W]
    have wy := M.diff w.1 y.1
    refine ⟨V :: L,R ∪ (W \ Y),List.mem_cons_of_mem V tl,?_,M.union r wy,
      union_subset rw' sdiff_subset,?_,?_⟩
    · intro A ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact v
      · exact lh A ha
    · rw [add r wy (by tauto_set),rm,size,Nat.cast_succ]
      ring
    · intro A B a b al
      have ab := prop A B a b (fun K k => al K (List.mem_cons_of_mem V k))
      have eq' := middle h s v y t w a b (by rw [inter_comm]; exact vt)
        (al V (by simp))
      rw [eq']
      exact union_subset ab sdiff_subset

private lemma equal_at_half (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (u : Half M S U) (g : Extension M S U H)
    (mid : M.mass (U ∩ T) = 1/2) : H = W := by
  have hw := M.diff g.1 w.1
  have he : H \ W = ∅ := by
    apply (M.zero hw).mp
    refine le_antisymm ?_ (M.nonneg hw)
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / M.mass (H \ W))
    obtain ⟨L,R,_,_,r,rw',rm,_⟩ := pack h s t w u g mid n
    have lt := (div_lt_iff₀ hp).mp hn
    have le := M.mono r w.1 rw'
    rw [rm,w.2.1] at le
    exact (not_lt_of_ge le) lt
  exact fill g.1 w.1 (by tauto_set) (by rw [g.2.1,w.2.1])

private lemma equal_extension (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (u : Half M S U) (g : Extension M S U H) : H = W := by
  have hl : ∀ A ∈ [T,U], Half M S A := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact t
    · exact u
  obtain ⟨V,v,hv⟩ := common_half s [T,U] hl
  obtain ⟨Y,y⟩ := extend_half h s v
  exact (equal_at_half h s u g v y (hv U (by simp))).symm.trans
    (equal_at_half h s t w v y (hv T (by simp)))

-- The set S ∪ W has mass three. Every good subset of mass two is a core.
private lemma all_halves (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (u : Half M S U) : Extension M S U W := by
  obtain ⟨H,g⟩ := extend_half h s u
  rwa [← equal_extension h s t w u g]

private lemma all_cores (h : CoreLaws M) (s : M.Core S) (t : Half M S T)
    (w : Extension M S T W) (d : M.good D) (ds : D ⊆ S ∪ W) (dm : M.mass D = 2) :
    M.Core D := by
  have dw : D \ S ⊆ W := fun _ hx => (ds hx.1).resolve_left hx.2
  have le := M.mono (M.diff d s.1) w.1 dw
  rw [M.sub d s.1,dm,w.2.1] at le
  obtain ⟨U,u,ui,um⟩ := M.split 1 (M.inter d s.1) (by norm_num) (by linarith)
  have ud : U ⊆ D := ui.trans inter_subset_left
  have us : U ⊆ S := ui.trans inter_subset_right
  have uh : Half M S U := ⟨u,us,um⟩
  have vs := other s uh
  obtain ⟨_,_,_,first,second⟩ := all_halves h s t w uh
  have ws := w.2.2.1
  have v : Half M ((S \ U) ∪ W) (S \ U) := ⟨vs.1,subset_union_left,vs.2.2⟩
  have b : Extension M ((S \ U) ∪ W) (S \ U) U := by
    refine ⟨u,um,?_,?_,?_⟩
    · ext i
      simp only [Set.ext_iff, mem_inter_iff, mem_empty_iff_false, mem_union, mem_sdiff] at ws ⊢
      specialize ws i
      have iu : i ∈ U → i ∈ S := fun hi => us hi
      grind
    · rwa [Set.sdiff_union_of_subset us]
    · have eq : (((S \ U) ∪ W) \ (S \ U)) ∪ U = U ∪ W := by
        ext i
        simp only [Set.ext_iff, mem_inter_iff, mem_empty_iff_false, mem_union, mem_sdiff] at ws ⊢
        specialize ws i
        grind only
      rwa [eq]
  have j : Half M ((S \ U) ∪ W) (D \ U) := by
    refine ⟨M.diff d u,?_,?_⟩
    · intro i hi
      exact (ds hi.1).imp_left (fun h' => ⟨h',hi.2⟩)
    rw [minus d u ud,dm,um]
    norm_num
  have c := (all_halves h second v b j).2.2.2.1
  rwa [Set.sdiff_union_of_subset ud] at c

private lemma saturated (h : CoreLaws M) :
    ∃ K, M.good K ∧ M.mass K = 3 ∧
      ∀ D, M.good D → D ⊆ K → M.mass D = 2 → M.Core D := by
  obtain ⟨S,s⟩ := h.exists_core
  obtain ⟨T,t,ts,tm⟩ := M.split 1 s.1 (by norm_num) (by rw [s.2.1]; norm_num)
  have th : Half M S T := ⟨t,ts,tm⟩
  obtain ⟨W,w⟩ := extend_half h s th
  refine ⟨S ∪ W,M.union s.1 w.1,?_,fun _ => all_cores h s th w⟩
  rw [add s.1 w.1 (by rw [inter_comm]; exact w.2.2.1),s.2.1,w.2.1]
  norm_num

private lemma large_trace (h : CoreLaws M) (k : M.good K) (km : M.mass K = 3)
    (c : ∀ D, M.good D → D ⊆ K → M.mass D = 2 → M.Core D)
    (f : M.edge F) : 2 ≤ M.mass (F ∩ K) := by
  have g := M.edge_good f
  obtain ⟨U,u,uk,um⟩ := M.split 2 k (by norm_num) (by rw [km]; norm_num)
  have h₁ := h.edge_core f (c U u uk um)
  have hu := M.mono (M.inter g u) (M.inter g k) (by intro x hx; exact ⟨hx.1,uk hx.2⟩)
  obtain ⟨V,v,vi,vm⟩ := M.split 1 (M.inter g k) (by norm_num) (h₁.trans hu)
  have vk : V ⊆ K := vi.trans inter_subset_right
  have ck := c (K \ V) (M.diff k v) sdiff_subset (by rw [minus k v vk,km,vm]; norm_num)
  have h₂ := h.edge_core f ck
  rw [show F ∩ (K \ V) = (F ∩ K) \ V by tauto_set,
    minus (M.inter g k) v vi,vm] at h₂
  linarith

-- Inside L of mass 8/3 take three cores by deleting three disjoint
-- sets of mass 2/3. Their common part has mass 2/3.
private lemma three (k : M.good K) (km : M.mass K = 8/3)
    (c : ∀ D, M.good D → D ⊆ K → M.mass D = 2 → M.Core D) :
    ∃ A B C, M.Core A ∧ M.Core B ∧ M.Core C ∧ A ⊆ K ∧ B ⊆ K ∧ C ⊆ K ∧
      M.mass (A ∩ B ∩ C) = 2/3 := by
  obtain ⟨A,a,ak,am⟩ := M.split 2 k (by norm_num) (by linarith)
  obtain ⟨U,u,ua,um⟩ := M.split (2/3) a (by norm_num) (by linarith)
  have au := M.diff a u
  have em := minus a u ua
  obtain ⟨V,v,va,vm⟩ := M.split (2/3) au (by norm_num) (by linarith)
  have uk := ua.trans ak
  have vk : V ⊆ K := fun _ hx => ak (va hx).1
  have bm : M.mass (K \ U) = 2 := by rw [minus k u uk]; linarith
  have cm : M.mass (K \ V) = 2 := by rw [minus k v vk]; linarith
  refine ⟨A,K \ U,K \ V,c A a ak am,c _ (M.diff k u) sdiff_subset bm,
    c _ (M.diff k v) sdiff_subset cm,ak,sdiff_subset,sdiff_subset,?_⟩
  rw [show A ∩ (K \ U) ∩ (K \ V) = (A \ U) \ V by tauto_set,minus au v va]
  linarith

private lemma three_edges (a : M.Core A) (b : M.Core B) (c : M.Core C)
    (k : M.good K) (ak : A ⊆ K) (bk : B ⊆ K) (ck : C ⊆ K)
    (sm : M.mass (A ∩ B ∩ C) = 2/3) :
    ∃ X Y Z, M.edge X ∧ M.edge Y ∧ M.edge Z ∧ M.mass (X ∩ Y ∩ Z) ≤ 2/3 ∧
      2 ≤ M.mass (X ∩ K) ∧ 2 ≤ M.mass (Y ∩ K) ∧ 2 ≤ M.mass (Z ∩ K) := by
  obtain ⟨X,x,ax,xk⟩ := a.2.2 K k
  obtain ⟨Y,y,by',yx⟩ := b.2.2 X (M.edge_good x)
  obtain ⟨Z,z,cz,zx⟩ := c.2.2 X (M.edge_good x)
  have x' := M.edge_good x
  have y' := M.edge_good y
  have z' := M.edge_good z
  have sub : X ∩ Y ∩ Z ⊆ A ∩ B ∩ C := by
    intro i hi
    have ib := yx ⟨hi.1.2,hi.1.1⟩
    exact ⟨⟨xk ⟨hi.1.1,bk ib⟩,ib⟩,zx ⟨hi.2,hi.1.1⟩⟩
  refine ⟨X,Y,Z,x,y,z,?_,?_,?_,?_⟩
  · exact (M.mono (M.inter (M.inter x' y') z') (M.inter (M.inter a.1 b.1) c.1) sub).trans sm.le
  · exact a.2.1.ge.trans (M.mono a.1 (M.inter x' k) (subset_inter ax ak))
  · exact b.2.1.ge.trans (M.mono b.1 (M.inter y' k) (subset_inter by' bk))
  · exact c.2.1.ge.trans (M.mono c.1 (M.inter z' k) (subset_inter cz ck))

private lemma grow (k : M.good K) (a : M.good A) (ak : K ⊆ A) (b : M.edge B)
    (tr : 2 ≤ M.mass (B ∩ K)) : M.mass (A ∪ B) ≤ M.mass A + 3 := by
  have g := M.edge_good b
  have sub : B ∩ K ⊆ A ∩ B := by tauto_set
  have le := M.mono (M.inter g k) (M.inter a g) sub
  linarith [M.modular a g,M.edge_size b]

private lemma four_small (k : M.good K) (km : M.mass K = 8/3)
    (a : M.edge A) (b : M.edge B) (c : M.edge C) (d : M.edge D)
    (ta : 2 ≤ M.mass (A ∩ K)) (tb : 2 ≤ M.mass (B ∩ K))
    (tc : 2 ≤ M.mass (C ∩ K)) (td : 2 ≤ M.mass (D ∩ K)) :
    M.mass (A ∪ B ∪ C ∪ D) < 15 := by
  have a' := M.edge_good a
  have b' := M.edge_good b
  have c' := M.edge_good c
  have d' := M.edge_good d
  have ka := M.union k a'
  have kb := M.union ka b'
  have kc := M.union kb c'
  have sub : A ∪ B ∪ C ∪ D ⊆ K ∪ A ∪ B ∪ C ∪ D := by
    intro i hi
    simp only [mem_union] at hi ⊢
    grind only
  have le := M.mono (M.union (M.union (M.union a' b') c') d') (M.union kc d') sub
  have h₁ := grow k k (by intro i hi; exact hi) a ta
  have h₂ := grow k ka subset_union_left b tb
  have h₃ := grow k kb (fun _ hi => Or.inl (Or.inl hi)) c tc
  have h₄ := grow k kc (fun _ hi => Or.inl (Or.inl (Or.inl hi))) d td
  linarith

private lemma impossible (h : CoreLaws M) : False := by
  obtain ⟨Q,q,qm,sat⟩ := saturated h
  obtain ⟨R,r,rq,rm⟩ := M.split (1/3) q (by norm_num) (by linarith)
  have k := M.diff q r
  have km : M.mass (Q \ R) = 8/3 := by rw [minus q r rq]; linarith
  obtain ⟨U,V,W,u,v,w,uk,vk,wk,tr⟩ :=
    three k km (fun D g sub => sat D g (sub.trans sdiff_subset))
  obtain ⟨A,B,C,a,b,c,sm,ta,tb,tc⟩ := three_edges u v w k uk vk wk tr
  obtain ⟨D,d,dr,lb⟩ := M.finish a b c r (by linarith) (by linarith)
  have td := large_trace h q qm sat d
  have de := Set.disjoint_iff_inter_eq_empty.mp dr
  rw [show D ∩ Q = D ∩ (Q \ R) by tauto_set] at td
  exact (not_lt_of_ge lb) (four_small k km a b c d ta tb tc td)

end Extensions

theorem no_model {α : Type} (M : Model α) (h : CoreLaws M) : False :=
  Extensions.impossible h

end E616
end

theorem E616.strictSaving : E616.Saving := by
  by_contra h
  obtain ⟨s⟩ := E616.series_of_failure h
  exact E616.no_model s.model (E616.coreLaws s.model)

theorem Conjectures.Erdos.P616 : ((
letI := Classical.propDecidable;
let hasTransversal {n : ℕ} (H : Finset (Finset (Fin n))) (b : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ b ∧ ∀ e ∈ H, ∃ v ∈ T, v ∈ e;
let t (r : ℕ) : ℕ :=
  sInf {b : ℕ | ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = r) →
    (∀ S : Finset (Fin n), S.card ≤ 3 * r - 3 →
      hasTransversal (H.filter (fun e => e ⊆ S)) 1) →
    hasTransversal H b};
∃ c : ℝ, c < 1 / 5 ∧ ∀ᶠ r : ℕ in Filter.atTop, (t r : ℝ) ≤ c * (r : ℝ)
)) := by
  convert E616.strictSaving using 0
  unfold E616.Saving E616.bound
  dsimp only
  congr!
