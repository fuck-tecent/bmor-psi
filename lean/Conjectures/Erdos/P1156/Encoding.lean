import Conjectures.Erdos.P1156.Foundations

-- Graph definitions adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace OMA.S_erdos_1156
open Finset Classical
noncomputable section
variable {n : ℕ}

def sampleSpace (n : ℕ) := ((univ : Finset (Fin n)).powersetCard 2).powerset

def encodeGraph (graph : Graph n) : Fam n :=
  (univ.powersetCard 2).filter fun block =>
    ∀ first ∈ block, ∀ second ∈ block, first ≠ second → graph.Adj first second

def decodeGraph (edges : Fam n) : Graph n :=
  SimpleGraph.fromRel (fun first second => ({first, second} : Block n) ∈ edges)

lemma encode_valid (graph : Graph n) : encodeGraph graph ∈ sampleSpace n :=
  mem_powerset.mpr (filter_subset _ _)

lemma encode_pair (graph : Graph n) (first second : Fin n) :
    ({first, second} : Block n) ∈ encodeGraph graph ↔ graph.Adj first second := by
  rw [encodeGraph, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, size⟩, adjacent⟩
    have different : first ≠ second := by
      intro equal
      subst second
      simp at size
    exact adjacent first (by simp) second (by simp) different
  · intro adjacent
    refine ⟨⟨subset_univ _, card_pair adjacent.ne⟩, ?_⟩
    intro left left_mem right right_mem different
    simp only [mem_insert, mem_singleton] at left_mem right_mem
    rcases left_mem with rfl | rfl <;> rcases right_mem with rfl | rfl
    · exact (different rfl).elim
    · exact adjacent
    · exact adjacent.symm
    · exact (different rfl).elim

lemma decode_pair (edges : Fam n) (first second : Fin n) :
    (decodeGraph edges).Adj first second ↔
      first ≠ second ∧ ({first, second} : Block n) ∈ edges := by
  change (first ≠ second ∧ (({first,second} : Block n) ∈ edges ∨
    ({second,first} : Block n) ∈ edges)) ↔ _
  rw [pair_comm second first, or_self]

lemma decode_encode (graph : Graph n) : decodeGraph (encodeGraph graph) = graph := by
  ext first second
  rw [decode_pair, encode_pair]
  exact ⟨And.right, fun edge => ⟨edge.ne, edge⟩⟩

lemma encode_decode (edges : Fam n) (valid : edges ∈ sampleSpace n) :
    encodeGraph (decodeGraph edges) = edges := by
  ext block
  by_cases size : block.card = 2
  · obtain ⟨first, second, different, rfl⟩ := card_eq_two.mp size
    rw [encode_pair, decode_pair, and_iff_right different]
  · exact iff_of_false
      (fun member => size (mem_powersetCard.mp (mem_powerset.mp (encode_valid _) member)).2)
      (fun member => size (mem_powersetCard.mp (mem_powerset.mp valid member)).2)

def edgeChi (edges : Fam n) := sInf {count : ℕ | ∃ coloring : Fin n → Fin count,
  ∀ first second : Fin n, ({first,second} : Block n) ∈ edges → coloring first ≠ coloring second}

lemma edgeChi_encode (graph : Graph n) : edgeChi (encodeGraph graph) = chi graph := by
  let colors := {count : ℕ | ∃ coloring : Fin n → Fin count,
    ∀ first second : Fin n, ({first,second} : Block n) ∈ encodeGraph graph →
      coloring first ≠ coloring second}
  obtain ⟨optimal⟩ := optColorForEncoding graph
  have feasible : chi graph ∈ colors :=
    ⟨optimal, fun first second member => optimal.valid ((encode_pair graph first second).mp member)⟩
  change sInf colors = chi graph
  refine le_antisymm (Nat.sInf_le feasible) ?_
  obtain ⟨coloring, valid⟩ := Nat.sInf_mem (show colors.Nonempty from ⟨_, feasible⟩)
  have paint : graph.Colorable (sInf colors) :=
    ⟨SimpleGraph.Coloring.mk coloring (fun {first second} edge =>
      valid first second ((encode_pair graph first second).mpr edge))⟩
  exact ENat.toNat_le_of_le_natCast paint.chromaticNumber_le
where
  optColorForEncoding (graph : Graph n) : graph.Colorable (chi graph) := by
    have paint : graph.Colorable n := ⟨SimpleGraph.Coloring.mk id (fun edge => edge.ne)⟩
    exact SimpleGraph.colorable_chromaticNumber paint

lemma count_encode (accept : ℕ → Prop) :
    (univ.filter (fun graph : Graph n => accept (chi graph))).card =
      ((sampleSpace n).filter (fun edges => accept (edgeChi edges))).card := by
  apply card_bij (fun graph _ => encodeGraph graph)
  · intro graph member
    exact mem_filter.mpr ⟨encode_valid graph, by rw [edgeChi_encode]; exact (mem_filter.mp member).2⟩
  · intro left _ right _ equal
    simpa only [decode_encode] using congrArg decodeGraph equal
  · intro edges member
    obtain ⟨valid, accepted⟩ := mem_filter.mp member
    have recover := encode_decode edges valid
    refine ⟨decodeGraph edges, mem_filter.mpr ⟨mem_univ _, ?_⟩, recover⟩
    rwa [← edgeChi_encode, recover]

def sampleProb1156 (n : ℕ) (accept : ℕ → Prop) : ℝ :=
  (((sampleSpace n).filter (fun edges => accept (edgeChi edges))).card : ℝ) / (sampleSpace n).card

lemma sampleProb1156_eq (n : ℕ) (accept : ℕ → Prop) :
    sampleProb1156 n accept = pr n (fun graph => accept (chi graph)) := by
  have total : Fintype.card (Graph n) = (sampleSpace n).card := by
    simpa using count_encode (n := n) (fun _ => True)
  unfold sampleProb1156 pr
  rw [count_encode, total]

end
end OMA.S_erdos_1156
