import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Preorder.Finsupp
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part000DivisorBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part006Degree

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
section

/-!
# Line divisor and marks
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F ι : Type} [Field F] [Algebra K F]

/-- For a tuple of nonzero functions, the divisor with coefficients
`- min_i ord_P x_i`. Its class is the pullback of O(1). -/
def lineDiv [Finite ι] [Nonempty ι] (x : ι → F) : Place F →₀ ℤ :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty fun i => - divs (x i)

/-- Places mapping into one or more of the coordinate hyperplanes. -/
def marks (x : ι → F) : Set (Place F) :=
  {P | ∃ i j, P.ord (x i) ≠ P.ord (x j)}

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount
section

/-!
# Line divisor coefficients and counting marks
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F ι : Type} [Field F] [Algebra K F]
variable [Finite ι] [Nonempty ι] (x : ι → F) (P : Place F)

theorem lineDiv_le_iff {x : ι → F} {D : Divisor F} :
    lineDiv x ≤ D ↔ ∀ i, -divs (x i) ≤ D := by
  simp [lineDiv, Finset.sup'_le_iff]

theorem neg_divs_le_lineDiv (i : ι) : -divs (x i) ≤ lineDiv x :=
  lineDiv_le_iff.mp le_rfl i

theorem lineDiv_add_divs_nonneg (i : ι) : 0 ≤ lineDiv x + divs (x i) :=
  neg_le_iff_add_nonneg.mp (neg_divs_le_lineDiv x i)

variable [IsCurve F]

section Support

variable [FinitenessOfSupport]

theorem neg_ord_le_lineDiv (i : ι) : -P.ord (x i) ≤ lineDiv x P := by
  simpa using neg_divs_le_lineDiv x i P

theorem exists_neg_ord_eq_lineDiv : ∃ i, -P.ord (x i) = lineDiv x P := by
  let := Fintype.ofFinite ι
  let val := fun D : Divisor F ↦ D P
  let f := fun i ↦ -divs (x i)
  have he : lineDiv x P = Finset.univ.sup' Finset.univ_nonempty (val ∘ f) :=
    Finset.apply_sup'_eq_sup'_comp _ val fun _ _ ↦ Finsupp.sup_apply ..
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (val ∘ f)
  exact ⟨i, by rw [he, hi]; simp [val, f]⟩

theorem mem_marks_iff {x : ι → F} {P : Place F} :
    P ∈ marks x ↔ ∃ i, -P.ord (x i) < lineDiv x P := by
  constructor
  · rintro ⟨i, j, h⟩
    rcases h.lt_or_gt with hij|hji
    · exact ⟨j, (neg_lt_neg hij).trans_le (neg_ord_le_lineDiv ..)⟩
    · exact ⟨i, (neg_lt_neg hji).trans_le (neg_ord_le_lineDiv ..)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_neg_ord_eq_lineDiv x P
    exact ⟨i, j, by omega⟩

theorem marks_eq_support {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → F) :
    marks x = ((∑ i, (lineDiv x + divs (x i))).support : Set (Place F)) := by
  ext P
  have h (i) : 0 ≤ (lineDiv x + divs (x i)) P := lineDiv_add_divs_nonneg x i P
  rw [mem_marks_iff, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.finsetSum_apply,
    ← (Finset.sum_nonneg fun i _ ↦ h i).lt_iff_ne',
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ h i)]
  simp [neg_lt_iff_pos_add]

theorem marks_finite : (marks x).Finite := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support]
  exact Finset.finite_toSet _

end Support

variable [DivisorTheory]

theorem deg_lineDiv_nonneg : 0 ≤ deg (lineDiv x) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa using deg_nonneg (lineDiv_add_divs_nonneg x i)

theorem marks_ncard_le :
    ((marks x).ncard : ℤ) ≤ (Nat.card ι : ℤ) * deg (lineDiv x) := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support, Set.ncard_coe_finset]
  exact (support_card_le_deg (Finset.sum_nonneg fun i _ ↦ lineDiv_add_divs_nonneg x i)).trans
    (by simp [Nat.card_eq_fintype_card])

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
end
