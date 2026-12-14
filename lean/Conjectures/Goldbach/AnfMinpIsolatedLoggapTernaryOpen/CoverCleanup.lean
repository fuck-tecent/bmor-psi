import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverEdges
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverPrimeDensity

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped BigOperators Classical Topology


noncomputable def coverUncovered (P : Finset ℕ) (W : Finset ℤ) (a : ResidueChoices P)
    (Q : Finset ℕ) (V : Finset ℤ) (J : ℕ → ℕ) (n : ℕ → ℤ) : Finset ℤ :=
  W.filter (survives P a) \ Q.biUnion (fun q => coverEdge V q (J q) (n q))


theorem coverUncovered_card_le (P : Finset ℕ) (W : Finset ℤ) (a : ResidueChoices P)
    (Q : Finset ℕ) (V : Finset ℤ) (J : ℕ → ℕ) (n : ℕ → ℤ) :
    (coverUncovered P W a Q V J n).card ≤ ((W.filter (survives P a)) \ V).card +
      (V \ Q.biUnion (fun q => coverEdge V q (J q) (n q))).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro v hv
  obtain ⟨hs, he⟩ := mem_sdiff.mp hv
  by_cases hV : v ∈ V
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hV, he⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, hV⟩)


theorem exists_prime_residue_representative (U : Finset ℕ)
    (a : ResidueChoices U) (hU : ∀ p ∈ U, p.Prime) :
    ∃ b : ℕ, b < ∏ p ∈ U, p ∧ ∀ p : U, (b : ZMod (p : ℕ)) = a p := by
  classical
  let r (p : ℕ) : ℕ := if h : p ∈ U then (a ⟨p, h⟩).val else 0
  have hpos : ∀ p ∈ U, p ≠ 0 := fun p hp => (hU p hp).ne_zero
  have hcop : Set.Pairwise (↑U : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hU p hp) (hU q hq)).mpr hpq
  let b := Nat.chineseRemainderOfFinset r id U hpos hcop
  refine ⟨b, Nat.chineseRemainderOfFinset_lt_prod r id hpos hcop, fun p => ?_⟩
  have : NeZero (p : ℕ) := ⟨hpos p p.property⟩
  have he := (ZMod.natCast_eq_natCast_iff (b : ℕ) (r p) (p : ℕ)).mpr
    (b.property p p.property)
  simpa only [r, dite_eq_left p.property, ZMod.natCast_zmod_val] using he




theorem exists_double_cover_residue (P Q₁ Q₂ R : Finset ℕ) (W : Finset ℤ) (N : ℤ)
    (a : ResidueChoices P) (V₁ V₂ : Finset ℤ) (J₁ J₂ : ℕ → ℕ) (n₁ n₂ : ℕ → ℤ)
    (hP : Disjoint P (Q₁ ∪ Q₂)) (hQ : Disjoint Q₁ Q₂)
    (hR : Disjoint (P ∪ Q₁ ∪ Q₂) R)
    (hprime : ∀ p ∈ P ∪ Q₁ ∪ Q₂ ∪ R, p.Prime)
    (hcard : (coverUncovered P W a Q₁ V₁ J₁ n₁).card +
      (coverUncovered P W (reflectResidues P (-N) a) Q₂ V₂ J₂ n₂).card ≤ R.card) :
    ∃ b : ℕ, b < ∏ p ∈ P ∪ Q₁ ∪ Q₂ ∪ R, p ∧
      ∀ k : ℤ, let B := (b : ℤ) + k * (↑(∏ p ∈ P ∪ Q₁ ∪ Q₂ ∪ R, p) : ℤ)
        ∀ v ∈ W, (∃ p ∈ P ∪ Q₁ ∪ Q₂ ∪ R, (p : ℤ) ∣ B + v) ∧
          (∃ p ∈ P ∪ Q₁ ∪ Q₂ ∪ R, (p : ℤ) ∣ N - B + v) := by
  classical
  let U := P ∪ Q₁ ∪ Q₂ ∪ R
  let E₁ := Q₁.biUnion (fun q => coverEdge V₁ q (J₁ q) (n₁ q))
  let E₂ := Q₂.biUnion (fun q => coverEdge V₂ q (J₂ q) (n₂ q))
  let A₁ := coverUncovered P W a Q₁ V₁ J₁ n₁
  let A₂ := coverUncovered P W (reflectResidues P (-N) a) Q₂ V₂ J₂ n₂
  let A := (A₁ : Type) ⊕ (A₂ : Type)
  have hA : Fintype.card A ≤ R.card := by
    simpa only [A, Fintype.card_sum, Fintype.card_coe] using hcard
  let e : A ↪ R := (Fintype.equivFin A).toEmbedding.trans
    ((Fin.castLEEmb hA).trans R.equivFin.symm.toEmbedding)
  let spareValue : A → ℤ := Sum.elim (fun v : A₁ => -(v : ℤ)) (fun v : A₂ => N + (v : ℤ))
  let spare (q : ℕ) : ℤ :=
    if h : ∃ i : A, (e i : ℕ) = q then spareValue (Classical.choose h) else 0
  have hspare (i : A) : spare (e i) = spareValue i := by
    have hi : ∃ j : A, (e j : ℕ) = (e i : ℕ) := ⟨i, rfl⟩
    have he : Classical.choose hi = i := e.injective (Subtype.ext (Classical.choose_spec hi))
    simp only [spare, dite_eq_left hi, he]
  have memP {q : ℕ} (hq : q ∈ P) : q ∈ U :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ hq))
  have memQ₁ {q : ℕ} (hq : q ∈ Q₁) : q ∈ U :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ hq))
  have memQ₂ {q : ℕ} (hq : q ∈ Q₂) : q ∈ U := mem_union_left _ (mem_union_right _ hq)
  have memR {q : ℕ} (hq : q ∈ R) : q ∈ U := mem_union_right _ hq
  let residue (q : U) : ZMod (q : ℕ) :=
    if h : (q : ℕ) ∈ P then -a ⟨q, h⟩
    else if (q : ℕ) ∈ Q₁ then ((-n₁ q : ℤ) : ZMod (q : ℕ))
    else if (q : ℕ) ∈ Q₂ then ((N + n₂ q : ℤ) : ZMod (q : ℕ))
    else (spare q : ZMod (q : ℕ))
  obtain ⟨b, hb, hbres⟩ := exists_prime_residue_representative U residue hprime
  refine ⟨b, hb, fun k => ?_⟩
  let B := (b : ℤ) + k * (↑(∏ p ∈ U, p) : ℤ)
  have hB (q : U) : (B : ZMod (q : ℕ)) = residue q := by
    have hqprod : (q : ℕ) ∣ ∏ p ∈ U, p := dvd_prod_of_mem id q.property
    have hzero : ((∏ p ∈ U, p : ℕ) : ZMod (q : ℕ)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hqprod
    simp only [B, Int.cast_add, Int.cast_mul, Int.cast_natCast, hzero, mul_zero, add_zero, hbres]
  have hBP (q : P) : (B : ZMod (q : ℕ)) = -a q := by
    simpa only [residue, dite_eq_left q.property] using hB ⟨q, memP q.property⟩
  have hBQ₁ (q : ℕ) (hq : q ∈ Q₁) : (B : ZMod q) = ((-n₁ q : ℤ) : ZMod q) := by
    have hnP : q ∉ P := fun hp => disjoint_left.mp hP hp (mem_union_left Q₂ hq)
    simpa only [residue, dite_eq_right hnP, ite_eq_left hq] using hB ⟨q, memQ₁ hq⟩
  have hBQ₂ (q : ℕ) (hq : q ∈ Q₂) : (B : ZMod q) = ((N + n₂ q : ℤ) : ZMod q) := by
    have hnP : q ∉ P := fun hp => disjoint_left.mp hP hp (mem_union_right Q₁ hq)
    have hnQ₁ : q ∉ Q₁ := fun hq₁ => disjoint_left.mp hQ hq₁ hq
    simpa only [residue, dite_eq_right hnP, ite_eq_right hnQ₁, ite_eq_left hq] using hB ⟨q, memQ₂ hq⟩
  have hBR (i : A) : (B : ZMod (e i : ℕ)) = (spareValue i : ZMod (e i : ℕ)) := by
    have hnP : (e i : ℕ) ∉ P := fun hp =>
      disjoint_left.mp hR (mem_union_left Q₂ (mem_union_left Q₁ hp)) (e i).property
    have hnQ₁ : (e i : ℕ) ∉ Q₁ := fun hq =>
      disjoint_left.mp hR (mem_union_left Q₂ (mem_union_right P hq)) (e i).property
    have hnQ₂ : (e i : ℕ) ∉ Q₂ := fun hq =>
      disjoint_left.mp hR (mem_union_right (P ∪ Q₁) hq) (e i).property
    simpa only [residue, dite_eq_right hnP, ite_eq_right hnQ₁, ite_eq_right hnQ₂, hspare] using
      hB ⟨e i, memR (e i).property⟩
  change ∀ v ∈ W, (∃ p ∈ U, (p : ℤ) ∣ B + v) ∧ (∃ p ∈ U, (p : ℤ) ∣ N - B + v)
  intro v hv
  constructor
  · by_cases hs : survives P a v
    · by_cases he : v ∈ E₁
      · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp he
        refine ⟨q, memQ₁ hq, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
        have hvn := (ZMod.intCast_eq_intCast_iff_dvd_sub (n₁ q) v q).mpr
          (dvd_sub_start_of_mem_coverEdge hvq)
        rw [Int.cast_add, hBQ₁ q hq, Int.cast_neg, hvn, neg_add_cancel]
      · let i : A := Sum.inl ⟨v, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv, hs⟩, he⟩⟩
        refine ⟨e i, memR (e i).property, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
        rw [Int.cast_add, hBR i]
        simp [i, spareValue]
    · simp only [survives, not_forall, not_ne_iff] at hs
      obtain ⟨q, hq⟩ := hs
      refine ⟨q, memP q.property, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
      rw [Int.cast_add, hBP q, hq, neg_add_cancel]
  · by_cases hs : survives P (reflectResidues P (-N) a) v
    · by_cases he : v ∈ E₂
      · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp he
        refine ⟨q, memQ₂ hq, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
        have hvn := (ZMod.intCast_eq_intCast_iff_dvd_sub (n₂ q) v q).mpr
          (dvd_sub_start_of_mem_coverEdge hvq)
        rw [Int.cast_add, Int.cast_sub, hBQ₂ q hq, Int.cast_add, hvn]
        ring
      · let i : A := Sum.inr ⟨v, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv, hs⟩, he⟩⟩
        refine ⟨e i, memR (e i).property, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
        rw [Int.cast_add, Int.cast_sub, hBR i]
        change (N : ZMod (e i : ℕ)) - ((N + v : ℤ) : ZMod (e i : ℕ)) + v = 0
        push_cast
        ring
    · simp only [survives, not_forall, not_ne_iff] at hs
      obtain ⟨q, hq⟩ := hs
      change ((-N : ℤ) : ZMod (q : ℕ)) - a q = (v : ZMod (q : ℕ)) at hq
      push_cast at hq
      refine ⟨q, memP q.property, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
      rw [Int.cast_add, Int.cast_sub, hBP q, ← hq]
      ring



theorem double_cover_cleanup_card_le {A₁ A₂ : Finset ℤ} {R : Finset ℕ} {x : ℝ}
    (h₁ : (A₁.card : ℝ) ≤ x / (5 * Real.log x))
    (h₂ : (A₂.card : ℝ) ≤ x / (5 * Real.log x))
    (hR : 2 * (x / (5 * Real.log x)) ≤ (R.card : ℝ)) :
    A₁.card + A₂.card ≤ R.card := by
  exact_mod_cast (show (A₁.card : ℝ) + (A₂.card : ℝ) ≤ (R.card : ℝ) by linarith)


noncomputable def coverSparePrimes (x : ℝ) : Finset ℕ :=
  primeClass 4 1 ⌊x/2⌋₊ ⌊x⌋₊ ∪ primeClass 4 3 ⌊x/2⌋₊ ⌊x⌋₊

theorem bounds_of_mem_coverSparePrimes {x : ℝ} {p : ℕ} (hp : p ∈ coverSparePrimes x) :
    p.Prime ∧ ⌊x/2⌋₊ < p ∧ p ≤ ⌊x⌋₊ := by
  rcases mem_union.mp hp with h | h
  all_goals exact ⟨(mem_filter.mp h).2.2, mem_Ioc.mp (mem_filter.mp h).1⟩


theorem eventually_coverSparePrimes_card : ∀ᶠ x : ℝ in atTop,
    2 * (x / (5 * Real.log x)) ≤ ((coverSparePrimes x).card : ℝ) := by
  have h₁ := tendsto_modFour_window_density (ξ := 2) (i := 1) (by norm_num) (Or.inl rfl)
  have h₃ := tendsto_modFour_window_density (ξ := 2) (i := 3) (by norm_num) (Or.inr rfl)
  have hbound : (21/100 : ℝ) < (1 - 1/2)/2 := by norm_num
  filter_upwards [eventually_gt_atTop (1 : ℝ), h₁.eventually_const_lt hbound,
    h₃.eventually_const_lt hbound] with x hx h₁x h₃x
  have hdis : Disjoint (primeClass 4 1 ⌊x/2⌋₊ ⌊x⌋₊) (primeClass 4 3 ⌊x/2⌋₊ ⌊x⌋₊) := by
    refine disjoint_left.mpr fun p hp₁ hp₃ => ?_
    have he := (mem_filter.mp hp₁).2.1.symm.trans (mem_filter.mp hp₃).2.1
    norm_num at he
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  change 21/100 < ((primeClass 4 1 ⌊x/2⌋₊ ⌊x⌋₊).card : ℝ) * Real.log x / x at h₁x
  change 21/100 < ((primeClass 4 3 ⌊x/2⌋₊ ⌊x⌋₊).card : ℝ) * Real.log x / x at h₃x
  have h₁' := (lt_div_iff₀ hxpos).mp h₁x
  have h₃' := (lt_div_iff₀ hxpos).mp h₃x
  rw [coverSparePrimes, card_union_of_disjoint hdis, Nat.cast_add]
  have hle : 2*x/5 ≤ (((primeClass 4 1 ⌊x/2⌋₊ ⌊x⌋₊).card : ℝ) +
      (primeClass 4 3 ⌊x/2⌋₊ ⌊x⌋₊).card) * Real.log x := by
    rw [add_mul]
    linarith
  have h := (div_le_iff₀ hlog).mpr hle
  convert h using 1
  ring

end Goldbach.IsolatedLoggap
