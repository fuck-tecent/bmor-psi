import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Linear
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointMarkedSharp

namespace SignedDebit
open Finset MidpointRows MidpointWindow MidpointSeed MidpointDebit
open scoped Classical
noncomputable section

def active (N q : ℕ) [Fact q.Prime] :=
  (range (N+1)).filter fun r : ℕ =>
    r.Prime ∧ (N:ℝ)^x₀ ≤ (r:ℝ) ∧
    ((r:ℝ) < (N:ℝ)^k ∨
     (quadraticChar (ZMod q) (r : ZMod q) = -1 ∧ (r:ℝ) < (N:ℝ)^yStar))

theorem outer_active {N q r n : ℕ} [Fact q.Prime] (hr : r ∈ range (N+1))
    (ho : r ∈ outerMarks N q n) : r ∈ active N q := by
  obtain ⟨hp,h⟩ := mem_filter.mp ho
  exact mem_filter.mpr ⟨hr,Nat.prime_of_mem_primeFactors hp,h⟩

theorem debit_active (N q : ℕ) [Fact q.Prime] :
    (debit N q:ℝ) = ∑ r ∈ active N q, (weight N r:ℝ)*rowCost N q r := by
  rw [debit_eq_row_costs]
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr ho
  have h₁ : rowBase N q r = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
    ho (outer_active hr (mem_filter.mp hn).2.1)
  have h₂ : plainBase N q r = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
    ho (outer_active hr (mem_filter.mp hn).2.1)
  simp [rowCost,← triple_fibers_eq,h₁,h₂]

def inner (N r : ℕ) :=
  if modified N r then (markRange N r).erase r else ∅

def baseCut (N r : ℕ) := if modified N r then aCut N r else rowCut N r

def baseSet (N q r : ℕ) [Fact q.Prime] :=
  if modified N r then rowBase N q r else plainBase N q r

theorem modified_cuts {N r : ℕ} (hN : 2 ≤ N) (hm : modified N r) :
    (N:ℝ)^cutoff ≤ aCut N r ∧ aCut N r ≤ (N:ℝ)^x₀ := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨hl,hu⟩ := hm
  unfold x₀ at hl
  unfold c at hu
  unfold aCut cutoff c u x₀
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hx <;> linarith

theorem base_subset {N q r : ℕ} [Fact q.Prime] (hN : 2 ≤ N) :
    baseSet N q r ⊆ sifted N q r r (baseCut N r) := by
  intro n hn
  have hh : n ∈ pool N q ∧ r ∈ outerMarks N q n ∧
      rough (cofactorPrimes n r) (baseCut N r) := by
    by_cases hm : modified N r
    · simpa only [baseSet,baseCut,ite_eq_left hm,rowBase,mem_filter] using hn
    · simpa only [baseSet,baseCut,ite_eq_right hm,plainBase,mem_filter] using hn
  obtain ⟨hp,ho,hr⟩ := hh
  obtain ⟨hl,hpr,hw,_,ha⟩ := mem_filter.mp hp
  obtain ⟨hf,hx,_⟩ := mem_filter.mp ho
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hpr,hw,ha⟩,hf,hf,?_⟩
  intro p h
  by_cases he : p = r
  · subst p
    unfold baseCut
    split
    · exact (modified_cuts hN ‹_›).2.trans hx
    · exact min_le_left _ _
  · exact hr p (mem_erase.mpr ⟨he,h⟩)

def creditSet (N q r t : ℕ) [Fact q.Prime] :=
  (rowBase N q r).filter fun n => t ∈ auxiliary N n r

theorem credit_subset {N q r t : ℕ} [Fact q.Prime] (hr : r ∈ active N q)
    (ht : t ∈ (markRange N r).erase r) :
    (sifted N q r t (aCut N r)).filter Squarefree ⊆ creditSet N q r t := by
  intro n hn
  obtain ⟨hs,hsq⟩ := mem_filter.mp hn
  obtain ⟨hS,hfr,hft,hh⟩ := mem_filter.mp hs
  obtain ⟨hl,hp,hw,ha⟩ := mem_filter.mp hS
  obtain ⟨hne,hm⟩ := mem_erase.mp ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hp,hw,hsq,ha⟩,
    mem_filter.mpr ⟨hfr,(mem_filter.mp hr).2.2⟩,
    fun p h => hh p (mem_of_mem_erase h)⟩,
    mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hft⟩,(mem_filter.mp hm).2.2⟩⟩

theorem credit_sum (N q r : ℕ) [Fact q.Prime] :
    (∑ n ∈ rowBase N q r, ((auxiliary N n r).card:ℝ)) =
      ∑ t ∈ (markRange N r).erase r, ((creditSet N q r t).card:ℝ) := by
  have hsub (n : ℕ) (hn : n ∈ rowBase N q r) :
      ((markRange N r).erase r).filter (fun t => t ∈ auxiliary N n r) =
      auxiliary N n r := by
    rw [filter_mem_eq_inter]
    apply inter_eq_right.mpr
    intro t ht
    obtain ⟨hf,hcut⟩ := mem_filter.mp ht
    obtain ⟨hne,hp⟩ := mem_erase.mp hf
    have hn' := mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1
    exact mem_erase.mpr ⟨hne,mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors hp).trans_lt hn'),
        Nat.prime_of_mem_primeFactors hp,hcut⟩⟩
  calc
    _ = ∑ n ∈ rowBase N q r, ∑ t ∈ (markRange N r).erase r,
        if t ∈ auxiliary N n r then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter,hsub n hn]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      simp [creditSet]

def cubic (N q r : ℕ) [Fact q.Prime] : ℝ :=
  if modified N r then ∑ n ∈ rowBase N q r, ((auxiliary N n r).card.choose 3:ℝ) else 0

theorem row_split (N q r : ℕ) [Fact q.Prime] : rowCost N q r =
    2*((baseSet N q r).card:ℝ) - (∑ t ∈ inner N r, ((creditSet N q r t).card:ℝ)) +
      cubic N q r := by
  by_cases hm : modified N r <;>
    simp [rowCost, baseSet, inner, cubic, hm, ← triple_fibers_eq, credit_sum]

def costError (B : ℝ) (N q r t : ℕ) [Fact q.Prime] := err B N q r t + loss N q r t

theorem costError_nn (B : ℝ) (N q r t : ℕ) [Fact q.Prime] : 0 ≤ costError B N q r t :=
  by exact add_nonneg (tagged_nonneg fun _ => abs_nonneg _) (tagged_nonneg fun _ => zero_le_one)

theorem base_bound {N q r : ℕ} [Fact q.Prime] {B : ℝ} {w : ℕ → ℝ}
    (hN : 2 ≤ N) (hw : Majorant N (seedLevel B N) r r (baseCut N r) w) :
    ((baseSet N q r).card:ℝ) ≤ mainTerm N q (seedLevel B N) w + costError B N q r r := by
  have hc : ((baseSet N q r).card:ℝ) ≤ (sifted N q r r (baseCut N r)).card := by
    exact_mod_cast card_le_card (base_subset hN)
  exact (hc.trans (upper_sift hN hw)).trans
    (add_le_add le_rfl (le_add_of_nonneg_right (tagged_nonneg fun _ => zero_le_one)))

theorem credit_bound {N q r t : ℕ} [Fact q.Prime] {B : ℝ} {w : ℕ → ℝ}
    (hN : 2 ≤ N) (hr : r ∈ active N q) (ht : t ∈ inner N r)
    (hw : Minorant N (seedLevel B N) r t (aCut N r) w) :
    mainTerm N q (seedLevel B N) w - costError B N q r t ≤ ((creditSet N q r t).card:ℝ) := by
  unfold inner at ht
  split at ht
  · have hb := tagged_loss (q := q) (r := r) (t := t) (modified_cuts hN ‹_›).1
    have hc : (((sifted N q r t (aCut N r)).filter Squarefree).card:ℝ) ≤
        (creditSet N q r t).card := by exact_mod_cast card_le_card (credit_subset hr ht)
    unfold costError
    linarith only [hb,hc,lower_sift (q := q) hN hw]
  · simp at ht

end
end SignedDebit
