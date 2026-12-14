import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTriples

/- TriRaw -/
section

/-! Reorder `raw` into the outer triple sum `lower`. -/
open Finset
namespace Tri
noncomputable section

private lemma sset_eq_filter_primes (x D : ℕ) :
    sset x D = (primes D (2*D)).filter (fun s => s.Coprime (2*x)) := by
  ext s
  simp [sset, primes, and_assoc]

theorem raw_eq_lower (x D Q A B E F : ℕ) (wt : ℕ → ℝ) (g : ℕ → ℂ) :
    raw x D Q A B E F wt g = lower x D Q A B E F wt g := by
  unfold raw lower triples
  rw [Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sset_eq_filter_primes, Finset.sum_filter]
  have hite :
      (if D < b ∧ b < c ∧ height x e ≤ 27/1000 ∧ modQ (b, c, e) ∈ qset x Q then
        ∑ s ∈ primes D (2*D),
          if s.Coprime (2*x) then
            if s < b then (wt e : ℂ) * g (modQ (b, c, e) * s) else 0
          else 0
      else 0) =
      ∑ s ∈ primes D (2*D),
        if D < b ∧ b < c ∧ height x e ≤ 27/1000 ∧ modQ (b, c, e) ∈ qset x Q then
          if s.Coprime (2*x) then
            if s < b then (wt e : ℂ) * g (modQ (b, c, e) * s) else 0
          else 0
        else 0 := by
    split_ifs <;> simp
  rw [hite]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hDs : D ≤ s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
  have hmul : s * b * c * e = b * c * e * s := by ring
  have hcop : (s * b * c * e).Coprime (2 * x) ↔ s.Coprime (2 * x) ∧ (b * c * e).Coprime (2 * x) := by
    have : s * b * c * e = s * (b * c * e) := by ring
    rw [this, Nat.coprime_mul_iff_left]
  simp only [modQ, qset, Finset.mem_filter, Finset.mem_Ico]
  split_ifs with h1 h2 hcs hsb h2 hcs hsb
  · rw [hmul]
  · exact (hsb h1.1).elim
  · exact (hcs (hcop.mp h1.2.2.2.2.2).1).elim
  · exact (h2 ⟨lt_of_le_of_lt hDs h1.1, h1.2.1, h1.2.2.1, ⟨h1.2.2.2.1, h1.2.2.2.2.1⟩,
      (hcop.mp h1.2.2.2.2.2).2⟩).elim
  · exact (h1 ⟨hsb, h2.2.1, h2.2.2.1, h2.2.2.2.1.1, h2.2.2.2.1.2, hcop.mpr ⟨hcs, h2.2.2.2.2⟩⟩).elim
  · rfl
  · rfl
  · rfl

end
end Tri

end
