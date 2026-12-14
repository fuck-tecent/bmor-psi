import Conjectures.Goldbach.KoukoulopoulosMaynard2020DuffinSchaefferConjecture.Main

open MeasureTheory Filter

private theorem large_denominator (ψ : ℕ → ℝ) (α : ℝ)
    (hinf : (DuffinSchaeffer.solutions ψ α).Infinite) (Q : ℕ) :
    ∃ q : ℕ, Q ≤ q ∧ 1 ≤ q ∧ ∃ a : ℤ, Int.gcd a q = 1 ∧
      |α - (a : ℝ) / q| ≤ ψ q / q := by
  classical
  by_contra! h
  let fiber (q : ℕ) : Set (ℤ × ℕ) :=
    Set.Icc ⌊(q:ℝ)*α - ψ q⌋ ⌈(q:ℝ)*α + ψ q⌉ ×ˢ {q}
  have hfin : (⋃ q ∈ Set.Iio Q, fiber q).Finite :=
    (Set.finite_Iio Q).biUnion (fun q _ => (Set.finite_Icc _ _).prod (Set.finite_singleton q))
  apply hinf
  apply hfin.subset
  rintro ⟨a,q⟩ ha
  obtain ⟨hq,hg,herr⟩ := ha
  have hqQ : q < Q := by
    by_contra! hqQ
    exact (not_lt_of_ge herr.le) (h q hqQ hq a hg)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have herr' : |(q:ℝ)*α - a| ≤ ψ q := by
    calc
      _ = (q:ℝ)*|α-(a:ℝ)/q| := by
        have he : (q:ℝ)*α-a = (q:ℝ)*(α-(a:ℝ)/q) := by field_simp
        rw [he, abs_mul, abs_of_pos hqr]
      _ ≤ (q:ℝ)*(ψ q / q) := mul_le_mul_of_nonneg_left herr.le hqr.le
      _ = _ := by field_simp
  obtain ⟨hl,hu⟩ := abs_le.mp herr'
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqQ,?_⟩⟩
  refine ⟨⟨?_,?_⟩,rfl⟩
  · exact Int.cast_le.mp ((Int.floor_le _).trans (by linarith))
  · exact Int.cast_le.mp ((show (a:ℝ) ≤ (q:ℝ)*α+ψ q by linarith).trans (Int.le_ceil _))



theorem Conjectures.Goldbach.KoukoulopoulosMaynard2020DuffinSchaefferConjecture : (letI := Classical.propDecidable;
∀ ψ : ℕ → ℝ, (∀ q : ℕ, 0 ≤ ψ q) →
  ¬Summable (fun q : ℕ => (Nat.totient (q + 1) : ℝ) * ψ (q + 1) / ((q + 1 : ℕ) : ℝ)) →
  MeasureTheory.volume {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
    ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ,
      Int.gcd a q = 1 ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)} = 1) := by
  classical
  intro ψ hψ hdiv
  have hd : DuffinSchaeffer.DSSeriesDiverges ψ := by
    intro hs
    apply hdiv
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  have ha := ((DuffinSchaeffer.duffin_schaeffer ψ hψ).1).2 hd
  have heq : {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ,
        Int.gcd a q = 1 ∧ |α - (a:ℝ)/(q:ℝ)| ≤ ψ q / (q:ℝ)} =ᵐ[volume] Set.Icc 0 1 := by
    filter_upwards [ha] with α hα
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,large_denominator ψ α hα⟩⟩
  rw [measure_congr heq, Real.volume_Icc]
  norm_num
