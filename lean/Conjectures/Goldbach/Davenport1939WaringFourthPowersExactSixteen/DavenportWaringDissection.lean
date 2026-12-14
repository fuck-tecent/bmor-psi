import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportShiftedAssembly
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorWaring.WaringAsymptotic

open MeasureTheory Set
namespace DavenportWaringDissection
open DavenportWideArcs DavenportShiftedAssembly
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def recipSpan (P : ℕ) : ℝ := (span P)⁻¹

theorem span_pos {P : ℕ} (hP : 2 ≤ P) : 0 < span P := by
  unfold span
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

theorem cut_pos {P : ℕ} (hP : 2 ≤ P) : 1 ≤ cut P := by
  unfold cut
  apply Nat.le_floor
  exact Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)

theorem one_div_recipSpan (P : ℕ) : 1 / recipSpan P = span P := by simp [recipSpan]

theorem dissection_parameters {P : ℕ} (hP : 2 ≤ P) :
    (1:ℝ) ≤ cut P ∧ 2*(cut P:ℝ) ≤ recipSpan P := by
  have hs := span_pos hP
  refine ⟨by exact_mod_cast cut_pos hP,?_⟩
  rw [recipSpan, ← one_div,le_div_iff₀ hs]
  nlinarith [quartic_span_cut_small hP]

theorem arc_eq (P q a : ℕ) (hP : 2 ≤ P) (hq : 0 < q) :
    majorArc q (a:ℤ) (recipSpan P) = arc (span P) q a := by
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hP' : span P ≠ 0 := (span_pos hP).ne'
  have hrad : 1/((q:ℝ)*recipSpan P)=span P/q := by
    unfold recipSpan
    field_simp
  simp only [majorArc,arc,Int.cast_natCast,hrad]

theorem complete_band {P : ℕ} (hP : 2 ≤ P) :
    band (cut P) (span P) =
      majorArcs (cut P:ℝ) (recipSpan P) ∪ arc (span P) 1 1 := by
  ext θ
  simp only [band,majorArcs,majorArcDenoms,Nat.floor_natCast,Set.mem_union,
    Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨q,hq,a,ha,hθ⟩
    have hp := (Finset.mem_Icc.mp hq).1
    have ⟨hA,hCo⟩ := Finset.mem_filter.mp ha
    have hle : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    rcases lt_or_eq_of_le hle with ht|he
    · left
      exact ⟨q,hq,a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hCo⟩,
        (arc_eq P q a hP (by omega)).symm ▸ hθ⟩
    · right
      subst a
      have q1 : q = 1 := by simpa [Nat.Coprime] using hCo
      simpa [q1] using hθ
  · rintro (⟨q,hq,a,ha,hθ⟩|hθ)
    · have hp := (Finset.mem_Icc.mp hq).1
      have ⟨hA,hCo⟩ := Finset.mem_filter.mp ha
      have ht := Finset.mem_range.mp hA
      exact ⟨q,hq,a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hCo⟩,
        arc_eq P q a hP (by omega) ▸ hθ⟩
    · exact ⟨1,Finset.mem_Icc.mpr ⟨by omega,cut_pos hP⟩,1,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.coprime_one_left _⟩,hθ⟩

theorem zero_arc_subset {P : ℕ} (hP : 2 ≤ P) :
    Icc (-(span P)) (span P) ⊆ majorArcs (cut P:ℝ) (recipSpan P) := by
  intro θ hθ
  simp only [majorArcs,Set.mem_iUnion,exists_prop,majorArcDenoms,Nat.floor_natCast]
  exact ⟨1, Finset.mem_Icc.mpr ⟨by omega,cut_pos hP⟩, 0,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.coprime_one_right _⟩,
    (arc_eq P 1 0 hP (by omega)).symm ▸ (by simpa [arc] using hθ)⟩

theorem trueMinor_eq_open {P : ℕ} (hP : 2 ≤ P) :
    trueMinor P =
      Ioo (span P) (1-span P) \ majorArcs (cut P:ℝ) (recipSpan P) := by
  have hp := span_pos hP
  unfold trueMinor
  rw [complete_band hP]
  ext θ
  have A : arc (span P) 1 1 = Icc (1-span P) (1+span P) := by simp [arc]
  rw [A]
  constructor
  · rintro ⟨hU,hNot⟩
    have hθ0 : 0 < θ := hU.1
    have hθ1 : θ ≤ 1 := hU.2
    have hn₀ : θ ∉ majorArcs (cut P:ℝ) (recipSpan P) := fun h => hNot (.inl h)
    have L : span P < θ := lt_of_not_ge (fun h => hn₀ (zero_arc_subset hP ⟨by linarith,h⟩))
    have U : θ < 1-span P := lt_of_not_ge (fun h => hNot (.inr ⟨h,by linarith⟩))
    exact ⟨⟨L,U⟩,hn₀⟩
  · rintro ⟨⟨hL,hU⟩,hnot⟩
    exact ⟨⟨by linarith,by linarith⟩,fun h => h.elim hnot (fun h => (not_le_of_gt hU) h.1)⟩

theorem standardMinor_eq {P : ℕ} (hP : 2 ≤ P) :
    minorArcs (cut P:ℝ) (recipSpan P) \ {1-span P} = trueMinor P := by
  rw [trueMinor_eq_open hP,minorArcs,one_div_recipSpan]
  ext θ
  have hp := span_pos hP
  constructor
  · rintro ⟨⟨hB,hN⟩,hE⟩
    have hL : span P < θ := lt_of_not_ge (fun h => hN (zero_arc_subset hP ⟨hB.1,h⟩))
    exact ⟨⟨hL, lt_of_le_of_ne hB.2 hE⟩, hN⟩
  · rintro ⟨⟨hL,hU⟩,hN⟩
    exact ⟨⟨⟨by linarith,hU.le⟩,hN⟩,hU.ne⟩

theorem minor_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℕ} (hP : 2 ≤ P) (f : ℝ → E) :
    (∫ θ in minorArcs (cut P:ℝ) (recipSpan P), f θ) = ∫ θ in trueMinor P, f θ := by
  rw [← standardMinor_eq hP]
  congr 1
  apply Measure.restrict_congr_set
  change ∀ᵐ a ∂(volume : Measure ℝ), a ∈ minorArcs (cut P:ℝ) (recipSpan P) ↔
     a ∈ minorArcs (cut P:ℝ) (recipSpan P) \ {1-span P}
  rw [ae_iff]
  have hh : {a | ¬(a ∈ minorArcs (cut P:ℝ) (recipSpan P) ↔
       a ∈ minorArcs (cut P:ℝ) (recipSpan P) \ {1-span P})} ⊆ ({1-span P}:Set ℝ) := by
    intro a ha
    by_contra he
    exact ha ⟨fun hm => ⟨hm, he⟩,fun hm => hm.1⟩
  exact measure_mono_null hh (measure_singleton _)

end
end DavenportWaringDissection
