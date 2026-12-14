import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpanData
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.VectorGram
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramMoments

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 8192 in
theorem pair_spans_nodup : (spanPairs.map Prod.fst).Nodup := by decide

theorem pair_spans_valid : (spanPairs.all (fun z ↦ z.2 == Fit.storedWeight z.1.natAbs && z.1.natAbs ≤ 128)) = true := by decide

set_option maxRecDepth 8192 in
theorem span_contains (i j : Fit.JumpIndex) : Fit.knotSpan i j ∈ activeSpan := by
  rcases i with ⟨i,b⟩
  fin_cases i <;> cases b
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨0,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨0,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨1,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨1,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨2,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨2,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨3,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨3,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨4,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨4,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨5,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨5,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨6,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨6,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨7,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨7,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨8,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨8,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨9,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨9,true⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨10,false⟩:Fit.JumpIndex) j ∈ activeSpan) j
  · exact (by decide : ∀ j : Fit.JumpIndex, Fit.knotSpan (⟨10,true⟩:Fit.JumpIndex) j ∈ activeSpan) j

theorem knotWeight_neg (d : ℤ) : Fit.knotWeight (-d) = Fit.knotWeight d := by
  unfold Fit.knotWeight Fit.knotSpan
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Fit.signedPlace j-Fit.signedPlace i=d
  · simp [h,show Fit.signedPlace i-Fit.signedPlace j= -d by omega,mul_comm]
  · simp [h,show Fit.signedPlace i-Fit.signedPlace j ≠ -d by omega]

theorem span_pair_weight {z : ℤ × ℤ} (hz : z ∈ spanPairs) : z.2 = Fit.knotWeight z.1 := by
  have hv := List.all_eq_true.mp pair_spans_valid _ hz
  have hh := Bool.and_eq_true_iff.mp hv
  have hW := beq_iff_eq.mp hh.1
  have hN : z.1.natAbs ≤ 128 := of_decide_eq_true hh.2
  rw [hW,Fit.storedWeight_bound hN]
  rcases le_total 0 z.1 with h | h
  · rw [Int.natCast_natAbs,abs_of_nonneg h]
  · rw [Int.natCast_natAbs,abs_of_nonpos h,knotWeight_neg]

theorem sum_over_spans (f : ℤ → ℤ) (L : List (ℤ × ℤ)) (hN : (L.map Prod.fst).Nodup)
    (hW : ∀ z ∈ L, z.2 = Fit.knotWeight z.1) :
    (L.map (fun z ↦ z.2*f z.1)).sum = ∑ k ∈ (L.map Prod.fst).toFinset, Fit.knotWeight k*f k := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hN
    have hin : a.1 ∉ (l.map Prod.fst).toFinset := by simpa using ha
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert hin,hW a (by simp)]
    rw [ih hl (fun z hz ↦ hW z (List.mem_cons_of_mem _ hz))]

theorem spanSum_pairs (f : ℤ → ℤ) : spanSum f =
    ∑ i : Fit.JumpIndex, ∑ j : Fit.JumpIndex, (Fit.jumpNum i*Fit.jumpNum j)*f (Fit.knotSpan i j) := by
  rw [spanSum,sum_over_spans f spanPairs pair_spans_nodup (fun _ h ↦ span_pair_weight h)]
  symm
  exact group_pairs Finset.univ activeSpan Fit.knotSpan (fun i j ↦ Fit.jumpNum i*Fit.jumpNum j) f
    (fun i _ j _ ↦ span_contains i j)

end KernelCert
end AquilaSpline
