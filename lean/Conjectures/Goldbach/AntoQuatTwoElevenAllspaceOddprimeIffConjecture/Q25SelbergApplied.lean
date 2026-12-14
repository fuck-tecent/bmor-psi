import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25SelbergDiscrete
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Progression
import Conjectures.Goldbach.AntoQuatTwoElevenAllspaceOddprimeIffConjecture.Q25Window
import New.Main

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,5,10).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

namespace Q25
open Finset
open scoped Classical
noncomputable section

theorem shortProgressionMoment :
    ∃ C : ℝ, 0 < C ∧ ∀ (r q : ℕ) [NeZero q] [NeZero (r*q)] (H X j : ℕ)
      (I : Finset ℕ) (b : ℕ → ℤ), 0 < r → 1000 ≤ X → r*q ≤ X → 1 ≤ r*H →
      r*H ≤ X / 100 → Set.InjOn b I →
      (∀ i ∈ I, IsUnit ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, b i - (r:ℤ)*(H+1) ∈
        Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (b i - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * X * (Real.log (4 * X + 2 : ℝ)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := selberg_imprimitive_discrete_L2 (New.zeros_on_line New.grh)
  refine ⟨C,hC,?_⟩
  intro r q _ _ H X j I b hr hX hq h1 hH hi ha hc
  have hb (i) (h : i ∈ I) : 0 ≤ b i - (r:ℤ)*(H+1) :=
    (Int.natCast_nonneg _).trans (Finset.mem_Icc.mp (hc i h)).1
  exact progressionEnergy I hr j b ArithmeticFunction.vonMangoldt hb hi ha hH hc _
    (fun χ => hS (r*q) χ X (r*H) hX hq h1 hH)

theorem shortProgressionMoment_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (D r q : ℕ) [NeZero q] [NeZero (r*q)] (c : ℤ)
      (N H j : ℕ) (I : Finset ℕ), 0 < D → 0 < r → 0 < H → 1000 ≤ D*N →
      100*c.natAbs ≤ D*N → 100*(r*(H+1)) ≤ D*N → r*q ≤ D*N →
      (∀ i ∈ I, IsUnit ((c + (D:ℤ)*(i:ℤ) - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, 3*(N:ℤ) ≤ 4*(i:ℤ) ∧ (i:ℤ) ≤ 5*(N:ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (c + (D:ℤ)*(i:ℤ) - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * (selbergScale D N : ℝ) *
          (Real.log (4 * (selbergScale D N : ℝ) + 2)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := shortProgressionMoment
  refine ⟨C,hC,?_⟩
  intro D r q _ _ c N H j I hD hr hH hX hc hh hq ha hu
  have hL := scale_left D N
  have hHr : 1 ≤ r * H := Nat.mul_pos hr hH
  have hbig : r * H ≤ selbergScale D N / 100 := by rw [Nat.mul_add, Nat.mul_one] at hh; omega
  exact hS r q H (selbergScale D N) j I (fun i => c+(D:ℤ)*(i:ℤ))
    hr (hX.trans hL) (hq.trans hL) hHr hbig ((base_inj hD c).comp (Nat.cast_injective (R := ℤ))).injOn ha
    (fun i hi => shift_range hX hc hh (hu i hi).1 (hu i hi).2)

end
end Q25
