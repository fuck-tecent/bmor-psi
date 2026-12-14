import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidueBound
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidueInt
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuBiwave

/- The residue transform combines the major arc expansion of Goldbach-Proofs,
   ChowlaTypicalLiouvilleCancellation.lean, with the two-frequency Mellin
   kernel of MoebiusShiftedPrimesSubexpShift.lean (Apache-2.0). -/

open Finset MeasureTheory ChowlaMajor
open scoped BigOperators Classical

noncomputable section
namespace CU.MA

theorem hermitian_major_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) {h M N Z : ℕ},
      1 ≤ h → 1 ≤ M → 1 ≤ N → ∀ (j : ℤ) {A0 L_maj R : ℝ},
      1 ≤ L_maj ^ A0 → 8 * (L_maj ^ A0) ^ 3 < (2 : ℝ) ^ j →
      R = (M : ℝ) * N / h → 1 ≤ R → ∀ (β : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊, ∀ j_arc ∈ (range q).filter (fun a => a.Coprime q),
       ∀ ω ∈ Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
       (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u *
         (Pwr P h (q*h) M N Z j q j_arc ω t β + Pwr P h (q*h) M N Z j q j_arc ω (t-u) β)) ≤ B) →
      ‖majSum P h M N Z j A0 L_maj β‖ ≤
        (∏ i : Fin k, P.V i) ^ (-2 : ℝ) * ((2 : ℝ) ^ j)⁻¹ * C * (L_maj ^ A0)^8 * B / R := by
  obtain ⟨C, hC, hdec⟩ := residueKernel_decay
  refine ⟨324*C, by positivity, ?_⟩
  intro k P h M N Z hh hM hN j A0 L_maj R hLA0 hY hReq hR β B hB hb
  have hV : 0 < ∏ i : Fin k, P.V i := Finset.prod_pos fun i _ => P.V_pos i
  have hYpos : 0 < (2 : ℝ)^j := by positivity
  have hD : 0 < (2:ℝ)^j * ((M:ℝ)*N) :=
    mul_pos hYpos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hN))
  have hbox : ∀ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
      ∀ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
      ∀ ω ∈ Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
        ‖∑ x ∈ residueBox (prodSet P) M N, sampleResidue (cTerm P h Z j β) x *
          sampleResidue (residueRaw h ((2:ℝ)^j) q j_arc ω) x‖ ≤
              C * (1/R) * (1 + |ω|)^4 * q * B := by
    intro q hq j_arc hj ω hω
    rw [residue_box_separate P hh hM hN j hReq hR β q j_arc ω (prodSet P)]
    exact residue_integral_bound hR hC ω (hdec hD hR ω)
      (fun t u =>
        ∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
          ∑ r ∈ Ioc M (2*M), ∑ s ∈ Ioc N (2*N),
            cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s)
      (fun t u => Pwr P h (q*h) M N Z j q j_arc ω t β +
                  Pwr P h (q*h) M N Z j q j_arc ω (t-u) β)
      (fun t u => biwave_bound P hh (mem_Icc.mp hq).1 j j_arc ω t u β)
      (residue_integrable P h (q*h) M N Z j q j_arc ω β hR)
      (hb q hq j_arc hj ω hω)
  have hsum := residue_arcs hC hR hB hV (residueBox (prodSet P) M N)
    (sampleResidue (cTerm P h Z j β)) hh hLA0 hYpos (qdl_local hLA0 hY) hbox
  simpa only [residueBox, sampleResidue, Finset.sum_product, cTerm, majSum] using hsum

end CU.MA
end
