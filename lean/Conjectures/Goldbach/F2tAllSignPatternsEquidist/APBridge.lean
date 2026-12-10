import Mathlib
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SignExpansion
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.Part25c2PointwiseAPChowla

namespace F2tSignPatterns

open scoped BigOperators Classical
open Finset Polynomial
open Char2Chowla.Part5 Char2Chowla.Part16 Char2Chowla.Part25c1 Char2Chowla.Part25c2

private noncomputable def oddPart (d : ℕ) (F : MonicDeg d) :
    Polynomial.degreeLT (ZMod 2) (d / 2 + 1) :=
  ⟨split1 F.1, Polynomial.mem_degreeLT.mpr (by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Char2Chowla.Part17d.coeff_split1_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega))⟩

private theorem abs_ap_sum_le_fibre {L : ℕ} (h : Fin L → Poly) (d : ℕ) (Q a : Poly) :
    |∑ c ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun c => Q ∣ monic d c - a),
      ∏ i : Fin L, (UniqueFactorizationMonoid.moebius (monic d c + h i) : ℝ)| ≤
      (2 : ℝ)^(d - Q.natDegree) * apFibreL1 h d Q a := by
  classical
  let P := (Finset.univ : Finset (MonicDeg d)).filter (fun F => Q ∣ F.1 - a)
  let weight := fun F : MonicDeg d => ((∏ i : Fin L, muZMod2 (F.1 + h i) : ℤ) : ℝ)
  have hchange :
      (∑ c ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun c => Q ∣ monic d c - a),
        ∏ i : Fin L, (UniqueFactorizationMonoid.moebius (monic d c + h i) : ℝ)) =
      ∑ F ∈ P, weight F := by
    unfold P
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Fintype.sum_equiv (coeffEquiv d)
    intro c
    simp only [coeffEquiv_apply, weight, Int.cast_prod, muZMod2]
  let part := fun y : Polynomial.degreeLT (ZMod 2) (d/2+1) =>
    ∑ F ∈ (Finset.univ : Finset (MonicDeg d)).filter
      (fun F => Q ∣ F.1 - a ∧ split1 F.1 = y.1), weight F
  have hsplit : (∑ F ∈ P, weight F) = ∑ y, part y := by
    rw [← Finset.sum_fiberwise P (oddPart d) weight]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext F
    simp [P, oddPart, Subtype.ext_iff]
  calc
    _ = |∑ y, part y| := by rw [hchange, hsplit]
    _ ≤ ∑ y, |part y| := Finset.abs_sum_le_sum_abs _ _
    _ = (2 : ℝ)^(d - Q.natDegree) * apFibreL1 h d Q a := by
      unfold apFibreL1
      rw [← mul_assoc, mul_one_div, div_self (by positivity : (2 : ℝ)^(d - Q.natDegree) ≠ 0),
        one_mul]

/-- Every nonempty subset of distinct shifts has a uniform unnormalized AP bound. -/
theorem signedAP_bound {k : ℕ} (h : Fin k → Poly) (hh : Function.Injective h)
    (S : Finset (Fin k)) (hS : S.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ Q : Poly, Q.Monic →
      6 * Q.natDegree ≤ d → ∀ a : Poly,
      |signedAP h S d Q a| ≤ (C * (2 : ℝ)^d / (d : ℝ)) *
        (((Q.natDegree : ℝ) + 1) / (2 : ℝ)^Q.natDegree) := by
  classical
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let hs : Fin (Fintype.card S) → Poly := fun j => h (e j).1
  have hi : Function.Injective hs := hh.comp (Subtype.val_injective.comp e.injective)
  have hk : 1 ≤ Fintype.card S := by simpa using Finset.card_pos.mpr hS
  obtain ⟨C, hC, hbound⟩ := thm_ap_char2_chowla_pointwise (Fintype.card S) hk hs hi
  refine ⟨C, hC, ?_⟩
  intro d hd Q hQ hQD a
  obtain ⟨hPm,hRm,_,hfac⟩ := sqPart_props Q hQ
  have hdeg := congrArg Polynomial.natDegree hfac
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 hPm.ne_zero) hRm.ne_zero,
    Polynomial.natDegree_pow] at hdeg
  have hfn := frobNormConductor_natDegree Q hQ
  have hP : 3 * (sqPart Q hQ).natDegree ≤ d / 2 := by omega
  have hfnle : (frobNormConductor Q hQ).natDegree ≤ Q.natDegree := by omega
  have hF : 3 * (frobNormConductor Q hQ).natDegree ≤ d / 2 := by omega
  have hB := hbound d hd Q hQ hF hP a
  have hweight (F : Poly) :
      (∏ i ∈ S, (UniqueFactorizationMonoid.moebius (F + h i) : ℝ)) =
      ∏ j, (UniqueFactorizationMonoid.moebius (F + hs j) : ℝ) := by
    rw [← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  have hsum : signedAP h S d Q a =
      ∑ c ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun c => Q ∣ monic d c - a),
        ∏ j, (UniqueFactorizationMonoid.moebius (monic d c + hs j) : ℝ) :=
    Finset.sum_congr rfl (fun c _ => hweight _)
  have hpow : (2 : ℝ)^(d - Q.natDegree) = 2^d / 2^Q.natDegree := by
    apply (eq_div_iff (by positivity)).2
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsum]
  calc
    _ ≤ (2 : ℝ)^(d - Q.natDegree) * apFibreL1 hs d Q a :=
      abs_ap_sum_le_fibre hs d Q a
    _ ≤ (2 : ℝ)^(d - Q.natDegree) * (C * (((frobNormConductor Q hQ).natDegree + 1 : ℝ) / d)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ (2 : ℝ)^(d - Q.natDegree) * (C * (((Q.natDegree : ℝ) + 1) / d)) := by
      gcongr
    _ = _ := by rw [hpow]; ring

end F2tSignPatterns
