import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreRows

namespace LiouvilleRowAssembly

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2C
open Char2Chowla.Part30a
open LiouvilleMaskedPeriod LiouvilleTDualGauge LiouvilleFibreQuotient LiouvilleDilatedGauge LiouvilleFibreRows
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem group_good {L : ℕ} (h : Fin L → K[X]) (hinj : Function.Injective h) (F R : K[X])
    (x : K[X] × K[X]) :
    (∏ i, ∏ P ∈ good (F+split1K (h i)) R, chiMultiPK (F+split1K (h i)) {split0K (h i)} P x) =
      ∏ v ∈ fibreShiftsK h, ∏ P ∈ good (F+v) R, chiMultiPK (F+v) (uShiftsAtK h v) P x := by
  have hmaps : ∀ i ∈ (univ : Finset (Fin L)), split1K (h i) ∈ fibreShiftsK h :=
    fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [← prod_fiberwise_of_maps_to hmaps]
  apply prod_congr rfl
  intro v hv
  let t := univ.filter (fun i => split1K (h i) = v)
  have hstep : (∏ i ∈ t, ∏ P ∈ good (F+split1K (h i)) R, chiMultiPK (F+split1K (h i)) {split0K (h i)} P x) =
      ∏ i ∈ t, ∏ P ∈ good (F+v) R, chiMultiPK (F+v) {split0K (h i)} P x := by
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [hstep,prod_comm]
  apply prod_congr rfl
  intro P hP
  have hn : (uShiftsAtK h v).Nonempty := by
    obtain ⟨i,_,hi⟩ := mem_image.mp hv
    exact ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  rw [← prod_chiMultiPK_singleton (F+v) hn P x, uShiftsAtK, prod_image]
  intro i hi j hj e
  dsimp only at e
  apply hinj
  rw [frobenius_split_exists_K (h i), frobenius_split_exists_K (h j), e, (mem_filter.mp hi).2, (mem_filter.mp hj).2]

omit [Fintype K] [CharP K 2] in
theorem good_congr_mod {M R S : K[X]} (hRS : ∀ P : K[X], Irreducible P → (P ∣ R ↔ P ∣ S)) :
    good M R = good M S := by
  ext P
  simp only [good, mem_filter]
  exact and_congr_right (fun h => not_congr (hRS _ (irreducible_of_mem_irredSuppK h)))

set_option maxHeartbeats 1600000 in
/-- The entire product has one periodic error and one quadratic phase. The prime support
and the principal local characters depend only on the original shifted fibres. -/
theorem assemble {L : ℕ} (h d : Fin L → K[X]) (hinj : Function.Injective h)
    (F D R R' : K[X]) (hd : ∀ i, (d i).Monic) (hdD : ∀ i, d i ∣ D) (hDR : D ∣ R)
    (hstep : D*R ∣ R') (hRS : ∀ P : K[X], Irreducible P → (P ∣ R ↔ P ∣ R'))
    (hmon : ∀ i, (F+split1K (h i)).Monic) (hdiv : ∀ i, d i ∣ F+split1K (h i))
    (hfull : ∀ i, sqfullPartK (F+split1K (h i)) ∣ R)
    (ε : Fin L → ℤ) (hε : ∀ i, |ε i| = 1) (B : Finset (K[X] × K[X]))
    (hsign : ∀ x ∈ B, ∀ i,
      let W := (frobNormMapK x + split0K (h i)) /ₘ d i
      let M := (F+split1K (h i)) /ₘ d i
      d i ∣ frobNormMapK x + split0K (h i) → ∀ Z, IsCoprime W M → M^2 ∣ W*Z-1 →
      muK (W^2+X*M^2) = ε i * signZ2 (trK (Char2Chowla.Part27a2A.phiDFK M W Z))) :
    ∃ (fR : (K[X] × K[X]) → ℤ) (Φ : (K[X] × K[X]) → ZMod 2),
      (∀ x, |fR x| ≤ 1) ∧ periodic R' fR ∧ ANFDegreeLeK 2 Φ ∧ ∀ x ∈ B,
        LiouvilleFrobeniusMatrix.masked h d ((frobNormMapK x)^2+X*F^2) =
          fR x * (∏ v ∈ fibreShiftsK h, ∏ P ∈ good (F+v) R', chiMultiPK (F+v) (uShiftsAtK h v) P x) * signZ2 (Φ x) := by
  let u (i : Fin L) := split0K (h i)
  let V (i : Fin L) := F+split1K (h i)
  let M (i : Fin L) := V i /ₘ d i
  have hfac (i) : d i * M i = V i := by
    obtain ⟨g,hg⟩ := hdiv i
    change d i * ((F+split1K (h i)) /ₘ d i) = F+split1K (h i)
    rw [hg,mul_divByMonic_cancel_left _ (hd i)]
  have hm (i) : (M i).Monic := (Polynomial.Monic.of_mul_monic_left (hd i)) ((hfac i).symm ▸ hmon i)
  have hHR (i) : sqfullPartK (M i) ∣ R :=
    (sqfullPart_dvd_of_dvd (hmon i).ne_zero ⟨d i, (hfac i).symm.trans (mul_comm _ _)⟩).trans (hfull i)
  let b (i : Fin L) := quotientMask (d i) (u i) (badFactors (M i) R)
  let g (i : Fin L) (x : K[X] × K[X]) := ∏ P ∈ good (V i) R', dilQuadSign P (V i) (d i) (u i) x
  let fR (x : K[X] × K[X]) := ∏ i, ε i * b i x
  let fG (x : K[X] × K[X]) := ∏ i, g i x
  have hb (i x) : |b i x| ≤ 1 := quotientMask_abs_le_one (abs_badFactors _ _) x
  have hg (x) : |fG x| = 1 := by simp [fG,g,Finset.abs_prod,abs_dilQuadSign]
  refine ⟨fR, fun x => signBit (fG x), ?_, ?_, quadraticPhase_of_threeShift fG hg ?_, ?_⟩
  · intro x
    simpa [fR, Finset.abs_prod, abs_mul, hε] using (prod_le_one₀ (s := univ) (fun i _ => abs_nonneg (b i x)) (fun i _ => hb i x))
  · obtain ⟨t, ht⟩ := hstep
    intro x a a'
    apply prod_congr rfl
    intro i _
    have hp := quotientMask_periodic (hd i) (hdD i) (u i) (badFactors_periodic (hHR i))
    change ε i * b i (x.1+R' * a, x.2+R' * a') = ε i * b i x
    have hco (z : K[X]) : R'*z = (D*R)*(t*z) := by rw [ht]; ring
    rw [hco a, hco a']
    change periodic (D*R) (b i) at hp
    exact congrArg (fun z : ℤ => ε i*z) (hp x (t*a) (t*a'))
  · intro a b c x
    change deltaList [a,b,c] (fun y => ∏ i, g i y) x = 1
    rw [deltaList_finset_prod]
    have he i : deltaList [a,b,c] (g i) x = 1 := by
      unfold g
      rw [deltaList_finset_prod]
      simp only [deltaList_three_dilQuadSign_eq_one, prod_const_one]
    simp [he]
  · intro x hx
    rw [masked_eq_prod_row h d hd x F, ite_eq_left hdiv, signZ2_signBit (hg x), ← group_good h hinj F R' x]
    have hval i : maskedMu (M i) (d i) (u i) x = (ε i * b i x) *
        (∏ P ∈ good (V i) R', chiMultiPK (V i) {u i} P x) * g i x := by
      have hh := maskedMu_eq_factors (hm i) (hd i) ((hdD i).trans hDR) x (ε i) (hsign x hx i)
      rw [hfac i, good_congr_mod hRS] at hh
      exact hh
    change (∏ i, maskedMu (M i) (d i) (u i) x) = _ 
    simp_rw [hval]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

end LiouvilleRowAssembly
