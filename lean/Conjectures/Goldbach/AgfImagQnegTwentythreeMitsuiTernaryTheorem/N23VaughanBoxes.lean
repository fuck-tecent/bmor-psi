import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMVaughan
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBoxes

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold.NP

variable {K : Type} [Field K] [NumberField K]

def quotientBox (c : ℤ) (X : ℕ) (I : Ideal (𝓞 K)) : Finset (𝓞 K) :=
  (box K c X).filter (fun x => I ∣ spanI x)

theorem mem_quotientBox {c : ℤ} {X : ℕ} {I : Ideal (𝓞 K)} {y : 𝓞 K} :
    y ∈ quotientBox c X I ↔ y ∈ box K c X ∧ I ∣ spanI y := Finset.mem_filter

theorem mem_quotientBox_iff {c : ℤ} {X : ℕ} {I : Ideal (𝓞 K)} {y : 𝓞 K} :
    y ∈ quotientBox c X I ↔ y ∈ box K c X ∧ y ∈ I := by
  rw [mem_quotientBox, Ideal.dvd_iff_le, spanI, Ideal.span_singleton_le_iff_mem]

def vaughanTypeIa (U : ℕ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ I ∈ idealBall K U, (idealMu I : ℂ) *
    ∑ y ∈ quotientBox c X I, (Real.log (Ideal.absNorm (idealDiv (spanI y) I) : ℝ) : ℂ) *
      (bump c X y : ℂ) * wave t y

def vaughanTypeIb (U : ℕ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ I ∈ idealBall K (U * U), (vaughanCoeffB U U I : ℂ) *
    ∑ y ∈ quotientBox c X I, (bump c X y : ℂ) * wave t y

def vaughanTypeII (U M : ℕ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ I ∈ (idealBall K M).filter (fun I => U < Ideal.absNorm I), (vm I : ℂ) *
    ∑ y ∈ (quotientBox c X I).filter (fun y => U < Ideal.absNorm (idealDiv (spanI y) I)),
      (vaughanCoeffA U (idealDiv (spanI y) I) : ℂ) * (bump c X y : ℂ) * wave t y

private theorem box_divisor_swap (c : ℤ) (X : ℕ) (t : Fr K)
    (T : Finset (Ideal (𝓞 K)))
    (P : Ideal (𝓞 K) → Prop) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ) :
    expSum (fun x => ∑ I ∈ T.filter (fun I => I ∣ spanI x ∧ P (idealDiv (spanI x) I)),
      F I (idealDiv (spanI x) I)) c X t =
    ∑ I ∈ T, ∑ y ∈ (quotientBox c X I).filter (fun y => P (idealDiv (spanI y) I)),
      (F I (idealDiv (spanI y) I) : ℂ) * (bump c X y : ℂ) * wave t y := by
  unfold expSum
  conv_lhs =>
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
    simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← Finset.sum_filter]
  simp only [quotientBox, Finset.filter_filter]

private theorem box_small_swap {c : ℤ} {X : ℕ} (t : Fr K)
    (hn : ∀ x ∈ box K c X, spanI x ≠ 0)
    (L : ℕ) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ) :
    expSum (fun x => ∑ I ∈ (idealDivisors (spanI x)).filter (fun I => Ideal.absNorm I ≤ L),
      F I (idealDiv (spanI x) I)) c X t =
    ∑ I ∈ idealBall K L, ∑ y ∈ quotientBox c X I,
      (F I (idealDiv (spanI y) I) : ℂ) * (bump c X y : ℂ) * wave t y := by
  have h := box_divisor_swap c X t (idealBall K L)
    (fun _ => True) F
  simp only [and_true, Finset.filter_true] at h
  rw [← h]
  unfold expSum
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : (idealDivisors (spanI x)).filter (fun I => Ideal.absNorm I ≤ L) =
      (idealBall K L).filter (fun I => I ∣ spanI x) := by
    ext I
    simp only [Finset.mem_filter, mem_idealBall, mem_idealDivisors (hn x hx)]
    exact ⟨fun h => ⟨⟨ne_zero_of_dvd_ne_zero (hn x hx) h.1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  dsimp only
  rw [he]

private theorem box_large_swap {U M : ℕ} {c : ℤ} {X : ℕ} (t : Fr K)
    (hU : 1 ≤ U) (hX : ∀ x ∈ box K c X, U < nrm x ∧ nrm x ≤ M * U) :
    expSum (fun x => ∑ I ∈ (idealDivisors (spanI x)).filter (fun I =>
      U < Ideal.absNorm I ∧ U < Ideal.absNorm (idealDiv (spanI x) I)),
      (vaughanCoeffA U (idealDiv (spanI x) I) : ℝ) * vm I) c X t =
    vaughanTypeII U M c X t := by
  let T := (idealBall K M).filter (fun I => U < Ideal.absNorm I)
  let P := fun J : Ideal (𝓞 K) => U < Ideal.absNorm J
  let F := fun I J : Ideal (𝓞 K) => (vaughanCoeffA U J : ℝ) * vm I
  refine Eq.trans ?_ ((box_divisor_swap c X t T
    P F).trans ?_)
  · unfold expSum
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hux, hxm⟩ := hX x hx
    have hx0 : spanI x ≠ 0 := by
      intro hz
      have := nrm_eq_zero.mpr (spanI_eq_zero.mp hz)
      omega
    have he : (idealDivisors (spanI x)).filter (fun I =>
        U < Ideal.absNorm I ∧ U < Ideal.absNorm (idealDiv (spanI x) I)) =
        T.filter (fun I => I ∣ spanI x ∧ P (idealDiv (spanI x) I)) := by
      ext I
      simp only [T, P, Finset.mem_filter, mem_idealBall, mem_idealDivisors hx0]
      constructor
      · rintro ⟨hd, hlo, hhi⟩
        have hle : Ideal.absNorm I ≤ M := by
          apply Nat.le_of_mul_le_mul_right _ hU
          calc
            _ ≤ Ideal.absNorm I * Ideal.absNorm (idealDiv (spanI x) I) :=
              Nat.mul_le_mul_left _ hhi.le
            _ = nrm x := by rw [← map_mul, mul_idealDiv hd, absNorm_spanI]
            _ ≤ M * U := hxm
        exact ⟨⟨⟨ne_zero_of_dvd_ne_zero hx0 hd, hle⟩, hlo⟩, hd, hhi⟩
      · rintro ⟨⟨_, hlo⟩, hd, hhi⟩
        exact ⟨hd, hlo, hhi⟩
    dsimp only
    rw [he]
    congr 3
    exact Finset.sum_congr (by ext; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  · unfold vaughanTypeII
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [F, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring

theorem vaughan_decomposition (U M : ℕ) (c : ℤ) (X : ℕ) (t : Fr K)
    (hU : 1 ≤ U) (hX : ∀ x ∈ box K c X, U < nrm x ∧ nrm x ≤ M * U) :
    vSum c X t = vaughanTypeIa U c X t - vaughanTypeIb U c X t - vaughanTypeII U M c X t := by
  have hn : ∀ x ∈ box K c X, spanI x ≠ 0 := by
    intro x hx h
    have h0 := nrm_eq_zero.mpr (spanI_eq_zero.mp h)
    have := (hX x hx).1
    omega
  have ha := box_small_swap t hn U
    (fun I J => (idealMu I : ℝ) * Real.log (Ideal.absNorm J : ℝ))
  have hb := box_small_swap t hn (U * U) (fun I _ => vaughanCoeffB U U I)
  have ha' : (∑ I ∈ idealBall K U, ∑ y ∈ quotientBox c X I,
      (((idealMu I : ℝ) * Real.log (Ideal.absNorm (idealDiv (spanI y) I) : ℝ) : ℝ) : ℂ) *
      (bump c X y : ℂ) * wave t y) = vaughanTypeIa U c X t := by
    unfold vaughanTypeIa
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  have hb' : (∑ I ∈ idealBall K (U * U), ∑ y ∈ quotientBox c X I,
      (vaughanCoeffB U U I : ℂ) * (bump c X y : ℂ) * wave t y) =
      vaughanTypeIb U c X t := by
    unfold vaughanTypeIb
    simp only [Finset.mul_sum, mul_assoc]
  rw [← ha.trans ha', ← hb.trans hb', ← box_large_swap t hU hX]
  unfold vSum expSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hv := pointwise_vaughan_identity hU (hn x hx)
    (show U < Ideal.absNorm (spanI x) by rw [absNorm_spanI]; exact (hX x hx).1)
  rw [wt, hv]
  simp only [sub_mul, Complex.ofReal_sub]

end CMGold.NP
end
