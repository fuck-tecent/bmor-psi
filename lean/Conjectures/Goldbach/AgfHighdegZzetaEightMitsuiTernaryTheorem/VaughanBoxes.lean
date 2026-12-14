import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Vaughan
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Boxes
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.VaughanBoxes (Apache-2.0). -/

/- Adapted from zc635, QGold5Vaughan (Apache-2.0). The divisors here are ideals. -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

def quotientBox (c : ℤ) (X : ℕ) (I : Ideal (𝓞 K)) : Finset (𝓞 K) :=
  if h : I ≠ 0 then (box K c X).preimage (fun y => gen I * y)
    (mul_right_injective₀ (gen_ne_zero h)).injOn else ∅

theorem mem_quotientBox {c : ℤ} {X : ℕ} {I : Ideal (𝓞 K)} {y : 𝓞 K} (hI : I ≠ 0) :
    y ∈ quotientBox c X I ↔ gen I * y ∈ box K c X := by
  rw [quotientBox, dite_eq_left hI, Finset.mem_preimage]

def vaughanTypeIa (U : ℕ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ I ∈ idealBall K U, (idealMu I : ℂ) *
    ∑ y ∈ quotientBox c X I, (Real.log (nrm y : ℝ) : ℂ) *
      (bump c X (gen I * y) : ℂ) * wave t (gen I * y)

def vaughanTypeIb (U : ℕ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ I ∈ idealBall K (U * U), (vaughanCoeffB U U I : ℂ) *
    ∑ y ∈ quotientBox c X I, (bump c X (gen I * y) : ℂ) * wave t (gen I * y)

def vaughanTypeII (U M : ℕ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ I ∈ (idealBall K M).filter (fun I => U < Ideal.absNorm I), (vm I : ℂ) *
    ∑ y ∈ (quotientBox c X I).filter (fun y => U < nrm y),
      (vaughanCoeffA U (spanI y) : ℂ) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y)

/-- Move a divisor sum across the outer sum over the box. Multiplication by
the chosen generator parametrizes all elements of an ideal without repetitions. -/
private theorem box_divisor_swap (c : ℤ) (X : ℕ) (t : Fr K)
    (T : Finset (Ideal (𝓞 K))) (hT : ∀ I ∈ T, I ≠ 0)
    (P : Ideal (𝓞 K) → Prop) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ) :
    expSum (fun x => ∑ I ∈ T.filter (fun I => I ∣ spanI x ∧ P (idealDiv (spanI x) I)),
      F I (idealDiv (spanI x) I)) c X t =
    ∑ I ∈ T, ∑ y ∈ (quotientBox c X I).filter (fun y => P (spanI y)),
      (F I (spanI y) : ℂ) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y) := by
  unfold expSum
  conv_lhs =>
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
    simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hI0 := hT I hI
  have hdiv (y : 𝓞 K) : idealDiv (spanI (gen I * y)) I = spanI y := by
    rw [spanI_mul, spanI_gen, idealDiv_mul_right hI0]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun y _ => gen I * y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyQ, hyP⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨(mem_quotientBox hI0).mp hyQ, ?_, by rwa [hdiv]⟩
    rw [spanI_mul, spanI_gen]
    exact dvd_mul_right _ _
  · exact fun _ _ _ _ h => mul_left_cancel₀ (gen_ne_zero hI0) h
  · intro x hx
    obtain ⟨hxB, hxI, hxP⟩ := Finset.mem_filter.mp hx
    have hxg : gen I ∣ x := Ideal.span_singleton_le_span_singleton.mp
      (by change spanI x ≤ spanI (gen I); rw [spanI_gen]; exact Ideal.dvd_iff_le.mp hxI)
    obtain ⟨y, rfl⟩ := hxg
    rw [hdiv] at hxP
    exact ⟨y, Finset.mem_filter.mpr ⟨(mem_quotientBox hI0).mpr hxB, hxP⟩, rfl⟩
  · intro y _
    rw [hdiv]

private theorem box_small_swap {c : ℤ} {X : ℕ} (t : Fr K)
    (hn : ∀ x ∈ box K c X, spanI x ≠ 0)
    (L : ℕ) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ) :
    expSum (fun x => ∑ I ∈ (idealDivisors (spanI x)).filter (fun I => Ideal.absNorm I ≤ L),
      F I (idealDiv (spanI x) I)) c X t =
    ∑ I ∈ idealBall K L, ∑ y ∈ quotientBox c X I,
      (F I (spanI y) : ℂ) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y) := by
  have h := box_divisor_swap c X t (idealBall K L) (fun _ hi => (mem_idealBall.mp hi).1)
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
    (fun _ hi => (mem_idealBall.mp (Finset.mem_filter.mp hi).1).1) P F).trans ?_)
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
    simp only [P, absNorm_spanI, Finset.mul_sum]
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
      (((idealMu I : ℝ) * Real.log (Ideal.absNorm (spanI y) : ℝ) : ℝ) : ℂ) *
      (bump c X (gen I * y) : ℂ) * wave t (gen I * y)) = vaughanTypeIa U c X t := by
    unfold vaughanTypeIa
    simp only [absNorm_spanI, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  have hb' : (∑ I ∈ idealBall K (U * U), ∑ y ∈ quotientBox c X I,
      (vaughanCoeffB U U I : ℂ) * (bump c X (gen I * y) : ℂ) * wave t (gen I * y)) =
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

end CMGold
end
