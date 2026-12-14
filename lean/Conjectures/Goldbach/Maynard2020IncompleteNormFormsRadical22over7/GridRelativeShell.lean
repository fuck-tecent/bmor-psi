import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MeshSupport
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridShell
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.PartialPrimeContrast

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GridRelativeShell (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardGridMoment

open Finset Filter NumberField CMGold MaynardClassOrbit MaynardBilinear MaynardMaximal
open MaynardArchGrid MaynardIntegralCoordinates MaynardKernelReduction MaynardMixedModes MaynardGridShell
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n θ : ℕ}
  {I : (Ideal (𝓞 K))⁰} {Y Bad : Finset ↥I.val} {f : Ideal (𝓞 K) → 𝓞 K}
  {F : ℤ → Arch K → ℂ} {w X B : ℝ}

def shellValue (I : (Ideal (𝓞 K))⁰) (w : ℝ) (F : ℤ → Arch K → ℂ) (y : ↥I.val) : ℂ :=
  F (normCode w (quotientIdeal I y)) (normDir (emb y.val))

theorem relativeWeight_eq (hf : HasGenerators I f) (hF : ShellApprox I Y w X F Bad)
    (d : Ideal (𝓞 K)) (r : ↥I.val) (Q : Ideal (𝓞 K)) (hQ : Q ≠ 0) :
    relativeWeight I f d r (F (normCode w Q)) Q =
      ∑ y ∈ Y with y.val-r.val ∈ d*I.val ∧ quotientIdeal I y = Q, shellValue I w F y := by
  let S := Y.filter fun y => y.val-r.val ∈ d*I.val ∧ quotientIdeal I y = Q
  unfold relativeWeight
  split_ifs with hc
  · have hq := hf Q hQ hc
    have hz : f Q ≠ 0 := fun h =>
      mul_ne_zero hQ (nonZeroDivisors.coe_ne_zero I) (hq.trans (spanI_eq_zero.mpr h))
    have hm : f Q ∈ I.val := (Ideal.span_singleton_le_iff_mem I.val).mp
      (hq.symm.le.trans Ideal.mul_le_right)
    let U := fun u : (𝓞 K)ˣ => (⟨f Q*(u:𝓞 K),I.val.mul_mem_right _ hm⟩ : ↥I.val)
    have hU (u : (𝓞 K)ˣ) : quotientIdeal I (U u) = Q := by
      rw [quotientIdeal_eq_iff,hq]
      exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u,rfl⟩
    have hi : Function.Injective U := fun _ _ h =>
      Units.ext (mul_left_cancel₀ hz (congrArg Subtype.val h))
    have he (u : (𝓞 K)ˣ) : shellValue I w F (U u) =
        F (normCode w Q) (emb (u:𝓞 K)*normDir (emb (f Q))) := by
      rw [shellValue,hU]
      change F (normCode w Q) (normDir (emb (f Q*(u:𝓞 K)))) = _
      rw [mul_comm (f Q),emb_mul,normDir_unit (emb_ne_zero hz)]
    let V := fun u : (𝓞 K)ˣ => if f Q*(u:𝓞 K)-r.val ∈ d*I.val
      then F (normCode w Q) (emb (u:𝓞 K)*normDir (emb (f Q))) else 0
    have hs : Function.support V ⊆ ↑(S.preimage U hi.injOn) := by
      intro u hu
      change V u ≠ 0 at hu
      unfold V at hu
      split_ifs at hu with h
      · exact mem_preimage.mpr (mem_filter.mpr ⟨hF.support (U u)
          ((he u).trans_ne hu),h,hU u⟩)
      · exact (hu rfl).elim
    change (∑ᶠ u, V u) = ∑ y ∈ S, shellValue I w F y
    rw [finsum_eq_sum_of_support_subset V hs]
    apply Eq.trans _ (sum_preimage U S hi.injOn (shellValue I w F) ?_)
    · apply sum_congr rfl
      intro u hu
      have h : f Q*(u:𝓞 K)-r.val ∈ d*I.val := (mem_filter.mp (mem_preimage.mp hu)).2.1
      unfold V
      rw [ite_eq_left h,he]
    · intro y hy h
      have heq := (quotientIdeal_eq_iff I y Q).mp (mem_filter.mp hy).2.2
      obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hq.symm.trans heq)
      exact (h ⟨u,Subtype.ext hu⟩).elim
  · symm
    apply sum_eq_zero
    intro y hy
    have heq := (quotientIdeal_eq_iff I y Q).mp (mem_filter.mp hy).2.2
    have hy₀ : y.val ≠ 0 := fun h =>
      mul_ne_zero hQ (nonZeroDivisors.coe_ne_zero I) (heq.trans (spanI_eq_zero.mpr h))
    exact (hc ((idealClass_eq hQ).trans
      (ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨y.val,hy₀,heq⟩))).elim

theorem relativeWeight_sum (hf : HasGenerators I f) (hF : ShellApprox I Y w X F Bad)
    (d : Ideal (𝓞 K)) (r : ↥I.val) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (hT : ∀ Q ∈ T, Q ≠ 0) :
    (∑ Q ∈ T, g Q • relativeWeight I f d r (F (normCode w Q)) Q) =
      ∑ y ∈ Y with y.val-r.val ∈ d*I.val, weight I T g y • shellValue I w F y := by
  let Z := Y.filter fun y => y.val-r.val ∈ d*I.val
  calc
    _ = ∑ Q ∈ T, ∑ y ∈ Z, if quotientIdeal I y = Q then g Q • shellValue I w F y else 0 := by
      apply sum_congr rfl
      intro Q hQ
      rw [relativeWeight_eq hf hF d r Q (hT Q hQ),smul_sum,←sum_filter,filter_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      simp only [sum_ite_eq,weight,ite_smul,zero_smul]

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰)

theorem grid_shell_error (H : ℕ) (A C D : ℝ) (q : ℕ) (hq : 0 < q) (t : Label n q)
    (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ) (hT : ∀ Q ∈ T, Q ≠ 0)
    (hf : HasGenerators I f) {Bad : Finset ↥I.val}
    (hF : ShellApprox I (gridFiber hn E I H A C D t.1) w X F Bad)
    (hB : 0 ≤ B) (hw : ∀ y ∈ insideBall hn E I A C H, |weight I T g y| ≤ B) :
    ‖(gridWeight hn E I H A C T g D q t:ℂ) -
      ∑ r ∈ residueReps hn E I q hq t.2,
        ∑ Q ∈ T, g Q • relativeWeight I f (spanI (q:𝓞 K)) r (F (normCode w Q)) Q‖ ≤
      B*(Bad.card:ℝ) := by
  let Y := gridFiber hn E I H A C D t.1
  let S := Y.filter fun y => castVector q (coordinates hn E y.val) = t.2
  have he : (insideBall hn E I A C H).filter (fun y => columnLabel hn E I H A D q y = t) = S := by
    ext y
    simp only [S,Y,gridFiber,columnLabel,label,mem_filter,Prod.ext_iff,and_assoc]
  have he' : (∑ r ∈ residueReps hn E I q hq t.2,
        ∑ Q ∈ T, g Q • relativeWeight I f (spanI (q:𝓞 K)) r (F (normCode w Q)) Q) =
      ∑ y ∈ S, weight I T g y • shellValue I w F y := by
    unfold S
    rw [sum_residueReps hn E I q hq]
    exact sum_congr rfl fun r _ => relativeWeight_sum hf hF _ r T g hT
  rw [gridWeight,he,he',Complex.ofReal_sum,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ y ∈ S, if y ∈ Bad then B else 0 := by
      apply sum_le_sum
      intro y hy
      have hy' := (mem_filter.mp hy).1
      have heq := hF.error y
      rw [ite_eq_left hy'] at heq
      rw [show (weight I T g y:ℂ) - weight I T g y • shellValue I w F y =
        weight I T g y • ((1:ℂ) - shellValue I w F y) by
          simp only [smul_sub,Complex.real_smul,mul_one],norm_smul,Real.norm_eq_abs]
      apply (mul_le_mul (hw y (mem_filter.mp hy').1) heq (norm_nonneg _) hB).trans_eq
      simp only [mul_ite,mul_one,mul_zero]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
        (fun _ h => (mem_filter.mp h).2))) hB

end
end MaynardGridMoment
