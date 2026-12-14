import Conjectures.Goldbach.Ogp14SecondUnion14.Height
import Conjectures.Goldbach.Ogp14SecondUnion14.Cover
import Conjectures.PrimeCertificateComplexity.ReducedEcppNode.PointCount

open Finset FiniteLevel WeierstrassCurve.Affine Module
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

abbrev project (pts : Points) (prime : ℕ) [Fact prime.Prime] :=
  Fintype.linearCombination ℤ (reduceAt prime ∘ pts)

def width {dim : ℕ} (vec : Fin dim → ℤ) := univ.sup fun idx => (vec idx).natAbs

lemma width_le {dim size : ℕ} {vec : Fin dim → ℤ} :
    width vec ≤ size ↔ inBox size vec := by simp [width, inBox]

lemma projected (pts : Points) {prime size : ℕ} [hp : Fact prime.Prime]
    (disc : (red model prime).Δ ≠ 0) {vec : Vector7}
    (le : width vec ≤ size) (outside : prime ∉ exceptions pts size) :
    reduceAt prime (Fintype.linearCombination ℤ pts vec) = project pts prime vec :=
  reduce_combination disc (clear_outside hp.out outside) (width_le.mp le)

variable {dim : ℕ}

lemma large_image {prime size : ℕ} [hp : Fact prime.Prime]
    (disc : (red model prime).Δ ≠ 0) {family : Fin dim → curve.Point}
    (li : LinearIndependent ℤ family) (out : prime ∉ exceptions family size)
    {sub : AddSubgroup (Pt model prime)} (mem : ∀ idx, reduceAt prime (family idx) ∈ sub) :
    (size + 1) ^ dim ≤ Nat.card sub := by
  let embed : (Fin dim → Fin (size+1)) → (Fin dim → ℤ) := fun arg idx => (arg idx).val
  let eval := Fintype.linearCombination ℤ (reduceAt prime ∘ family)
  have he (arg) : eval (embed arg) ∈ sub := by
    rw [show eval = Fintype.linearCombination ℤ (reduceAt prime ∘ family) from rfl,
      Fintype.linearCombination_apply]
    exact sub.sum_mem fun idx _ => sub.zsmul_mem (mem idx) _
  let val := fun arg => (⟨eval (embed arg), he arg⟩ : sub)
  have inj : Function.Injective val := by
    intro left right eq
    have e : eval (embed left) = eval (embed right) := congrArg Subtype.val eq
    have small : inBox size (embed left - embed right) := by
      intro idx
      simp only [Pi.sub_apply,embed]
      have := (left idx).isLt
      have := (right idx).isLt
      omega
    have box := clear_outside hp.out out
    have zero : reduceAt prime (Fintype.linearCombination ℤ family (embed left - embed right)) = 0 := by
      rw [reduce_combination disc box small, map_sub]
      exact sub_eq_zero.mpr e
    have same := not_ne_iff.mp fun ne => reduce_nonzero disc ne (box _ small) zero
    rw [map_sub,sub_eq_zero] at same
    have equal := li.fintypeLinearCombination_injective same
    funext idx
    exact Fin.ext (Int.ofNat_injective (congrFun equal idx))
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective val inj

lemma lattice_vectors (space : Lattice) (rank : dim ≤ finrank ℤ space) :
    ∃ basis : Fin dim → Vector7, LinearIndependent ℤ basis ∧ ∀ idx, basis idx ∈ space := by
  obtain ⟨vec,li⟩ := exists_linearIndependent_of_le_finrank rank
  exact ⟨space.subtype ∘ vec, li.map' space.subtype (Submodule.ker_subtype _), fun idx => (vec idx).property⟩

set_option maxHeartbeats 800000 in
theorem index_exceptions {pts : Points} (hp : GivenPoints pts) (space : Lattice) (dim : ℕ) :
    ∃ exceptional : ℕ → Finset ℕ, ∃ cost : ℝ, 0 ≤ cost ∧
      (∀ size : ℕ, 0 < size → ((exceptional size).card : ℝ) ≤ cost * (size : ℝ)^(dim + 2)) ∧
      ∀ size : ℕ, 0 < size → ∀ prime : ℕ, ∀ proof : Fact prime.Prime,
        letI := proof
        (red model prime).Δ ≠ 0 → prime ∉ exceptional size → ∀ cutoff : ℕ,
        2 * prime + 1 ≤ (size + 1)^dim * cutoff → ¬ thin (project pts prime) cutoff dim space := by
  by_cases enough : dim ≤ finrank ℤ space
  · obtain ⟨basis,li,mem⟩ := lattice_vectors space enough
    let family := Fintype.linearCombination ℤ pts ∘ basis
    have hind : LinearIndependent ℤ pts := Fintype.linearIndependent_iff.mpr (independent hp)
    have lf : LinearIndependent ℤ family :=
      li.map' _ (LinearMap.ker_eq_bot.mpr hind.fintypeLinearCombination_injective)
    let extra := exceptions pts (univ.sup fun idx => width (basis idx))
    obtain ⟨coef,nonneg,bound⟩ := exception_bound family
    refine ⟨fun size => extra ∪ exceptions family size, extra.card + coef, by positivity, ?_, ?_⟩
    · intro size hs
      have one : 1 ≤ (size : ℝ)^(dim + 2) := one_le_pow₀ (by exact_mod_cast hs)
      rw [add_mul]
      apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
      rw [Nat.cast_add]
      exact add_le_add (le_mul_of_one_le_right (by positivity) one) (bound size hs)
    intro size _ prime proof disc outside cutoff small bad
    let _ : Fact prime.Prime := proof
    let sub := imageGroup (project pts prime) space
    have incl (idx) : reduceAt prime (family idx) ∈ sub := by
      have w := le_sup (f := fun pos => width (basis pos)) (mem_univ idx)
      have he : prime ∉ extra := fun hn => outside (mem_union_left _ hn)
      exact ⟨basis idx,mem idx,(projected pts disc w he).symm⟩
    have big := large_image (size := size) (sub := sub) disc lf (fun hn => outside (mem_union_right _ hn)) incl
    have ub : Nat.card (Pt model prime) ≤ 2 * prime + 1 := by
      simpa only [Nat.card_eq_fintype_card, ZMod.card] using
        natCard_point_le_two_mul_natCard_add_one (red model prime)
    have lt : (size + 1)^dim * cutoff < Nat.card sub * sub.index :=
      Nat.mul_lt_mul_of_le_of_lt big bad.2 Nat.card_pos
    rw [AddSubgroup.card_mul_index] at lt
    exact lt.not_ge (ub.trans small)
  · refine ⟨fun _ => ∅, 0, le_rfl, fun _ _ => by simp, ?_⟩
    intro _ _ _ _ _ _ _ _ h
    exact enough h.1

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
