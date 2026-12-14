import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShortDefs

/- BrickAuxBrickBodySplit -/
section

/-! Splitting off any given coordinate of a brick with its exact multiplicities. -/

open Finset Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
open scoped Classical

noncomputable section
namespace EXBrick.Brick

variable {r L : ℕ} {b : Brick r} {i : Fin r}

def otherPoints (b : Brick r) (L : ℕ) (i : Fin r) :
    Finset ({j : Fin r // j ≠ i} → ℕ) :=
  Fintype.piFinset (fun j : {j : Fin r // j ≠ i} => b.side L j)

lemma other_prime {q : {j : Fin r // j ≠ i} → ℕ} (hq : q ∈ b.otherPoints L i)
    (j : {j : Fin r // j ≠ i}) : (q j).Prime :=
  (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).2.1

lemma other_pos {q : {j : Fin r // j ≠ i} → ℕ} (hq : q ∈ b.otherPoints L i) :
    0 < ∏ j, q j :=
  prod_pos fun j _ => (other_prime hq j).pos

def other (b : Brick r) (L : ℕ) (i : Fin r) : Weight :=
  ⟨fun m => ((b.otherPoints L i).filter fun q => (∏ j, q j) = m).card, by
    have h : ((b.otherPoints L i).filter fun q => (∏ j, q j) = 0) = ∅ :=
      filter_eq_empty_iff.mpr fun _ hq => (other_pos hq).ne'
    simp [h]⟩

lemma other_apply (b : Brick r) (L : ℕ) (i : Fin r) (m : ℕ) :
    b.other L i m = ((b.otherPoints L i).filter fun q => (∏ j, q j) = m).card := rfl

lemma split_mem (b : Brick r) (L : ℕ) (i : Fin r) (q : Fin r → ℕ) :
    q ∈ b.points L ↔ Equiv.funSplitAt i ℕ q ∈ (b.side L i) ×ˢ (b.otherPoints L i) := by
  change q ∈ b.points L ↔ (q i, fun j : {j : Fin r // j ≠ i} => q j) ∈ _
  rw [points, Fintype.mem_piFinset, mem_product]
  refine ⟨fun h => ⟨h i, Fintype.mem_piFinset.mpr (fun j => h j)⟩, fun h j => ?_⟩
  by_cases he : j = i
  · subst j
    exact h.1
  · exact Fintype.mem_piFinset.mp h.2 ⟨j,he⟩

lemma split_prod (i : Fin r) (q : Fin r → ℕ) :
    val q = q i * ∏ j : {j : Fin r // j ≠ i}, q j := by
  have he : ∀ j, j ∈ (univ : Finset (Fin r)).erase i ↔ j ≠ i := by simp
  rw [← prod_subtype (univ.erase i) he q, mul_comm, prod_erase_mul _ q (mem_univ i), val]

lemma sum_split (b : Brick r) (L : ℕ) (i : Fin r) (f : ℕ → ℝ) :
    (∑ q ∈ b.points L, f (val q)) =
      ∑ p ∈ b.side L i, ∑ q ∈ b.otherPoints L i, f (p * ∏ j, q j) := by
  let F (x : ℕ × ({j : Fin r // j ≠ i} → ℕ)) := f (x.1 * ∏ j, x.2 j)
  calc
    _ = ∑ x ∈ (b.side L i) ×ˢ (b.otherPoints L i), F x :=
      sum_equiv (Equiv.funSplitAt i ℕ) (split_mem b L i) (fun q _ => congrArg f (split_prod i q))
    _ = _ := sum_product _ _ F

lemma A_mul_other (b : Brick r) (L : ℕ) (i : Fin r) (n : ℕ) :
    (b.A L i * b.other L i) n =
      ∑ q ∈ b.points L, if val q = n then (1 : ℝ) else 0 := by
  have hterm (v : ℕ × ℕ) : b.A L i v.1 * b.other L i v.2 =
      ∑ p ∈ b.side L i, ∑ q ∈ b.otherPoints L i,
        if v = (p, ∏ j, q j) then (1 : ℝ) else 0 := by
    rw [A_apply, other_apply]
    by_cases hp : v.1 ∈ b.side L i
    · rw [ite_eq_left hp, one_mul, sum_eq_single_of_mem v.1 hp]
      · simp [Prod.ext_iff, eq_comm (a := v.2), sum_boole]
      · intro p _ hne
        simp [Prod.ext_iff, Ne.symm hne]
    · rw [ite_eq_right hp, zero_mul]
      symm
      exact sum_eq_zero fun p hp' => by
        have h : v.1 ≠ p := fun e => hp (e.symm ▸ hp')
        simp [Prod.ext_iff, h]
  rw [ArithmeticFunction.mul_apply, sum_split b L i (fun x => if x = n then (1 : ℝ) else 0)]
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hpos := Nat.mul_pos (mem_filter.mp hp).2.1.pos (other_pos hq)
  have hm : (p, ∏ j, q j) ∈ n.divisorsAntidiagonal ↔ p * (∏ j, q j) = n := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact and_iff_left_of_imp fun he => he ▸ hpos.ne'
  simp only [sum_ite_eq', hm]

end EXBrick.Brick
end

end
