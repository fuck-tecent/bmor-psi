import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Conjectures.Goldbach.Anon16Fermat5p11.Part016

/-! Dirichlet parity argument, adapted from our (5,5,7) Part024.
This version counts the torsion factor as well and needs no chosen basis. -/
noncomputable section
namespace F511Field
open NumberField Module
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]
abbrev U (K : Type*) [Field K] [NumberField K] := (𝓞 K)ˣ
abbrev Ex (K : Type*) [Field K] [NumberField K] := Fin (NumberField.Units.rank K)

private def dc (x : U K) :=
  Classical.choose (NumberField.Units.exist_unique_eq_mul_prod K x).exists

private theorem dc_eq (x : U K) :
    x = (dc x).1 * ∏ i, NumberField.Units.fundSystem K i ^ ((dc x).2 i) :=
  Classical.choose_spec (NumberField.Units.exist_unique_eq_mul_prod K x).exists

open Classical in
def color (x : U K) : (Ex K → Bool) × Bool :=
  (fun i => ((dc x).2 i % 2 == 1), decide (((dc x).1 : U K) = 1))

theorem same_color (hK : finrank ℚ K = 5) {x y : U K} (he : color x = color y) :
    ∃ z : U K, x = y*z^2 := by
  classical
  let A : Ex K → U K := NumberField.Units.fundSystem K
  let dx := (dc x).2
  let dy := (dc y).2
  let d : Ex K → ℤ := fun i => (dx i - dy i)/2
  have hd (i : Ex K) : dx i = dy i + d i * 2 := by
    have h := congrFun (congrArg Prod.fst he) i
    change (dx i % 2 == 1) = (dy i % 2 == 1) at h
    have h' : dx i % 2 = 1 ↔ dy i % 2 = 1 := by
      simpa only [beq_iff_eq] using congrArg (· = true) h |>.to_iff
    dsimp only [d]
    omega
  have hc : ∏ i, A i ^ (dx i) = (∏ i, A i ^ (dy i))*(∏ i, A i ^ (d i))^2 := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hd,zpow_add,zpow_mul]
    norm_num
  have hodd : Odd (finrank ℚ K) := by rw [hK]; decide
  have h1 := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd (dc x).1
  have h2 := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd (dc y).1
  have ht : ((dc x).1 : U K) = ((dc y).1 : U K) := by
    have ho : ((dc x).1 : U K) = 1 ↔ ((dc y).1 : U K) = 1 := by
      simpa only [color, decide_eq_true_eq] using (congrArg (· = true) (congrArg Prod.snd he)).to_iff
    by_cases hh : ((dc x).1 : U K) = 1
    · exact hh.trans (ho.mp hh).symm
    exact (h1.resolve_left hh).trans (h2.resolve_left (mt ho.mpr hh)).symm
  have hx : x = (dc x).1 * ∏ i, A i ^ (dx i) := dc_eq x
  have hy : y = (dc y).1 * ∏ i, A i ^ (dy i) := dc_eq y
  refine ⟨∏ i,A i ^ (d i),?_⟩
  rw [hc,ht,← mul_assoc,← hy] at hx
  exact hx

theorem rank_bound (hK : finrank ℚ K = 5) : NumberField.Units.rank K ≤ 4 := by
  have hd := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hK] at hd
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

abbrev Bits := Bool × Bool × Bool × Bool × Bool

theorem span32 (hK : finrank ℚ K = 5) (rep : Bits → U K)
    (hind : ∀ i j : Bits, ∀ z : U K, rep i = rep j * z^2 → i=j)
    (x : U K) : ∃ i : Bits, ∃ z : U K, x = rep i * z^2 := by
  let f : Bits → (Ex K → Bool) × Bool := fun i => color (rep i)
  have hi : Function.Injective f := by
    intro i j e
    obtain ⟨z,hz⟩ := same_color hK (x:=rep i) (y:=rep j) e
    exact hind i j z hz
  have hle : Fintype.card ((Ex K → Bool) × Bool) ≤ Fintype.card Bits := by
    simp only [Bits,Ex,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (rank_bound hK)
    omega
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, Nat.le_antisymm (Fintype.card_le_of_injective f hi) hle⟩
  obtain ⟨i,hi⟩ := hs.2 (color x)
  exact ⟨i,same_color hK hi.symm⟩

end F511Field
