import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RAliasRemainder
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractDefs
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxDefs

/-!
Physical forms of the moments of the binary walk. The existing two-sided
walk and its unit normalization are from the Goldbach-Proofs contributors,
BlueLinnikSubpowerTripleVariance.AliasReduction and AliasRemainder.
-/

noncomputable section
open Finset GBLin.Alias GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
namespace Five.Base
open Aux Contract

section
variable {X ι : Type} [AddCommGroup X] [Fintype X] [Fintype ι]

def back (f : X → ℝ) (v : ι → X) (x : X) : ℝ := 𝔼 i, f (x + v i)

theorem dual (f g : X → ℝ) (v : ι → X) :
    (𝔼 x, d2 f v x * g x) = 𝔼 x, f x * back g v x := by
  simp only [d2, back, expect_mul, mul_expect]
  rw [expect_comm, expect_comm (f := fun x i => f x * g (x + v i))]
  refine expect_congr rfl fun i _ => ?_
  refine Fintype.expect_equiv (Equiv.subRight (v i)) _ _ fun x => ?_
  simp

theorem d2_mean [Nonempty ι] (f : X → ℝ) (v : ι → X) :
    (𝔼 x, d2 f v x) = 𝔼 x, f x := by
  simpa only [back, Fintype.expect_const, mul_one] using dual f (fun _ => 1) v

theorem back_mean [Nonempty ι] (f : X → ℝ) (v : ι → X) :
    (𝔼 x, back f v x) = 𝔼 x, f x := by
  simpa only [d2, Fintype.expect_const, one_mul] using (dual (fun _ => 1) f v).symm

theorem back_sq (f : X → ℝ) (v : ι → X) :
    (𝔼 x, back f v x ^ 2) = 𝔼 x, d2 f v x ^ 2 := by
  have hn : d2 (back f v) v = back (d2 f v) v := by
    funext x
    unfold back d2
    rw [expect_comm]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    rw [sub_add_eq_add_sub]
  simp only [sq]
  rw [← dual (back f v) f v, hn, dual f (d2 f v) v]
  exact expect_congr rfl fun _ _ => mul_comm _ _

end

variable {Q d : ℕ} [NeZero Q]

def D (Q d j : ℕ) [NeZero Q] (x : ZMod Q) : ℝ :=
  𝔼 u : Fin j → Fin d, baseWeight Q (x - ∑ i, (2 : ZMod Q)^(u i).val)

theorem D_zero (x : ZMod Q) : D Q d 0 x = baseWeight Q x := by
  simp [D]

theorem D_succ (j : ℕ) (x : ZMod Q) :
    D Q d (j+1) x = d2 (D Q d j) (aliasPos Q d) x := by
  unfold D d2
  rw [← expect_product', univ_product_univ]
  symm
  refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (j+1) => Fin d)) _ _ ?_
  rintro ⟨i,u⟩
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    aliasPos, sub_add_eq_sub_sub]

theorem D_one (x : ZMod Q) : D Q d 1 x = active Q d x := by
  rw [D_succ]
  unfold d2 active
  rw [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [D_zero]
  simp only [baseWeight, aliasPos]
  by_cases hh : IsUnit (x - 2^i.val) <;> simp [hh]

theorem D_two (x : ZMod Q) :
    D Q d 2 x = d2 (active Q d) (aliasPos Q d) x := by
  rw [D_succ, show D Q d 1 = active Q d by ext y; exact D_one y]

theorem D_three (x : ZMod Q) :
    D Q d 3 x = d3 (active Q d) (aliasPos Q d) x := by
  rw [D_succ, show D Q d 2 = d2 (active Q d) (aliasPos Q d) by ext y; exact D_two y]
  rfl

theorem D_sq (Q d j : ℕ) [NeZero Q] :
    (𝔼 x, (D Q d j x)^2) =
      (∑ r ∈ openNumerators Q, aliasD Q d j r) / (Q.totient:ℝ) := by
  let v : (Fin j → Fin d) → ZMod Q := fun u => ∑ i, (2 : ZMod Q)^(u i).val
  rw [← baseWeight_mean (aliasD Q d j)]
  simp only [aliasD, walk, ZMod.natCast_zmod_val, sq]
  exact dual (baseWeight Q) (D Q d j) v

theorem active_nonneg (Q d : ℕ) [NeZero Q] [NeZero d] (x : ZMod Q) : 0 ≤ active Q d x := by
  unfold active
  exact mul_nonneg (by positivity) (expect_nonneg fun _ _ => by split <;> norm_num)

theorem mean (Q d : ℕ) [NeZero Q] [NeZero d] : (𝔼 x, active Q d x) = 1 := by
  have hc : (openNumerators Q).card = Q.totient := by
    unfold openNumerators
    simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime Q).symm
  have hp : (Q.totient:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  have hb := baseWeight_mean (Q := Q) (fun _ => 1)
  simp only [mul_one, sum_const, hc, nsmul_eq_mul, div_self hp] at hb
  have h : active Q d = d2 (baseWeight Q) (aliasPos Q d) := by
    funext x
    rw [← D_one, D_succ, show D Q d 0 = baseWeight Q by ext y; exact D_zero y]
  rw [h,d2_mean,hb]

theorem mean2 (Q d : ℕ) [NeZero Q] [NeZero d] :
    (𝔼 x, d2 (active Q d) (aliasPos Q d) x) = 1 := by
  rw [d2_mean, mean]

theorem mean3 (Q d : ℕ) [NeZero Q] [NeZero d] :
    (𝔼 x, d3 (active Q d) (aliasPos Q d) x) = 1 := by
  change (𝔼 x, d2 (d2 (active Q d) (aliasPos Q d)) (aliasPos Q d) x) = 1
  rw [d2_mean, mean2]

end Five.Base
