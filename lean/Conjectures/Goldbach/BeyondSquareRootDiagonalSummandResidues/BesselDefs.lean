import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- Box averages on the integers. The functions being averaged have finite support,
so no wrap-around convention is needed in the adjunction and kernel formulas. -/
namespace GBDiag.Bessel
open Finset Function
open scoped BigOperators
noncomputable section

def row (H N : ℕ) (k : ℤ) (F : ℤ → ℝ) : ℝ :=
  𝔼 s ∈ seg N, 𝔼 t ∈ seg N, 𝔼 x ∈ seg H, F x * F (x + k * (t - s))

def P (N : ℕ) (k : ℤ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  𝔼 s ∈ seg N, f (x + k*s)

def res (M : ℕ) (L : ℤ) (f : ℤ → ℝ) : ℤ → ℝ :=
  f - P M L f

def pair (f g : ℤ → ℝ) : ℝ := ∑ᶠ x, f x * g x

def mass (f : ℤ → ℝ) : ℝ := pair f f

def weighted (V f g : ℤ → ℝ) : ℝ := ∑ᶠ x, V x * (f x * g x)

theorem seg_size (N : ℕ) : (seg N).card = N := by
  rw [seg, Int.card_Icc]
  omega

theorem seg_ne {N : ℕ} (hn : 0 < N) : (seg N).Nonempty := by
  rwa [← Finset.card_pos, seg_size]

theorem finite_of_sub {s : Finset ℤ} {f : ℤ → ℝ}
    (hf : ∀ x, x ∉ s → f x = 0) : HasFiniteSupport f := by
  apply s.finite_toSet.subset
  intro x hx
  exact of_not_not fun h => hx (hf x h)

theorem finsum_of_sub (s : Finset ℤ) {f : ℤ → ℝ}
    (hf : ∀ x, x ∉ s → f x = 0) : (∑ᶠ x, f x) = ∑ x ∈ s, f x := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact of_not_not fun h => hx (hf x h)

theorem finite_shift {f : ℤ → ℝ} (hf : HasFiniteSupport f) (k : ℤ) :
    HasFiniteSupport (fun x => f (x + k)) :=
  hf.comp_of_injective (Equiv.addRight k).injective

theorem finite_P (N : ℕ) (k : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (P N k f) := by
  have h := HasFiniteSupport.sum (f := fun s x => f (x+k*s))
    (fun s => finite_shift hf (k*s)) (seg N)
  unfold P
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  exact h.mul_left (fun _ => ((seg N).card : ℝ)⁻¹)

theorem finite_res (M : ℕ) (L : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (res M L f) := hf.sub (finite_P M L hf)

theorem finsum_expect {ι : Type*} (s : Finset ι) (f : ℤ → ι → ℝ)
    (hf : ∀ i ∈ s, HasFiniteSupport fun x => f x i) :
    (∑ᶠ x, 𝔼 i ∈ s, f x i) = 𝔼 i ∈ s, ∑ᶠ x, f x i := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, ← finsum_mul, finsum_sum_comm s f hf]

theorem pair_comm (f g : ℤ → ℝ) : pair f g = pair g f := by
  exact finsum_congr fun x => mul_comm _ _

theorem mass_eq (f : ℤ → ℝ) : mass f = ∑ᶠ x, f x ^ 2 := by
  simp only [mass, pair, sq]

theorem mass_nn (f : ℤ → ℝ) : 0 ≤ mass f := by
  rw [mass_eq]
  exact finsum_nonneg fun _ => sq_nonneg _

theorem pair_sub (f : ℤ → ℝ) {g h : ℤ → ℝ}
    (hg : HasFiniteSupport g) (hh : HasFiniteSupport h) :
    pair f (g - h) = pair f g - pair f h := by
  simp only [pair, Pi.sub_apply, mul_sub]
  exact finsum_sub_distrib (hg.mul_right f) (hh.mul_right f)

theorem pair_P (N : ℕ) (k : ℤ) {f : ℤ → ℝ} (hf : HasFiniteSupport f) (g : ℤ → ℝ) :
    pair f (P N k g) = 𝔼 s ∈ seg N, pair f (fun x => g (x + k*s)) := by
  simp only [pair, P, mul_expect]
  exact finsum_expect _ _ (fun i _ => hf.mul_left (fun x => g (x+k*i)))

theorem pair_adjoint (N : ℕ) (k : ℤ) {f g : ℤ → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    pair f (P N (-k) g) = pair (P N k f) g := by
  rw [pair_comm (P N k f), pair_P N _ hf, pair_P N _ hg]
  apply expect_congr rfl
  intro s _
  rw [pair_comm]
  unfold pair
  rw [← finsum_comp_equiv (Equiv.addRight (k*s))
    (f := fun x => g (x + -k*s) * f x)]
  apply finsum_congr
  intro x
  simp only [Equiv.coe_addRight, neg_mul, add_neg_cancel_right]

end
end GBDiag.Bessel
