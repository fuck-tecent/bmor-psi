import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Disk
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.WeightBound

/-! A translation moves only a bounded number of end points of each
lattice line. We allow the integrand to depend on all sieve parameters,
and assume a bound only on the union of the two annuli. -/
open Finset
open scoped Classical
noncomputable section
namespace Disc35

def pathLength (z : R) : ℝ := z.re.natAbs + (z.im.natAbs:ℝ)

theorem walk_int (M : ℕ) (u : R) (hu : u = 1 ∨ u = w) (f : R → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (z : R) (n : ℤ) :
    ‖travel M f (z+n • u) - travel M f z‖ ≤ n.natAbs * (2*((side M).card:ℝ)) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul,Int.natAbs_natCast]
    exact walk M u hu f hf z n
  | negSucc n =>
    rw [negSucc_zsmul,Int.natAbs_negSucc,norm_sub_rev]
    simpa only [neg_add_cancel_right] using walk M u hu f hf (z + -((n+1) • u)) (n+1)

theorem disk_reflect (M : ℕ) (z : R) (f : R → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖(∑ a ∈ disk M, f (z-a)) - ∑ a ∈ disk M, f a‖ ≤
      pathLength z * (2*((side M).card:ℝ)) := by
  have he : z.re • (1:R) + z.im • w = z := by
    ext <;> simp [zsmul_eq_mul,w]
  have hh : ∑ a ∈ disk M, f (z-a) = travel M f z := by
    refine sum_equiv (Equiv.neg R) ?_ (fun a _ => ?_)
    · intro a
      change a ∈ disk M ↔ -a ∈ disk M
      rw [disk_norm,disk_norm,prin_neg]
    change f (z-a) = f (-a+z)
    rw [sub_eq_add_neg,add_comm]
  have h := (norm_sub_le_norm_sub_add_norm_sub (travel M f (z.re • (1:R) + z.im • w))
    (travel M f (z.re • (1:R))) (travel M f 0)).trans
    (add_le_add (walk_int M w (.inr rfl) f hf _ z.im)
      (by simpa only [zero_add] using walk_int M 1 (.inl rfl) f hf 0 z.re))
  rw [he,← add_mul,add_comm (_:ℝ) (z.re.natAbs:ℝ)] at h
  rw [hh]
  simpa only [travel,add_zero,pathLength] using h

theorem annulus_as_diff {A : Type*} [AddCommGroup A] (X : ℕ) (f : R → A) :
    ∑ a ∈ annulus X, f a = (∑ a ∈ disk X, f a) - ∑ a ∈ disk (X/2), f a :=
  sum_sdiff_eq_sub (fun _ h => disk_norm.mpr ((disk_norm.mp h).trans (Nat.div_le_self _ _)))

theorem swap_annulus_unit {X : ℕ} (hx : 1 ≤ X) (z : R) (f : R → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖(∑ a ∈ annulus X, f (z-a)) - ∑ a ∈ annulus X, f a‖ ≤
      36 * pathLength z * Real.sqrt X := by
  have hside (M : ℕ) (hm : M ≤ X) : ((side M).card:ℝ) ≤ 9*Real.sqrt X := by
    have hs : ((M.sqrt:ℕ):ℝ) ≤ Real.sqrt X := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast (Nat.sqrt_le M).trans hm
    have h1 : (1:ℝ) ≤ Real.sqrt X :=
      Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ X by exact_mod_cast hx))
    have he : (side M).card = 4*M.sqrt+5 := by rw [side,Int.card_Icc];omega
    rw [he]; push_cast; linarith
  rw [annulus_as_diff,annulus_as_diff,sub_sub_sub_comm]
  refine (norm_sub_le ..).trans
    ((add_le_add (disk_reflect X z f hf) (disk_reflect (X/2) z f hf)).trans ?_)
  have hp : 0 ≤ pathLength z := by unfold pathLength; positivity
  linarith only [mul_le_mul_of_nonneg_left (hside X le_rfl) hp,
    mul_le_mul_of_nonneg_left (hside _ (Nat.div_le_self X 2)) hp]

theorem swap_annulus {X : ℕ} (hx : 1 ≤ X) (z : R) (f : R → ℝ) {C : ℝ} (hc : 0 < C)
    (hf : ∀ a ∈ annulus X, |f a| ≤ C ∧ |f (z-a)| ≤ C) :
    |(∑ a ∈ annulus X, f (z-a)) - ∑ a ∈ annulus X, f a| ≤
      36 * pathLength z * Real.sqrt X * C := by
  let g (a : R) : ℂ := if |f a| ≤ C then ((f a / C : ℝ):ℂ) else 0
  have hg (a) : ‖g a‖ ≤ 1 := by
    unfold g
    split
    · rename_i h
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
      exact h
    rw [norm_zero]; exact zero_le_one
  have h := swap_annulus_unit hx z g hg
  have h₁ : ∑ a ∈ annulus X, g (z-a) = (↑((∑ a ∈ annulus X, f (z-a)) / C:ℝ):ℂ) := by
    rw [Finset.sum_div,Complex.ofReal_sum]
    exact sum_congr rfl fun a ha => ite_eq_left (hf a ha).2
  have h₂ : ∑ a ∈ annulus X, g a = (↑((∑ a ∈ annulus X, f a) / C:ℝ):ℂ) := by
    rw [Finset.sum_div,Complex.ofReal_sum]
    exact sum_congr rfl fun a ha => ite_eq_left (hf a ha).1
  rw [h₁,h₂,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,abs_div,
    abs_of_pos hc,div_le_iff₀ hc] at h
  exact h

theorem swap_annulus_on {X : ℕ} (hx : 1 ≤ X) (z : R) (f : R → ℝ) (P : R → Prop)
    {C : ℝ} (hc : 0 < C) (hf : ∀ a ∈ annulus X, |f a| ≤ C ∧ |f (z-a)| ≤ C) :
    |(∑ a ∈ annulus X with P (z-a), f (z-a)) - ∑ a ∈ annulus X with P a, f a| ≤
      36 * pathLength z * Real.sqrt X * C := by
  rw [sum_filter,sum_filter]
  apply swap_annulus hx z (fun a => if P a then f a else 0) hc
  intro a ha
  obtain ⟨h₁,h₂⟩ := hf a ha
  split_ifs <;> simp [h₁,h₂,hc.le]

end Disc35
end
