import Conjectures.Goldbach.Ogp12FactorWeighted.FwAFrozen
import Conjectures.Goldbach.Ogp12FactorWeighted.FwADisp
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABudget

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open PDisp (Point M D T Rough)
noncomputable section

lemma fwFrozen_split {Q : Finset ℕ} {c : ℕ} {η : ℕ → ℂ} {d : ℕ → ℕ} {r : ℕ}
    {w : Point} (f : Point → ℂ)
    (hR : ∀ q ∈ Q, d q = r → r ∣ q ∧ r.Coprime (q / r)) :
    fwFrozen Q c η d r w f = fun z =>
      fwScalar (fwFibre Q d r) r η * mask r c w f z +
      fwRest (fwFibre Q d r) r c η w f z := by
  funext z
  let L := Q.filter (fun q => d q = r)
  have hd (q : ℕ) (hq : q ∈ L) : r * (q / r) = q :=
    Nat.mul_div_cancel' (hR q (mem_filter.mp hq).1 (mem_filter.mp hq).2).1
  have hi : Set.InjOn (fun q => q / r) (L : Set ℕ) := by
    intro q hq q' hq' he
    exact (hd q hq).symm.trans ((congrArg (r * ·) he).trans (hd q' hq'))
  rw [fwFrozen, fwScalar, fwRest, fwU, fwFibre, sum_image hi, sum_image hi, sum_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hc := (hR q (mem_filter.mp hq).1 (mem_filter.mp hq).2).2
  have hm := PDisp.M_crt hc c z w
  rw [hd q hq] at hm
  rw [hd q hq, fwMask_eq, fwMask_eq, hm, D]
  ring

lemma fwEnergy_summable {q : ℕ} {w : Point} {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    {A : ℝ} {f : Point → ℂ} (hf : ∀ z ∉ fwBox A, f z = 0) :
    Summable fun z => ‖fwAverage q w p f z‖ ^ 2 := by
  let V := (hp.toFinset ×ˢ fwBox A).image (fun kz => kz.2 - (kz.1 * (q:ℤ)) • turn w)
  refine summable_of_ne_finset_zero (s := V) fun z hz => ?_
  have he : fwAverage q w p f z = 0 := by
    rw [fwAverage, tsum_eq_sum (s := (∅ : Finset ℤ)), sum_empty]
    intro k _
    by_cases hk : p k = 0
    · rw [hk,zero_mul]
    have hn : shift q w k z ∉ fwBox A := by
      intro h
      exact hz (mem_image.mpr ⟨(k, shift q w k z), mem_product.mpr
        ⟨hp.mem_toFinset.mpr hk, h⟩, by simp [shift]⟩)
    rw [hf _ hn, mul_zero]
  simp [he]

lemma fwEnergy_add_box {q : ℕ} {w : Point} {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    {A : ℝ} {f g : Point → ℂ} (hf : ∀ z ∉ fwBox A, f z = 0) (hg : ∀ z ∉ fwBox A, g z = 0) :
    fwEnergy q w p (fun t => f t + g t) ≤ 2 * fwEnergy q w p f + 2 * fwEnergy q w p g := by
  have hfg : ∀ z ∉ fwBox A, f z + g z = 0 := fun z hz => by rw [hf z hz, hg z hz, zero_add]
  unfold fwEnergy
  have h₁ := (fwEnergy_summable (q := q) (w := w) hp hf).mul_left 2
  have h₂ := (fwEnergy_summable (q := q) (w := w) hp hg).mul_left 2
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_add h₂]
  refine (fwEnergy_summable (q := q) (w := w) hp (f := fun z => f z + g z)
    hfg).tsum_le_tsum (fun z => ?_) (h₁.add h₂)
  rw [fwAverage_add hp]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖fwAverage q w p f z‖ - ‖fwAverage q w p g z‖)]

lemma fwEnergy_nn (q : ℕ) (w : Point) (p : ℤ → ℂ) (f : Point → ℂ) :
    0 ≤ fwEnergy q w p f := tsum_nonneg fun _ => sq_nonneg _

lemma fwFrozen_restrict (Q I : Finset ℕ) (c : ℕ) (d : ℕ → ℕ) (W : Finset Point)
    (η : ℕ → ℂ) (p : ℤ → ℂ) (f : Point → ℂ) :
    (∑ r ∈ I, ∑ w ∈ W, fwEnergy r w p (fwFrozen Q c η d r w f)) ≤
      ∑ r ∈ Q.image d, ∑ w ∈ W, fwEnergy r w p (fwFrozen Q c η d r w f) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := I))
    (fun r _ _ => sum_nonneg fun w _ => fwEnergy_nn r w p _))
  refine le_of_eq (sum_subset inter_subset_left (fun r hr hn => ?_)).symm
  have hnot : r ∉ Q.image d := fun h => hn (mem_inter.mpr ⟨hr,h⟩)
  have he (w : Point) : fwFrozen Q c η d r w f = fun _ => 0 := by
    funext z
    refine sum_eq_zero fun q hq => ?_
    exact (hnot (mem_image.mpr ⟨q, mem_filter.mp hq⟩)).elim
  exact sum_eq_zero fun w _ => by simp [he w, fwEnergy, fwAverage]

theorem fwFrozen_direct (Q I : Finset ℕ) (c : ℕ) (W : Finset Point)
    (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1) (p : ℤ → ℂ) (f : Point → ℂ) :
    (∑ r ∈ I, ∑ w ∈ W, fwEnergy r w p (fwFrozen Q c η id r w f)) ≤
      ∑ r ∈ Q, ∑ w ∈ W, fwEnergy r w p (mask r c w f) := by
  refine (fwFrozen_restrict Q I c id W η p f).trans ?_
  rw [image_id]
  refine sum_le_sum fun r hr => sum_le_sum fun w _ => ?_
  have he : fwFrozen Q c η id r w f = fun z => η r * mask r c w f z := by
    funext z
    simp [fwFrozen, sum_filter, hr]
  rw [he, fwEnergy_scale]
  exact mul_le_of_le_one_left (fwEnergy_nn _ _ _ _) (pow_le_one₀ (norm_nonneg _) (hη _))

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
