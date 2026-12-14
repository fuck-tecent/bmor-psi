import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ReflectedWeight
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ZoneBounds

/-! Reindex the two orientations by the same center. Only the negative
orientation requires restricting the partner to the original interval. -/

noncomputable section
namespace ShortAP
open Finset Decouple Directional
open scoped BigOperators

namespace RefJoin
variable {q X a b N₀ : ℕ} [NeZero q] {E : Finset ℕ} {z : ZMod q}

private theorem flip_sum {J M : Finset ℤ} {N : ℤ} (g : ℤ → ℝ)
    (h : ∀ x ∈ J, N-x ∈ M) (hz : ∀ y ∈ M, N-y ∉ J → g y = 0) :
    (∑ y ∈ M, g y) = ∑ x ∈ J, g (N-x) := by
  have hs : J.image (fun x => N-x) ⊆ M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact h x hx
  rw [← sum_subset hs, sum_image (by intro i _ j _ hij; dsimp at hij; omega)]
  intro y hy he
  exact hz y hy fun hn => he (mem_image.mpr ⟨N-y, hn, sub_sub_cancel N y⟩)

private theorem average_change
    (hp : Zone X (intE E) (Jp X b z) (Jm X a b N₀)) (hZ : 0 < Z X)
    (g : ℕ × ℕ → ℝ) (u v : ℤ → ℤ → ℝ)
    (he : ∀ N ∈ E, ∀ n ∈ I X b, g (N,n) = u N (coord X (N,n) z) +
      v N ((N:ℤ) - coord X (N,n) z))
    (hz : ∀ N ∈ E, ∀ y ∈ Jm X a b N₀, (N:ℤ)-y ∉ Jp X b z → v N y = 0) :
    (𝔼 ω ∈ windows X b E, g ω) = Z X / (I X b).card *
      ((𝔼 N ∈ intE E, (∑ x ∈ Jp X b z, u N x) / Z X) +
       (𝔼 N ∈ intE E, (∑ y ∈ Jm X a b N₀, v N y) / Z X)) := by
  rw [windows, expect_product, ← expect_add_distrib, mul_expect, intE,
    expect_image ((Nat.cast_injective (R := ℤ)).injOn)]
  apply expect_congr rfl
  intro N hN
  have hN' : (N:ℤ) ∈ intE E := mem_image_of_mem _ hN
  have hi : Set.InjOn (fun n : ℕ => (n:ℤ) + (W X : ℤ) * z.val) ↑(I X b) := by
    intro i _ j _ hij
    exact Int.natCast_inj.mp (add_right_cancel hij)
  rw [flip_sum (v N) (hp.cover N hN') (hz N hN), Finset.expect_eq_sum_div_card,
    sum_congr rfl (he N hN), sum_add_distrib, Jp, sum_image hi, sum_image hi, ← add_div]
  unfold coord
  rw [div_mul_div_comm, mul_comm (Z X), mul_div_mul_right _ _ hZ.ne']

private theorem sum_term {d r s : ℕ} (A : Vec d → Fin r → ℤ)
    (B : Vec d → Fin s → ℤ) (ν : ℤ → ℝ)
    (mask : Vec d → Prop) [DecidablePred mask] (l : Vec d) (ω : ℕ × ℕ)
    (J : Finset ℤ) (hx : coord X ω z ∈ J) :
    (if mask l then (wt X ν ω z - 1) *
      (∏ i, winFactor X ω z (A l i)) * (∏ i, winFactor X ω z (B l i)) else 0) =
      target A B (W X) ν (f X) l (coord X ω z) *
        partner X A B ν true mask (fun _ => True) l ((ω.1 : ℤ) - coord X ω z) +
      target (-A) (-B) (W X) ν (f X) l ((ω.1 : ℤ) - coord X ω z) *
        partner X (-A) (-B) ν false mask (fun x => x ∈ J) l
          ((ω.1 : ℤ) - ((ω.1 : ℤ) - coord X ω z)) := by
  by_cases hm : mask l
  · simp only [hm, ite_true, target, partner, sub_sub_cancel, hx, and_self,
      Bool.false_eq_true, ite_false, wt, winFactor, prod_mul_distrib,
      Pi.neg_apply, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    ring
  · simp [partner, hm]

end RefJoin

open RefJoin
theorem reflected_window {q X C a b N₀ : ℕ} [NeZero q] {E : Finset ℕ}
    {ν : ℤ → ℝ} {ε : ℝ} {d r s : ℕ}
    {A : Vec d → Fin r → ℤ} {B : Vec d → Fin s → ℤ}
    (hs : Sample X C q a b N₀ E) (hH : 100 * H X ≤ X)
    (hν : Sieve X ν) (hε : 0 < ε) (z : ZMod q)
    (hA : ∀ l ∈ box d q, ∀ i, |A l i| ≤ 10 * (q : ℤ))
    (hB : ∀ l ∈ box d q, ∀ i, |B l i| ≤ 10 * (q : ℤ))
    (hp : Reflected q X A B ν (intE E) (Jp X b z) (Jm X a b N₀) ε)
    (hm : Reflected q X (-A) (-B) ν (intE E) (Jm X a b N₀) (Ym X b) ε)
    (mask : Vec d → Prop) [DecidablePred mask]
    (hn : ∀ l ∈ box d q, mask l → nice A B l) :
    |(𝔼 l ∈ box d q, 𝔼 ω ∈ windows X b E,
      if mask l then (wt X ν ω z - 1) *
        (∏ i, winFactor X ω z (A l i)) * (∏ i, winFactor X ω z (B l i))
      else 0)| ≤ 60*ε := by
  have hp' := hs.zoneP hH z
  have hm' := hs.zoneM hH
  have hz := Z_pos hs hH
  let u (l : Vec d) (N x : ℤ) := target A B (W X) ν (f X) l x *
    partner X A B ν true mask (fun _ => True) l (N-x)
  let v (l : Vec d) (N y : ℤ) := target (-A) (-B) (W X) ν (f X) l y *
    partner X (-A) (-B) ν false mask (fun x => x ∈ Jp X b z) l (N-y)
  have he (l : Vec d) :
      (𝔼 ω ∈ windows X b E, if mask l then (wt X ν ω z - 1) *
        (∏ i, winFactor X ω z (A l i)) * (∏ i, winFactor X ω z (B l i)) else 0) =
      Z X / (I X b).card *
        ((𝔼 N ∈ intE E, (∑ x ∈ Jp X b z, u l N x) / Z X) +
         (𝔼 N ∈ intE E, (∑ y ∈ Jm X a b N₀, v l N y) / Z X)) := by
    apply average_change hp' hz _ (u l) (v l)
    · intro N _ n hn'
      have hx : coord X (N,n) z ∈ Jp X b z := mem_image_of_mem _ hn'
      exact sum_term A B ν mask l (N,n) (Jp X b z) hx
    · intro N _ y _ hy
      simp [v, partner, hy]
  have hA' : ∀ l ∈ box d q, ∀ i, |(-A) l i| ≤ 10 * (q : ℤ) := by
    simpa only [Pi.neg_apply, abs_neg] using hA
  have hB' : ∀ l ∈ box d q, ∀ i, |(-B) l i| ≤ 10 * (q : ℤ) := by
    simpa only [Pi.neg_apply, abs_neg] using hB
  have h₁ := partner_bound hs hH hν hp hp'.boundsY hA hB true mask hn (fun _ => True)
  have h₂ := partner_bound hs hH hν hm hm'.boundsY hA' hB' false mask
    (fun l hl h => nice_negate (hn l hl h)) (fun x => x ∈ Jp X b z)
  have h₀ : 0 ≤ Z X / (I X b).card := div_nonneg hz.le (by positivity)
  rw [expect_congr rfl (fun l _ => he l), ← mul_expect, expect_add_distrib,
    abs_mul, abs_of_nonneg h₀]
  apply le_trans (b := 30 * (ε + ε))
  · exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₀).trans
      (mul_le_mul_of_nonneg_right (hs.Z_div_I_le hH) (add_nonneg hε.le hε.le))
  · exact le_of_eq (by ring)

end ShortAP
