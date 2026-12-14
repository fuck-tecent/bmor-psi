import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Kernel
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry

/-!
# Choosing the aspect ratio after fixing the progression

This lets us place every prescribed difference well inside the
overlap of the two boxes. It also controls the bilinear weights.
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

def size (f : Profile) : ℝ :=
  ht (f.A-f.B) + geoConst K * ht ((f.m:O)*f.L)*2 +
    geoConst K * ht (2*(f.m:O)^2) * (geoConst K *2*2)

lemma val_height (f : Profile) {a : O × O} (hy : 0 < Y) (ha : a ∈ square Y) :
    ht (shift f a) ≤ size f * ((Y:ℝ)*Y) := by
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hk : 0 ≤ geoConst K := (geoConst_pos K).le
  have hs : ht (a.1+a.2) ≤ 2*(Y:ℝ) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    linarith [ht_add_le a.1 a.2,mem_cube.mp h₁,mem_cube.mp h₂]
  have h₀ : ht (f.A-f.B) ≤ ht (f.A-f.B) * ((Y:ℝ)*Y) :=
    le_mul_of_one_le_right (ht_nonneg _) (one_le_mul_of_one_le_of_one_le hy' hy')
  have h₁ : ht ((f.m:O)*f.L*(a.1+a.2)) ≤
      geoConst K * ht ((f.m:O)*f.L)*2 * ((Y:ℝ)*Y) := by
    refine (ht_mul_le _ _).trans ?_
    rw [mul_assoc _ 2]
    exact mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) hy') (by norm_num))) (mul_nonneg hk (ht_nonneg _))
  have h₂ : ht (2*(f.m:O)^2*(a.1+a.2)^2) ≤
      geoConst K * ht (2*(f.m:O)^2) * (geoConst K*2*2) * ((Y:ℝ)*Y) := by
    refine (ht_mul_le _ _).trans ?_
    rw [mul_assoc _ (geoConst K * 2 * 2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk (ht_nonneg _))
    rw [sq]
    refine (ht_mul_le _ _).trans ?_
    calc
      _ ≤ geoConst K * (2*(Y:ℝ)) * (2*(Y:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hk) hs (ht_nonneg _) (by positivity)
      _ = _ := by ring
  unfold shift Profile.val size
  rw [add_mul,add_mul]
  exact (ht_add_le _ _).trans
    (add_le_add ((ht_add_le _ _).trans (add_le_add h₀ h₁)) h₂)

def Short (f : Profile) (X Y : ℕ) (ε : ℝ) : Prop :=
  ∀ a ∈ square Y, ht (shift f a) ≤ ε*(X:ℝ) ∧ 1/2 ≤ smooth X a

theorem short_aspect (f : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ Y : ℕ, 0 < Y → Short f (D*(Y*Y)) Y ε := by
  obtain ⟨D,hd⟩ := exists_nat_gt (max (size f / ε) (2*geoConst K))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hd
  have hg := geoConst_pos K
  have hd' : 0 < D := by exact_mod_cast (by linarith : (0:ℝ) < D)
  refine ⟨D,hd',?_⟩
  intro Y hy a ha
  constructor
  · refine (val_height f hy ha).trans ?_
    push_cast
    rw [← mul_assoc ε,mul_comm ε]
    exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp h₁).le (by positivity)
  · obtain ⟨hx,hy'⟩ := mem_product.mp ha
    have hb := (ht_mul_le _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (mem_cube.mp hx) hg.le) (mem_cube.mp hy')
      (ht_nonneg _) (by positivity))
    unfold smooth bump center
    rw [Int.cast_zero,zero_mul,sub_zero]
    apply le_max_of_le_right
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    push_cast
    have hw := mul_le_mul_of_nonneg_right h₂.le (show (0:ℝ) ≤ (Y:ℝ)*Y by positivity)
    exact hb.trans (by linarith only [hw])

end SLEis
end
