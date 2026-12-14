import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleCost
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Fejer

/- Exchange the directions of a cube and enlarge a symmetric interval
to a union of translates. The latter operation will only be applied to
nonnegative row averages. -/
namespace GBDiag.Schedule
open Finset
open scoped BigOperators
noncomputable section

def mean (N : ℕ) (d : ℤ) (g : ℤ → ℝ) : ℝ :=
  𝔼 x ∈ seg N, 𝔼 y ∈ seg N, g (d * (y - x))

theorem mean_congr (N : ℕ) (d : ℤ) {f g : ℤ → ℝ}
    (h : ∀ x, f x = g x) : mean N d f = mean N d g := by
  rw [funext h]

theorem mean_neg (N : ℕ) (d : ℤ) (g : ℤ → ℝ) : mean N (-d) g = mean N d g := by
  unfold mean
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by
    rw [neg_mul, ← mul_neg, neg_sub]

theorem mean_comm (P Q : ℕ) (a b : ℤ) (g : ℤ → ℤ → ℝ) :
    mean P a (fun u => mean Q b (g u)) =
      mean Q b (fun v => mean P a (fun u => g u v)) := by
  unfold mean
  conv_lhs =>
    enter [2, x]
    rw [expect_comm (seg P) (seg Q)]
  rw [expect_comm (seg P) (seg Q)]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm (seg Q) (seg P)]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

def tile (H P Q N : ℕ) (f : ℤ → ℝ) (a b c : ℤ) : ℝ :=
  mean P a fun u => mean Q b fun v => mean N c (cube H f u v)

theorem tile_nonneg {H : ℕ} {f : ℤ → ℝ} (hf : ∀ x ∉ seg H, f x = 0)
    (P Q N : ℕ) (a b c : ℤ) : 0 ≤ tile H P Q N f a b c := by
  refine expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
  exact Bessel.row_nonneg H N c _ (support_quad hf _ _)

theorem tile_neg (H P Q N : ℕ) (f : ℤ → ℝ) (a b c : ℤ) :
    tile H P Q N f (-a) (-b) (-c) = tile H P Q N f a b c := by
  simp only [tile, mean_neg]

private theorem cube_swap (H : ℕ) (f : ℤ → ℝ) (u v z : ℤ) :
    cube H f u v z = cube H f u z v := by
  refine expect_congr rfl fun x _ => ?_
  unfold quad
  simp only [add_left_comm, add_comm]
  ring

private theorem cube_flip (H : ℕ) (f : ℤ → ℝ) (u v z : ℤ) :
    cube H f u v z = cube H f v u z := by
  refine expect_congr rfl fun x _ => ?_
  unfold quad
  simp only [add_left_comm, add_comm]
  ring

theorem tile_swap (H P Q N : ℕ) (f : ℤ → ℝ) (a b c : ℤ) :
    tile H P Q N f a b c = tile H P N Q f a c b := by
  refine mean_congr P a fun u => ?_
  rw [mean_comm]
  exact mean_congr _ _ fun z => mean_congr _ _ fun v => cube_swap H f u v z

theorem tile_flip (H P Q N : ℕ) (f : ℤ → ℝ) (a b c : ℤ) :
    tile H P Q N f a b c = tile H Q P N f b a c := by
  unfold tile
  rw [mean_comm]
  exact mean_congr _ _ fun v => mean_congr _ _ fun u => mean_congr _ _ fun z => cube_flip H f u v z

theorem tile_reverse (H P Q N : ℕ) (f : ℤ → ℝ) (a b c : ℤ) :
    tile H P Q N f a b c = tile H N Q P f c b a := by
  rw [tile_swap, tile_flip, tile_swap]

private theorem broaden_one (Y : ℕ) (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x)
    {i : ℕ} (hi : i ≤ Y) :
    (𝔼 g ∈ rad Y, f g) ≤ 2 * 𝔼 g ∈ rad (2*Y), f (i+g) := by
  have hs : (∑ g ∈ rad Y, f g) ≤ ∑ g ∈ rad (2*Y), f (i+g) := by
    let tr : ℤ → ℤ := fun g => g - i
    have sub : (rad Y).image tr ⊆ rad (2*Y) := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
      obtain ⟨hl, hu⟩ := mem_Icc.mp hg
      unfold tr
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      _ = ∑ g ∈ (rad Y).image tr, f (i+g) := by
        rw [sum_image (show Set.InjOn tr (rad Y) from fun _ _ _ _ h => sub_left_injective h)]
        exact sum_congr rfl fun x _ => by simp [tr]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hf _
  have h₁ : 0 < ((rad Y).card:ℝ) := by exact_mod_cast (rad_ne _).card_pos
  have h₂ : 0 < ((rad (2*Y)).card:ℝ) := by exact_mod_cast (rad_ne _).card_pos
  have hle : ((rad (2*Y)).card:ℝ) ≤ 2 * (rad Y).card := by
    exact_mod_cast (show (rad (2*Y)).card ≤ 2 * (rad Y).card by
      rw [rad, rad, Int.card_Icc, Int.card_Icc]; omega)
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← mul_div_assoc, div_le_div_iff₀ h₁ h₂]
  calc
    _ ≤ (∑ g ∈ rad (2*Y), f (i+g)) * (2 * (rad Y).card) :=
      mul_le_mul hs hle h₂.le (sum_nonneg fun _ _ => hf _)
    _ = _ := by ring

theorem broaden {B Y : ℕ} (hB : 0 < B) (hY : 2*B ≤ Y)
    (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 g ∈ rad Y, f g) ≤ 2 * 𝔼 g ∈ rad (2*Y), 𝔼 i ∈ band B, f (i+g) := by
  rw [expect_comm (rad (2*Y)), mul_expect]
  refine le_expect (band_ne hB) fun i hi => ?_
  exact broaden_one Y f hf ((mem_Ico.mp hi).2.le.trans hY)

end
end GBDiag.Schedule
