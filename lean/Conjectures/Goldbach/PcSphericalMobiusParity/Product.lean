import Mathlib

open Finset Function
noncomputable section
namespace SpherePC

variable {ι α β : Type} [Fintype ι] [DecidableEq ι]

def grid (t : ι → Finset α) := Fintype.piFinset t

theorem mem {t : ι → Finset α} {z : ι → α} :
    z ∈ grid t ↔ ∀ j, z j ∈ t j := Fintype.mem_piFinset

theorem upd {t : ι → Finset α} {z : ι → α} {i : ι} {u : α}
    (hz : z ∈ grid t) (hu : u ∈ t i) : update z i u ∈ grid t := by
  refine mem.mpr fun j => ?_
  by_cases h : j = i
  · subst j; simpa
  · rw [update_of_ne h]; exact mem.mp hz j

def wt (w : ι → α → ℝ) (z : ι → α) := ∏ i, w i (z i)

def av (t : ι → Finset α) (w : ι → α → ℝ) (f : (ι → α) → ℝ) :=
  ∑ z ∈ grid t, wt w z * f z

theorem weight_sum (t : ι → Finset α) (w : ι → α → ℝ) :
    (∑ z ∈ grid t, wt w z) = ∏ i, ∑ a ∈ t i, w i a :=
  (prod_univ_sum t w).symm

theorem weight_one {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ i, ∑ a ∈ t i, w i a = 1) : (∑ z ∈ grid t, wt w z) = 1 := by
  rw [weight_sum]
  exact prod_eq_one fun i _ => hw i

theorem wt_nn {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ i, ∀ a ∈ t i, 0 ≤ w i a) {z : ι → α} (hz : z ∈ grid t) : 0 ≤ wt w z :=
  prod_nonneg fun i _ => hw i _ (mem.mp hz i)

theorem av_le {t : ι → Finset α} {w : ι → α → ℝ}
    (hw : ∀ z ∈ grid t, 0 ≤ wt w z) {f g : (ι → α) → ℝ}
    (h : ∀ z ∈ grid t, f z ≤ g z) : av t w f ≤ av t w g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (hw z hz)

theorem av_const {t : ι → Finset α} {w : ι → α → ℝ} (hw : (∑ z ∈ grid t, wt w z) = 1)
    (c : ℝ) : av t w (fun _ => c) = c := by rw [av,← sum_mul,hw,one_mul]

theorem av_mul (t : ι → Finset α) (w : ι → α → ℝ) (c : ℝ) (f : (ι → α) → ℝ) :
    av t w (fun z => c * f z) = c * av t w f := by
  rw [av,av,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem av_add (t : ι → Finset α) (w : ι → α → ℝ) (f g : (ι → α) → ℝ) :
    av t w (fun z => f z + g z) = av t w f + av t w g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_prod (t : ι → Finset α) (w g : ι → α → ℝ) :
    av t w (fun z => ∏ i, g i (z i)) = ∏ i, ∑ u ∈ t i, w i u * g i u := by
  rw [prod_univ_sum t (fun i a => w i a * g i a)]
  simp only [av,wt,prod_mul_distrib,grid]

theorem wt_swap (w : ι → α → ℝ) (z : ι → α) (i : ι) (u : α) :
    wt w z * w i u = wt w (update z i u) * w i (z i) := by
  unfold wt
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
    (fun j => w j (update z i u j)) (mem_univ i),update_self,mul_right_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

theorem raw_resample (t : ι → Finset α) (w : ι → α → ℝ) (i : ι)
    (f : (ι → α) → ℝ) :
    av t w (fun z => ∑ u ∈ t i, w i u * f (update z i u)) = (∑ u ∈ t i, w i u) * av t w f := by
  let swap := fun x : (ι → α) × α => (update x.1 i x.2,x.1 i)
  have hs (x) (hx : x ∈ grid t ×ˢ t i) : swap x ∈ grid t ×ˢ t i :=
    mem_product.mpr ⟨upd (mem_product.mp hx).1 (mem_product.mp hx).2,
      mem.mp (mem_product.mp hx).1 i⟩
  have hi (x) : swap (swap x) = x := by simp [swap]
  calc
    _ = ∑ x ∈ grid t ×ˢ t i, wt w x.1 * w i x.2 * f (update x.1 i x.2) := by
      simp only [sum_product,av,mul_sum,mul_assoc]
    _ = ∑ x ∈ grid t ×ˢ t i, wt w x.1 * w i x.2 * f x.1 := by
      refine sum_bij' (fun x _ => swap x) (fun x _ => swap x) hs hs
        (fun x _ => hi x) (fun x _ => hi x) (fun x _ => ?_)
      exact congrArg (· * f (update x.1 i x.2)) (wt_swap w x.1 i x.2)
    _ = (∑ u ∈ t i, w i u) * av t w f := by
      rw [sum_product,av,mul_sum]
      apply sum_congr rfl
      intro z _
      dsimp only
      rw [← sum_mul,← mul_sum]
      ring

theorem resample (t : ι → Finset α) (w : ι → α → ℝ) (i : ι)
    (hw : ∑ u ∈ t i, w i u = 1) (f : (ι → α) → ℝ) :
    av t w (fun z => ∑ u ∈ t i, w i u * f (update z i u)) = av t w f := by
  rw [raw_resample t w i f,hw,one_mul]

theorem av_slice {t : ι → Finset α} {w : ι → α → ℝ} {i : ι}
    (hn : ∀ z ∈ grid t, 0 ≤ wt w z) (hw : ∑ u ∈ t i, w i u = 1)
    {f g : (ι → α) → ℝ}
    (h : ∀ z ∈ grid t, (∑ u ∈ t i, w i u * f (update z i u)) ≤
      ∑ u ∈ t i, w i u * g (update z i u)) : av t w f ≤ av t w g := by
  rw [← resample t w i hw f,← resample t w i hw g]
  exact av_le hn h

theorem grid_map {t : ι → Finset α} {s : ι → Finset β}
    (a : ι → α → β) (b : ι → β → α)
    (ha : ∀ i, ∀ x ∈ t i, a i x ∈ s i) (hb : ∀ i, ∀ y ∈ s i, b i y ∈ t i)
    (hab : ∀ i, ∀ x ∈ t i, b i (a i x) = x) (hba : ∀ i, ∀ y ∈ s i, a i (b i y) = y)
    {f : (ι → α) → ℝ} {g : (ι → β) → ℝ}
    (he : ∀ z ∈ grid t, f z = g (fun i => a i (z i))) :
    (∑ z ∈ grid t, f z) = ∑ z ∈ grid s, g z :=
  sum_bij' (fun z _ i => a i (z i)) (fun z _ i => b i (z i))
    (fun _ hz => mem.mpr fun i => ha i _ (mem.mp hz i))
    (fun _ hz => mem.mpr fun i => hb i _ (mem.mp hz i))
    (fun _ hz => funext fun i => hab i _ (mem.mp hz i))
    (fun _ hz => funext fun i => hba i _ (mem.mp hz i)) he

theorem pair_sum (t s : ι → Finset α) (f : (ι → α) → (ι → α) → ℝ) :
    (∑ z ∈ grid (fun i => t i ×ˢ s i), f (fun i => (z i).1) (fun i => (z i).2)) =
      ∑ x ∈ grid t, ∑ y ∈ grid s, f x y := by
  rw [← sum_product']
  exact sum_bij' (fun z _ => (fun i => (z i).1, fun i => (z i).2))
    (fun xy _ i => (xy.1 i,xy.2 i))
    (fun _ hz => mem_product.mpr ⟨mem.mpr fun i => (mem_product.mp (mem.mp hz i)).1,
      mem.mpr fun i => (mem_product.mp (mem.mp hz i)).2⟩)
    (fun _ hz => mem.mpr fun i => mem_product.mpr
      ⟨mem.mp (mem_product.mp hz).1 i,mem.mp (mem_product.mp hz).2 i⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end SpherePC
