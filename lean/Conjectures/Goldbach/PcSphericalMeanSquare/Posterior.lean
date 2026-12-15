import Conjectures.Goldbach.PcSphericalMeanSquare.Product2

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem av_right (t : ι → Finset α) (w : ι → α → ℝ) (f : (ι → α) → ℝ) (c : ℝ) :
    av t w (fun z => f z * c) = av t w f * c := by
  simp only [av,sum_mul,mul_assoc]

theorem av_sq {t : ι → Finset α} {w : ι → α → ℝ}
    (hn : ∀ z ∈ grid t, 0 ≤ wt w z) (hw : (∑ z ∈ grid t, wt w z) = 1)
    (f : (ι → α) → ℝ) : av t w f ^ 2 ≤ av t w (fun z => f z ^ 2) := by
  let a := av t w f
  have ht : av t w (fun z => 2*a*f z) ≤ av t w (fun z => f z^2 + a^2) :=
    av_le hn fun z _ => by nlinarith [sq_nonneg (f z - a)]
  rw [av_mul,av_add,av_const hw] at ht
  unfold a at ht
  linarith

def patch (A : Finset ι) (s r : ι → α) := fun i => if i ∈ A then s i else r i

theorem patch_mem {t : ι → Finset α} (A : Finset ι) {s r}
    (hs : s ∈ grid t) (hr : r ∈ grid t) : patch A s r ∈ grid t := by
  refine mem.mpr fun i => ?_
  unfold patch
  split
  · exact mem.mp hs i
  · exact mem.mp hr i

theorem av_swap (t : ι → Finset α) (v w : ι → α → ℝ) (A : Finset ι)
    (hv : ∀ i ∈ A, ∀ x ∈ t i, ∀ y ∈ t i, v i x * w i y = v i y * w i x)
    (f : (ι → α) → (ι → α) → ℝ) :
    av t v (fun r => av t w (f r)) =
      av t v (fun r => av t w (fun s => f (patch A s r) (patch A r s))) := by
  let swap := fun p : (ι → α) × (ι → α) => (patch A p.2 p.1,patch A p.1 p.2)
  have hm (p) (hp : p ∈ grid t ×ˢ grid t) : swap p ∈ grid t ×ˢ grid t :=
    mem_product.mpr ⟨patch_mem A (mem_product.mp hp).2 (mem_product.mp hp).1,
      patch_mem A (mem_product.mp hp).1 (mem_product.mp hp).2⟩
  have hi (p) : swap (swap p) = p := by
    ext i <;> by_cases h : i ∈ A <;> simp [swap,patch,h]
  have he (g : (ι → α) → (ι → α) → ℝ) : av t v (fun r => av t w (g r)) =
      ∑ p ∈ grid t ×ˢ grid t, wt v p.1 * wt w p.2 * g p.1 p.2 := by
    simp only [av,sum_product,mul_sum,mul_assoc]
  rw [he,he]
  refine sum_bij' (fun p _ => swap p) (fun p _ => swap p) hm hm (fun p _ => hi p)
    (fun p _ => hi p) ?_
  intro p hp
  change _ = wt v (swap p).1 * wt w (swap p).2 * f (swap (swap p)).1 (swap (swap p)).2
  rw [hi]
  congr 1
  unfold wt
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A
  · simp only [swap,patch,h,ite_true]
    exact hv i h _ (mem.mp (mem_product.mp hp).1 i) _ (mem.mp (mem_product.mp hp).2 i)
  · simp [swap,patch,h]

namespace Model

variable (m : Model ι)

def post (A : Finset ι) (z : Pair ι) (i : ι) (u : ℕ) :=
  if i ∈ A ∩ m.J ∧ m.mu i (z i) ≠ 0 then m.eW z i u / m.mu i (z i) else m.prob i u

omit [Fintype ι] in
theorem post_nn (A z i u) : 0 ≤ m.post A z i u := by
  unfold post
  split
  · exact div_nonneg (m.edge_nn ..) (m.mu_nn ..)
  · exact m.prob_nn ..

omit [Fintype ι] in
theorem post_one (A z i) : ∑ u ∈ m.plans i, m.post A z i u = 1 := by
  by_cases h : i ∈ A ∩ m.J ∧ m.mu i (z i) ≠ 0
  · simp only [post,ite_eq_left h,← sum_div]
    exact div_self h.2
  · simp only [post,ite_eq_right h,m.prob_one]

theorem postW_nn (A z) (r) (_ : r ∈ grid m.plans) : 0 ≤ wt (m.post A z) r :=
  prod_nonneg fun _ _ => m.post_nn ..

theorem postW_sum (A z) : ∑ r ∈ grid m.plans, wt (m.post A z) r = 1 :=
  weight_one (m.post_one A z)

omit [Fintype ι] in
theorem post_mul {A : Finset ι} (z) {i} (hi : i ∈ A) {u} (hu : u ∈ m.plans i) :
    m.mu i (z i) * m.post A z i u = m.eW z i u := by
  by_cases hj : i ∈ m.J
  · by_cases h : m.mu i (z i) = 0
    · rw [h,zero_mul]
      exact le_antisymm (m.edge_nn ..) (calc
        m.edge i u (z i) ≤ m.mu i (z i) :=
          single_le_sum (f := fun v => m.edge i v (z i)) (fun _ _ => m.edge_nn ..) hu
        _ = 0 := h)
    · rw [post,ite_eq_left ⟨mem_inter.mpr ⟨hi,hj⟩,h⟩,mul_div_cancel₀ _ h]
  · have hs (v) (hv : v ≠ (m.s i).r₀) : m.edge i v (z i) = 0 := by
      simp [edge,prob,hj,hv]
    rw [post,ite_eq_right (fun h => hj (mem_inter.mp h.1).2)]
    by_cases h : u = (m.s i).r₀
    · subst u
      simp only [prob,hj,ite_false,ite_true,mul_one]
      exact sum_eq_single_of_mem _ (m.center_mem i) (fun v _ hv => hs v hv)
    · simp [prob,hj,h,eW,hs u h]

omit [Fintype ι] in
theorem post_eq {A : Finset ι} {z w} (h : ∀ i ∈ A ∩ m.J, z i = w i) :
    m.post A z = m.post A w := by
  funext i u
  by_cases hi : i ∈ A ∩ m.J
  · simp only [post,eW,h i hi]
  · simp [post,hi]

theorem integrate (A : Finset ι) (f g : Plan ι → Pair ι → ℝ)
    (hf : ∀ r s z, (∀ i ∈ A, r i = s i) → f r z = f s z)
    (hg : ∀ r s z, (∀ i ∉ A, r i = s i) → g r z = g s z) :
    m.joint (fun r z => g r z * f r z) =
      m.joint (fun r z => g r z * av m.plans (m.post A z) (fun s => f s z)) := by
  rw [m.joint_alt,m.joint_alt]
  refine sum_congr rfl fun z _ => ?_
  have hv (i) (hi : i ∈ A) (x) (hx : x ∈ m.plans i) (y) (hy : y ∈ m.plans i) :
      m.eW z i x * m.post A z i y = m.eW z i y * m.post A z i x := by
    rw [← m.post_mul z hi hx,← m.post_mul z hi hy,mul_right_comm]
  have h := av_swap m.plans (m.eW z) (m.post A z) A hv (fun r _ => g r z * f r z)
  have he (r s) : g (patch A s r) z * f (patch A s r) z = g r z * f s z := by
    rw [hg (patch A s r) r z (fun i hi => ite_eq_right hi),hf (patch A s r) s z (fun i hi => ite_eq_left hi)]
  simpa only [he,av_const (m.postW_sum A z),av_mul] using h

theorem integrate_one (A : Finset ι) (f : Plan ι → Pair ι → ℝ)
    (hf : ∀ r s z, (∀ i ∈ A, r i = s i) → f r z = f s z) :
    m.joint f = av m.states m.mu (fun z => av m.plans (m.post A z) (fun r => f r z)) := by
  have ht := m.integrate A f (fun _ _ => 1) hf (fun _ _ _ _ => rfl)
  simp only [one_mul] at ht
  exact ht.trans (m.marginal _)

end Model
end
end SphMS.SpherePC
