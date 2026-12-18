import Conjectures.TriangleLogSaving.SF9.Sums

noncomputable section
open Finset
namespace SquareWindow

def amp (h : ℝ) (p : ℕ × ℕ) := min (h / (p.1:ℝ)^2) (1 / (p.2:ℝ))

def same (x : (ℕ × ℕ) × ℕ × ℕ) : Prop :=
  x.1.2*x.2.1^2 = x.2.2*x.1.1^2

def diagIndex (p : (ℕ × ℕ) × ℕ × ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  ((p.1.1*p.2.1, p.1.2*p.2.1^2),(p.1.1*p.2.2,p.1.2*p.2.2^2))

lemma amp_ge {h : ℝ} (hh : 0 ≤ h) (p : ℕ × ℕ) : 0 ≤ amp h p := by
  unfold amp
  positivity

lemma amp_scale (h : ℝ) (g m r : ℕ) :
    amp h (g*r,m*r^2) = amp h (g,m) * (1/(r:ℝ)^2) := by
  unfold amp
  dsimp only
  rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ 1 / (r:ℝ)^2)]
  push_cast
  rw [mul_pow, div_mul_div_comm, div_mul_div_comm, mul_one, one_mul]

lemma same_decompose {d e k l : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hk : 1 ≤ k)
    (h : k*e^2 = l*d^2) :
    ∃ g m r s : ℕ, 1 ≤ g ∧ 1 ≤ m ∧ 1 ≤ r ∧ 1 ≤ s ∧
      d = g*r ∧ k = m*r^2 ∧ e = g*s ∧ l = m*s^2 := by
  obtain ⟨g,r,s,_,hg,hr,hs,hco,rfl,rfl⟩ := factor_gcd hd he
  have hx : k * s^2 = l * r^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    calc
      _ = k * (g*s)^2 := by ring
      _ = l * (g*r)^2 := h
      _ = _ := by ring
  have hdv : r^2 ∣ k := (hco.pow 2 2).dvd_of_dvd_mul_right (by
    rw [hx]
    exact dvd_mul_left _ _)
  obtain ⟨m,hm⟩ := hdv
  rw [mul_comm] at hm
  have hmpos : 1 ≤ m := by
    by_contra! hneg
    rw [show m = 0 by omega, zero_mul] at hm
    omega
  refine ⟨g,m,r,s,hg,hmpos,hr,hs,rfl,hm,rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < r^2 by positivity)
  rw [← hx,hm]
  ring

def diagWeight (h : ℝ) (p : (ℕ × ℕ) × ℕ × ℕ) :=
  (amp h p.1)^2 * ((1/(p.2.1:ℝ)^2) * (1/(p.2.2:ℝ)^2))

lemma diag_factor {D N : ℕ} (h : ℝ) {x : (ℕ × ℕ) × ℕ × ℕ}
    (hx : x ∈ box D N ×ˢ box D N) (heq : same x) :
    ∃ p ∈ box D N ×ˢ box D D, diagIndex p = x ∧
      amp h x.1 * amp h x.2 ≤ diagWeight h p := by
  rcases x with ⟨⟨d,k⟩,e,l⟩
  obtain ⟨h1,h2⟩ := mem_product.mp hx
  obtain ⟨⟨hd,hd'⟩,hk,hk'⟩ := box_iff.mp h1
  obtain ⟨⟨he,he'⟩,_⟩ := box_iff.mp h2
  obtain ⟨g,m,r,s,hg,hm,hr,hs,rfl,rfl,rfl,rfl⟩ :=
    same_decompose (d:=d) (e:=e) (k:=k) (l:=l) hd he hk heq
  refine ⟨((g,m),r,s),mem_product.mpr ⟨box_iff.mpr ?_,box_iff.mpr ?_⟩,rfl,?_⟩
  · exact ⟨⟨hg,(Nat.le_mul_of_pos_right g hr).trans hd'⟩,
      hm,(Nat.le_mul_of_pos_right m (by positivity : 0 < r^2)).trans hk'⟩
  · exact ⟨⟨hr,(Nat.le_mul_of_pos_left r hg).trans hd'⟩,
      hs,(Nat.le_mul_of_pos_left s hg).trans he'⟩
  · unfold diagWeight
    dsimp only
    rw [amp_scale, amp_scale]
    exact le_of_eq (by ring)

lemma diag_bound {h : ℝ} (hh : 0 < h) (D N : ℕ)
    (S : Finset ((ℕ × ℕ) × ℕ × ℕ))
    (hS : S ⊆ box D N ×ˢ box D N) (he : ∀ x ∈ S, same x) :
    ∑ x ∈ S, amp h x.1 * amp h x.2 ≤ 32 * Real.sqrt h := by
  apply (sum_cover S (box D N ×ˢ box D D) _ (diagWeight h) diagIndex
    (fun p _ => by unfold diagWeight; positivity)
    (fun x hx => diag_factor h (hS hx) (he x hx))).trans
  let u := ∑ r ∈ Icc 1 D, (1/(r:ℝ)^2)
  have hu : u ≤ 2 := recip_sq_one D
  have hu₀ : 0 ≤ u := sum_nonneg fun _ _ => by positivity
  have hv : u*u ≤ 4 := by nlinarith
  rw [sum_product]
  calc
    _ = (∑ x ∈ box D N, (amp h x)^2) * (u*u) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      unfold u box
      rw [sum_product, sum_mul]
      simp only [diagWeight, mul_sum]
    _ ≤ (8 * Real.sqrt h) * 4 := by
      apply mul_le_mul _ hv (by positivity) (by positivity)
      unfold box
      rw [sum_product]
      exact double_sq_sum hh D N
    _ = _ := by ring

end SquareWindow
end
