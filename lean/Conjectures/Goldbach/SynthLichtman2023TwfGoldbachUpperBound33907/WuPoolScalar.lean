import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFamily

/-!
SPDX-License-Identifier: Apache-2.0
Wu three-mark switch, scalar inequality for five prime exponents.
Original proof by Tazocin with Codex assistance. The normalization follows
Tazocin's WeakChenUnrestrictedComplementMass (Goldbach-Proofs, Apache-2.0).
-/
noncomputable section
namespace WuChen.Pool
open Finset

theorem b_pos : 0 < b := by norm_num [b]
theorem b_lt_a : b < a := by norm_num [a, b]
theorem a_lt_one : a < 1 := by norm_num [a]

private def simplex : Set (Fin 5 → ℝ) :=
  {x | (∀ i, b ≤ x i) ∧ ∑ i, x i = 1}

private def score (x : Fin 5 → ℝ) : ℝ :=
  (1+15*∑ i, (x i - 1/5)^2) * ∏ i, x i

private theorem simplex_compact : IsCompact simplex := by
  have h : simplex = Set.Icc (fun _ : Fin 5 => b) (fun _ : Fin 5 => (1:ℝ)) ∩
      {x | ∑ i, x i = 1} := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      refine ⟨⟨hx,?_⟩,hs⟩
      intro i
      exact (single_le_sum (f := x) (fun j _ => b_pos.le.trans (hx j))
        (mem_univ i)).trans_eq hs
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [h]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

private def rest (i j : Fin 5) := (univ.erase i).erase j

private theorem two_sum {i j : Fin 5} (h : i ≠ j) (f : Fin 5 → ℝ) :
    ∑ k, f k = f i + f j + ∑ k ∈ rest i j, f k := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [rest,add_assoc,add_sum_erase _ _ hj,add_sum_erase _ _ (mem_univ i)]

private theorem two_prod {i j : Fin 5} (h : i ≠ j) (f : Fin 5 → ℝ) :
    ∏ k, f k = f i * f j * ∏ k ∈ rest i j, f k := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [rest,mul_assoc,mul_prod_erase _ _ hj,mul_prod_erase _ _ (mem_univ i)]

private def stage (x : Fin 5 → ℝ) (i j : Fin 5) (p : ℝ) :=
  p * (1 + 15 * ((x i+x j)^2 - (2/5)*(x i+x j) + 2/25 +
    (∑ k ∈ rest i j, (x k-1/5)^2)) - 30*p)

private theorem stage_eq {x y : Fin 5 → ℝ} {i j : Fin 5} (h : i ≠ j)
    (hs : y i+y j=x i+x j) (hr : ∀ k ∈ rest i j, y k = x k) :
    score y = stage x i j (y i * y j) * ∏ k ∈ rest i j, x k := by
  have he := sum_congr (s₁ := rest i j) rfl
    (fun k hk => congrArg (fun t : ℝ => (t-1/5)^2) (hr k hk))
  rw [score,two_sum h,two_prod h,he,prod_congr rfl hr,stage,← hs]
  ring

private theorem minimal_pair {x : Fin 5 → ℝ} (hx : x ∈ simplex)
    (hm : IsMinOn score simplex x) {i j : Fin 5} (h : i ≠ j)
    (u v : ℝ) (hu : b ≤ u) (hv : b ≤ v) (hs : u+v = x i + x j) :
    stage x i j (x i * x j) ≤ stage x i j (u*v) := by
  let y : Fin 5 → ℝ := fun k => if k=i then u else if k=j then v else x k
  have hi : y i = u := by simp [y]
  have hj : y j = v := by simp [y,h.symm]
  have hr : ∀ k ∈ rest i j, y k = x k := by
    intro k hk
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    simp [y,hkj,(mem_erase.mp hk).1]
  have hy : y ∈ simplex := by
    constructor
    · intro k
      unfold y
      split
      · exact hu
      split
      · exact hv
      exact hx.1 k
    · rw [two_sum h,hi,hj,hs,sum_congr rfl hr,← two_sum h]
      exact hx.2
  have hxy : score x ≤ score y := hm hy
  rw [stage_eq (x:=x) (y:=x) h rfl (fun _ _ => rfl),
    stage_eq h (by rw [hi,hj,hs]) hr,hi,hj] at hxy
  exact le_of_mul_le_mul_right hxy (prod_pos fun k _ => b_pos.trans_le (hx.1 k))

private theorem middle_impossible (x : Fin 5 → ℝ) (i j : Fin 5) (p q r : ℝ)
    (hpq : p < q) (hqr : q < r) (h₁ : stage x i j q ≤ stage x i j p)
    (h₂ : stage x i j q ≤ stage x i j r) : False := by
  let C := 1 + 15 * ((x i+x j)^2 - (2/5)*(x i+x j) + 2/25 +
    (∑ k ∈ rest i j, (x k-1/5)^2))
  change q * (C - 30*q) ≤ p * (C - 30*p) at h₁
  change q * (C - 30*q) ≤ r * (C - 30*r) at h₂
  have h₃ : C ≤ 30*(p+q) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hpq)
    linarith only [h₁]
  have h₄ : 30*(q+r) ≤ C := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hqr)
    linarith only [h₂]
  linarith only [h₃,h₄,hpq,hqr]

private theorem interior_equal {x : Fin 5 → ℝ} (hx : x ∈ simplex)
    (hm : IsMinOn score simplex x) (i j : Fin 5) (hi : b < x i) (hj : b < x j) :
    x i = x j := by
  by_contra h
  have hij : i ≠ j := fun e => h (congrArg x e)
  have hl := minimal_pair hx hm hij b (x i+x j-b) le_rfl (by linarith) (by ring)
  have hm2 : b ≤ (x i+x j)/2 := by linarith
  have hr := minimal_pair hx hm hij _ _ hm2 hm2 (by ring)
  apply middle_impossible x i j _ _ _ _ _ hl hr
  · nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj)]
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

private theorem boundary_value (m n : ℕ) (u : ℝ) (h : m+n=5)
    (hs : (m:ℝ)*b + n*u = 1) :
    1 ≤ 3125 * ((1 + 15 *((m:ℝ)*(b-1/5)^2 + n*(u-1/5)^2))* (b^m*u^n)) := by
  have hm : m ≤ 5 := by omega
  interval_cases m
  · have hn : n = 5 := by omega
    rw [hn] at hs ⊢
    have hu : u = 1/5 := by norm_num [b] at hs; linarith only [hs]
    norm_num [b,hu]
  · have hn : n = 4 := by omega
    rw [hn] at hs ⊢
    have hu : u = 53/250 := by norm_num [b] at hs; linarith only [hs]
    norm_num [b,hu]
  · have hn : n = 3 := by omega
    rw [hn] at hs ⊢
    have hu : u = 29/125 := by norm_num [b] at hs; linarith only [hs]
    norm_num [b,hu]
  · have hn : n = 2 := by omega
    rw [hn] at hs ⊢
    have hu : u = 34/125 := by norm_num [b] at hs; linarith only [hs]
    norm_num [b,hu]
  · have hn : n = 1 := by omega
    rw [hn] at hs ⊢
    have hu : u = 49/125 := by norm_num [b] at hs; linarith only [hs]
    norm_num [b,hu]
  · have hn : n = 0 := by omega
    rw [hn] at hs
    norm_num [b] at hs

private theorem score_minimum {x : Fin 5 → ℝ} (hx : x ∈ simplex)
    (hm : IsMinOn score simplex x) : 1 ≤ 3125 * score x := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, b < x i := by
    by_contra! h
    have he : x = fun _ => b := funext fun i => (h i).antisymm (hx.1 i)
    have hsum := hx.2
    rw [he] at hsum
    norm_num [b] at hsum
  let A : Finset (Fin 5) := univ.filter fun i => x i = b
  let B : Finset (Fin 5) := univ.filter fun i => ¬ x i = b
  have hcard : A.card+B.card=5 := by
    unfold A B
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have hu : ∀ j ∈ B, x j = x i := fun j hj =>
    interior_equal hx hm j i ((hx.1 j).lt_of_ne (Ne.symm (mem_filter.mp hj).2)) hi
  have he (f : ℝ → ℝ) :
      ∑ j, f (x j) = (A.card:ℝ) * f b + B.card * f (x i) := by
    have hr : ∑ j ∈ A, f (x j) = ∑ _ ∈ A, f b :=
      sum_congr rfl fun _ hj => congrArg f (mem_filter.mp hj).2
    have hs : ∑ j ∈ B, f (x j) = ∑ _ ∈ B, f (x i) :=
      sum_congr rfl fun _ hj => congrArg f (hu _ hj)
    rw [← sum_filter_add_sum_filter_not univ (fun j => x j = b),hr,hs,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hp : ∏ j, x j = b^A.card * x i^B.card := by
    have hr : ∏ j ∈ A, x j = ∏ _ ∈ A, b :=
      prod_congr rfl fun _ hj => (mem_filter.mp hj).2
    have hs : ∏ j ∈ B, x j = ∏ _ ∈ B, x i := prod_congr rfl hu
    rw [← prod_filter_mul_prod_filter_not univ (fun j => x j = b),hr,hs,
      prod_const,prod_const]
  rw [score, hp, he (fun u => (u-1/5)^2)]
  exact boundary_value _ _ _ hcard ((he id).symm.trans hx.2)

theorem simplex_bound (x : Fin 5 → ℝ) (hx : ∀ i, b ≤ x i) (hs : ∑ i, x i = 1) :
    1 ≤ 3125 * ((1 + 15*∑ i, (x i - 1/5)^2) * ∏ i, x i) := by
  have hx' : x ∈ simplex := ⟨hx,hs⟩
  have hc : Continuous score := by unfold score; fun_prop
  obtain ⟨u,hu,hum⟩ := simplex_compact.exists_isMinOn ⟨x,hx'⟩ hc.continuousOn
  exact (score_minimum hu hum).trans (mul_le_mul_of_nonneg_left (hum hx') (by norm_num))

theorem simplex_prod (x : Fin 5 → ℝ) (hx : ∀ i, b ≤ x i) (hs : ∑ i, x i = 1) :
    ∏ i, x i ≤ (1/5:ℝ)^5 := by
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) x
    (fun _ _ => zero_le_one) (by norm_num) (fun i _ => b_pos.le.trans (hx i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul,mul_one,hs,
    Real.rpow_one] at h
  have hp : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => b_pos.le.trans (hx i)
  have hr := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h 5
  rw [Real.rpow_inv_natCast_pow hp (by decide)] at hr
  norm_num at hr ⊢
  exact hr

def poly5 (x y z t : ℝ) : ℝ :=
  3125 * (1 + 15*((x-1/5)^2 + (y-1/5)^2 + (z-1/5)^2 +
    (t-1/5)^2 + (1-x-y-z-t-1/5)^2))

theorem five_bounds {x y z t : ℝ} (hx : b ≤ x) (hy : b ≤ y) (hz : b ≤ z) (ht : b ≤ t)
    (he : b ≤ 1-x-y-z-t) :
    3125 ≤ 1/(x*y*z*t*(1-x-y-z-t)) ∧
      1/(x*y*z*t*(1-x-y-z-t)) ≤ poly5 x y z t := by
  let f : Fin 5 → ℝ := ![x,y,z,t,1-x-y-z-t]
  have hf : ∀ i, b ≤ f i := by
    intro i
    fin_cases i <;> simp [f,hx,hy,hz,ht,he]
  have hs : ∑ i, f i = 1 := by simp [Fin.sum_univ_five, f]
  have hu := simplex_bound f hf hs
  have hl := simplex_prod f hf hs
  simp only [Fin.sum_univ_five,Fin.prod_univ_five] at hu hl
  change 1 ≤ 3125*((1+15*((x-1/5)^2+(y-1/5)^2+(z-1/5)^2+
    (t-1/5)^2+(1-x-y-z-t-1/5)^2))*(x*y*z*t*(1-x-y-z-t))) at hu
  change x*y*z*t*(1-x-y-z-t) ≤ (1/5:ℝ)^5 at hl
  have hp : 0 < x*y*z*t*(1-x-y-z-t) :=
    mul_pos (mul_pos (mul_pos (mul_pos (b_pos.trans_le hx) (b_pos.trans_le hy))
      (b_pos.trans_le hz)) (b_pos.trans_le ht)) (b_pos.trans_le he)
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hl]),
    (div_le_iff₀ hp).mpr (by rw [poly5,mul_assoc]; exact hu)⟩

def poly6 : ℝ := 1 / (b^5*(1-5*b))

private theorem combine {x y : ℝ} (hx : b ≤ x) (hy : b ≤ y) :
    b*(x+y-b) ≤ x*y := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem six_bound {x y z t u : ℝ} (hx : b ≤ x) (hy : b ≤ y) (hz : b ≤ z)
    (ht : b ≤ t) (hu : b ≤ u) (he : b ≤ 1-x-y-z-t-u) :
    1/(x*y*z*t*u*(1-x-y-z-t-u)) ≤ poly6 := by
  let e := 1-x-y-z-t-u
  have hb := b_pos
  have hz' := hb.trans_le hz
  have ht' := hb.trans_le ht
  have hu' := hb.trans_le hu
  have he' : 0 < e := hb.trans_le he
  apply one_div_le_one_div_of_le (by norm_num [b] : 0 < b^5*(1-5*b))
  have h₁ := combine hx hy
  have h₂ := combine (x:=x+y-b) (by linarith) hz
  have h₃ := combine (x:=x+y-b+z-b) (by linarith) ht
  have h₄ := combine (x:=x+y-b+z-b+t-b) (by linarith) hu
  have h₅ := combine (x:=x+y-b+z-b+t-b+u-b) (by linarith) he
  calc
    _ = b^4*(b*(x+y-b+z-b+t-b+u-b+e-b)) := by unfold e; ring
    _ ≤ b^4*((x+y-b+z-b+t-b+u-b)*e) := mul_le_mul_of_nonneg_left h₅ (by positivity)
    _ = b^3*(b*(x+y-b+z-b+t-b+u-b))*e := by ring
    _ ≤ b^3*((x+y-b+z-b+t-b)*u)*e := by gcongr
    _ = b^2*(b*(x+y-b+z-b+t-b))*u*e := by ring
    _ ≤ b^2*((x+y-b+z-b)*t)*u*e := by gcongr
    _ = b*(b*(x+y-b+z-b))*t*u*e := by ring
    _ ≤ b*((x+y-b)*z)*t*u*e := by gcongr
    _ = b*(x+y-b)*z*t*u*e := by ring
    _ ≤ x*y*z*t*u*e := by gcongr

def center : ℝ := 39/200
def base : ℝ := 1 - 3*center
def edge : ℝ := 1 - 3*a
def poly4 (x y z : ℝ) :=
  1/base + (x+y+z-3*center)/base^2 + (x+y+z-3*center)^2 / (base^2 * edge)

private theorem reciprocal_quad (d s e : ℝ) (hd : 0 < d) (he : 0 < e) (h : e ≤ d-s) :
    1/(d-s) ≤ 1/d + s/d^2 + s^2/(d^2*e) := by
  have hh := he.trans_le h
  calc
    _ = 1/d + s/d^2 + s^2/(d^2*(d-s)) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem four_bound {x y z : ℝ} (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) :
    1/(1-x-y-z) ≤ poly4 x y z := by
  rw [show 1-x-y-z = base - (x+y+z-3*center) by unfold base; ring]
  exact reciprocal_quad _ _ _ (by norm_num [base,center]) (by norm_num [edge,a])
    (by unfold base edge; linarith)

end WuChen.Pool
end
