import Mathlib

namespace Mgn
noncomputable def phi (u v t : ℝ) := max (u*t) (-v*t)
def fit {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) (C : Fin m → Fin n → ℝ) :=
  (∀ i j, 0 ≤ C i j) ∧ (∀ i, (∑ j, C i j)=r i) ∧ (∀ j, (∑ i, C i j)=c j)
def data {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ) :=
  0 < m ∧ 0 < n ∧ (∑ i, r i)=(∑ j, c j) ∧ (∀ i, 0 < r i ∧ 0 < A i) ∧ (∀ j, 0 < c j ∧ 0 < B j)
def margin {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ) (P : ℝ → ℝ) (C : Fin m → Fin n → ℝ) (d : ℝ) :=
  let F := fun (x : Fin m → ℝ) (y : Fin n → ℝ) =>
    (∑ i, A i*P (1-x i))+(∑ j, B j*P (y j))+(∑ i, ∑ j, C i j*P (y j-x i))
  ∀ x y, d*((∑ i, r i*|x i|)+(∑ j, c j*|y j|)) ≤ F x y-F 0 0
noncomputable def mass {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m)) := ∑ i ∈ S, w i
noncomputable def bit {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ S then 1 else 0
end Mgn


namespace Mgn

private noncomputable def prodFlow {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ)
    (i : Fin m) (j : Fin n) : ℝ := r i * c j / ∑ k, r k

private theorem flow_scale {x s : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) : x*s/s = x := by
  by_cases h : s = 0
  · have := le_antisymm (show x ≤ 0 by simpa [h] using hs) hx
    simp [this]
  exact mul_div_cancel_right₀ x h

private theorem prodFlow_fit {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (he : (∑ i, r i) = ∑ j, c j) :
    fit r c (prodFlow r c) := by
  have hs : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr i
  refine ⟨fun i j => div_nonneg (mul_nonneg (hr i) (hc j)) hs, ?_, ?_⟩
  · intro i
    simp only [prodFlow, ← Finset.sum_div, ← Finset.mul_sum, ← he]
    exact flow_scale (hr i) (Finset.single_le_sum (fun k _ => hr k) (Finset.mem_univ i))
  · intro j
    simp only [prodFlow, ← Finset.sum_div, ← Finset.sum_mul, he]
    rw [mul_comm]
    exact flow_scale (hc j) (Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ j))

private theorem flow_ordered {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ)
    (h : data r A c B) (S : Finset (Fin m)) (T : Finset (Fin n))
    (hle : mass r S ≤ mass c T) :
    ∃ C, fit r c C ∧ ∀ i j, i ∈ S → j ∉ T → C i j = 0 := by
  have hr := fun i => (h.2.2.2.1 i).1.le
  have hc := fun j => (h.2.2.2.2 j).1.le
  have hs : 0 ≤ mass r S := Finset.sum_nonneg (fun i _ => hr i)
  let a := mass r S / mass c T
  have ha : 0 ≤ a := div_nonneg hs (hs.trans hle)
  have ha' : a ≤ 1 := div_le_one_of_le₀ hle (hs.trans hle)
  let r₁ := fun i => if i ∈ S then r i else 0
  let c₁ := fun j => if j ∈ T then a*c j else 0
  have hr₁ (i) : 0 ≤ r₁ i ∧ r₁ i ≤ r i := by
    dsimp [r₁]
    split <;> simp [hr i]
  have hc₁ (j) : 0 ≤ c₁ j ∧ c₁ j ≤ c j := by
    dsimp [c₁]
    split
    · exact ⟨mul_nonneg ha (hc j), mul_le_of_le_one_left (hc j) ha'⟩
    · exact ⟨le_rfl,hc j⟩
  have he : (∑ i, r₁ i) = ∑ j, c₁ j := by
    simp only [r₁, c₁, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum]
    change mass r S = mass r S / mass c T * mass c T
    rw [div_mul_eq_mul_div,flow_scale hs hle]
  have hfit := prodFlow_fit r₁ c₁ (fun i => (hr₁ i).1) (fun j => (hc₁ j).1) he
  have hfit' := prodFlow_fit (fun i => r i-r₁ i) (fun j => c j-c₁ j)
    (fun i => sub_nonneg.mpr (hr₁ i).2) (fun j => sub_nonneg.mpr (hc₁ j).2)
    (by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, he, h.2.2.1])
  refine ⟨fun i j => prodFlow r₁ c₁ i j +
      prodFlow (fun i => r i-r₁ i) (fun j => c j-c₁ j) i j, ⟨?_,?_,?_⟩,?_⟩
  · exact fun i j => add_nonneg (hfit.1 i j) (hfit'.1 i j)
  · intro i
    rw [Finset.sum_add_distrib, hfit.2.1 i, hfit'.2.1 i, add_sub_cancel]
  · intro j
    rw [Finset.sum_add_distrib, hfit.2.2 j, hfit'.2.2 j, add_sub_cancel]
  · intro i j hi hj
    simp [prodFlow,r₁,c₁,hi,hj]

private theorem flow_linear {m n : ℕ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    {C : Fin m → Fin n → ℝ} (h : fit r c C) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    (∑ i, ∑ j, C i j * (bit T j - bit S i)) = mass c T - mass r S := by
  have sumBit {k : ℕ} (w : Fin k → ℝ) (D : Finset (Fin k)) :
      (∑ i, w i*bit D i) = mass w D := by
    simp only [bit, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, mass]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h.2.2, sumBit]
  · simp only [← Finset.sum_mul, h.2.1, sumBit]

private theorem flow_side {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ)
    (u v : ℝ) (h : data r A c B) (hu : 0 < u) (hv : 0 < v)
    (S : Finset (Fin m)) (T : Finset (Fin n)) (hle : mass r S ≤ mass c T) :
    ∃ C, fit r c C ∧
      (∑ i, ∑ j, C i j * phi u v (bit T j - bit S i)) = phi u v (mass c T - mass r S) ∧
      (∑ i, ∑ j, C i j * phi u v (bit S i - bit T j)) = phi u v (mass r S - mass c T) := by
  obtain ⟨C,hC,hzero⟩ := flow_ordered r A c B h S T hle
  have hpos {x y : ℝ} (hxy : x ≤ y) : phi u v (y-x) = u*(y-x) :=
    max_eq_left (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr hv.le).trans hu.le)
      (sub_nonneg.mpr hxy))
  have hneg {x y : ℝ} (hxy : x ≤ y) : phi u v (x-y) = v*(y-x) := by
    rw [phi,max_eq_right (mul_le_mul_of_nonpos_right ((neg_nonpos.mpr hv.le).trans hu.le)
      (sub_nonpos.mpr hxy))]
    ring
  have hbit (i j) (hij : C i j ≠ 0) : bit S i ≤ bit T j := by
    by_cases hi : i ∈ S
    · have hj : j ∈ T := by_contra fun hj => hij (hzero i j hi hj)
      simp [bit,hi,hj]
    · by_cases hj : j ∈ T <;> simp [bit,hi,hj]
  refine ⟨C,hC,?_,?_⟩
  · rw [hpos hle, ← flow_linear hC S T]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : C i j = 0
    · simp [hij]
    rw [hpos (hbit i j hij),mul_left_comm]
  · rw [hneg hle, ← flow_linear hC S T]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : C i j = 0
    · simp [hij]
    rw [hneg (hbit i j hij),mul_left_comm]

theorem flow {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ)
    (u v : ℝ) (h : data r A c B) (hu : 0 < u) (hv : 0 < v)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ∃ C, fit r c C ∧
      (∑ i, ∑ j, C i j * phi u v (bit T j - bit S i)) = phi u v (mass c T - mass r S) ∧
      (∑ i, ∑ j, C i j * phi u v (bit S i - bit T j)) = phi u v (mass r S - mass c T) := by
  rcases le_total (mass r S) (mass c T) with hle|hle
  · exact flow_side r A c B u v h hu hv S T hle
  have h' : data c B r A := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩
  obtain ⟨C,hC,h₁,h₂⟩ := flow_side c B r A u v h' hu hv T S hle
  refine ⟨fun i j => C j i, ⟨fun i j => hC.1 j i,hC.2.2,hC.2.1⟩,?_,?_⟩
  · rw [Finset.sum_comm]
    exact h₂
  · rw [Finset.sum_comm]
    exact h₁

end Mgn


namespace Mgn

private theorem upper_sum {k : ℕ} (w : Fin k → ℝ) (D : Finset (Fin k)) :
    (∑ i, w i*bit D i) = mass w D := by
  simp only [bit, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, mass]

theorem upper {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ) (u v z : ℝ)
    (h : data r A c B) (hu : 0 < u) (hv : 0 < v)
    (hz : ∀ C, fit r c C → margin r A c B (phi u v) C z)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    z*(mass r S+mass c T) ≤ min (-u*mass A S+u*mass B T+phi u v (mass c T-mass r S))
      (u*mass A S+v*mass B T+phi u v (mass r S-mass c T)) := by
  obtain ⟨C,hC,h₁,h₂⟩ := flow r A c B u v h hu hv S T
  have h0 : phi u v 0 = 0 := by simp [phi]
  have hp {a : ℝ} (ha : 0 ≤ a) : phi u v a = u*a :=
    max_eq_left (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr hv.le).trans hu.le) ha)
  have hn {a : ℝ} (ha : 0 ≤ a) : phi u v (-a) = v*a := by
    rw [phi, max_eq_right (mul_le_mul_of_nonpos_right
      ((neg_nonpos.mpr hv.le).trans hu.le) (neg_nonpos.mpr ha))]
    ring
  have hb {k : ℕ} (D : Finset (Fin k)) (i : Fin k) : 0 ≤ bit D i := by
    unfold bit
    split <;> norm_num
  have hb' {k : ℕ} (D : Finset (Fin k)) (i : Fin k) : |bit D i| = bit D i :=
    abs_of_nonneg (hb D i)
  have hA (i) : A i*phi u v (1-bit S i) = A i*u-u*(A i*bit S i) := by
    have hle : bit S i ≤ 1 := by unfold bit; split <;> norm_num
    rw [hp (sub_nonneg.mpr hle)]
    ring
  have hA' (i) : A i*phi u v (1- -bit S i) = A i*u+u*(A i*bit S i) := by
    rw [sub_neg_eq_add, hp (add_nonneg zero_le_one (hb S i))]
    ring
  have hB (j) : B j*phi u v (bit T j) = u*(B j*bit T j) := by
    rw [hp (hb T j), mul_left_comm]
  have hB' (j) : B j*phi u v (-bit T j) = v*(B j*bit T j) := by
    rw [hn (hb T j), mul_left_comm]
  have hm : phi u v 1 = u := by rw [hp zero_le_one, mul_one]
  apply le_min
  · have H := hz C hC (bit S) (bit T)
    simp only [hb', upper_sum, hA, hB, h₁, Pi.zero_apply, sub_zero, h0, hm, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
    linarith only [H]
  · have H := hz C hC (fun i => -bit S i) (fun j => -bit T j)
    simp only [abs_neg, hb', upper_sum, hA', hB', neg_sub_neg, h₂, Pi.zero_apply, sub_zero,
      h0, hm, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
      ← Finset.mul_sum] at H
    linarith only [H]

end Mgn

namespace Mgn
noncomputable def dot {m : ℕ} (r x : Fin m → ℝ) := ∑ i, r i * x i
noncomputable def edge {m n : ℕ} (u v : ℝ) (C : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :=
  ∑ i, ∑ j, C i j * phi u v (y j - x i)
def lin {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ) (C : Fin m → Fin n → ℝ) (u v d a b : ℝ) :=
  ∀ (x : Fin m → ℝ) (y : Fin n → ℝ), (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
    d*(dot r x+dot c y) ≤ a*dot A x+b*dot B y+edge u v C x y
end Mgn

namespace Mgn

noncomputable def tick (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

theorem layers (U : Finset ℝ) (hU : ∀ z ∈ U, 0 ≤ z) (h0 : 0 ∈ U) :
    ∃ w : ℝ → ℝ, (∀ t ∈ U, 0 ≤ w t) ∧ (∀ x ∈ U, (∑ t ∈ U, w t * tick t x) = x) := by
  induction U using Finset.induction_on_max with
  | empty => simp at h0
  | insert a s ha ih =>
    have hs : ∀ z ∈ s, 0 ≤ z := fun z hz => hU z (Finset.mem_insert_of_mem hz)
    rcases Finset.mem_insert.mp h0 with he | hz
    · have he' : s = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro x hx
        exact (not_lt_of_ge (hs x hx)) (he.symm ▸ ha x hx)
      subst s
      subst a
      exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨w, hw, hw'⟩ := ih hs hz
    have hne : s.Nonempty := ⟨0, hz⟩
    let b := s.max' hne
    have hb : b ∈ s := s.max'_mem hne
    let v := fun t => if t = a then a-b else w t
    have hv : ∀ t ∈ s, v t = w t := fun t ht => ite_eq_right (ha t ht).ne
    refine ⟨v, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · simp only [v, ite_eq_left rfl]
        exact sub_nonneg.mpr (ha b hb).le
      · rw [hv t ht']
        exact hw t ht'
    · intro x hx
      rw [Finset.sum_insert (fun hm => (ha a hm).false)]
      have heq : (∑ t ∈ s, v t * tick t x) = ∑ t ∈ s, w t * tick t x :=
        Finset.sum_congr rfl fun t ht => by rw [hv t ht]
      rw [heq]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · have H : (∑ t ∈ s, w t * tick t x) = b := by
          refine Eq.trans ?_ (hw' b hb)
          exact Finset.sum_congr rfl fun t ht => by
            simp [tick, (ha t ht).le, show t ≤ b from s.le_max' t ht]
        rw [H]
        simp [v, tick]
      · rw [hw' x hx']
        simp [tick, (ha x hx').not_ge]

theorem layer_phi (U : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ x ∈ U, (∑ t ∈ U, w t * tick t x) = x)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) :
    (∑ t ∈ U, w t * phi u v (tick t y - tick t x)) = phi u v (y-x) := by
  have hmon : ∀ t : ℝ, Monotone (tick t) := by
    intro t a b hab
    unfold tick
    split_ifs <;> linarith
  have hneg : -v ≤ u := by linarith
  have hsum : ∀ c : ℝ, (∑ t ∈ U, w t * (c * (tick t y - tick t x))) = c * (y-x) := by
    intro c
    simp_rw [mul_left_comm (w _) c, ← Finset.mul_sum, mul_sub (w _), Finset.sum_sub_distrib,
      hw y hy, hw x hx]
  rcases le_total x y with h | h
  · have hp : ∀ z : ℝ, 0 ≤ z → phi u v z = u*z :=
      fun z hz => max_eq_left (mul_le_mul_of_nonneg_right hneg hz)
    rw [hp _ (sub_nonneg.mpr h)]
    refine Eq.trans ?_ (hsum u)
    exact Finset.sum_congr rfl fun t _ => by rw [hp _ (sub_nonneg.mpr (hmon t h))]
  · have hn : ∀ z : ℝ, z ≤ 0 → phi u v z = -v*z :=
      fun z hz => max_eq_right (mul_le_mul_of_nonpos_right hneg hz)
    rw [hn _ (sub_nonpos.mpr h)]
    refine Eq.trans ?_ (hsum (-v))
    exact Finset.sum_congr rfl fun t _ => by rw [hn _ (sub_nonpos.mpr (hmon t h))]

end Mgn

namespace Mgn

variable {m n : ℕ}

theorem dotbit (r : Fin m → ℝ) (S : Finset (Fin m)) : dot r (bit S) = mass r S := by
  simp [dot, bit, mass, mul_ite]

private theorem edge_lb (r : Fin m → ℝ) (c : Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (h : fit r c C) (u v : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    phi u v (dot c y-dot r x) ≤ edge u v C x y := by
  have hxy : dot c y-dot r x = ∑ i, ∑ j, C i j * (y j-x i) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h.2.2 j]
    · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, h.2.1 i]
  have hl (z : ℝ) (hz : ∀ a, z*a ≤ phi u v a) : z*(dot c y-dot r x) ≤ edge u v C x y := by
    rw [hxy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hz _) (h.1 i j)
  exact max_le (hl u fun _ => le_max_left _ _) (hl (-v) fun _ => le_max_right _ _)

private theorem dot_layers (U : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ U, (∑ t ∈ U, w t * tick t x) = x)
    (r x : Fin m → ℝ) (hx : ∀ i, x i ∈ U) :
    (∑ t ∈ U, w t * dot r (fun i => tick t (x i))) = dot r x := by
  unfold dot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (w _) (r i), ← Finset.mul_sum, hw (x i) (hx i)]

theorem extend (r A : Fin m → ℝ) (c B : Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (u v d a b : ℝ) (hf : fit r c C) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ S T, d*(mass r S+mass c T) ≤ a*mass A S+b*mass B T+phi u v (mass c T-mass r S)) :
    lin r A c B C u v d a b := by
  intro x y hx hy
  let U := insert (0 : ℝ) (Finset.univ.image x ∪ Finset.univ.image y)
  have hu0 : ∀ z ∈ U, 0 ≤ z := by
    intro z hz
    simp only [U,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hz
    rcases hz with rfl | ⟨i,_,rfl⟩ | ⟨j,_,rfl⟩
    · exact le_rfl
    · exact hx i
    · exact hy j
  have hX (i) : x i ∈ U := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have hY (j) : y j ∈ U := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem y (Finset.mem_univ j)))
  obtain ⟨w,hw,he⟩ := layers U hu0 (Finset.mem_insert_self _ _)
  let X := fun t i => tick t (x i)
  let Y := fun t j => tick t (y j)
  have hp (t : ℝ) : d*(dot r (X t)+dot c (Y t)) ≤
      a*dot A (X t)+b*dot B (Y t)+edge u v C (X t) (Y t) := by
    let S := Finset.univ.filter (fun i => t ≤ x i)
    let T := Finset.univ.filter (fun j => t ≤ y j)
    refine le_trans ?_ (add_le_add (le_refl _) (edge_lb r c C hf u v (X t) (Y t)))
    have ex : X t = bit S := by funext i; simp [X,bit,tick,S]
    have ey : Y t = bit T := by funext j; simp [Y,bit,tick,T]
    simpa only [ex,ey,dotbit] using (show d*(dot r (bit S)+dot c (bit T)) ≤
        a*dot A (bit S)+b*dot B (bit T)+phi u v (dot c (bit T)-dot r (bit S)) from by
          simpa only [dotbit] using h S T)
  have ee : (∑ t ∈ U, w t * edge u v C (X t) (Y t)) = edge u v C x y := by
    unfold edge
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_left_comm (w _) (C i j), ← Finset.mul_sum]
    exact congrArg (fun z => C i j*z) (layer_phi U w he u v hu hv (x i) (y j) (hX i) (hY j))
  have hh := Finset.sum_le_sum (s := U) fun t ht => mul_le_mul_of_nonneg_left (hp t) (hw t ht)
  simp only [mul_left_comm (w _) d, mul_left_comm (w _) a, mul_left_comm (w _) b,
    mul_add, Finset.sum_add_distrib] at hh
  simp only [← Finset.mul_sum, ee] at hh
  dsimp only [X,Y] at hh
  rw [dot_layers U w he r x hX, dot_layers U w he c y hY,
    dot_layers U w he A x hX, dot_layers U w he B y hY] at hh
  linarith only [hh]
end Mgn

namespace Mgn

private theorem split_cross (u v x y : ℝ) (hu : 0 < u) (hv : 0 < v) :
    phi u v (y-x) = phi u v (max y 0 - max x 0) + phi v u (max (-y) 0 - max (-x) 0) := by
  have idm (z : ℝ) : max z 0 - max (-z) 0 = z := by
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), zero_sub, neg_neg]
  have pos (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) : phi a b z = a*z :=
    max_eq_left ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hz).trans
      (mul_nonneg ha.le hz))
  have neg (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : z ≤ 0) : phi a b z = -b*z :=
    max_eq_right ((mul_nonpos_of_nonneg_of_nonpos ha.le hz).trans
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb.le) hz))
  rcases le_total x y with h | h
  · rw [pos u v _ hu hv (sub_nonneg.mpr h),
      pos u v _ hu hv (sub_nonneg.mpr (max_le_max h le_rfl)),
      neg v u _ hv hu (sub_nonpos.mpr (max_le_max (neg_le_neg h) le_rfl))]
    linear_combination u * idm x - u * idm y
  · rw [neg u v _ hu hv (sub_nonpos.mpr h),
      neg u v _ hu hv (sub_nonpos.mpr (max_le_max h le_rfl)),
      pos v u _ hv hu (sub_nonneg.mpr (max_le_max (neg_le_neg h) le_rfl))]
    linear_combination v * idm y - v * idm x

theorem combine {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ)
    (C : Fin m → Fin n → ℝ) (u v d : ℝ) (h : data r A c B) (hu : 0 < u) (hv : 0 < v)
    (hp : lin r A c B C u v d (-u) u) (hn : lin r A c B C v u d u v) :
    margin r A c B (phi u v) C d := by
  intro x y
  let xp := fun i => max (x i) 0
  let xn := fun i => max (-x i) 0
  let yp := fun j => max (y j) 0
  let yn := fun j => max (-y j) 0
  have pp := hp xp yp (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  have pn := hn xn yn (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  have hab {k : ℕ} (f z : Fin k → ℝ) :
      (∑ i, f i * |z i|) =
        dot f (fun i => max (z i) 0) + dot f (fun i => max (-z i) 0) := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rcases le_total 0 (z i) with hz | hz
    · rw [abs_of_nonneg hz, max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), mul_zero, add_zero]
    · rw [abs_of_nonpos hz, max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), mul_zero, zero_add]
  have hrow : (-u)*dot A xp + u*dot A xn ≤
      (∑ i, A i * phi u v (1-x i)) - ∑ i, A i*u := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hA := (h.2.2.2.1 i).2
    have h0 := mul_le_mul_of_nonneg_left (show u*(1-x i) ≤ phi u v (1-x i) from
      le_max_left _ _) hA.le
    dsimp only [xp, xn]
    rcases le_total 0 (x i) with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
      linarith only [h0]
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]
      linarith only [h0]
  have hcol : u*dot B yp + v*dot B yn = ∑ j, B j * phi u v (y j) := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [yp, yn, phi]
    rcases le_total 0 (y j) with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz),
        max_eq_left ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) hz).trans
          (mul_nonneg hu.le hz))]
      ring
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz),
        max_eq_right ((mul_nonpos_of_nonneg_of_nonpos hu.le hz).trans
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hv.le) hz))]
      ring
  have hed : (∑ i, ∑ j, C i j * phi u v (y j - x i)) =
      edge u v C xp yp + edge v u C xn yn := by
    unfold edge
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [split_cross u v (x i) (y j) hu hv, mul_add]
  have hz : phi u v 0 = 0 := by simp [phi]
  have ho : phi u v 1 = u := by simpa [phi] using max_eq_left ((neg_nonpos.mpr hv.le).trans hu.le)
  simp only [Pi.zero_apply, sub_zero, hz, ho, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hab r x, hab c y, hed, ← hcol]
  change d * (dot r xp + dot r xn + (dot c yp + dot c yn)) ≤ _
  linarith only [pp, pn, hrow]

end Mgn

namespace Mgn

theorem demo :
    ∃ (r A c B : Fin 2 → ℝ) (d : ℝ) (C : Fin 2 → Fin 2 → ℝ), data r A c B ∧
     0 < d ∧ margin r A c B (fun x => |x|) (fun i j => r i*c j/(∑ k, r k)) d ∧ fit r c C ∧
     ¬margin r A c B (fun x => |x|) C 0 := by
  let r : Fin 2 → ℝ := fun _ => 1
  let A : Fin 2 → ℝ := fun _ => 1/4
  let B : Fin 2 → ℝ := fun j => if j = 0 then 1/8 else 1
  let C : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
  refine ⟨r, A, r, B, 1/8, C, ?_, by norm_num, ?_, ?_, ?_⟩
  · norm_num [data, r, A, B, Fin.forall_fin_two]
  · intro x y
    have hx (z : ℝ) : 1 ≤ |1-z| + |z| := by
      simpa using abs_add_le (1-z) z
    have hxy (z : ℝ) : |z| ≤ |y 1-z| + |y 1| := by
      rw [abs_sub_comm]
      simpa using abs_add_le (z-y 1) (y 1)
    norm_num [r, A, B, Fin.sum_univ_two]
    linarith only [hx (x 0), hx (x 1), hxy (x 0), hxy (x 1),
      abs_nonneg (y 0-x 0), abs_nonneg (y 0-x 1), abs_nonneg (y 1-x 0),
      abs_nonneg (y 1-x 1), abs_nonneg (y 1)]
  · norm_num [fit, r, C, Fin.forall_fin_two, Fin.sum_univ_two]
  · intro h
    let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    have hbad := h x x
    norm_num [r, A, B, C, x, Fin.sum_univ_two] at hbad

end Mgn

set_option maxHeartbeats 1200000 in
theorem Conjectures.TwinPrimes.SharpSignedMarginForCouplingsWithFixedMarginals : (by
  classical
  exact
    let data := fun {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ) =>
     0 < m ∧ 0 < n ∧ (∑ i, r i)=(∑ j, c j) ∧ (∀ i, 0 < r i ∧ 0 < A i) ∧ (∀ j, 0 < c j ∧ 0 < B j)
    let fit := fun {m n : ℕ} (r : Fin m → ℝ) (c : Fin n → ℝ) (C : Fin m → Fin n → ℝ) =>
     (∀ i j, 0 ≤ C i j) ∧ (∀ i, (∑ j, C i j)=r i) ∧ (∀ j, (∑ i, C i j)=c j)
    let margin := fun {m n : ℕ} (r A : Fin m → ℝ) (c B : Fin n → ℝ) (P : ℝ → ℝ) (C : Fin m → Fin n → ℝ) (d : ℝ) =>
     let F := fun (x : Fin m → ℝ) (y : Fin n → ℝ) =>
      (∑ i, A i*P (1-x i))+(∑ j, B j*P (y j))+(∑ i, ∑ j, C i j*P (y j-x i))
     ∀ x y, d*((∑ i, r i*|x i|)+(∑ j, c j*|y j|)) ≤ F x y-F 0 0
    (∀ (m n : ℕ) (r A : Fin m → ℝ) (c B : Fin n → ℝ) (u v : ℝ),
     data r A c B → 0 < u → 0 < v →
     let P := fun t : ℝ => max (u*t) (-v*t)
     let cuts := {q : ℝ | ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
      let s := ∑ i ∈ S, r i
      let t := ∑ j ∈ T, c j
      let a := ∑ i ∈ S, A i
      let b := ∑ j ∈ T, B j
      0 < s+t ∧ q=min (-u*a+u*b+P (t-s)) (u*a+v*b+P (s-t))/(s+t)}
     ∃ d, IsLeast cuts d ∧ IsGreatest {z | ∀ C, fit r c C → margin r A c B P C z} d) ∧
    ∃ (r A c B : Fin 2 → ℝ) (d : ℝ) (C : Fin 2 → Fin 2 → ℝ), data r A c B ∧
     0 < d ∧ margin r A c B (fun x => |x|) (fun i j => r i*c j/(∑ k, r k)) d ∧ fit r c C ∧
     ¬margin r A c B (fun x => |x|) C 0) := by

  classical
  intro data fit margin
  refine ⟨?_,Mgn.demo⟩
  intro m n r A c B u v h hu hv P cuts
  change Mgn.data r A c B at h
  let Z := Finset (Fin m) × Finset (Fin n)
  let wt := fun z : Z => Mgn.mass r z.1 + Mgn.mass c z.2
  let val := fun z : Z => min
    (-u*Mgn.mass A z.1+u*Mgn.mass B z.2+Mgn.phi u v (Mgn.mass c z.2-Mgn.mass r z.1))
    (u*Mgn.mass A z.1+v*Mgn.mass B z.2+Mgn.phi u v (Mgn.mass r z.1-Mgn.mass c z.2))
  let F := (Finset.univ : Finset Z).filter (fun z => 0 < wt z)
  let i₀ : Fin m := ⟨0,h.1⟩
  have ne : F.Nonempty := by
    refine ⟨({i₀},∅),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simpa [wt,Mgn.mass] using (h.2.2.2.1 i₀).1
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image F (fun z => val z / wt z) ne
  have hz0 : 0 < wt z := (Finset.mem_filter.mp hz).2
  let d := val z / wt z
  have hlo (S : Finset (Fin m)) (T : Finset (Fin n)) :
      d * wt (S,T) ≤ val (S,T) := by
    by_cases hp : 0 < wt (S,T)
    · exact (le_div_iff₀ hp).mp (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
    · have zero {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (s : Finset (Fin k)) :
          0 ≤ Mgn.mass a s := Finset.sum_nonneg fun i _ => (ha i).le
      have pos {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) (s : Finset (Fin k)) (hn : s ≠ ∅) :
          0 < Mgn.mass a s := Finset.sum_pos (fun i _ => ha i) (Finset.nonempty_iff_ne_empty.mpr hn)
      have hr := fun i => (h.2.2.2.1 i).1
      have hc := fun j => (h.2.2.2.2 j).1
      have hs : S = ∅ := by
        by_contra hn
        exact hp (add_pos_of_pos_of_nonneg (pos r hr S hn) (zero c hc T))
      have ht : T = ∅ := by
        by_contra hn
        exact hp (add_pos_of_nonneg_of_pos (zero r hr S) (pos c hc T hn))
      simp [hs,ht,wt,val,Mgn.mass,Mgn.phi]
  refine ⟨d, ⟨⟨z.1,z.2,hz0,rfl⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro q ⟨S,T,hp,rfl⟩
    exact hmin (S,T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  · intro C hf
    apply Mgn.combine r A c B C u v d h hu hv
    · apply Mgn.extend r A c B C u v d (-u) u hf hu hv
      exact fun S T => (le_min_iff.mp (hlo S T)).1
    · apply Mgn.extend r A c B C v u d u v hf hv hu
      intro S T
      have hp : Mgn.phi v u (Mgn.mass c T-Mgn.mass r S) =
          Mgn.phi u v (Mgn.mass r S-Mgn.mass c T) := by
        unfold Mgn.phi
        rw [max_comm]
        congr 1 <;> ring
      rw [hp]
      exact (le_min_iff.mp (hlo S T)).2
  · intro b hb
    exact (le_div_iff₀ hz0).mpr (Mgn.upper r A c B u v b h hu hv hb z.1 z.2)
