import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Composition

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {α : Type*} {a : Fin m → ℕ} {B : ℕ} {s : Finset α} {t : α → Fin m → ℕ}

def wheel (o : Fin m) (a : Fin m → ℕ) (i : Fin m) := if i = o then 1 else a i
abbrev Chips (o : Fin m) (a : Fin m → ℕ) := ∀ i, Fin (wheel o a i)

theorem wheel_size (o : Fin m) (a : Fin m → ℕ) :
    a o * Fintype.card (Chips o a) = ∏ i, a i := by
  simp only [Chips, Fintype.card_pi, Fintype.card_fin]
  rw [← mul_prod_erase _ (wheel o a) (mem_univ o), ← mul_prod_erase _ a (mem_univ o)]
  rw [show wheel o a o = 1 by simp [wheel], one_mul]
  exact congrArg (a o * ·) (prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1)

def blend (o : Fin m) (a : Fin m → ℕ) (v : Fin m → ℕ) (d : Chips o a) (i : Fin m) :=
  (d i).val + a i*v i + if i=o then ((∑ j, a j) - ∑ j, (d j).val) else 0

theorem blend_mem (ha : ∀ i, 0<a i) {v : Fin m → ℕ} (hv : ∑ i, a i*v i = B)
    (o : Fin m) (d : Chips o a) :
    blend o a v d ∈ layer m (B+∑ i, a i) := by
  have hd : (∑ i, (d i).val) ≤ ∑ i, a i := sum_le_sum fun i _ => by
    apply (d i).isLt.le.trans
    unfold wheel
    split
    · exact ha i
    · exact le_rfl
  simp only [mem_layer, blend, sum_add_distrib, hv, sum_ite_eq', mem_univ, if_true]
  omega

theorem blend_inj (ha : ∀ i, 0<a i) {o : Fin m} {v w : Fin m → ℕ} {d e : Chips o a}
    (hv : ∑ i, a i*v i = B) (hw : ∑ i, a i*w i = B)
    (h : blend o a v d = blend o a w e) : v = w ∧ d = e := by
  have main (i : Fin m) (hi : i ≠ o) : v i = w i ∧ d i = e i := by
    have hh := congrFun h i
    simp only [blend,if_neg hi,add_zero] at hh
    have hd : (d i).val < a i := by simpa [wheel,hi] using (d i).isLt
    have he : (e i).val < a i := by simpa [wheel,hi] using (e i).isLt
    have h' := congrArg (· / a i) hh
    simp only [Nat.add_mul_div_left _ _ (ha i), Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he,
      zero_add] at h'
    exact ⟨h', Fin.ext (Nat.add_right_cancel (by rwa [h'] at hh))⟩
  constructor
  · ext i
    by_cases hi : i = o
    · subst i
      have hs : ∑ j ∈ univ.erase o, a j*v j = ∑ j ∈ univ.erase o, a j*w j :=
        sum_congr rfl fun j hj => congrArg (a j * ·) (main j (mem_erase.mp hj).1).1
      rw [← add_sum_erase _ _ (mem_univ o), hs] at hv
      rw [← add_sum_erase _ _ (mem_univ o)] at hw
      exact Nat.eq_of_mul_eq_mul_left (ha _) (Nat.add_right_cancel (hv.trans hw.symm))
    exact (main i hi).1
  · funext i
    by_cases hi : i = o
    · subst i
      apply Fin.ext
      have hd := (d o).isLt
      have he := (e o).isLt
      simp only [wheel,if_true] at hd he
      omega
    exact (main i hi).2

theorem chip_bound (o : Fin m) (c : Fin m → ℕ) (ha : ∀ i, 0<a i)
    (ht : ∀ x ∈ s, ∑ i, a i*t x i = B) (hi : Set.InjOn t s) :
    (∏ i, a i) * m.factorial * (∑ x ∈ s, ∑ i, c i*(a i*t x i)) ≤
    a o * (B+(∑ i, a i)+m)^m * ∑ i, c i := by
  let f : α × Chips o a → Fin m → ℕ := fun z => blend o a (t z.1) z.2
  have h : Fintype.card (Chips o a) * (∑ x ∈ s, ∑ i, c i*(a i*t x i)) ≤
      ∑ x ∈ layer m (B+∑ i, a i), ∑ i, c i*x i := by
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    change (∑ _ : Chips o a, ∑ x ∈ s, ∑ i, c i*(a i*t x i)) ≤ _
    rw [← sum_product_right (f:=fun z : α × Chips o a => ∑ i, c i*(a i*t z.1 i))]
    refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · intro x hx y hy he
      have hx' := (mem_product.mp hx).1
      have hy' := (mem_product.mp hy).1
      have hh := blend_inj ha (ht _ hx') (ht _ hy') he
      exact Prod.ext (hi hx' hy' hh.1) hh.2
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact blend_mem ha (ht _ (mem_product.mp hx).1) o x.2
    · intro x _
      refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
      unfold f blend
      omega
  have hm := Nat.zero_lt_of_lt o.isLt
  have hh := Nat.mul_le_mul_left (a o) ((Nat.mul_le_mul_left m.factorial h).trans
    (moment_bound hm _ c))
  rw [← wheel_size o]
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))

end
end RadicalSieve.Mesh
