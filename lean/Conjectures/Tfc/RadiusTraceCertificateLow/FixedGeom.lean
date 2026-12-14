import Conjectures.Tfc.RadiusTraceCertificateLow.FixedDefs

namespace LowFixed
open CertBox

lemma floor_exact (n j : ℤ) (hj : 0 ≤ j) :
    qFloor ((n : ℚ) / (j : ℚ)) = n / j := by
  unfold qFloor
  rw [← Rat.floor_def']
  have h := Rat.floor_intCast_div_natCast n j.toNat
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hj] at h

lemma down_exact (z : ℚ) (n j : ℤ) (hj : 0 ≤ j)
    (hz : 10000000*z = (n : ℚ) / (j : ℚ)) :
    down z = Q (n/j) := by
  unfold down P Q
  rw [hz, floor_exact n j hj]

lemma up_exact (z : ℚ) (n j : ℤ) (hj : 0 ≤ j)
    (hz : 10000000*z = (n : ℚ) / (j : ℚ)) :
    up z = Q (ce n j) := by
  unfold up P Q ce
  rw [neg_mul, hz, ← neg_div, ← Int.cast_neg, floor_exact _ _ hj]

lemma Q_sub (x y : ℤ) : Q x-Q y = Q (x-y) := by
  unfold Q
  rw [Int.cast_sub, sub_div]

lemma Q_le {x y : ℤ} (h : x ≤ y) : Q x ≤ Q y :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)
lemma Q_pos {x : ℤ} (h : 0 < x) : 0 < Q x :=
  div_pos (Int.cast_pos.mpr h) (by norm_num)
lemma Q_neg {x : ℤ} (h : x < 0) : Q x < 0 :=
  div_neg_of_neg_of_pos (by exact_mod_cast h : (x : ℚ) < 0) (by norm_num)

lemma dpos {x y : ℤ} (hx : 0 < x) (hy : 0 < y) : 0 < d x y := by
  unfold d
  positivity

lemma scale_a (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    10000000*a (Q x) (Q y) = ((S^3 : ℤ) : ℚ)/((d x y : ℤ) : ℚ) := by
  have hx' : 0 < (x : ℚ) := by exact_mod_cast hx
  have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
  unfold a Q d S
  push_cast
  field_simp
  ring

lemma scale_B (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    10000000*B (Q x) (Q y) = ((topB x y : ℤ) : ℚ)/((S*d x y : ℤ) : ℚ) := by
  have hx' : 0 < (x : ℚ) := by exact_mod_cast hx
  have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
  unfold B a Q topB d S
  push_cast
  field_simp
  ring

lemma scale_m (x y : ℤ) (hx : 0 < x) (hy : 0 < y) :
    10000000*m (Q x) (Q y) = ((topM x y : ℤ) : ℚ)/((botM x y : ℤ) : ℚ) := by
  have hx' : 0 < (x : ℚ) := by exact_mod_cast hx
  have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
  unfold m a Q topM botM d S
  push_cast
  field_simp
  ring

lemma scale_prod (x y : ℤ) :
    10000000*(Q x*Q y) = ((x*y : ℤ) : ℚ)/(S : ℚ) := by
  unfold Q S
  push_cast
  ring

lemma scale_quot (r : Row) (x : ℤ) :
    10000000*(Q x/rhi r) = ((rd r*x : ℤ) : ℚ)/((rn r : ℤ) : ℚ) := by
  cases h : r.small <;> simp [rhi,rn,rd,h,Q] <;> ring

lemma pos_R (r : Row) : 0 < rhi r := by
  cases h : r.small <;> norm_num [rhi,h]
lemma range_R (r : Row) : 0 ≤ rlo r ∧ rhi r ≤ 43/50 := by
  cases h : r.small <;> norm_num [rlo,rhi,h]

lemma ai_eq (b : BoxZ) (hx : 0 < b.1.1) (hy : 0 < b.2.1)
    (hu : 0 < b.1.2) (hv : 0 < b.2.2) :
    ai (box b) = (Q (loA b), Q (hiA b)) := by
  exact Prod.ext (down_exact _ _ _ (dpos hu hv).le (scale_a _ _ hu hv))
    (up_exact _ _ _ (dpos hx hy).le (scale_a _ _ hx hy))

lemma ji_eq (b : BoxZ) (r : Row) (hx : 0 < b.1.1) (hy : 0 < b.2.1)
    (hu : 0 < b.1.2) (hv : 0 < b.2.2) :
    ji (box b) (Q r.B, Q r.C) = (Q (loJ r b), Q (hiJ r b)) := by
  unfold ji
  rw [ai_eq b hx hy hu hv]
  dsimp only [box]
  have sp : 0 ≤ S := by decide
  rw [down_exact _ _ _ (mul_nonneg sp (dpos hx hy).le) (scale_B _ _ hx hy),
      up_exact _ _ _ sp (scale_prod r.C (hiA b)),
      up_exact _ _ _ (mul_nonneg sp (dpos hu hv).le) (scale_B _ _ hu hv),
      down_exact _ _ _ sp (scale_prod r.B (loA b)), Q_sub, Q_sub]
  rfl

lemma den_eq (r : Row) (b : BoxZ) (hu : 0 < b.1.2) (hv : 0 < b.2.2) :
    down (down (m (Q b.1.2) (Q b.2.2))/rhi r) - 197/1000 = Q (den r b) := by
  have hp : 0 ≤ botM b.1.2 b.2.2 := by
    unfold botM d
    positivity
  have hn : 0 ≤ rn r := by cases h : r.small <;> norm_num [rn,h]
  rw [down_exact _ _ _ hp (scale_m _ _ hu hv),
      down_exact _ _ _ hn (scale_quot r _),
      show (197 : ℚ)/1000 = Q 1970000 by norm_num [Q], Q_sub]
  rfl

end LowFixed
