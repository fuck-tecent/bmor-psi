import Conjectures.Goldbach.Ogp12ErdosDistinct.LongCover
import Conjectures.Goldbach.Ogp12ErdosDistinct.PhysicalSpace

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter
noncomputable section

def walk {m n : ℕ} (f : Fin m → Fin n) : ℤ := ∑ i, ((f i).val : ℤ)

def boxPower (m n : ℕ) (k : ℤ) : ℂ :=
  ((univ.filter fun f : Fin m → Fin n => walk f = k).card : ℂ) / (n : ℂ) ^ m

lemma walk_support {m n : ℕ} : Function.support (boxPower m n) ⊆
    ((univ.image (@walk m n)) : Finset ℤ) := by
  intro k hk
  by_contra h
  have he : (univ.filter fun f : Fin m → Fin n => walk f = k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf; exact h (mem_image.mpr ⟨f, mem_univ _, (mem_filter.mp hf).2⟩)
  exact hk (by simp [boxPower, he])

lemma walk_average (m n : ℕ) (F : ℤ → ℂ) :
    (∑' k, boxPower m n k * F k) = (∑ f : Fin m → Fin n, F (walk f)) / (n : ℂ) ^ m := by
  let S := univ.image (@walk m n)
  have hf (f : Fin m → Fin n) (h : f ∈ univ) : walk f ∈ S := mem_image_of_mem _ h
  rw [tsum_eq_sum (s := S) (fun k hk => ?_), ← sum_fiberwise_of_maps_to hf (fun f => F (walk f)), sum_div]
  · refine sum_congr rfl fun k _ => ?_
    have he : ∑ f : Fin m → Fin n with walk f = k, F (walk f) =
        ∑ _f : Fin m → Fin n with walk _f = k, F k := by
      exact sum_congr rfl fun f h => by rw [(mem_filter.mp h).2]
    rw [he, sum_const, nsmul_eq_mul, boxPower, div_mul_eq_mul_div]
  · have hz : boxPower m n k = 0 := not_ne_iff.mp fun h => hk (walk_support h)
    rw [hz, zero_mul]

lemma walk_normal {m n : ℕ} (hn : 0 < n) : (∑' k, boxPower m n k) = 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [Fintype.card_fun, div_self (pow_ne_zero m hn')] using walk_average m n (fun _ => 1)

lemma walk_bound {m n : ℕ} {k : ℤ} (hk : boxPower m n k ≠ 0) :
    0 ≤ k ∧ k ≤ (m : ℤ) * n := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp (walk_support hk)
  refine ⟨sum_nonneg fun _ _ => Int.natCast_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, (n : ℤ) := sum_le_sum fun i _ => by exact_mod_cast (f i).isLt.le
    _ = _ := by simp

theorem normal_box {X : ℝ} {q m n : ℕ} {w : ℤ × ℤ} (hn : 0 < n)
    (hs : ((m : ℝ) * n * q * rad w) ^ 2 ≤ X) : NormalKernel X q w (boxPower m n) := by
  refine ⟨⟨(univ.image (@walk m n)).finite_toSet.subset walk_support, walk_normal hn, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨hp, hu⟩ := walk_bound hk
    have hk' : (k : ℝ) ≤ m * (n : ℝ) := by exact_mod_cast hu
    refine le_trans ?_ hs; gcongr
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, Complex.ofReal_one, ← walk_normal (m := m) hn]
    refine tsum_congr fun k => ?_
    simp only [boxPower, norm_div, Complex.norm_natCast, norm_pow, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]

def multiplier (p : ℤ → ℂ) (t : ℝ) := ∑' k : ℤ, p k * wave ((k : ℝ) * t)

lemma multiplier_norm {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ} (hp : NormalKernel X q w p)
    (t : ℝ) : ‖multiplier p t‖ ≤ 1 := by
  have hz (k : ℤ) (hk : k ∉ hp.1.1.toFinset) : p k = 0 :=
    not_ne_iff.mp fun h => hk (hp.1.1.mem_toFinset.mpr h)
  rw [multiplier, tsum_eq_sum (s := hp.1.1.toFinset) (fun k hk => by rw [hz k hk, zero_mul])]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, wave_unit, mul_one]
  exact (tsum_eq_sum (s := hp.1.1.toFinset) (fun k hk => by rw [hz k hk, norm_zero])).symm.trans hp.2

lemma wave_power (t : ℝ) (k : ℕ) : wave (k * t) = wave t ^ k := by
  rw [wave, wave, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma box_multiplier (m n : ℕ) (t : ℝ) : multiplier (boxPower m n) t =
    ((∑ k ∈ range n, wave t ^ k) / n) ^ m := by
  rw [multiplier, walk_average m n (fun k => wave ((k : ℝ) * t)), div_pow]
  congr 1
  have he (f : Fin m → Fin n) : wave ((walk f : ℝ) * t) = ∏ i, wave t ^ (f i).val := by
    simp only [walk, Int.cast_sum, Int.cast_natCast, sum_mul, ← wave_power]
    unfold wave
    rw [Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  simp_rw [he]
  have h := Fintype.prod_sum (fun (_ : Fin m) (k : Fin n) => wave t ^ k.val)
  rw [← h, prod_const, card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => wave t ^ k)]

lemma geometric_decay {n : ℕ} (hn : 0 < n) {D t : ℝ} (hd : 1 ≤ (n : ℝ) * D)
    (ht : ¬ NearInteger D t) : ‖(∑ k ∈ range n, wave t ^ k) / n‖ ≤ 1 / 2 := by
  have hc : 4 * |t - round t| ≤ ‖wave t - 1‖ := B3.chord t
  have hn' : (0 : ℝ) < n := by positivity
  have ht' : D ≤ |t - round t| := le_of_not_ge fun h => ht ⟨_, h⟩
  have hch : 4 ≤ n * ‖wave t - 1‖ := by
    linarith only [hd, mul_le_mul_of_nonneg_left ht' hn'.le, mul_le_mul_of_nonneg_left hc hn'.le]
  have hmul : ‖∑ k ∈ range n, wave t ^ k‖ * ‖wave t - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, wave_unit, one_pow, norm_one]; norm_num)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hpos : 0 < ‖wave t - 1‖ := pos_of_mul_pos_right (by linarith : 0 < n * ‖wave t - 1‖) hn'.le
  exact (mul_le_mul_iff_left₀ hpos).mp (by linarith)

theorem box_decay {n : ℕ} (hn : 0 < n) (m : ℕ) {D t : ℝ} (hd : 1 ≤ (n : ℝ) * D)
    (ht : ¬ NearInteger D t) : ‖multiplier (boxPower m n) t‖ ≤ (1 / 2 : ℝ) ^ m := by
  rw [box_multiplier, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (geometric_decay hn hd ht) _

def repetitions (X : ℝ) := ⌈32 * Real.log X⌉₊

theorem fast_decay {X : ℝ} (hx : 1 ≤ X) {n : ℕ} (hn : 0 < n) {D t : ℝ}
    (hd : 1 ≤ (n : ℝ) * D) (ht : ¬ NearInteger D t) :
    ‖multiplier (boxPower (repetitions X) n) t‖ ≤ 1 / X ^ 16 := by
  have hx' : 0 < X := by linarith
  have hl := Real.log_nonneg hx
  have hr : 32 * Real.log X ≤ repetitions X := Nat.le_ceil _
  refine (box_decay hn _ hd ht).trans ?_
  rw [div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (repetitions X))
  push_cast; linarith

def bandKernel (X D : ℝ) := boxPower (repetitions X) ⌈1 / D⌉₊

lemma bandKernel_bound {X D : ℝ} (hx : 1 ≤ Real.log X) (hd : 0 < D) (hd' : D ≤ 1) :
    (repetitions X : ℝ) * ⌈1 / D⌉₊ * D ≤ 66 * Real.log X := by
  have hl : 0 < Real.log X := by linarith
  have hr : (repetitions X : ℝ) ≤ 33 * Real.log X :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * Real.log X)).le.trans (by linarith)
  have hn : (⌈1 / D⌉₊ : ℝ) * D ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / D)).le hd.le
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h; linarith
  rw [mul_assoc]
  exact (mul_le_mul hr hn (by positivity) (by positivity)).trans_eq (by ring)

theorem bandKernel_normal {X D : ℝ} (hx : 1 ≤ Real.log X) (hd : 0 < D) (hd' : D ≤ 1)
    {q : ℕ} {w : ℤ × ℤ} (hs : 66 * Real.log X * q * rad w ≤ D * Real.sqrt X) (hx' : 0 ≤ X) :
    NormalKernel X q w (bandKernel X D) := by
  apply normal_box (Nat.ceil_pos.mpr (by positivity))
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (Real.sq_sqrt hx').le
  apply (mul_le_mul_iff_right₀ hd).mp
  refine le_trans ?_ hs
  rw [show D * (↑(repetitions X) * (⌈1 / D⌉₊ : ℝ) * q * rad w) =
    ↑(repetitions X) * (⌈1 / D⌉₊ : ℝ) * D * q * rad w by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bandKernel_bound hx hd hd')
    (by positivity)) (by positivity)

theorem bandKernel_decay {X D t : ℝ} (hx : 1 ≤ X) (hd : 0 < D) (ht : ¬ NearInteger D t) :
    ‖multiplier (bandKernel X D) t‖ ≤ 1 / X ^ 16 :=
  fast_decay hx (Nat.ceil_pos.mpr (by positivity)) ((div_le_iff₀ hd).mp (Nat.le_ceil _)) ht

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
