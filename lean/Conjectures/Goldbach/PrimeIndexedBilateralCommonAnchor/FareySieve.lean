import Mathlib

open Finset
open scoped Classical ComplexConjugate

namespace BilateralAnchor.Farey

abbrev Arc := AddCircle (1 : ℝ)

noncomputable def grid (d : ℕ) : Finset Arc :=
  (range d).image (fun a : ℕ => (((a : ℝ) / d : ℝ) : Arc))

noncomputable def phase (n : ℕ) (x : Arc) : ℂ :=
  (AddCircle.toCircle (n • x) : ℂ)

noncomputable def divisorSum (D : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 D, if d ∣ n then a d else 0

def far (N H B : ℕ) (x : Arc) : Prop :=
  ∀ q ∈ Icc 1 ⌊(Real.log N)^B⌋₊, (Real.log N)^B / H < ‖q • x‖

noncomputable def decay (H : ℕ) (x : Arc) : ℝ := 1 / (1 + H * ‖x‖)

theorem mem_grid {d : ℕ} (hd : 0 < d) {x : Arc} : x ∈ grid d ↔ d • x = 0 := by
  rw [AddCircle.nsmul_eq_zero_iff hd]
  simp only [grid, mem_image, mem_range, mul_one]

theorem grid_injective {d : ℕ} (hd : 0 < d) :
    Set.InjOn (fun a : ℕ => (((a : ℝ)/d : ℝ) : Arc)) (↑(range d) : Set ℕ) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  intro a ha b hb h
  change (((a : ℝ) / d : ℝ) : Arc) = (((b : ℝ) / d : ℝ) : Arc) at h
  rw [← ZMod.toAddCircle_natCast, ← ZMod.toAddCircle_natCast, ZMod.toAddCircle_inj] at h
  rw [← ZMod.val_natCast_of_lt (mem_range.mp ha), h, ZMod.val_natCast_of_lt (mem_range.mp hb)]

theorem grid_card {d : ℕ} (hd : 0 < d) : (grid d).card = d := by
  rw [grid, card_image_of_injOn (grid_injective hd), card_range]

theorem grid_separated {d : ℕ} (hd : 0 < d) {x y : Arc}
    (hx : x ∈ grid d) (hy : y ∈ grid d) (hne : x ≠ y) :
    1 ≤ (d : ℝ) * ‖x-y‖ := by
  have h : d • (x-y) = 0 := by
    rw [smul_sub, (mem_grid hd).mp hx, (mem_grid hd).mp hy, sub_self]
  have h₁ : addOrderOf (x-y) ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  have h₂ : IsOfFinAddOrder (x-y) :=
    addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos h₁ hd)
  have h₃ := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder h₂
    (sub_ne_zero.mpr hne)
  rw [nsmul_eq_mul] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hd h₁))
    (norm_nonneg _))

theorem phase_norm (n : ℕ) (x : Arc) : ‖phase n x‖ = 1 := Circle.norm_coe _

theorem phase_add (n : ℕ) (x y : Arc) : phase n (x+y) = phase n x * phase n y := by
  rw [phase, smul_add, AddCircle.toCircle_add]
  rfl

theorem phase_sub (n : ℕ) (x y : Arc) : phase n (x-y) = phase n x * conj (phase n y) := by
  rw [sub_eq_add_neg, phase_add]
  congr 1
  rw [phase, smul_neg, AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj _

theorem phase_add_left (n m : ℕ) (x : Arc) : phase (n+m) x = phase n x * phase m x := by
  rw [phase, add_smul, AddCircle.toCircle_add]
  rfl

theorem phase_pow (n : ℕ) (x : Arc) :
    phase n x = (AddCircle.toCircle x : ℂ)^n := by
  rw [phase, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem phase_zero (n : ℕ) : phase n 0 = 1 := by simp [phase]

theorem decay_nonneg (H : ℕ) (x : Arc) : 0 ≤ decay H x := by unfold decay; positivity

theorem decay_le_one (H : ℕ) (x : Arc) : decay H x ≤ 1 := by
  unfold decay
  exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))

theorem decay_product (H : ℕ) (x y : Arc) :
    decay H x * decay H y ≤ decay H (x-y) * (decay H x + decay H y) := by
  unfold decay
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le x y) (Nat.cast_nonneg (α := ℝ) H)]

theorem representative (x : Arc) : ∃ a : ℝ, (a : Arc) = x ∧ |a| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    refine ⟨x - round x, ?_, UnitAddCircle.norm_eq.symm⟩
    rw [AddCircle.coe_sub, show ((round x : ℤ) : ℝ) = round x • (1 : ℝ) by simp,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

theorem norm_coe_le (x : ℝ) : ‖(x : Arc)‖ ≤ |x| := by
  rcases le_or_gt |x| (|(1 : ℝ)| / 2) with h | h
  · exact ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr h).le
  · exact (AddCircle.norm_le_half_period _ one_ne_zero).trans h.le

end BilateralAnchor.Farey

open Finset

namespace BilateralAnchor.Farey

private theorem nat_range_pack {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ range n, (1 / (1 + t * ((i : ℝ) + 1)))^2 ≤
      (1 - 1 / (1 + t * n)) / t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add ih le_rfl).trans ?_
    have hp : 0 < 1 + t * n := by positivity
    rw [mul_add t, mul_one, ← add_assoc]
    field_simp
    nlinarith [mul_pos ht hp]

theorem nat_pack_pos {t : ℝ} (ht : 0 < t) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, (1 / (1 + t * i))^2 ≤ 1 / t := by
  let n := s.sup id
  have hsub : s.image Nat.pred ⊆ range n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h : i ≤ n := le_sup (f := id) hi
    exact mem_range.mpr ((Nat.pred_lt (hs i hi).ne').trans_le h)
  have hinj : Set.InjOn Nat.pred (↑s : Set ℕ) := by
    intro i hi j hj he
    have hi' := hs i hi
    have hj' := hs j hj
    rw [← Nat.succ_pred_eq_of_pos hi', he, Nat.succ_pred_eq_of_pos hj']
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ => (1 / (1 + t * ((i : ℝ) + 1)))^2)
    hsub (fun _ _ _ => sq_nonneg _)
  rw [sum_image hinj] at h
  refine (le_of_eq ?_).trans (h.trans ((nat_range_pack ht n).trans ?_))
  · refine sum_congr rfl fun i hi => ?_
    rw [← Nat.cast_succ, Nat.succ_pred_eq_of_pos (hs i hi)]
  · exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) ht.le

theorem nat_pack {t : ℝ} (ht : 0 < t) (s : Finset ℕ) :
    ∑ i ∈ s, (1 / (1 + t * i))^2 ≤ 1 + 1 / t := by
  by_cases h : 0 ∈ s
  · rw [← add_sum_erase _ _ h]
    simpa using add_le_add (show (1/(1+t*(0 : ℕ)))^2 ≤ 1 by simp)
      (nat_pack_pos ht (s.erase 0) (fun _ hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1))
  · exact (nat_pack_pos ht s (fun i hi => Nat.pos_of_ne_zero fun he => h (he ▸ hi))).trans
      (le_add_of_nonneg_left zero_le_one)

end BilateralAnchor.Farey

open Finset

namespace BilateralAnchor.Farey

def separated (D : ℕ) (S : Finset Arc) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ (D : ℝ) * ‖x-y‖

variable {H D : ℕ} {S : Finset Arc}

private theorem pack_injection (_hd : 0 < D) (hs : separated D S) (z : Arc)
    (f : Arc → ℝ) (hf : ∀ x, (f x : Arc) = z+x ∧ |f x| = ‖z+x‖)
    {A : Finset Arc} (ha : A ⊆ S)
    (hsign : (∀ x ∈ A, 0 ≤ f x) ∨ (∀ x ∈ A, f x ≤ 0)) :
    Set.InjOn (fun x => ⌊(D : ℝ) * ‖z+x‖⌋₊) (↑A : Set Arc) := by
  intro x hx y hy h
  by_contra hne
  have h₁ : 1 ≤ (D : ℝ) * |f x - f y| := by
    refine (hs x (ha hx) y (ha hy) hne).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have ht := norm_coe_le (f x - f y)
    rw [AddCircle.coe_sub, (hf x).1, (hf y).1, add_sub_add_left_eq_sub] at ht
    exact ht
  have ex := Nat.floor_le (show 0 ≤ (D : ℝ) * ‖z+x‖ by positivity)
  have ey := Nat.floor_le (show 0 ≤ (D : ℝ) * ‖z+y‖ by positivity)
  have lx := Nat.lt_floor_add_one ((D : ℝ) * ‖z+x‖)
  have ly := Nat.lt_floor_add_one ((D : ℝ) * ‖z+y‖)
  change ⌊(D : ℝ) * ‖z+x‖⌋₊ = ⌊(D : ℝ) * ‖z+y‖⌋₊ at h
  rw [h] at ex lx
  have hh : (D : ℝ) * |f x - f y| < 1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D), ← abs_mul, abs_lt]
    rcases hsign with hpos | hneg
    · have hx' := (abs_of_nonneg (hpos x hx)).symm.trans (hf x).2
      have hy' := (abs_of_nonneg (hpos y hy)).symm.trans (hf y).2
      rw [hx',hy']
      constructor <;> linarith
    · have hx' := (abs_of_nonpos (hneg x hx)).symm.trans (hf x).2
      have hy' := (abs_of_nonpos (hneg y hy)).symm.trans (hf y).2
      rw [show f x = -‖z+x‖ by linarith, show f y = -‖z+y‖ by linarith]
      constructor <;> linarith
  exact h₁.not_gt hh

private theorem pack_half (hd : 0 < D) (hh : 0 < H) (z : Arc) (A : Finset Arc)
    (hinj : Set.InjOn (fun x => ⌊(D : ℝ) * ‖z+x‖⌋₊) (↑A : Set Arc)) :
    ∑ x ∈ A, decay H (z+x)^2 ≤
      ∑ i ∈ A.image (fun x => ⌊(D : ℝ) * ‖z+x‖⌋₊),
        (1 / (1 + ((H : ℝ) / D) * i))^2 := by
  rw [sum_image hinj]
  refine sum_le_sum fun x _ => pow_le_pow_left₀ (decay_nonneg H _) ?_ 2
  unfold decay
  refine one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (D : ℝ)*‖z+x‖))
    (by positivity : 0 ≤ (H : ℝ)/D)).trans_eq ?_
  field_simp

theorem pack_both (hd : 0 < D) (hs : separated D S) (hh : 0 < H) (z : Arc)
    (C : ℝ) (hc : ∀ A : Finset Arc, A ⊆ S →
      (∑ i ∈ A.image (fun x => ⌊(D : ℝ) * ‖z+x‖⌋₊),
        (1 / (1 + ((H : ℝ) / D) * i))^2) ≤ C) :
    (∑ x ∈ S, decay H (z+x)^2) ≤ 2*C := by
  choose f hf using (fun x : Arc => representative (z+x))
  rw [← sum_filter_add_sum_filter_not S (fun x => 0 ≤ f x), two_mul]
  refine add_le_add ((pack_half hd hh z _ ?_).trans (hc _ (filter_subset _ _)))
    ((pack_half hd hh z _ ?_).trans (hc _ (filter_subset _ _)))
  · exact pack_injection hd hs z f hf (filter_subset _ _) (Or.inl fun _ h => (mem_filter.mp h).2)
  · exact pack_injection hd hs z f hf (filter_subset _ _)
      (Or.inr fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le)

theorem pack (hd : 0 < D) (hs : separated D S) (hh : 0 < H) (z : Arc) :
    (∑ x ∈ S, decay H (z+x)^2) ≤ 2*(1 + (D : ℝ)/H) := by
  refine pack_both hd hs hh z _ ?_
  intro A _
  simpa only [one_div, inv_div] using
    nat_pack (by positivity : 0 < (H : ℝ)/D) (A.image (fun x => ⌊(D : ℝ)*‖z+x‖⌋₊))

theorem pack_away (hd : 0 < D) (hs : separated D S) (hh : 0 < H) (z : Arc)
    (hz : ∀ x ∈ S, 1 ≤ (D : ℝ)*‖z+x‖) :
    (∑ x ∈ S, decay H (z+x)^2) ≤ 2*((D : ℝ)/H) := by
  refine pack_both hd hs hh z _ ?_
  intro A ha
  rw [← inv_div (H : ℝ) D, ← one_div]
  refine nat_pack_pos (by positivity) _ ?_
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Nat.floor_pos.mpr (hz x (ha hx))

theorem grid_sep (hd : 0 < D) : separated D (grid D) :=
  fun _ hx _ hy hne => grid_separated hd hx hy hne

end BilateralAnchor.Farey

open Finset

namespace BilateralAnchor.Farey

noncomputable def kernel (m : ℕ) (x : Arc) : ℂ := ∑ n ∈ range m, phase n x

theorem phase_distance (x : Arc) :
    ‖x‖ ≤ ‖(AddCircle.toCircle x : ℂ) - 1‖ := by
  obtain ⟨a, rfl, ha⟩ := representative x
  have hπ := Real.pi_pos
  have he : |a| ≤ 1/2 := by
    simpa only [ha, abs_one] using
      (AddCircle.norm_le_half_period 1 one_ne_zero (x := (a : Arc)))
  have h : |Real.pi * a| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    linarith [mul_le_mul_of_nonneg_left he hπ.le]
  rw [← ha, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
    mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * a) / 2 = Real.pi * a by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at ht
  linarith [abs_nonneg a]

theorem kernel_small (m : ℕ) (x : Arc) : ‖kernel m x‖ ≤ m := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [phase_norm]

theorem kernel_product (m : ℕ) (x : Arc) : ‖kernel m x‖ * ‖x‖ ≤ 2 := by
  refine (mul_le_mul_of_nonneg_left (phase_distance x) (norm_nonneg _)).trans ?_
  simp only [kernel, phase_pow]
  rw [← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, Circle.norm_coe, one_pow, norm_one]
  norm_num

theorem kernel_bound {H m : ℕ} (hm : m ≤ 1100 * H) (x : Arc) :
    ‖kernel m x‖ ≤ 1102 * H * decay H x := by
  have hm' : (m : ℝ) ≤ 1100 * H := by exact_mod_cast hm
  rw [decay, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  linarith [kernel_small m x,
    mul_le_mul_of_nonneg_left (kernel_product m x) (Nat.cast_nonneg (α := ℝ) H)]

theorem short_kernel_bound {H m : ℕ} (hm : m ≤ 2 * H) (x : Arc) :
    ‖kernel m x‖ ≤ 4 * H * decay H x := by
  have hm' : (m : ℝ) ≤ 2 * H := by exact_mod_cast hm
  rw [decay, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  linarith [kernel_small m x,
    mul_le_mul_of_nonneg_left (kernel_product m x) (Nat.cast_nonneg (α := ℝ) H)]

theorem short_grid_sum {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ x ∈ grid d, phase n x = if d ∣ n then (d : ℂ) else 0 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have he (a : ℕ) : phase n ((a : ℝ)/d : ℝ) =
      (AddCircle.toCircle (((n : ℝ)/d : ℝ) : Arc) : ℂ)^a := by
    rw [← phase_pow, phase, phase, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, mul_comm (n : ℝ)]
  rw [grid, sum_image (grid_injective hd)]
  simp_rw [he]
  split_ifs with h
  · obtain ⟨n,rfl⟩ := h
    rw [Nat.cast_mul, mul_comm (d : ℝ), mul_div_cancel_right₀ _
      (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
    have hz : ((n : ℝ) : Arc) = 0 := by
      rw [show (n : ℝ) = n • (1 : ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period,
        smul_zero]
    simp [hz]
  · let x := (((n : ℝ)/d : ℝ) : Arc)
    have hx : x ≠ 0 := by
      unfold x
      rw [← ZMod.toAddCircle_natCast, Ne, ZMod.toAddCircle_eq_zero,
        ZMod.natCast_eq_zero_iff]
      exact h
    have hne : (AddCircle.toCircle x : ℂ) - 1 ≠ 0 :=
      norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le (phase_distance x))
    have hh : d • x = 0 := (mem_grid hd).mp
      (by unfold x; rw [← ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]
          exact mem_image.mpr ⟨_, mem_range.mpr (ZMod.val_lt _),rfl⟩)
    change (∑ a ∈ range d, (AddCircle.toCircle x : ℂ)^a) = 0
    apply mul_right_cancel₀ hne
    rw [zero_mul, geom_sum_mul, ← phase_pow, phase, hh, AddCircle.toCircle_zero, Circle.coe_one,
      sub_self]

end BilateralAnchor.Farey

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Farey

noncomputable def wave (S : Finset Arc) (c : Arc → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ S, c x * phase n x

noncomputable def shifted (S : Finset Arc) (c : Arc → ℂ) (n m : ℕ) : ℂ :=
  ∑ x ∈ S, c x * phase n x * conj (phase m x)

theorem wave_shifted (S : Finset Arc) (c : Arc → ℂ) (n m : ℕ) :
    shifted S c (n+m) m = wave S c n := by
  refine sum_congr rfl fun x _ => ?_
  rw [phase_add_left, mul_assoc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    phase_norm, one_pow, Complex.ofReal_one, mul_one]

theorem sum_shifted {N : ℕ} (S : Finset Arc) (c : Arc → ℂ) :
    N * (∑ n ∈ Icc 1 N, ‖wave S c n‖ ^ 2) ≤
      ∑ m ∈ range N, ∑ n ∈ range (2*N), ‖shifted S c n m‖ ^ 2 := by
  rw [show (N : ℝ) * (∑ n ∈ Icc 1 N, ‖wave S c n‖ ^ 2) =
      ∑ _m ∈ range N, ∑ n ∈ Icc 1 N, ‖wave S c n‖ ^ 2 by simp]
  refine sum_le_sum fun m hm => ?_
  have hsub : (Icc 1 N).image (fun n => n + m) ⊆ range (2*N) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hm ⊢
    rw [mem_Icc] at hn
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _))
  rw [sum_image (by exact fun _ _ _ _ h => Nat.add_right_cancel h)]
  simp_rw [wave_shifted]
  exact le_rfl

theorem norm_sq_complex (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem shifted_expand (S : Finset Arc) (c : Arc → ℂ) (n m : ℕ) :
    ((‖shifted S c n m‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ S, ∑ y ∈ S,
      c x * conj (c y) * phase n (x-y) * conj (phase m (x-y)) := by
  rw [norm_sq_complex, shifted, map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [phase_sub, map_mul, starRingEnd_self_apply]
  ring

theorem shifted_gram (S : Finset Arc) (c : Arc → ℂ) (N : ℕ) :
    ((∑ m ∈ range N, ∑ n ∈ range (2*N), ‖shifted S c n m‖ ^ 2 : ℝ) : ℂ) =
    ∑ x ∈ S, ∑ y ∈ S,
      c x * conj (c y) * kernel (2*N) (x-y) * conj (kernel N (x-y)) := by
  have h (m : ℕ) :
      ((∑ n ∈ range (2*N), ‖shifted S c n m‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S,
        c x * conj (c y) * kernel (2*N) (x-y) * conj (phase m (x-y)) := by
    rw [Complex.ofReal_sum]
    simp_rw [shifted_expand]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← mul_sum]
    rfl
  rw [Complex.ofReal_sum]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, ← map_sum]
  rfl

end BilateralAnchor.Farey

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Farey

theorem decay_flip (N : ℕ) (x y : Arc) : decay N (x-y) = decay N (y-x) := by
  unfold decay
  rw [norm_sub_rev]

theorem gram_entry (N : ℕ) (c : Arc → ℂ) (x y : Arc) :
    ‖c x * conj (c y) * kernel (2*N) (x-y) * conj (kernel N (x-y))‖ ≤
      8*(N:ℝ)^2 * (‖c x‖^2 * decay N (x-y)^2 + ‖c y‖^2 * decay N (y-x)^2) := by
  rw [decay_flip N y x, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
    mul_assoc (‖c x‖ * ‖c y‖)]
  have h1 := short_kernel_bound (show 2*N ≤ 2*N from le_rfl) (x-y)
  have h2 := short_kernel_bound (show N ≤ 2*N by omega) (x-y)
  refine (mul_le_mul (show ‖c x‖ * ‖c y‖ ≤ (‖c x‖^2 + ‖c y‖^2)/2 by
    nlinarith [sq_nonneg (‖c x‖ - ‖c y‖)]) (mul_le_mul h1 h2 (norm_nonneg _)
      ((norm_nonneg _).trans h1)) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem large_sieve {D N : ℕ} {S : Finset Arc} (hd : 0 < D) (hs : separated D S)
    (hn : 0 < N) (c : Arc → ℂ) :
    ∑ n ∈ Icc 1 N, ‖wave S c n‖ ^ 2 ≤
      32 * ((N : ℝ) + D) * ∑ x ∈ S, ‖c x‖ ^ 2 := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have he (x : Arc) : ∑ y ∈ S, decay N (x-y)^2 ≤ 2 * (1 + (D : ℝ)/N) := by
    have h := pack hd hs hn (-x)
    simpa only [neg_add_eq_sub, ← decay_flip N x] using h
  let f (x y : Arc) := ‖c x‖^2 * decay N (x-y)^2
  have hr : ∑ x ∈ S, ∑ y ∈ S, f x y ≤
      (∑ x ∈ S, ‖c x‖^2) * (2*(1 + (D : ℝ)/N)) := by
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    unfold f
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (he x) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hn'
  refine (sum_shifted S c).trans ?_
  let A := ∑ m ∈ range N, ∑ n ∈ range (2*N), ‖shifted S c n m‖ ^ 2
  have ha : ‖(A : ℂ)‖ = A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sum_nonneg fun m _ => sum_nonneg fun n _ => sq_nonneg _
  change A ≤ _
  rw [← ha]
  unfold A
  rw [shifted_gram]
  have hu : ∀ x : Arc,
      ‖∑ y ∈ S, c x * conj (c y) * kernel (2*N) (x-y) * conj (kernel N (x-y))‖ ≤
      8*(N:ℝ)^2 * ((∑ y ∈ S, f x y) + ∑ y ∈ S, f y x) := by
    intro x
    rw [← sum_add_distrib, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun y _ => gram_entry N c x y)
  refine ((norm_sum_le _ _).trans (sum_le_sum fun x _ => hu x)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_comm (s := S) (t := S) (f := fun x y => f y x)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hr hr) (by positivity : 0 ≤ 8*(N:ℝ)^2)).trans_eq ?_
  field_simp
  ring

end BilateralAnchor.Farey
