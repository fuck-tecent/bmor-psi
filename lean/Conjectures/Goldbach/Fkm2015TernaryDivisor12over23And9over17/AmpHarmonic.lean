import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPhase
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRTDefs

/-!
The complete product-frequency average costs one harmonic sum. The interval
can be longer than the modulus. We separate its zero frequency, then use
the nonzero interval bound of SieveParity/KloostermanGeneralWeilBound.
Chinese remaindering and multiplication by units simply permute the waves.
-/

noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

variable {m n p c d : ℕ} [NeZero m] [NeZero n] [NeZero p] [NeZero c] [NeZero d]

private def wave (x : ZMod m) (w : ℕ) : ℂ := phase (x * (w : ZMod m))

private def totalTone (A : ℕ) (g : ℕ → ℂ) : ℝ := ‖∑ w ∈ Icc 1 A, g w‖

private theorem totalTone_wave (A : ℕ) (x : ZMod m) :
    totalTone A (wave x) = ‖coef (Ioc 0 A) (-x)‖ := by
  have hi : Icc 1 A = Ioc 0 A := by ext i; simp [Nat.succ_le_iff]
  simp only [totalTone, wave, coef, hi, neg_mul_neg, mul_comm x]

private theorem wave_nonzero (A : ℕ) {x : ZMod m} (hx : x ≠ 0) :
    totalTone A (wave x) ≤ (m : ℝ) * ((x.val : ℝ)⁻¹ + ((-x).val : ℝ)⁻¹) := by
  rw [totalTone_wave, coef_eq_interval, neg_neg]
  have hu := intervalFourier_norm_le_reciprocals (q := m) ((0 : ℤ) + 1) (A - 0) x.val
    (ZMod.val_pos.mpr hx) x.val_lt
  have : NeZero x := ⟨hx⟩
  rw [ZMod.natCast_zmod_val] at hu
  rw [ZMod.val_neg_of_ne_zero]
  exact hu

private theorem wave_sum (m : ℕ) [NeZero m] (A : ℕ) :
    ∑ x : ZMod m, totalTone A (wave x) ≤ A + 32 * (m : ℝ) * (1 + Real.log m) := by
  let U := (univ : Finset (ZMod m)).erase 0
  let f (x : ZMod m) : ℝ := (x.val : ℝ)⁻¹
  have he : ∑ x ∈ U, f (-x) = ∑ x ∈ U, f x := by
    have hn : ∀ x ∈ U, -x ∈ U := fun x hx =>
      mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1, mem_univ _⟩
    exact sum_bij' (fun x _ => -x) (fun x _ => -x) hn hn
      (fun x _ => neg_neg _) (fun x _ => neg_neg _) (fun _ _ => rfl)
  have hf : ∑ x ∈ U, f x ≤ 1 + Real.log m := by
    have hsub : U.image ZMod.val ⊆ Icc 1 m := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨ZMod.val_pos.mpr (mem_erase.mp hx).1, x.val_lt.le⟩
    calc
      _ = ∑ i ∈ U.image ZMod.val, (i:ℝ)⁻¹ := by
        rw [sum_image (ZMod.val_injective m).injOn]
      _ ≤ ∑ i ∈ Icc 1 m, (i:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := by
        simpa only [one_div, add_comm] using
          InverseCompletion.sum_inv_Icc_le_log_add_one m (NeZero.pos m)
  have hz : totalTone A (wave (0 : ZMod m)) = A := by
    simp [totalTone, wave, Nat.card_Icc]
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod m)), hz]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ x ∈ U, (m:ℝ) * (f x + f (-x)) :=
      sum_le_sum fun _ hx => wave_nonzero A (mem_erase.mp hx).1
    _ = (m:ℝ) * ((∑ x ∈ U, f x) + ∑ x ∈ U, f x) := by
      rw [← mul_sum, sum_add_distrib, he]
    _ ≤ (m:ℝ) * ((1 + Real.log m) + (1 + Real.log m)) :=
      mul_le_mul_of_nonneg_left (add_le_add hf hf) (by positivity)
    _ ≤ _ := by
      have hn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast NeZero.pos m)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

private theorem wave_product (h : m.Coprime n) (F : (ℕ → ℂ) → ℝ) :
    (∑ z : ZMod (m*n), F (wave z)) =
      ∑ u : ZMod m, ∑ v : ZMod n, F (wave u * wave v) := by
  obtain ⟨a,b,⟨a,rfl⟩,⟨b,rfl⟩,hr⟩ := phase_crt h
  let e := (ZMod.chineseRemainder h).toEquiv.trans (Equiv.prodCongr a.mulLeft b.mulLeft)
  trans ∑ z : ZMod m × ZMod n, F (wave z.1 * wave z.2)
  · refine Fintype.sum_equiv e _ _ fun z => congrArg F ?_
    funext w
    change phase (z * (w : ZMod (m*n))) =
      phase ((a.val * (ZMod.chineseRemainder h z).1) * (w : ZMod m)) *
      phase ((b.val * (ZMod.chineseRemainder h z).2) * (w : ZMod n))
    rw [hr, map_mul, map_natCast]
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, mul_assoc]
  · exact Fintype.sum_prod_type _

theorem massTone_all (hpc : p.Coprime c) (hpd : p.Coprime d) (hcd : c.Coprime d) (A : ℕ) :
    (∑ t : ZMod p, ∑ x : ZMod c, ∑ y : ZMod d, massTone t x y A) ≤
      A + 32 * (p:ℝ) * c * d * (1 + Real.log ((p:ℝ)*c*d)) := by
  have h := wave_sum (p*c*d) A
  rw [wave_product (hpd.mul_left hcd),
      wave_product hpc (fun g => ∑ y : ZMod d, totalTone A (g * wave y))] at h
  simp only [Nat.cast_mul, mul_assoc] at h ⊢
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
  simp [massTone, tone, totalTone, wave, neg_mul, mul_assoc]

theorem massTone_zero (p : ℕ) [NeZero p] (hcd : c.Coprime d) (A : ℕ) :
    (∑ x : ZMod c, ∑ y : ZMod d, massTone (0 : ZMod p) x y A) ≤
      A + 32 * (c:ℝ) * d * (1 + Real.log ((c:ℝ)*d)) := by
  have h := wave_sum (c*d) A
  rw [wave_product hcd] at h
  simp only [Nat.cast_mul, mul_assoc] at h ⊢
  refine le_trans (le_of_eq ?_) h
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
  simp [massTone, tone, totalTone, wave, neg_mul]

theorem massTone_same (hpc : p.Coprime c) (x : ZMod c) (A : ℕ) :
    (∑ t : ZMod p, ∑ y : ZMod c, massTone t x y A) ≤
      A + 32 * (p:ℝ) * c * (1 + Real.log ((p:ℝ)*c)) := by
  have h := wave_sum (p*c) A
  rw [wave_product hpc] at h
  simp only [Nat.cast_mul, mul_assoc] at h ⊢
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.addLeft (-x)) _ _ fun y => ?_
  simp [massTone, tone, totalTone, wave, add_mul, neg_mul, phase_add, mul_assoc]

theorem massTone_zero_same (p : ℕ) [NeZero p] (x : ZMod c) (A : ℕ) :
    (∑ y : ZMod c, massTone (0 : ZMod p) x y A) ≤
      A + 32 * (c:ℝ) * (1 + Real.log c) := by
  refine le_trans (le_of_eq ?_) (wave_sum c A)
  refine Fintype.sum_equiv (Equiv.addLeft (-x)) _ _ fun y => ?_
  simp [massTone, tone, totalTone, wave, add_mul, neg_mul, phase_add]

theorem massTone_nonneg (t : ZMod p) (x : ZMod c) (y : ZMod d) (A : ℕ) :
    0 ≤ massTone t x y A := norm_nonneg _

private theorem zero_row (p c d : ℕ) [NeZero p] [NeZero c] [NeZero d] (A : ℕ) :
    (A:ℝ) ≤ ∑ y : ZMod d, massTone (0 : ZMod p) (0 : ZMod c) y A := by
  have he : massTone (0 : ZMod p) (0 : ZMod c) (0 : ZMod d) A = A := by
    simp [massTone, tone, Nat.card_Icc]
  exact he.symm.le.trans (single_le_sum (f := fun y => massTone (0 : ZMod p) (0 : ZMod c) y A)
    (fun _ _ => massTone_nonneg _ _ _ _) (mem_univ (0 : ZMod d)))

theorem massTone_ne (hpc : p.Coprime c) (hpd : p.Coprime d) (hcd : c.Coprime d) (A : ℕ) :
    (∑ t : ZMod p, ∑ x ∈ (univ : Finset (ZMod c)).erase 0, ∑ y : ZMod d, massTone t x y A) ≤
      32 * (p:ℝ) * c * d * (1 + Real.log ((p:ℝ)*c*d)) := by
  have hz : (A:ℝ) ≤ ∑ t : ZMod p, ∑ y : ZMod d, massTone t (0 : ZMod c) y A :=
    (zero_row p c d A).trans
      (single_le_sum (f := fun t => ∑ y : ZMod d, massTone t (0 : ZMod c) y A)
        (fun t _ => sum_nonneg fun y _ => massTone_nonneg t (0 : ZMod c) y A)
        (mem_univ (0 : ZMod p)))
  simp_rw [sum_erase_eq_sub (mem_univ (0 : ZMod c))]
  rw [sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr ((massTone_all hpc hpd hcd A).trans (add_le_add hz le_rfl))

theorem massTone_zero_ne (p : ℕ) [NeZero p] (hcd : c.Coprime d) (A : ℕ) :
    (∑ x ∈ (univ : Finset (ZMod c)).erase 0, ∑ y : ZMod d, massTone (0 : ZMod p) x y A) ≤
      32 * (c:ℝ) * d * (1 + Real.log ((c:ℝ)*d)) := by
  rw [sum_erase_eq_sub (mem_univ (0 : ZMod c))]
  exact sub_le_iff_le_add'.mpr
    ((massTone_zero p hcd A).trans (add_le_add (zero_row p c d A) le_rfl))

theorem massTone_zero_eq (p : ℕ) [NeZero p] (x : ZMod c) (A : ℕ) :
    massTone (0 : ZMod p) x x A = (A:ℝ) := by
  simp [massTone, tone, ← phase_add, Nat.card_Icc]

theorem massTone_zero_same_ne (p : ℕ) [NeZero p] (x : ZMod c) (A : ℕ) :
    (∑ y : ZMod c, if x = y then 0 else massTone (0 : ZMod p) x y A) ≤
      32 * (c:ℝ) * (1 + Real.log c) := by
  have he (y : ZMod c) :
      (if x = y then 0 else massTone (0 : ZMod p) x y A) =
        massTone (0 : ZMod p) x y A - (if x = y then (A:ℝ) else 0) := by
    by_cases hy : x = y
    · subst y
      simp [massTone_zero_eq]
    · simp [hy]
  simp only [he, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  exact sub_le_iff_le_add'.mpr (massTone_zero_same p x A)

end Dwork.FKM
