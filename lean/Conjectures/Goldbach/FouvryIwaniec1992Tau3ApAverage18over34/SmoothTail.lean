import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothDefs
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
The omitted Fourier modes of the smoothed interval. A product of m
short averages makes their contribution at most (q / H / L)^m per
triple. The retained negative frequencies are the conjugates of the
positive ones.
-/
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Dwork.Tau.Mean

variable {q : ℕ} [NeZero q]

private lemma phase_neg' (t : ZMod q) : phase (-t) = conj (phase t) := by
  rw [← Complex.inv_eq_conj (norm_phase t)]
  exact AddChar.map_neg_eq_inv _ _

private lemma coef_neg (I : Finset ℕ) (t : ZMod q) : coef I (-t) = conj (coef I t) := by
  simp only [coef, map_sum, mul_neg, phase_neg']

private lemma weight_neg (I : Finset ℕ) (L m : ℕ) (t : ZMod q) :
    weight I L m (-t) = conj (weight I L m t) := by
  unfold weight
  rw [map_mul, map_pow, map_div₀, Complex.conj_natCast,
    coef_neg I t, coef_neg _ (-t)]

private lemma block_neg (u U v V b : ℕ) (t : ZMod q) :
    Recip.block u U v V b (-t) = conj (Recip.block u U v V b t) := by
  simp only [Recip.block, Recip.freq, Recip.invK, map_sum, mul_neg, neg_mul, phase_neg']

private lemma block_nat (a : ℤ) (u U v V t : ℕ) :
    Recip.block u U v V (res a q) (t : ZMod q) = row a q u U v V t := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have he : (res a q : ZMod q) = (a : ZMod q) := by
    rw [← Int.cast_natCast, cast_res hq, ZMod.intCast_mod]
  simp only [Recip.block, Recip.invK, Recip.freq, he, row, wave,
    dite_eq_right (NeZero.ne q)]

private lemma block_le (u U v V b : ℕ) (t : ZMod q) :
    ‖Recip.block u U v V b t‖ ≤ (U : ℝ) * V := by
  unfold Recip.block Recip.invK
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (U : ℝ)) fun y _ => (norm_sum_le _ _).trans ?_).trans ?_
  · simp only [norm_phase, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Recip.units_card_le q u U
  · rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Recip.units_card_le q v V) (by positivity)

private lemma weight_le (I : Finset ℕ) (L m : ℕ) {H : ℕ} (hH : 0 < H) {t : ZMod q}
    (ht : t ≠ 0) (hpos : H < t.val) (hneg : H < (-t).val) :
    ‖weight I L m t‖ ≤ (I.card : ℝ) * ((q : ℝ) / H / L)^m := by
  have hi : Icc 1 L = Ioc 0 L := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  rw [weight, norm_mul, norm_pow, norm_div, Complex.norm_natCast, hi]
  have hf := (le_min_iff.mp (norm_coef_le 0 L (neg_ne_zero.mpr ht))).2
  rw [neg_neg] at hf
  have hb : ‖coef (Ioc 0 L) (-t)‖ ≤ (q : ℝ) / H :=
    hf.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast (lt_min hneg hpos).le))
  gcongr
  exact norm_coef_le_card I t

private lemma modes {H : ℕ} (hH : 2 * H < q) (F : ZMod q → ℂ) (hf : ∀ t, F (-t) = conj (F t))
    {B : ℝ} (hb : 0 ≤ B)
    (htail : ∀ t : ZMod q, t ≠ 0 → H < t.val → H < (-t).val → ‖F t‖ ≤ B) :
    ‖∑ t ∈ (univ : Finset (ZMod q)).erase 0, F t‖ ≤
      (q : ℝ) * B + 2 * ‖∑ n ∈ Icc 1 H, F (n : ZMod q)‖ := by
  let I := Icc 1 H
  let P := I.image (fun n : ℕ => (n : ZMod q))
  let M := I.image (fun n : ℕ => -(n : ZMod q))
  let E := (univ : Finset (ZMod q)).erase 0
  have hp {t : ZMod q} : t ∈ P ↔ 1 ≤ t.val ∧ t.val ≤ H := by
    constructor
    · intro h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      rw [ZMod.val_natCast_of_lt (by omega : n < q)]
      exact ⟨hl,hu⟩
    · intro h
      exact mem_image.mpr ⟨t.val,mem_Icc.mpr h,ZMod.natCast_zmod_val t⟩
  have hm {t : ZMod q} : t ∈ M ↔ -t ∈ P := by
    simp only [M, P, mem_image, neg_eq_iff_eq_neg]
  have hne {t : ZMod q} (h : t ∈ P) : t ≠ 0 := ZMod.val_pos.mp (hp.mp h).1
  have hdis : Disjoint P M := by
    apply disjoint_left.mpr
    intro t ht ht'
    have : NeZero t := ⟨hne ht⟩
    have hh := (hp.mp (hm.mp ht')).2
    rw [ZMod.val_neg_of_ne_zero] at hh
    have := (hp.mp ht).2
    omega
  have hs : P ∪ M ⊆ E := by
    intro t ht
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases mem_union.mp ht with h|h
    · exact hne h
    · exact neg_ne_zero.mp (hne (hm.mp h))
  have ht : ‖∑ t ∈ E \ (P ∪ M), F t‖ ≤ (q : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => B) fun t h => ?_).trans ?_
    · obtain ⟨he,hno⟩ := mem_sdiff.mp h
      have hn := (mem_erase.mp he).1
      apply htail t hn
      · exact lt_of_not_ge (fun j => hno (mem_union.mpr (.inl
          (hp.mpr ⟨ZMod.val_pos.mpr hn,j⟩))))
      · exact lt_of_not_ge (fun j => hno (mem_union.mpr (.inr
          (hm.mpr (hp.mpr ⟨ZMod.val_pos.mpr (neg_ne_zero.mpr hn),j⟩)))))
    · rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hb
      exact_mod_cast ((card_le_univ _).trans_eq (ZMod.card q))
  have hi : Set.InjOn (fun n : ℕ => (n : ZMod q)) (↑I) := by
    intro n hn m hm h
    have hn' := (mem_Icc.mp hn).2
    have hm' := (mem_Icc.mp hm).2
    simpa only [ZMod.val_natCast_of_lt (by omega : n < q),
      ZMod.val_natCast_of_lt (by omega : m < q)] using congrArg ZMod.val h
  have hi' : Set.InjOn (fun n : ℕ => -(n : ZMod q)) (↑I) :=
    fun _ hn _ hm h => hi hn hm (neg_inj.mp h)
  rw [← sum_sdiff hs, sum_union hdis, sum_image hi, sum_image hi']
  simp_rw [hf]
  rw [← map_sum]
  exact (norm_add_le _ _).trans (add_le_add ht
    ((norm_add_le _ _).trans (by rw [Complex.norm_conj, two_mul])))


theorem full_le_low {a : ℤ} {u U v V L m H : ℕ} {I : Finset ℕ}
    (hH : 1 ≤ H) (hHq : 2 * H < q) :
    ‖full a q u U v V I L m‖ ≤
      (I.card : ℝ) * ((q : ℝ) / H / L)^m * (U * (V : ℝ)) +
      2 * low a q u U v V I L m H := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (0 : ℝ) < q := by positivity
  let B := (I.card : ℝ) * ((q : ℝ) / H / L)^m * (U * (V : ℝ))
  let F := fun t : ZMod q => weight I L m t * Recip.block u U v V (res a q) t
  have hf (t : ZMod q) : F (-t) = conj (F t) := by
    unfold F
    rw [weight_neg, block_neg, map_mul]
  have ht (t : ZMod q) (ht : t ≠ 0) (hpos : H < t.val) (hneg : H < (-t).val) :
      ‖F t‖ ≤ B := by
    unfold F B
    rw [norm_mul]
    exact mul_le_mul (weight_le I L m hH ht hpos hneg) (block_le _ _ _ _ _ _)
      (norm_nonneg _) (by positivity)
  have hl : low a q u U v V I L m H = (q : ℝ)⁻¹ * ‖∑ n ∈ Icc 1 H, F (n : ZMod q)‖ := by
    rw [low, ← Complex.norm_natCast q, ← norm_inv, ← norm_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    simp only [F, coeffAt, dite_eq_right (NeZero.ne q), block_nat, mul_assoc]
  rw [full, norm_mul, norm_inv, Complex.norm_natCast, hl]
  have hb : 0 ≤ B := by unfold B; positivity
  refine (mul_le_mul_of_nonneg_left (modes hHq F hf hb ht) (by positivity : 0 ≤ (q : ℝ)⁻¹)).trans ?_
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hqr.ne', one_mul, mul_left_comm]

end Dwork.Tau.Mean
