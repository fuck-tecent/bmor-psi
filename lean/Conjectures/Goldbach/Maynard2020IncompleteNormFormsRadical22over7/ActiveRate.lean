import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.InteriorBoxes
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.QuantitativeEuler

/- Dependency from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ActiveRate (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset NumberField CMGold MaynardOrderPartition MaynardTruncated
open scoped Classical nonZeroDivisors

noncomputable section
variable {α ι β : Type*} {K : Type} [Field K] [NumberField K]

def fiberMean (B : Finset α) (p : α → β) (q : α → ℝ) (x : α) : ℝ :=
  (∑ y ∈ B with p y = p x, q y) / ((B.filter fun y => p y = p x).card:ℝ)

theorem fiberMean_sum (B : Finset α) (p : α → β) (q : α → ℝ) (b : β) :
    (∑ x ∈ B with p x = b, fiberMean B p q x) = ∑ x ∈ B with p x = b, q x := by
  let V := B.filter fun x => p x = b
  by_cases h : V.Nonempty
  · have hc : 0 < (V.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    calc
      _ = ∑ _x ∈ V, (∑ y ∈ V, q y) / (V.card:ℝ) := by
        apply sum_congr rfl
        intro x hx
        rw [fiberMean,(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']
  · change (∑ x ∈ V, _) = ∑ x ∈ V, q x
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,sum_empty]

theorem fiberMean_cancel (B : Finset α) (p : α → β) (q : α → ℝ) (v : β → ℝ) :
    ∑ x ∈ B, (q x - fiberMean B p q x) * v (p x) = 0 := by
  have hm : Set.MapsTo p ↑B ↑(B.image p) := fun x hx => mem_image_of_mem p hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_eq_zero
  intro y _
  calc
    _ = ∑ x ∈ B with p x = y, (q x - fiberMean B p q x)*v y :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = 0 := by rw [←sum_mul,sum_sub_distrib,fiberMean_sum,sub_self,zero_mul]

theorem fiberMean_norm (B : Finset α) (p : α → β) (A : Finset ι) (q : ι → α → ℝ)
    (hq : ∀ y ∈ B, ∑ j ∈ A, |q j y| ≤ 1) (x : α) :
    ∑ j ∈ A, |fiberMean B p (q j) x| ≤ 1 := by
  let V := B.filter fun y => p y = p x
  by_cases h : V.Nonempty
  · have hc : 0 < (V.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    simp only [fiberMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),←sum_div]
    apply (div_le_iff₀ hc).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ j ∈ A, ∑ y ∈ V, |q j y| := sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
      _ ≤ ∑ _y ∈ V, (1:ℝ) := by
        rw [sum_comm]
        exact sum_le_sum fun y hy => hq y (mem_filter.mp hy).1
      _ = _ := by simp
  · simp [fiberMean,show (B.filter fun y => p y = p x) = ∅ from not_nonempty_iff_eq_empty.mp h]

def columnMean (B : Finset (Ideal (𝓞 K))) (p : Ideal (𝓞 K) → β) (z : ℕ)
    (q : Ideal (𝓞 K) → ℝ) : Ideal (𝓞 K) → ℝ :=
  roughWeight z (fiberMean (B.filter fun D => (primorial z).Coprime D.absNorm) p q)

theorem columnMean_norm (B : Finset (Ideal (𝓞 K))) (p : Ideal (𝓞 K) → β) (z : ℕ)
    (A : Finset ι) (q : ι → Ideal (𝓞 K) → ℝ) (hq : ∀ D ∈ B, ∑ j ∈ A, |q j D| ≤ 1)
    (D : Ideal (𝓞 K)) :
    ∑ j ∈ A, |columnMean B p z (q j) D| ≤ 1 := by
  by_cases hc : (primorial z).Coprime D.absNorm
  · let R := B.filter fun D => (primorial z).Coprime D.absNorm
    have hr (d) (hd : d ∈ R) := hq d (mem_filter.mp hd).1
    refine le_trans (le_of_eq ?_) (fiberMean_norm R p A q hr D)
    apply sum_congr rfl
    intro j _
    rw [columnMean,roughWeight,ite_eq_left hc]
  · simp [columnMean,roughWeight,hc]

theorem columnMean_cancel (B : Finset (Ideal (𝓞 K))) (p : Ideal (𝓞 K) → β) (z : ℕ)
    (q : Ideal (𝓞 K) → ℝ) (hq : ∀ D ∈ B, q D ≠ 0 → (primorial z).Coprime D.absNorm)
    (v : β → ℝ) :
    ∑ D ∈ B, (q D - columnMean B p z q D)*v (p D) = 0 := by
  rw [← sum_filter_of_ne (p:=fun D => (primorial z).Coprime D.absNorm)]
  · refine Eq.trans ?_ (fiberMean_cancel (B.filter fun D => (primorial z).Coprime D.absNorm) p q v)
    exact sum_congr rfl fun D hD => by rw [columnMean,roughWeight,ite_eq_left (mem_filter.mp hD).2]
  · intro D hD h
    by_contra hc
    have hz : q D = 0 := by_contra fun he => hc (hq D hD he)
    exact h (by simp [columnMean,roughWeight,hc,hz])

omit [NumberField K] in
theorem column_norm (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ) (i : ℕ)
    (g : Ideal (𝓞 K) → ℝ) (hg : ∀ D ∈ T, |g D| ≤ 1) (D : Ideal (𝓞 K)) :
    ∑ j ∈ blocks (depth S T) i, |windowWeight (columnSet S T U r i j) g D| ≤ 1 := by
  by_cases h : D ∈ T
  · let J := firstPosition S T U r D / 2^i
    by_cases hm : J ∈ blocks (depth S T) i
    · rw [sum_eq_single_of_mem J hm]
      · unfold windowWeight
        split
        · exact hg D h
        · simp
      · intro j _ hj
        have he : D ∉ columnSet S T U r i j := fun hh => hj (left_parent (mem_filter.mp hh).2).symm
        simp [windowWeight,he]
    · rw [sum_eq_zero]
      · norm_num
      · intro j hj
        have he : D ∉ columnSet S T U r i j := fun hh =>
          hm (by rw [show J = j from left_parent (mem_filter.mp hh).2]; exact hj)
        simp [windowWeight,he]
  · simp [windowWeight,columnSet,h]

theorem centered_column_norm (I : (Ideal (𝓞 K))⁰) (S T U B : Finset (Ideal (𝓞 K)))
    (r : Ideal (𝓞 K) → ℕ) (i z : ℕ) (p : Ideal (𝓞 K) → β)
    (g : Ideal (𝓞 K) → ℝ) (hg : ∀ D ∈ T, |g D| ≤ 1) (y : ↥I.val) :
    let q := fun j => windowWeight (columnSet S T U r i j) g
    ∑ j ∈ blocks (depth S T) i, |weight I B (q j - columnMean B p z (q j)) y| ≤ 2 := by
  intro q
  let D := MaynardClassOrbit.quotientIdeal I y
  by_cases hd : D ∈ B
  · have hq (d) : ∑ j ∈ blocks (depth S T) i, |q j d| ≤ 1 := column_norm S T U r i g hg d
    simp only [weight,show MaynardClassOrbit.quotientIdeal I y ∈ B from hd,ite_true,Pi.sub_apply]
    refine (sum_le_sum fun _ _ => abs_sub _ _).trans ?_
    rw [sum_add_distrib]
    exact (add_le_add (hq D) (columnMean_norm B p z _ q (fun d _ => hq d) D)).trans (by norm_num)
  · simp only [weight,show MaynardClassOrbit.quotientIdeal I y ∉ B from hd,ite_false,abs_zero,
      sum_const_zero,zero_le_two]

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField CMGold Finset Filter MaynardMaximal MaynardComparison MaynardHarman
open MaynardTruncated MaynardClassOrbit MaynardIdealLift MaynardPureNorm
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {n k θ H z i j t : ℕ}
variable {a c l u ε : ℝ} {J F : Ideal (𝓞 K)} {S U : Finset (Ideal (𝓞 K))}
variable {r : Ideal (𝓞 K) → ℕ} {D : ClassGroup (𝓞 K)}

theorem band_column_range (hH : 1 ≤ (H:ℝ)) (hl : (k:ℝ)+ε ≤ l)
    (hu : u ≤ (n:ℝ)-2*k-ε) (hF : F ∈ columnSet S (bandColumns K H l u) U r i j) :
    (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε) := by
  have hfu := (mem_filter.mp (mem_filter.mp hF).1).1
  have hsize := ((mem_primePool K H u F).mp hfu).2.2
  exact ⟨band_column_lower hl hH hF,hsize.trans (Real.rpow_le_rpow_of_exponent_le hH hu)⟩

theorem crossing_column_range (hH : 1 ≤ (H:ℝ)) (hε : 0 < ε)
    (hF : F ∈ columnSet S (crossed (pool K H z (lowerCut n k ε)) r
      ((H:ℝ)^((k:ℝ)+2*ε))) U r i j) :
    (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε) := by
  refine ⟨crossing_column_lower hε hH hF,?_⟩
  have hu := (crossed_in_range (mem_filter.mp hF).1).2.2.2
  rw [← Real.rpow_add (zero_lt_one.trans_le hH)] at hu
  exact hu.trans (Real.rpow_le_rpow_of_exponent_le hH (by unfold lowerCut; linarith only [hε]))

theorem rowPart_power (E : RationalOrder n θ ≃ₐ[ℚ] K) (hn : 0 < n) (hJ : J ∈ rowPart S D t) :
    J ≠ 0 ∧
    ((2:ℝ)^t)^n ≤ (J.absNorm:ℝ) * (paired (representative K D)).val.absNorm ∧
    (J.absNorm:ℝ) ≤ (2:ℝ)^n*((2:ℝ)^t)^n := by
  let I := representative K D
  have hdeg : deg K = n := (deg_eq K).trans (E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ))
  have he : rowSize I J ^ n = (J.absNorm:ℝ) * (paired I).val.absNorm := by
    rw [rowSize,hdeg,one_div,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne',map_mul,Nat.cast_mul]
  obtain ⟨_,_,hl,hu⟩ := mem_rowPart.mp hJ
  have hlo : ((2:ℝ)^t)^n ≤ (J.absNorm:ℝ)*(paired I).val.absNorm :=
    (pow_le_pow_left₀ (by positivity) hl n).trans_eq he
  have hne : J ≠ 0 := by
    intro h
    rw [h,map_zero,Nat.cast_zero,zero_mul] at hlo
    exact (not_le_of_gt (by positivity)) hlo
  have hi : (1:ℝ) ≤ (paired I).val.absNorm := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (paired I)
  refine ⟨hne,hlo,?_⟩
  rw [pow_succ'] at hu
  calc
    _ ≤ (J.absNorm:ℝ)*(paired I).val.absNorm := le_mul_of_one_le_right (Nat.cast_nonneg _) hi
    _ = rowSize I J ^ n := he.symm
    _ ≤ (2*(2:ℝ)^t)^n := pow_le_pow_left₀ ((show 0 ≤ (2:ℝ)^t by positivity).trans hl) hu.le n
    _ = _ := mul_pow ..

theorem rowPart_card_le (E : RationalOrder n θ ≃ₐ[ℚ] K) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal (𝓞 K))) (D : ClassGroup (𝓞 K)) (t : ℕ),
      ((rowPart S D t).card:ℝ) ≤ C*((2:ℝ)^t)^n := by
  obtain ⟨L,hL⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  let B := max 1 L
  have hB : 1 ≤ B := le_max_left ..
  have hB0 := zero_lt_one.trans_le hB
  refine ⟨B*2^n,by positivity,?_⟩
  intro S D t
  let Y := (2:ℕ)^n*(2^t)^n
  have hsub : rowPart S D t ⊆ idealBall K Y := by
    intro J hJ
    obtain ⟨hne,_,hsize⟩ := rowPart_power E hn hJ
    exact mem_idealBall.mpr ⟨hne,by unfold Y; exact_mod_cast hsize⟩
  have hcard : ((idealBall K Y).card:ℝ) / (Y:ℝ) ≤ B :=
    le_trans (hL (Set.mem_range_self Y)) (le_max_right ..)
  have hY : 0 < (Y:ℝ) := by unfold Y; positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans (((div_le_iff₀ hY).mp hcard).trans_eq ?_)
  simp only [Y,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

private theorem ratio_lower {x A P y z : ℝ} (hn : 0 < n) (hx : 0 < x) (hA : 0 < A)
    (hP : 0 ≤ P)
    (hscale : c*P ≤ x^(ε/2)) (hpart : A^n ≤ y*P)
    (hprod : z*y ≤ c*x^n) (hz : x^((k:ℝ)+ε) ≤ z) :
    x^(((k:ℝ)+ε/2)/(n:ℝ)) ≤ x/A := by
  apply le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hx.le hA.le)
  rw [← Real.rpow_mul_natCast hx.le,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',div_pow]
  apply (le_div_iff₀ (pow_pos hA _)).mpr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx (ε/2))
  calc
    _ = x^((k:ℝ)+ε) * A^n := by
      rw [← mul_assoc,← Real.rpow_add hx,show ε/2+((k:ℝ)+ε/2) = k+ε by ring]
    _ ≤ z * (y*P) := mul_le_mul hz hpart (by positivity) ((Real.rpow_pos_of_pos hx _).le.trans hz)
    _ = (z*y)*P := (mul_assoc ..).symm
    _ ≤ (c*x^n)*P := mul_le_mul_of_nonneg_right hprod hP
    _ = c*P*x^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)

private theorem ratio_upper {x A y z : ℝ} (hn : 0 < n) (ha : 0 < a) (hx : 0 < x) (hA : 0 < A)
    (hy : 0 ≤ y) (hscale : (2:ℝ)^n ≤ a * x^(ε/2)) (hpart : y ≤ 2^n*A^n)
    (hprod : a*x^n ≤ z*y) (hz : z ≤ x^((n:ℝ)-2*k-ε)) :
    x/A ≤ x^(((n:ℝ)-2*k-ε/2)/(n:ℝ)) := by
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg hx.le _)
  rw [← Real.rpow_mul_natCast hx.le,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',div_pow]
  apply (div_le_iff₀ (pow_pos hA _)).mpr
  apply le_of_mul_le_mul_left _ ha
  calc
    _ ≤ z*y := hprod
    _ ≤ x^((n:ℝ)-2*k-ε) * (2^n*A^n) := mul_le_mul hz hpart hy (by positivity)
    _ ≤ x^((n:ℝ)-2*k-ε) * (a*x^(ε/2)*A^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (by positivity)) (by positivity)
    _ = a*((x^((n:ℝ)-2*k-ε)*x^(ε/2))*A^n) := by ring
    _ = _ := by rw [← Real.rpow_add hx,show (n:ℝ)-2*k-ε+ε/2=n-2*(k:ℝ)-ε/2 by ring]

theorem row_scale_range (E : RationalOrder n θ ≃ₐ[ℚ] K) (hn : 0 < n)
    (k : ℕ) (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ {S : Finset (Ideal (𝓞 K))} {D : ClassGroup (𝓞 K)}
      {t : ℕ} {J F : Ideal (𝓞 K)}, J ∈ rowPart S D t →
      (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm → (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε) →
      F*J ∈ window K n a c H →
      (H:ℝ)^(((k:ℝ)+ε/2)/(n:ℝ)) ≤ (H:ℝ)/2^t ∧ (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/(n:ℝ)) := by
  have htop : Tendsto (fun H : ℕ => (H:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hc (D : ClassGroup (𝓞 K)) : ∀ᶠ H : ℕ in atTop,
      c * (paired (representative K D)).val.absNorm ≤ (H:ℝ)^(ε/2) :=
    htop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_all.mpr hc,htop.eventually (eventually_ge_atTop ((2:ℝ)^n/a)),
    eventually_gt_atTop (0:ℕ)] with H hleft hright hH
  intro S D t J F hJ hF hF' hw
  have hH' := Nat.cast_pos (α:=ℝ) |>.mpr hH
  obtain ⟨_,hl,hu⟩ := rowPart_power E hn hJ
  have hscale : (2:ℝ)^n ≤ a * (H:ℝ)^(ε/2) := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp hright
  obtain ⟨h1,h2⟩ := (mem_window K n ha.le (ha.trans hac).le H _).mp hw
  rw [map_mul,Nat.cast_mul] at h1 h2
  exact ⟨ratio_lower hn hH' (by positivity) (Nat.cast_nonneg _) (hleft D) hl h2 hF,
    ratio_upper hn ha hH' (by positivity) (Nat.cast_nonneg _) hscale hu h1.le hF'⟩

end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold Filter MaynardMaximal MaynardCell MaynardComparison
open MaynardTruncated MaynardMacroPartition MaynardBoxPreSieve MaynardOrderPartition
open MaynardTypeILevel MaynardClassOrbit MaynardPureNorm
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H Y z : ℕ} {a c C ε : ℝ}
  {S T U : Finset (Ideal (𝓞 K))} {r : Ideal (𝓞 K) → ℕ}

def occurs (W S T : Finset (Ideal (𝓞 K))) : Prop :=
  ∃ J ∈ S, ∃ F ∈ T, F*J ∈ W

theorem inactive_error (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (g : Ideal (𝓞 K) → ℝ) (B : Finset (Ideal (𝓞 K)))
    (h : ¬ occurs (window K n a c H) S T) :
    bilinearError hn E b H a c S B (fun _ => 1) (windowWeight T g) (windowWeight T g) = 0 := by
  rw [bilinearError,sub_eq_zero]
  apply sum_congr rfl
  intro J hJ
  rw [one_mul,one_mul]
  apply sum_congr rfl
  intro F _
  by_cases hf : F ∈ T
  · have hw : F*J ∉ window K n a c H := fun hh => h ⟨J,hJ,F,hf,hh⟩
    have he := congrFun (localized_discrepancy hn E ha hac hb hH) (F*J)
    rw [windowWeight,ite_eq_right hw,Pi.sub_apply] at he
    rw [sub_eq_zero.mp he.symm]
  · rw [windowWeight,ite_eq_right hf,zero_mul,zero_mul]

theorem secondMoment_zero (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ)
    (B : Finset (Ideal (𝓞 K))) :
    secondMoment hn E b H I A C B 0 = 0 := by
  simp [secondMoment,weight]

def live (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ) :=
  (blocks (depth S T) i).filter fun j =>
    occurs W (rowPart (rowSet S T U r i j) D t) (columnSet S T U r i j)

def restricted (A : Finset ℕ) (q h : ℕ → Ideal (𝓞 K) → ℝ) (j : ℕ) :=
  if j ∈ A then h j else q j

theorem rowCost_restrict (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (C : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ)
    (h : ℕ → Ideal (𝓞 K) → ℝ) (Y : ℕ) :
    let B := idealBall K Y
    let V := fun j => rowPart (rowSet S T U r i j) D t
    let q := fun j => windowWeight (columnSet S T U r i j) g
    let A := live (window K n a c H) S T U r i D t
    rowCost hn E b H Y a c C S T U r g i D t (restricted A q h) =
      (∑ j ∈ A, |bilinearError hn E b H a c (V j) B (fun _ => 1) (q j) (h j)|) +
        Real.sqrt (((rowPart S D t).card:ℝ) *
          (∑ j ∈ A, secondMoment hn E b H (representative K D) (2^t) C B (q j - h j))) := by
  intro B V q A
  have he (j) (hj : j ∈ blocks (depth S T) i) :
      j ∈ A ↔ occurs (window K n a c H) (V j) (columnSet S T U r i j) :=
    mem_filter.trans (and_iff_right hj)
  rw [rowCost]
  dsimp only
  apply congrArg₂ (· + ·)
  · conv_rhs =>
      unfold A live
      rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hp : j ∈ A
    · rw [restricted,ite_eq_left hp,ite_eq_left ((he j hj).mp hp)]
    · have hn' := mt (he j hj).mpr hp
      rw [restricted,ite_eq_right hp,ite_eq_right hn',inactive_error hn E ha hac hb hH g B hn',abs_zero]
  · apply congrArg Real.sqrt
    apply congrArg (_ * ·)
    conv_rhs =>
      unfold A live
      rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hp : j ∈ A
    · rw [restricted,ite_eq_left hp,ite_eq_left ((he j hj).mp hp)]
    · rw [restricted,ite_eq_right hp,ite_eq_right (mt (he j hj).mpr hp)]
      change secondMoment _ _ _ _ _ _ _ _ (q j - q j) = 0
      rw [sub_self,secondMoment_zero]

theorem live_scale (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
      (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ),
      (∀ j, ∀ F ∈ columnSet S T U r i j,
        (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm ∧ (F.absNorm:ℝ) ≤ (H:ℝ)^((n:ℝ)-2*k-ε)) →
      (live (window K n a c H) S T U r i D t).Nonempty →
        (H:ℝ)^(((k:ℝ)+ε/2)/n) ≤ (H:ℝ)/2^t ∧
        (H:ℝ)/2^t ≤ (H:ℝ)^(((n:ℝ)-2*k-ε/2)/n) := by
  filter_upwards [row_scale_range E hn k ha hac hε] with H h
  rintro S T U r i D t hf ⟨j,hj⟩
  obtain ⟨J,hj',F,hf',hw⟩ := (mem_filter.mp hj).2
  exact h hj' (hf j F hf').1 (hf j F hf').2 hw

theorem live_level (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hkn : k ≤ n) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (a : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
      (i : ℕ) (D : ClassGroup (𝓞 K)) (t z : ℕ),
      (∀ j, ∀ F ∈ columnSet S T U r i j, (H:ℝ)^((k:ℝ)+ε) ≤ F.absNorm) →
      (∀ j, (columnSet S T U r i j).Nonempty → ∀ J ∈ rowPart (rowSet S T U r i j) D t,
        (primorial z).Coprime J.absNorm) →
      ∀ j ∈ live (window K n a c H) S T U r i D t,
        rowPart (rowSet S T U r i j) D t ⊆ levelIdeals K (n-k) (ε/2) H (primorial z) := by
  have hdeg : Module.finrank ℚ K = n :=
    E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  filter_upwards [row_scale_eventually n c hε,eventually_ge_atTop (1:ℕ)] with H hscale hH
  intro a S T U r i D t z hf hcop j hj J hJ
  obtain ⟨J₀,hj',F,hf',hw⟩ := (mem_filter.mp hj).2
  exact (mem_levelIdeals K).mpr ⟨(rowPart_power E hn hJ).1,hcop j ⟨F,hf'⟩ J hJ,
    rowPart_window_norm hdeg hkn hc (by exact_mod_cast hH) hscale (hf j F hf') hw hj' hJ⟩

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField CMGold Filter MaynardMaximal MaynardCell MaynardComparison
open MaynardTruncated MaynardMacroPartition MaynardBoxPreSieve MaynardOrderPartition
open MaynardTypeILevel MaynardClassOrbit MaynardPureNorm
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M H Y z : ℕ} {a c C ε σ : ℝ}

def layerVariation (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (k H z : ℕ) (a c : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ)
    (d δ : ℕ → Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ j ∈ live (window K n a c H) S T U r i D t,
    ∑ J ∈ rowPart (rowSet S T U r i j) D t,
      rowVariation hn E k H z a c (windowWeight (columnSet S T U r i j) g) (d j) (δ j) J

def layerEnergy (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (a c C : ℝ) (S T U : Finset (Ideal (𝓞 K)))
    (r : Ideal (𝓞 K) → ℕ) (g : Ideal (𝓞 K) → ℝ) (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ)
    (h : ℕ → Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ j ∈ live (window K n a c H) S T U r i D t,
    secondMoment hn E b H (representative K D) (2^t) C (idealBall K ⌊c*(H:ℝ)^n⌋₊)
      (windowWeight (columnSet S T U r i j) g - h j)

def useRough (W S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (z : ℕ) (h : Approximation K) : Approximation K :=
  fun i D t => restricted (live W S T U r i D t)
    (fun j => windowWeight (columnSet S T U r i j) g) (fun j => roughWeight z (h i D t j))

theorem layer_bound (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} (ha : 0 < a) (hac : a < c)
    (hb : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H)
    (C : ℝ) (S T U : Finset (Ideal (𝓞 K))) (r : Ideal (𝓞 K) → ℕ)
    (g : Ideal (𝓞 K) → ℝ) (h : Approximation K) (i : ℕ) (D : ClassGroup (𝓞 K)) (t : ℕ)
    (d δ : ℕ → Ideal (𝓞 K) → ℝ)
    (hs : ∀ j ∈ live (window K n a c H) S T U r i D t,
      rowPart (rowSet S T U r i j) D t ⊆ levelIdeals K (n-k) σ H (primorial z))
    (hp : ∀ j ∈ live (window K n a c H) S T U r i D t,
      ∀ J ∈ rowPart (rowSet S T U r i j) D t, 0 ≤ δ j J ∧ |d j J|+δ j J ≤ 1)
    (hv : ∀ j ∈ live (window K n a c H) S T U r i D t, ∀ J ∈ rowPart (rowSet S T U r i j) D t,
      ∀ F ∈ rowSupport K n a c H z J, |h i D t j F - d j J| ≤ δ j J) :
    let A := window K n a c H
    let u := useRough A S T U r g z h
    rowCost hn E b H ⌊c*(H:ℝ)^n⌋₊ a c C S T U r g i D t (u i D t) ≤
      (∑ J ∈ levelIdeals K (n-k) σ H (primorial z), rowRemainder hn E b H z J) +
      layerVariation hn E k H z a c S T U r g i D t d δ +
      Real.sqrt (((rowPart S D t).card:ℝ) * layerEnergy hn E b H a c C S T U r g i D t
        (fun j => roughWeight z (h i D t j))) := by
  intro A u
  let V := fun j => rowPart (rowSet S T U r i j) D t
  have hd : Set.PairwiseDisjoint (↑(live A S T U r i D t) : Set ℕ) V := by
    intro j _ j' _ hne
    exact Disjoint.mono (rowPart_subset ..) (rowPart_subset ..)
      (right_filter_disjoint i hne S (firstPosition S T U r))
  unfold u useRough
  rw [rowCost_restrict hn E ha hac hb hH]
  exact add_le_add (sum_rough_error hn E ha hac hb hH _ V
    (fun j => windowWeight (columnSet S T U r i j) g) (h i D t) d δ σ hd hs hp hv) le_rfl

theorem row_remainder_log (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm : 2 ≤ n-k) (hσ : 0 < σ) (hσm : σ < ((n-k:ℕ):ℝ)) (L : ℝ) (hl : 0 < L) :
    ∃ κ₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < C₀ ∧ ∀ κ C : ℝ, 0 < κ → κ ≤ κ₀ → C₀ ≤ C →
      ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, ∀ b : Fin (n-k) → Fin M,
        let z := MaynardQuantitativeBrun.cutoff κ C H
        (∑ J ∈ levelIdeals K (n-k) σ H (primorial z), rowRemainder hn E b H z J) ≤
          (H:ℝ)^(n-k)/(Real.log H)^L := by
  obtain ⟨κ₀,C₀,hk,hc,h⟩ := MaynardQuantitativeBrun.box_log_saving hn (Nat.sub_le n k) E hm σ hσ hσm L hl
  refine ⟨κ₀,C₀,hk,hc,fun κ C hκ hκ₀ hC => ?_⟩
  filter_upwards [h κ C hκ hκ₀ hC] with H hH
  intro M b z
  exact hH (fun i => blockOffset H b i + 1) _ (Subset.refl _)

theorem energy_sqrt (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (k : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ H : ℕ, 1 < H → ∀ (S : Finset (Ideal (𝓞 K))) (D : ClassGroup (𝓞 K))
      (t : ℕ) (V : ℝ),
      V ≤ (H:ℝ)^(2*(n-k)) / ((2:ℝ)^t)^n / (Real.log H)^10 →
      Real.sqrt (((rowPart S D t).card:ℝ)*V) ≤ R * ((H:ℝ)^(n-k)/(Real.log H)^5) := by
  obtain ⟨R,hR,hr⟩ := rowPart_card_le E hn
  refine ⟨Real.sqrt R,Real.sqrt_pos.mpr hR,?_⟩
  intro H hH S D t V hv
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  apply (Real.sqrt_le_left (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (hr S D t) (by positivity)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hR.le]
  field_simp
  ring

end
end MaynardBilinear
