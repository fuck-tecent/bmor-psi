import Conjectures.Goldbach.Anon03Double.Defs
import Conjectures.Goldbach.Anon03Single.AsChar
import Conjectures.Goldbach.Anon03Single.AsOuterBounds
import Conjectures.Goldbach.Anon03Double.Atypical
import Conjectures.Goldbach.Anon03Single.AsGcd

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Anon03Single.AsGcd,
Anon03Single.AsOuter.

The second orientation is restricted to integers missed by the first.
We keep an arbitrary bounded weight on the smooth part throughout the split.

The reduction to initial intervals and the final comparison of scales follow
Anon03Single.AsOuterBounds by the Goldbach-Proofs contributors. For the
second orientation the class of b moves to the class of b+h.

The first two terms are negligible on every progression. The final term
counts simultaneous exceptions without splitting the progression into characters.
-/

section
open ASingle Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical
namespace ADouble


private lemma good_dilate_dvd {ε : ℝ} {H g : ℕ} {F σ : ℕ → ℂ}
    (hF : Good ε H F σ) (hg : g ∣ H) : Good ε H (fun t => F (g * t)) σ := by
  refine ⟨by simpa using hF.zero, fun t => hF.bd _, hF.weight, ?_⟩
  intro j hj p hp t hpt
  obtain ⟨hpr, hpH⟩ := (mem_filter.mp hp).2
  have hpg : p.Coprime g := hpr.coprime_iff_not_dvd.mpr fun hd => hpH (hd.trans hg)
  rw [mul_left_comm g p t, hF.mul j hj p hp (g * t) (hpg.mul_right hpt)]

private lemma typical_mul_dvd {ε : ℝ} {H g k : ℕ} (hg : g ∣ H) (v : ℕ) :
    Typical ε H k (g * v) ↔ Typical ε H k v := by
  simp only [Typical, ChowlaLiouvilleTop.hitH_mul_of_dvd_H hg]

/-- Split the initial sum through T by the exact gcd with the shift. -/
private lemma typical_split {ε : ℝ} {H h : ℕ} (hh : 1 ≤ h) (hd : h ∣ H)
    (k₀ k T : ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ (Ioo 0 (T + 1)).filter (fun n => (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n)),
      (liouville n : ℂ) * F (n + h)) =
    ∑ g ∈ h.divisors, (liouville g : ℂ) *
      ∑ m ∈ (Ioo 0 (T / g + 1)).filter
        (fun m => m.Coprime (h / g) ∧ (Typical ε H k (m + h / g) ∧ ¬ Typical ε H k₀ m)),
        (liouville m : ℂ) * F (g * (m + h / g)) := by
  have hmaps : ∀ n ∈ (Ioo 0 (T + 1)).filter (fun n => (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n)),
      Nat.gcd n h ∈ h.divisors :=
    fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n h, Nat.ne_of_gt hh⟩
  rw [← sum_fiberwise_of_maps_to (g := fun n => Nat.gcd n h) hmaps]
  refine sum_congr rfl fun g hg => ?_
  have hgh := (Nat.mem_divisors.mp hg).1
  have hgpos := Nat.pos_of_mem_divisors hg
  have hgH := hgh.trans hd
  have hsub (m : ℕ) : g * m + h = g * (m + h / g) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hgh]
  have hgn {n : ℕ} (hng : Nat.gcd n h = g) : g ∣ n := hng ▸ Nat.gcd_dvd_left n h
  rw [mul_sum]
  symm
  refine sum_nbij' (fun m => g * m) (fun n => n / g) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmI, hcop, htyp⟩ := mem_filter.mp hm
    obtain ⟨hm0, hmT⟩ := mem_Ioo.mp hmI
    have hle : g * m ≤ T := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hgpos).mp (Nat.le_of_lt_succ hmT)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr
      ⟨Nat.mul_pos hgpos hm0, Nat.lt_succ_of_le hle⟩, ?_⟩, ?_⟩
    · rwa [hsub, typical_mul_dvd hgH, typical_mul_dvd hgH]
    · rw [← Nat.mul_div_cancel' hgh, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro n hn
    obtain ⟨hn', hng⟩ := mem_filter.mp hn
    obtain ⟨hnI, htyp⟩ := mem_filter.mp hn'
    obtain ⟨hn0, hnT⟩ := mem_Ioo.mp hnI
    have hpos := Nat.div_pos (Nat.le_of_dvd hn0 (hgn hng)) hgpos
    have hlt : n / g < T / g + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hnT))
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpos, hlt⟩, ?_, ?_⟩
    · rw [← hng]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hh)
    · rwa [← typical_mul_dvd hgH (n/g + h/g), ← hsub, ← typical_mul_dvd (k := k₀) hgH (n/g),
        Nat.mul_div_cancel' (hgn hng)]
  · exact fun m _ => Nat.mul_div_cancel_left m hgpos
  · exact fun n hn => Nat.mul_div_cancel' (hgn (mem_filter.mp hn).2)
  · intro m _
    rw [liouville_apply_mul, Int.cast_mul, hsub, mul_assoc]

private lemma norm_liouville_le (n : ℕ) : ‖(liouville n : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact ChowlaLiouvilleTypeI.abs_liouville_real_le_one n

/-- Allow shorter initial sums by charging them at the ambient scale. -/
private lemma core_all_lengths {k₀ : ℕ} (core : Core k₀) {ε B A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ∣ H →
      (h : ℝ) ≤ (Real.log H)^B → X ≤ H →
      ∀ F σ : ℕ → ℂ, Good ε H F σ →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n)),
          (liouville n : ℂ) * F (n + h)‖ ≤ (H : ℝ)/(Real.log H)^A := by
  obtain ⟨k, hk, hcore⟩ := core he he1 hB hA
  obtain ⟨L₀, hL₀, hexp⟩ := exp_rpow_beats_poly (C := 1) (α := A) (c := 1)
    (β := 3/5) zero_le_one zero_lt_one (by norm_num)
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨k, hk, ?_⟩
  filter_upwards [hcore, ht.eventually (eventually_ge_atTop L₀)] with H hc hL
  have hLp : 0 < Real.log H := lt_of_lt_of_le (by linarith : 0 < L₀) hL
  have hp := Real.rpow_pos_of_pos hLp A
  intro X h hh hd hb hX F σ hF
  by_cases hx : (H : ℝ) * Real.exp (-((Real.log H)^(3/5 : ℝ))) ≤ X
  · exact (hc X h hh hd hb hx hX F σ hF).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hX) hp.le)
  have hsmall : (X : ℝ) ≤ (H : ℝ)/(Real.log H)^A := by
    apply (le_of_not_ge hx).trans
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg H) hp
    simpa only [one_mul] using hexp (Real.log H) hL
  let S := (Ioo 0 X).filter (fun n => n.Coprime h ∧ (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n))
  have hcard : S.card ≤ X :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ioo]; omega)
  calc
    _ ≤ ∑ n ∈ S, ‖(liouville n : ℂ) * F (n + h)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_liouville_le n)).trans (hF.bd _)
    _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := (Nat.cast_le.mpr hcard).trans hsmall

/-- Remove the coprimality restriction using one estimate for each divisor.
The extra logarithmic saving absorbs all divisors of the shift. -/
theorem typical_unrestricted {k₀ : ℕ} (core : Core k₀) {ε B A : ℝ}
    (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ∣ H →
      (h : ℝ) ≤ (Real.log H)^B → X ≤ H →
      ∀ F σ : ℕ → ℂ, Good ε H F σ →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => (Typical ε H k (n + h) ∧ ¬ Typical ε H k₀ n)),
          ((liouville n : ℤ) : ℂ) * F (n + h)‖ ≤ (H : ℝ)/(Real.log H)^A := by
  obtain ⟨k, hk, hcore⟩ := core_all_lengths core he he1 hB (add_pos hA hB)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hcore, eventually_ge_atTop 2] with H hc hH
  have hL := Real.log_pos (show (1 : ℝ) < H by exact_mod_cast (show 1 < H from hH))
  have hA' := Real.rpow_pos_of_pos hL A
  have hB' := Real.rpow_pos_of_pos hL B
  intro X h hh hd hb hX F σ hF
  cases X with
  | zero =>
    rw [Ioo_self, filter_empty, sum_empty, norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) hA'.le
  | succ T =>
    rw [typical_split hh hd]
    refine (norm_sum_le _ _).trans ?_
    trans ∑ _g ∈ h.divisors, (H : ℝ)/(Real.log H)^(A + B)
    · refine sum_le_sum fun g hg => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_liouville_le g)).trans ?_
      have hgh := (Nat.mem_divisors.mp hg).1
      have hgpos := Nat.pos_of_mem_divisors hg
      have hdiv : 1 ≤ h / g := (Nat.one_le_div_iff hgpos).mpr (Nat.le_of_dvd hh hgh)
      have hdivH := (Nat.div_dvd_of_dvd hgh).trans hd
      have hdB : ((h / g : ℕ) : ℝ) ≤ (Real.log H)^B :=
        (Nat.cast_le.mpr (Nat.div_le_self h g)).trans hb
      have hTH : T / g + 1 ≤ H := (Nat.succ_le_succ (Nat.div_le_self T g)).trans hX
      exact hc (T / g + 1) (h / g) hdiv hdivH hdB hTH (fun t => F (g * t)) σ
        (good_dilate_dvd hF (hgh.trans hd))
    · rw [sum_const, nsmul_eq_mul]
      have hcard : (h.divisors.card : ℝ) ≤ (Real.log H)^B :=
        (Nat.cast_le.mpr (Nat.card_divisors_le_self h)).trans hb
      refine (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (Nat.cast_nonneg H) (Real.rpow_nonneg hL.le (A+B)))).trans_eq ?_
      rw [Real.rpow_add hL]
      field_simp


end ADouble
end

section
open Finset ArithmeticFunction ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace ADouble

def ell (n : ℕ) : ℂ := (((-1 : ℝ)^n.primeFactorsList.length : ℝ) : ℂ)

theorem ell_eq {n : ℕ} (hn : 0 < n) : ell n = (liouville n : ℂ) := by
  rw [liouville_apply hn.ne',cardFactors_apply]
  unfold ell
  push_cast
  rfl

theorem ell_bd (n : ℕ) : ‖ell n‖ ≤ 1 := by simp [ell]

theorem ell_mul (m n : ℕ) (hc : m.Coprime n) : ell (m*n) = ell m * ell n := by
  by_cases hm : m = 0
  · subst m
    have : n = 1 := by simpa [Nat.Coprime] using hc
    simp [this,ell]
  by_cases hn : n = 0
  · subst n
    have : m = 1 := by simpa [Nat.Coprime] using hc
    simp [this,ell]
  rw [ell_eq (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)),
    ell_eq (Nat.pos_of_ne_zero hm),ell_eq (Nat.pos_of_ne_zero hn),liouville_apply_mul,Int.cast_mul]

lemma posWindow (a T h H : ℕ) (ha : 1 ≤ a) (hend : a + T ≤ H)
    (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℂ) (R : ℝ)
    (hr : ∀ X : ℕ, X ≤ H →
      ‖∑ n ∈ (Ioo 0 X).filter P, (liouville n : ℂ) * F (n+h)‖ ≤ R) :
    ‖∑ n ∈ (Ico a (a+T)).filter P, ell n * F (n+h)‖ ≤ 2 * R := by
  let S (X : ℕ) := (Ioo 0 X).filter P
  have hsub : S a ⊆ S (a+T) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have heq : (Ico a (a+T)).filter P = S (a+T) \ S a := by
    ext n
    simp only [S, mem_sdiff, mem_filter, mem_Ioo, mem_Ico]
    by_cases hp : P n <;> simp only [hp, and_true, and_false, not_false_eq_true] <;> omega
  have he : (∑ n ∈ (Ico a (a+T)).filter P, ell n * F (n+h)) =
      ∑ n ∈ S (a+T) \ S a, (liouville n : ℂ) * F (n+h) := by
    refine sum_congr heq fun n hn => ?_
    rw [ell_eq (mem_Ioo.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).1]
  rw [he, sum_sdiff_eq_sub hsub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hr _ hend) (hr _ (by omega)))

lemma posChar {ε : ℝ} {H q : ℕ} (hq : 1 ≤ q)
    (hc : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Coprime q)
    (b h : ℕ) (hh : 1 ≤ h) (s : Finset ℕ) (R : ℝ)
    (hf : ∀ F σ : ℕ → ℂ, Good ε H F σ →
      ‖∑ n ∈ s, ell n * F (n+h)‖ ≤ R) :
    ‖∑ n ∈ s.filter (fun n => n % q = b % q), ell n * ell (n+h)‖ ≤ R := by
  let W (v : ℕ) := ell (v-h)
  have transSum (u : Finset ℕ) (F : ℕ → ℂ) :
      (∑ n ∈ u, ell n * F (n+h)) = ∑ v ∈ u.image (fun n => n+h), F v * W v := by
    rw [sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
    refine sum_congr rfl fun n _ => ?_
    rw [show W (n+h) = ell n by unfold W; rw [Nat.add_sub_cancel], mul_comm]
  have hset : (s.filter (fun n => n % q = b % q)).image (fun n => n+h) =
      (s.image (fun n => n+h)).filter (fun n => n % q = (b+h) % q) := by
    ext n
    constructor
    · intro hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨hs,he⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_image.mpr ⟨m,hs,rfl⟩, (show m ≡ b [MOD q] from he).add_right h⟩
    · intro hn
      obtain ⟨hi,he⟩ := mem_filter.mp hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,Nat.ModEq.add_right_cancel' h he⟩,rfl⟩
  rw [transSum _ ell,hset]
  refine char_bound hq hc (b+h) ell ell_bd ell_mul _ ?_ W R ?_
  · intro n hn
    obtain ⟨m,_,rfl⟩ := mem_image.mp hn
    omega
  · intro F σ hF
    rw [← transSum s F]
    exact hf F σ hF

theorem gain {L M H T q B D ε : ℝ} (ht : 0 ≤ T) (hq : 0 < q)
    (hl : 4 ≤ L) (hm : L ≤ M) (he : 0 < ε) (he1 : ε < 1/2)
    (hb : q ≤ M^B) (hr : H / M^D ≤ T) :
    H / M ^ (D+B+1) ≤ T / q * L ^ (-1 + ε) ∧
    T / q * M ^ (-(1 : ℝ) + 7*ε/8) ≤ T / q * L ^ (-1 + ε) := by
  have hl0 : 0 < L := by linarith
  have hm0 := hl0.trans_le hm
  constructor
  · calc H / M ^ (D+B+1) = (H / M^D) / M^B * M ^ (-1:ℝ) := by
           rw [Real.rpow_add_one hm0.ne', Real.rpow_add hm0, Real.rpow_neg_one]; ring
      _ ≤ T / q * L ^ (-1 + ε) := by
           refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
           · exact (div_le_div_of_nonneg_right hr (by positivity)).trans
               (div_le_div_of_nonneg_left ht hq hb)
           · exact (Real.rpow_le_rpow_of_nonpos hl0 hm (by norm_num : (-1:ℝ) ≤ 0)).trans
               (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  · exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos hl0 hm (by linarith : -(1:ℝ)+7*ε/8 ≤ 0)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))) (by positivity)

end ADouble
end
end

section
open ASingle Finset Filter ArithmeticFunction
open scoped Classical
noncomputable section
namespace ADouble

theorem outer (left : ASingle.Core) (right : ∀ k₀ : ℕ, ADouble.Core k₀) : (by
  classical
  exact
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ B D ε : ℝ, 0 < B → 0 < D → 0 < ε → ε < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ X a H h q b : ℕ, N ≤ X → X ≤ a → a+H ≤ 2*X → (X : ℝ)/(Real.log X)^D ≤ H →
    1 ≤ h → (h : ℝ) ≤ (Real.log X)^B → 1 ≤ q → (q : ℝ) ≤ (Real.log X)^B →
    ‖∑ n ∈ (Finset.Ico a (a+H)).filter (fun n => n % q = b % q), (((l n : ℂ)) * (l (n+h) : ℂ))‖ ≤ C * ((H : ℝ)/q) * (Real.log X)^(-1+ε)) := by
  intro l B D ε hB hD he he'
  have he1 : ε < 1 := by linarith
  let D' := D+B+1
  have hD' : 0 < D' := by unfold D'; positivity
  let A := D'+B+1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨k, _, ht⟩ := ASingle.typical_unrestricted left he he1 hB hA
  obtain ⟨k', _, ht'⟩ := ADouble.typical_unrestricted (right k) he he1 hB hA
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.mp
    (((ht.and ht').and (ADouble.atypical he he1 hB hD' k k')).and (pool_coprime he hB))
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop H₀).and (eventually_ge_atTop 1)).and (hl.eventually_ge_atTop 4))
  refine ⟨5, by norm_num, N, ?_⟩
  intro X a T h q b hx hx' hend hlength hh hh' hq hq'
  obtain ⟨⟨hX₀,hX⟩,hL⟩ := hN X hx
  let H := 4*X*h
  have h4 : (H:ℝ) = 4 * (X:ℝ) * h := by unfold H; push_cast; rfl
  have hd : h ∣ H := dvd_mul_left h _
  obtain ⟨hXH,haH⟩ := Outer.endpoints hX hh hend
  have heH : a+T ≤ H := (Nat.le_add_right _ h).trans haH
  obtain ⟨⟨⟨hgood,hgood'⟩,hbad⟩,hc⟩ := hH₀ H (hX₀.trans hXH)
  have hXM : Real.log (X:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hX) (Nat.cast_le.mpr hXH)
  have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log (X:ℝ)) hXM hB.le
  have hvol := Outer.volume (Nat.cast_nonneg X) (Nat.cast_nonneg T) hB hD hL hXM hh' h4 hlength
  have hqM := hq'.trans hpow
  obtain ⟨hs,hb⟩ := gain (Nat.cast_nonneg T) (Nat.cast_pos.mpr hq)
    hL hXM he he' hqM hvol
  let E := (T:ℝ) / q * (Real.log X) ^ (-1+ε)
  let P := Typical ε H k
  let Q := fun n => Typical ε H k' (n+h)
  let R := fun n : ℕ => n % q = b % q
  let S := (Ico a (a+T)).filter R
  let U := S.filter (fun n => ¬ P n)
  let f := fun n => ell n * ell (n+h)
  have hmain : ‖∑ n ∈ S.filter P, f n‖ ≤ 2 * E := by
    have hcomm : S.filter P = ((Ico a (a+T)).filter P).filter R := by
      ext n
      simp only [S,mem_filter,and_right_comm]
    rw [hcomm]
    have hpos : ∀ n ∈ (Ico a (a+T)).filter P, 0 < n := fun n hn =>
      (hX.trans hx').trans (mem_Ico.mp (mem_filter.mp hn).1).1
    refine char_bound hq (hc q hq hqM) b ell ell_bd ell_mul _ hpos
      (fun n => ell (n+h)) _ ?_
    intro F σ hF
    refine Outer.window a T h H (hX.trans hx') haH P F E ?_
    intro Y hY
    exact (hgood Y h hh hd (hh'.trans hpow) hY F σ hF).trans hs
  have hnext : ‖∑ n ∈ U.filter Q, f n‖ ≤ 2 * E := by
    let J := fun n => Q n ∧ ¬ P n
    have hcomm : U.filter Q = ((Ico a (a+T)).filter J).filter R := by
      ext n
      simp only [S,U,J,mem_filter]
      tauto
    rw [hcomm]
    refine posChar hq (hc q hq hqM) b h hh _ _ ?_
    intro F σ hF
    refine posWindow a T h H (hX.trans hx') heH J F E ?_
    intro Y hY
    exact (hgood' Y h hh hd (hh'.trans hpow) hY F σ hF).trans hs
  have hlast : ‖∑ n ∈ U.filter (fun n => ¬ Q n), f n‖ ≤ E := by
    have hcomm : U.filter (fun n => ¬ Q n) =
        (Ico a (a+T)).filter (fun n => R n ∧ ¬ P n ∧ ¬ Q n) := by
      ext n
      simp only [S,U,mem_filter,and_assoc]
    rw [hcomm]
    exact (Outer.trivial_sum _ ell ell_bd h).trans
      ((hbad a T q b h hh (hh'.trans hpow) hq hqM hvol heH).trans hb)
  change ‖∑ n ∈ S, f n‖ ≤ 5 * ((T:ℝ) / q) * (Real.log X) ^ (-1+ε)
  rw [← sum_filter_add_sum_filter_not S P]
  refine (norm_add_le _ _).trans ?_
  change _ + ‖∑ n ∈ U, f n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not U Q]
  exact (add_le_add hmain ((norm_add_le _ _).trans (add_le_add hnext hlast))).trans_eq
    (by unfold E; ring)

end ADouble
end
end
