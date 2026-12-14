import Conjectures.Goldbach.Ogp12SmallPrimes.Endpoint

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.Gallagher
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (rootSample rootMap)
noncomputable section

variable {β color : ℕ}

lemma root_coprime {a d : ℕ} (ha : d ∣ β * a ^ 2 + 1) : β.Coprime d := by
  apply Nat.Coprime.of_dvd_right ha
  simp [Nat.coprime_mul_left_add_right]

lemma determinant_dvd {d e a b : ℕ} (ha : d ∣ β * a ^ 2 + 1) (hb : e ∣ β * b ^ 2 + 1)
    (hde : d % β = e % β) :
    (β : ℤ) * (d * (e : ℤ)) ∣ (β : ℤ) * (a * (e : ℤ) - b * (d : ℤ)) ^ 2 + ((d : ℤ) - e) ^ 2 := by
  have hcop := ((root_coprime ha).mul_right (root_coprime hb)).isCoprime
  rw [Nat.cast_mul] at hcop
  refine hcop.mul_dvd (dvd_add (dvd_mul_right _ _) (dvd_pow (Nat.ModEq.dvd
    (show Nat.ModEq β e d from hde.symm)) (by decide : 2 ≠ 0))) ?_
  obtain ⟨k, hk⟩ : (d : ℤ) ∣ (β : ℤ) * (a : ℤ) ^ 2 + 1 := by exact_mod_cast ha
  obtain ⟨l, hl⟩ : (e : ℤ) ∣ (β : ℤ) * (b : ℤ) ^ 2 + 1 := by exact_mod_cast hb
  exact ⟨k * e + l * d - 2 * (β * (a : ℤ) * b + 1), by
    linear_combination (e : ℤ) ^ 2 * hk + (d : ℤ) ^ 2 * hl⟩

variable [NeZero β]

lemma root_determinant_lb {d e a b : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : d ∣ β * a ^ 2 + 1) (hb : e ∣ β * b ^ 2 + 1) (hde : d % β = e % β)
    (hne : d ≠ e ∨ a ≠ b) :
    (d : ℝ) * e ≤ ((a : ℝ) * e - b * d) ^ 2 + ((d : ℝ) - e) ^ 2 := by
  have hβ := NeZero.pos β
  have hpos : 0 < (β : ℤ) * ((a : ℤ) * e - b * d) ^ 2 + ((d : ℤ) - e) ^ 2 := by
    by_cases heq : d = e
    · subst e
      have hne' : (a : ℤ) ≠ b := by exact_mod_cast hne.resolve_left (by simp)
      rw [← sub_mul, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact mul_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne') (by positivity)))
    · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr
        (by exact_mod_cast heq)))
  have hl : (β : ℝ) * (d * (e : ℝ)) ≤ (β : ℝ) * ((a : ℝ) * e - b * d) ^ 2 + ((d : ℝ) - e) ^ 2 := by
    exact_mod_cast Int.le_of_dvd hpos (determinant_dvd ha hb hde)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hβ : (0 : ℝ) < β)
  rw [mul_add]
  exact hl.trans (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr hβ)))

theorem root_spacing {T q d e a b : ℕ} (hq : 0 < q) (ht : 0 < T)
    (hd : d ∈ Icc T (2 * T)) (he : e ∈ Icc T (2 * T))
    (ha : d ∣ β * (q * a) ^ 2 + 1) (hb : e ∣ β * (q * b) ^ 2 + 1) (hmod : d % β = e % β) (hne : d ≠ e ∨ a ≠ b) :
    (4 * (q : ℝ) * T)⁻¹ ≤ |(a : ℝ) / d - (b : ℝ) / e| := by
  obtain ⟨hd, hd'⟩ := mem_Icc.mp hd
  obtain ⟨he, he'⟩ := mem_Icc.mp he
  have hd0 := ht.trans_le hd
  have he0 := ht.trans_le he
  have hd1 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd0
  have he1 : 0 < (e : ℝ) := Nat.cast_pos.mpr he0
  have hT : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hne' : d ≠ e ∨ q * a ≠ q * b := hne.imp_right (fun hn heq => hn
    (Nat.eq_of_mul_eq_mul_left hq heq))
  have hl := root_determinant_lb hd0 he0 ha hb hmod hne'
  push_cast at hl
  have hde : (d : ℝ) ≤ 2 * e := by exact_mod_cast (by omega : d ≤ 2 * e)
  have hed : (e : ℝ) ≤ 2 * d := by exact_mod_cast (by omega : e ≤ 2 * d)
  have hmul : (d : ℝ) * e ≤ (2 * (T : ℝ)) ^ 2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hd' he'
  let D := (q : ℝ) * a * e - q * b * d
  have hD : (d : ℝ) * e ≤ 2 * D ^ 2 := by
    unfold D
    linarith only [hl, mul_nonneg (sub_nonneg.mpr hde) (sub_nonneg.mpr hed)]
  have hsq : ((d : ℝ) * e) ^ 2 ≤ (4 * (T : ℝ) * |D|) ^ 2 := by
    rw [mul_pow _ |D|, sq_abs]
    have hbound : (d : ℝ) * e ≤ 8 * (T : ℝ) ^ 2 := by nlinarith
    linarith only [mul_le_mul hbound hD (by positivity) (by positivity)]
  have hle := le_of_sq_le_sq hsq (by positivity)
  rw [div_sub_div _ _ hd1.ne' he1.ne', abs_div, abs_of_pos (mul_pos hd1 he1), ← one_div,
    div_le_div_iff₀ (by positivity) (mul_pos hd1 he1), one_mul]
  dsimp only [D] at hle
  rw [show (q : ℝ) * a * e - q * b * d = q * ((a : ℝ) * e - b * d) by ring,
    abs_mul, abs_of_pos hq0] at hle
  rw [mul_comm (d : ℝ) (b : ℝ)]
  exact hle.trans_eq (by ring)

def RootBlock (β color T q : ℕ) (S : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ S,
  p.1 ∈ Icc T (2 * T) ∧ p.2 < p.1 ∧ p.1 ∣ β * (q * p.2) ^ 2 + 1 ∧ p.1 % β = color

theorem root_large_sieve {T q : ℕ} (hq : 0 < q) (ht : 0 < T) {S : Finset (ℕ × ℕ)}
    (hs : RootBlock β color T q S) {M : ℕ} (hm : 0 < M) (b : ℕ → ℂ) :
    (∑ p ∈ S, ‖poly (Icc 1 M) b (rootSample p)‖ ^ 2) ≤
      (4 * (q : ℝ) * T + 4 * Real.pi * M) * ∑ n ∈ Icc 1 M, ‖b n‖ ^ 2 := by
  have hpos : 0 < 4 * (q : ℝ) * T := by positivity
  have hb (p : ℕ × ℕ) (hp : p ∈ S) : (4 * (q : ℝ) * T)⁻¹ ≤ rootSample p ∧ rootSample p ≤ 1 := by
    obtain ⟨hd, ha, _⟩ := hs p hp
    have hd0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (ht.trans_le (mem_Icc.mp hd).1)
    have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
    have hle : (p.1 : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (mem_Icc.mp hd).2
    have ha' : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast ha
    rw [← one_div, rootSample]
    refine ⟨(one_div_le_one_div_of_le hd0 (show (p.1 : ℝ) ≤ 4 * (q : ℝ) * T by
      nlinarith [Nat.cast_nonneg (α := ℝ) T])).trans ?_, sub_le_self _ (by positivity)⟩
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hd0]; linarith
  have hsep (p : ℕ × ℕ) (hp : p ∈ S) (r : ℕ × ℕ) (hr : r ∈ S) (hne : p ≠ r) :
      (4 * (q : ℝ) * T)⁻¹ ≤ |rootSample p - rootSample r| := by
    rw [rootSample, rootSample, sub_sub_sub_cancel_left, abs_sub_comm]
    exact root_spacing hq ht (hs p hp).1 (hs r hr).1 (hs p hp).2.2.1 (hs r hr).2.2.1
      ((hs p hp).2.2.2.trans (hs r hr).2.2.2.symm)
      (or_iff_not_imp_left.mpr fun h he => hne (Prod.ext (not_not.mp h) he))
  simpa only [inv_inv] using additive S rootSample (inv_pos.mpr hpos) hb hsep (Icc 1 M) b hm
    (fun _ hn => (mem_Icc.mp hn).2)


omit [NeZero β] in
lemma RootBlock.unit {T q : ℕ} {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) :
    RootBlock β color T 1 (S.image (rootMap q)) := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
  obtain ⟨hd, hlt, hdiv, hcolor⟩ := hs r hr
  refine ⟨hd, Nat.mod_lt _ (by omega : 0 < r.1), ?_, hcolor⟩
  change r.1 ∣ β * (1 * (q * r.2 % r.1)) ^ 2 + 1
  rw [one_mul]
  exact (((((Nat.mod_modEq (q * r.2) r.1).pow 2).mul_left β).add_right 1).dvd_iff dvd_rfl).mpr hdiv

omit [NeZero β] in
lemma RootBlock.inj {T q : ℕ} {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) :
    Set.InjOn (rootMap q) S := by
  rintro ⟨d, a⟩ ha ⟨e, b⟩ hb heq
  obtain ⟨_, ha, hd, _⟩ := hs _ ha
  obtain ⟨_, hb, _⟩ := hs _ hb
  simp only [rootMap, Prod.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  have hu : q.Coprime d := by
    apply Nat.Coprime.of_dvd_right hd
    rw [sq, mul_assoc, mul_left_comm β q, Nat.coprime_mul_left_add_right]; simp
  have he : Nat.ModEq d a b := Nat.ModEq.cancel_left_of_coprime hu.symm heq
  exact Prod.ext rfl (he.eq_of_lt_of_lt ha hb)

theorem RootBlock.card {T q : ℕ} (ht : 0 < T) {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) :
    (S.card : ℝ) ≤ 20 * T := by
  have h := root_large_sieve (by decide : 0 < 1) ht hs.unit (by decide : 0 < 1) (fun _ => 1)
  simp only [poly, Icc_self, sum_singleton, one_mul, norm_phase, one_pow, sum_const, nsmul_eq_mul,
    mul_one, norm_one, Nat.cast_one, card_image_of_injOn hs.inj, card_singleton] at h
  linarith [Real.pi_lt_four, show 1 ≤ (T : ℝ) from Nat.one_le_cast.mpr ht]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
