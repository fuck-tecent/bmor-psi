import Conjectures.Goldbach.Ogp12DiagonalWeighted.RootModes
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIGallagher

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Gallagher
noncomputable section

theorem root_determinant_dvd {a b d e r₁ r₂ : ℤ}
    (h₁ : d ∣ a + b * r₁ ^ 2) (h₂ : e ∣ a + b * r₂ ^ 2) :
    d * e ∣ b * (r₁ * e - r₂ * d) ^ 2 + a * (d - e) ^ 2 := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨l, hl⟩ := h₂
  exact ⟨k * e + l * d - 2 * (b * r₁ * r₂ + a), by linear_combination e ^ 2 * hk + d ^ 2 * hl⟩

lemma root_determinant_lb {a b d e r₁ r₂ : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e)
    (h₁ : d ∣ a + b * r₁ ^ 2) (h₂ : e ∣ a + b * r₂ ^ 2) (hne : d ≠ e ∨ r₁ ≠ r₂) :
    (d : ℝ) * e ≤ (b : ℝ) * ((r₁ : ℝ) * e - r₂ * d) ^ 2 + (a : ℝ) * ((d : ℝ) - e) ^ 2 := by
  have h := root_determinant_dvd
    (a := (a : ℤ)) (b := (b : ℤ)) (d := (d : ℤ)) (e := (e : ℤ))
    (r₁ := (r₁ : ℤ)) (r₂ := (r₂ : ℤ))
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have ha0 : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  have hb0 : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hpos : 0 < (b : ℤ) * ((r₁ : ℤ) * e - r₂ * d) ^ 2 + (a : ℤ) * ((d : ℤ) - e) ^ 2 := by
    by_cases hde : d = e
    · subst e
      have hne' : (r₁ : ℤ) ≠ r₂ := by exact_mod_cast hne.resolve_left (by simp)
      rw [← sub_mul, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact mul_pos hb0 (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne') (by positivity)))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb0.le (sq_nonneg _))
        (mul_pos ha0 (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hde))))
  exact_mod_cast Int.le_of_dvd hpos h

theorem root_spacing_narrow {a b T q d e r₁ r₂ : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (ht : 0 < T)
    (hd : d ∈ Icc T (2 * T)) (he : e ∈ Icc T (2 * T))
    (hnarrow : 2 * (a : ℝ) * ((d : ℝ) - e) ^ 2 ≤ (d : ℝ) * e)
    (h₁ : d ∣ a + b * (q * r₁) ^ 2) (h₂ : e ∣ a + b * (q * r₂) ^ 2) (hne : d ≠ e ∨ r₁ ≠ r₂) :
    (4 * (b : ℝ) * (q : ℝ) * T)⁻¹ ≤ |(r₁ : ℝ) / d - (r₂ : ℝ) / e| := by
  obtain ⟨hd, hd'⟩ := mem_Icc.mp hd
  obtain ⟨he, he'⟩ := mem_Icc.mp he
  have hd0 := ht.trans_le hd
  have he0 := ht.trans_le he
  have hd1 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd0
  have he1 : 0 < (e : ℝ) := Nat.cast_pos.mpr he0
  have hT : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb0 : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hne' : d ≠ e ∨ q * r₁ ≠ q * r₂ := hne.imp_right (fun hn heq => hn
    (Nat.eq_of_mul_eq_mul_left hq heq))
  have hl := root_determinant_lb ha hb hd0 he0 h₁ h₂ hne'
  push_cast at hl
  have hmul : (d : ℝ) * e ≤ (2 * (T : ℝ)) ^ 2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hd' he'
  let D := (q : ℝ) * r₁ * e - q * r₂ * d
  have hD : (d : ℝ) * e ≤ 2 * (b : ℝ) * D ^ 2 := by
    unfold D
    linarith only [hl, hnarrow]
  have hsq : ((d : ℝ) * e) ^ 2 ≤ (4 * (b : ℝ) * (T : ℝ) * |D|) ^ 2 := by
    rw [mul_pow _ |D|, sq_abs]
    have hbound : (d : ℝ) * e ≤ 8 * (b : ℝ) * (T : ℝ) ^ 2 := by
      have h4 : (d : ℝ) * e ≤ 4 * (T : ℝ) ^ 2 := by nlinarith only [hmul]
      nlinarith only [h4, hb1, sq_nonneg (T : ℝ)]
    have hprod := mul_le_mul hbound hD (by positivity) (by positivity)
    linarith only [hprod]
  have hle := le_of_sq_le_sq hsq (by positivity)
  rw [div_sub_div _ _ hd1.ne' he1.ne', abs_div, abs_of_pos (mul_pos hd1 he1), ← one_div,
    div_le_div_iff₀ (by positivity) (mul_pos hd1 he1), one_mul]
  dsimp only [D] at hle
  rw [show (q : ℝ) * r₁ * e - q * r₂ * d = q * ((r₁ : ℝ) * e - r₂ * d) by ring,
    abs_mul, abs_of_pos hq0] at hle
  rw [mul_comm (d : ℝ) (r₂ : ℝ)]
  exact hle.trans_eq (by ring)

def rootSample (p : ℕ × ℕ) : ℝ := 1 - (p.2 : ℝ) / p.1

def RootBlock (a b T q : ℕ) (S : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ S,
  p.1 ∈ Icc T (2 * T) ∧ p.2 < p.1 ∧ p.1.Coprime q ∧ p.1 ∣ a + b * (q * p.2) ^ 2

private lemma slice_narrow {a T d e : ℕ} (ha : 0 < a) (ht : 0 < T)
    (hd : d ∈ Icc T (2 * T)) (he : e ∈ Icc T (2 * T))
    (hslice : 2 * a * (d - T) / (T + 1) = 2 * a * (e - T) / (T + 1)) :
    2 * (a : ℝ) * ((d : ℝ) - e) ^ 2 ≤ (d : ℝ) * e := by
  obtain ⟨hd1, _⟩ := mem_Icc.mp hd
  obtain ⟨he1, _⟩ := mem_Icc.mp he
  have hq_d := Nat.div_add_mod (2 * a * (d - T)) (T + 1)
  have hq_e := Nat.div_add_mod (2 * a * (e - T)) (T + 1)
  have hmod_d : 2 * a * (d - T) % (T + 1) ≤ T := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hmod_e : 2 * a * (e - T) % (T + 1) ≤ T := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hdiff_int : |(2 * (a : ℤ) * ((d : ℤ) - e))| ≤ (T : ℤ) := by
    have hcast_d : (2 * (a : ℤ) * ((d : ℤ) - T)) =
        (T + 1 : ℤ) * (2 * a * (d - T) / (T + 1) : ℕ) + (2 * a * (d - T) % (T + 1) : ℕ) := by
      have h1 : ((2 * a * (d - T) : ℕ) : ℤ) =
          (((T + 1) * (2 * a * (d - T) / (T + 1)) + 2 * a * (d - T) % (T + 1) : ℕ) : ℤ) :=
        congrArg Nat.cast hq_d.symm
      have h2 : ((2 * a * (d - T) : ℕ) : ℤ) = 2 * (a : ℤ) * ((d : ℤ) - T) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1]; norm_num
      rw [← h2, h1]; push_cast; ring
    have hcast_e : (2 * (a : ℤ) * ((e : ℤ) - T)) =
        (T + 1 : ℤ) * (2 * a * (e - T) / (T + 1) : ℕ) + (2 * a * (e - T) % (T + 1) : ℕ) := by
      have h1 : ((2 * a * (e - T) : ℕ) : ℤ) =
          (((T + 1) * (2 * a * (e - T) / (T + 1)) + 2 * a * (e - T) % (T + 1) : ℕ) : ℤ) :=
        congrArg Nat.cast hq_e.symm
      have h2 : ((2 * a * (e - T) : ℕ) : ℤ) = 2 * (a : ℤ) * ((e : ℤ) - T) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he1]; norm_num
      rw [← h2, h1]; push_cast; ring
    have hsub : 2 * (a : ℤ) * ((d : ℤ) - e) =
        ((2 * a * (d - T) % (T + 1) : ℕ) : ℤ) - ((2 * a * (e - T) % (T + 1) : ℕ) : ℤ) := by
      have h3 : 2 * (a : ℤ) * ((d : ℤ) - e) =
          2 * (a : ℤ) * ((d : ℤ) - T) - 2 * (a : ℤ) * ((e : ℤ) - T) := by ring
      rw [h3, hcast_d, hcast_e, hslice]; ring
    rw [hsub, abs_le]
    omega
  have hdiff_real : |2 * (a : ℝ) * ((d : ℝ) - e)| ≤ (T : ℝ) := by exact_mod_cast hdiff_int
  have hsq : (2 * (a : ℝ) * ((d : ℝ) - e)) ^ 2 ≤ (T : ℝ) ^ 2 := by
    rw [← sq_abs (2 * (a : ℝ) * ((d : ℝ) - e))]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_real 2
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hdT : (T : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd1
  have heT : (T : ℝ) ≤ (e : ℝ) := Nat.cast_le.mpr he1
  have hTde : (T : ℝ) ^ 2 ≤ (d : ℝ) * e := by
    rw [sq]; exact mul_le_mul hdT heT (by positivity) (by positivity)
  have h4a : 2 * (a : ℝ) * ((d : ℝ) - e) ^ 2 ≤ (2 * (a : ℝ) * ((d : ℝ) - e)) ^ 2 := by
    have : (2 * (a : ℝ) * ((d : ℝ) - e)) ^ 2 = 4 * (a : ℝ) ^ 2 * ((d : ℝ) - e) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg ((d : ℝ) - e), ha1]
  linarith only [h4a, hsq, hTde]

theorem root_large_sieve {a b T q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) {M : ℕ} (hm : 0 < M) (c : ℕ → ℂ) :
    (∑ p ∈ S, ‖poly (Icc 1 M) c (rootSample p)‖ ^ 2) ≤
      (2 * (a : ℝ)) * (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * M) *
        ∑ n ∈ Icc 1 M, ‖c n‖ ^ 2 := by
  let slice (p : ℕ × ℕ) : ℕ := 2 * a * (p.1 - T) / (T + 1)
  have hmaps : ∀ p ∈ S, slice p ∈ range (2 * a) := by
    intro p hp
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp (hs p hp).1
    refine mem_range.mpr ?_
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < T + 1)]
    have hle : p.1 - T ≤ T := by omega
    nlinarith
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hpos : 0 < 4 * (b : ℝ) * (q : ℝ) * T := by positivity
  have hslice_bound : ∀ j ∈ range (2 * a),
      (∑ p ∈ S with slice p = j, ‖poly (Icc 1 M) c (rootSample p)‖ ^ 2) ≤
        (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * M) * ∑ n ∈ Icc 1 M, ‖c n‖ ^ 2 := by
    intro j _
    let Sj := S.filter fun p => slice p = j
    have hb_sample : ∀ p ∈ Sj, (4 * (b : ℝ) * (q : ℝ) * T)⁻¹ ≤ rootSample p ∧ rootSample p ≤ 1 := by
      intro p hp
      obtain ⟨hd, hlt, _, _⟩ := hs p (mem_filter.mp hp).1
      have hd0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (ht.trans_le (mem_Icc.mp hd).1)
      have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
      have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
      have hle : (p.1 : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (mem_Icc.mp hd).2
      have ha' : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast hlt
      rw [← one_div, rootSample]
      have hdenom : (p.1 : ℝ) ≤ 4 * (b : ℝ) * (q : ℝ) * T := by
        have hbq : (1 : ℝ) ≤ (b : ℝ) * q := one_le_mul_of_one_le_of_one_le hb1 hq1
        have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
        nlinarith only [hle, hbq, hT0]
      refine ⟨(one_div_le_one_div_of_le hd0 hdenom).trans ?_, sub_le_self _ (by positivity)⟩
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hd0]
      linarith
    have hsep : ∀ p ∈ Sj, ∀ r ∈ Sj, p ≠ r →
        (4 * (b : ℝ) * (q : ℝ) * T)⁻¹ ≤ |rootSample p - rootSample r| := by
      intro p hp r hr hne
      obtain ⟨hpS, hps⟩ := mem_filter.mp hp
      obtain ⟨hrS, hrs⟩ := mem_filter.mp hr
      rw [rootSample, rootSample, sub_sub_sub_cancel_left, abs_sub_comm]
      exact root_spacing_narrow ha hb hq ht (hs p hpS).1 (hs r hrS).1
        (slice_narrow ha ht (hs p hpS).1 (hs r hrS).1 (hps.trans hrs.symm))
        (hs p hpS).2.2.2 (hs r hrS).2.2.2
        (or_iff_not_imp_left.mpr fun h he => hne (Prod.ext (not_not.mp h) he))
    simpa only [inv_inv] using additive Sj rootSample (inv_pos.mpr hpos) hb_sample hsep
      (Icc 1 M) c hm (fun _ hn => (mem_Icc.mp hn).2)
  refine (sum_le_sum hslice_bound).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

def rootMap (q : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, q * p.2 % p.1)

lemma RootBlock.unit {a b T q : ℕ} (ht : 0 < T) {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) :
    RootBlock a b T 1 (S.image (rootMap q)) := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
  obtain ⟨hd, _, _, hdiv⟩ := hs r hr
  have hr1 : 0 < r.1 := ht.trans_le (mem_Icc.mp hd).1
  refine ⟨hd, Nat.mod_lt _ hr1, Nat.coprime_one_right r.1, ?_⟩
  change r.1 ∣ a + b * (1 * (q * r.2 % r.1)) ^ 2
  rw [one_mul]
  exact (((((Nat.mod_modEq (q * r.2) r.1).pow 2).mul_left b).add_left a).dvd_iff dvd_rfl).mpr hdiv

lemma RootBlock.inj {a b T q : ℕ} {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) :
    Set.InjOn (rootMap q) S := by
  rintro ⟨d, r₁⟩ h₁ ⟨e, r₂⟩ h₂ heq
  obtain ⟨_, hr₁, hcop, _⟩ := hs _ h₁
  obtain ⟨_, hr₂, _, _⟩ := hs _ h₂
  simp only [rootMap, Prod.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  have he : Nat.ModEq d r₁ r₂ := Nat.ModEq.cancel_left_of_coprime hcop heq
  exact Prod.ext rfl (he.eq_of_lt_of_lt hr₁ hr₂)

theorem RootBlock.card {a b T q : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) :
    (S.card : ℝ) ≤ 40 * (a : ℝ) * b * T := by
  have h := root_large_sieve ha hb (by decide : 0 < 1) ht (hs.unit ht) (by decide : 0 < 1) (fun _ => 1)
  simp only [poly, Icc_self, sum_singleton, one_mul, norm_phase, one_pow, sum_const, nsmul_eq_mul,
    mul_one, norm_one, Nat.cast_one, card_image_of_injOn hs.inj, card_singleton] at h
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr ht
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpi : 4 * Real.pi ≤ 16 * (b : ℝ) * T := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) * T := one_le_mul_of_one_le_of_one_le hb1 hT1
    linarith [Real.pi_lt_four]
  have hinner : 4 * (b : ℝ) * T + 4 * Real.pi ≤ 20 * (b : ℝ) * T := by linarith only [hpi]
  have hmul : 2 * (a : ℝ) * (4 * (b : ℝ) * T + 4 * Real.pi) ≤ 2 * (a : ℝ) * (20 * (b : ℝ) * T) :=
    mul_le_mul_of_nonneg_left hinner (by positivity)
  linarith only [h, hmul]

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
