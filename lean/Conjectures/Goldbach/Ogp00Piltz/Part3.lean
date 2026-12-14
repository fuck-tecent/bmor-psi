import Conjectures.Goldbach.Ogp00Piltz.Proof461Base
open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical

/- The full-period bijection and union bound adapt FixedBadPrimeSplit
(card_residue_Ico_exact and card_unbounded_badProfile_Ico_le),
OurGoldbachProofs/anon-manuscript, aeb26a667, Apache-2.0.
Here the period starts at 1 and every excluded prime power divides it. -/
private theorem residue461 {M d : ℕ} (hd : 1 ≤ d) (hdM : d ∣ M) (b : ℤ) :
    ((Icc 1 M).filter (ok d b)).card = M / d := by
  let r := ((b-1) % (d:ℤ)).toNat
  have hz : 0 ≤ (b-1) % (d:ℤ) := Int.emod_nonneg _ (by omega)
  have hr : r < d := by
    have h := Int.emod_lt_of_pos (b-1) (by omega : 0 < (d:ℤ))
    dsimp [r]
    omega
  have hrb : (r : ℤ) ≡ b-1 [ZMOD (d : ℤ)] := by
    show (r:ℤ) % (d:ℤ) = (b-1) % (d:ℤ)
    rw [Int.toNat_of_nonneg hz, Int.emod_emod]
  obtain ⟨q, rfl⟩ := hdM
  have he : ((Icc 1 (d*q)).filter (ok d b)) =
      (range q).image (fun k => d*k+r+1) := by
    ext n
    simp only [mem_filter, mem_Icc, ok, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hl,hu⟩,hn⟩
      have hmod : ((n-1:ℕ):ℤ) ≡ b-1 [ZMOD (d:ℤ)] := by
        rw [Nat.cast_sub hl, Nat.cast_one]
        exact hn.sub_right 1
      have hnr := Int.natCast_modEq_iff.mp (hmod.trans hrb.symm)
      have hrem : (n-1) % d = r := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at hnr
      refine ⟨(n-1)/d, (Nat.div_lt_iff_lt_mul hd).mpr ?_, ?_⟩
      · rw [mul_comm]; omega
      · have := Nat.div_add_mod (n-1) d
        omega
    · rintro ⟨k,hk,rfl⟩
      have hmul := Nat.mul_le_mul_left d (show k+1 ≤ q from hk)
      rw [Nat.mul_succ] at hmul
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have he : ((d*k+r:ℕ):ℤ) ≡ (r:ℤ) [ZMOD (d:ℤ)] := by
        rw [Int.natCast_modEq_iff]
        show (d*k+r) % d = r % d
        simp
      rw [Nat.cast_add, Nat.cast_one]
      simpa only [sub_add_cancel] using (he.trans hrb).add_right 1
  rw [he, card_image_of_injective _ (fun a b h => by
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)), card_range, Nat.mul_div_cancel_left q hd]

private theorem bad461 {n d s : ℕ} (h : d ∣ n+s) : ok d (-(s:ℤ)) n := by
  unfold ok
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, sub_neg_eq_add, ← Nat.cast_add]
  exact_mod_cast h

set_option maxHeartbeats 600000 in
theorem tail (l h m : ℕ) (b : ℤ) (hl : 1 ≤ l) (hh : 1 ≤ h) (hm : l*h+2 ≤ m) :
    let M := period l m
    (((Icc 1 M).filter (ok l b)).card:ℝ) / M = 1 / (l:ℝ) ∧
    1/(l:ℝ) - 2 * m / (2:ℝ)^m ≤ ((block l h m b).card:ℝ) / M := by
  intro M
  have hlM : l ∣ M := dvd_mul_right _ _
  have hMr : 0 < (M:ℝ) := Nat.cast_pos.mpr
    (Nat.mul_pos hl (pow_pos (Nat.factorial_pos m) _))
  have hlr : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  let S := (Icc 1 M).filter (ok l b)
  have hS : (S.card:ℝ) / M = 1 / (l:ℝ) := by
    dsimp only [S]
    rw [residue461 hl hlM b, Nat.cast_div hlM hlr.ne']
    field_simp
  refine ⟨hS, ?_⟩
  let P := (Icc 1 m).filter Nat.Prime
  let B (p : ℕ) := ((Icc 1 M).filter (ok (p^m) 0)) ∪
    ((Icc 1 M).filter (ok (p^m) (-(h:ℤ))))
  have hsub : S ⊆ block l h m b ∪ P.biUnion B := by
    intro n hn
    obtain ⟨hi,ho⟩ := mem_filter.mp hn
    rw [mem_union]
    by_cases he : n ∈ P.biUnion B
    · exact Or.inr he
    left
    refine mem_filter.mpr ⟨hi,ho,?_,?_⟩
    · intro p hp hpm hd
      apply he
      refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpm⟩,hp⟩,
        mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,?_⟩))⟩
      simpa using bad461 (n := n) (s := 0) (d := p^m) (by simpa using hd)
    · intro p hp hpm hd
      exact he (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpm⟩,hp⟩,
        mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,bad461 hd⟩))⟩)
  have hb : (P.biUnion B).card ≤ 2 * m * (M / 2^m) := by
    have hP : P.card ≤ m := (card_filter_le ..).trans (by simp)
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p ∈ P, 2 * (M / 2^m) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpI,hp'⟩ := mem_filter.mp hp
        have hpm := (mem_Icc.mp hpI).2
        have hpow : 1 ≤ p^m := pow_pos hp'.pos _
        have hd : p^m ∣ M := dvd_mul_of_dvd_right
          (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp'.pos hpm) m) l
        refine (card_union_le _ _).trans ?_
        rw [residue461 hpow hd, residue461 hpow hd, ← two_mul]
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.pow_le_pow_left hp'.two_le m) (by positivity))
      _ = 2 * P.card * (M / 2^m) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
  have hnat : S.card ≤ (block l h m b).card + 2 * m * (M / 2^m) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))
  have hreal : (S.card:ℝ) ≤ (block l h m b).card +
      2 * (m:ℝ) * ((M / 2^m : ℕ):ℝ) := by exact_mod_cast hnat
  rw [← hS, sub_le_iff_le_add]
  calc
    _ ≤ ((block l h m b).card + 2 * (m:ℝ) * ((M:ℝ) / (2:ℝ)^m)) / M := by
      apply div_le_div_of_nonneg_right _ hMr.le
      refine hreal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_div_le (m := M) (n := 2^m) (α := ℝ))
    _ = _ := by field_simp

end CL461
end
