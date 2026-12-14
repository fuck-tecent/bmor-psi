import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperDefs

/-!
Each residue gets a total weight one from the two adjacent copies.
The taper at the endpoints allows variation estimates uniform in the modulus.
-/
noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau

theorem chi_period {q : ℕ} (hq : 0 < q) {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ q) :
    chi ((q:ℝ)/3) j + chi ((q:ℝ)/3) (j-q) = 1 := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  have ha : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg (by exact_mod_cast hj)
  have hb : |((↑(j-q):ℝ))| = (q:ℝ)-j := by
    rw [Int.cast_sub, Int.cast_natCast, abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr hj')]
    ring
  rcases le_or_gt (j:ℝ) (q/3:ℝ) with h1 | h1
  · rw [chi_one (by positivity) (by linarith : |(j:ℝ)| ≤ q/3),
      chi_vanish (by linarith : 2*(q/3:ℝ) ≤ |(↑(j-q):ℝ)|), add_zero]
  rcases le_or_gt (2*(q/3:ℝ)) (j:ℝ) with h2 | h2
  · rw [chi_vanish (by linarith : 2*(q/3:ℝ) ≤ |(j:ℝ)|),
      chi_one (by positivity) (by linarith : |(↑(j-q):ℝ)| ≤ q/3), zero_add]
  rw [chi, chi, ha, hb,
    max_eq_left (by linarith : 0 ≤ 2*(q/3:ℝ)-j),
    max_eq_left (by linarith : 0 ≤ 2*(q/3:ℝ)-(q-j)),
    max_eq_right (by linarith : (q/3:ℝ)-j ≤ 0),
    max_eq_right (by linarith : (q/3:ℝ)-(q-j) ≤ 0), ← add_div, div_eq_iff (by positivity)]
  ring

private lemma sum_zmod_Ico {q : ℕ} [NeZero q] (F : ℤ → ℂ) :
    ∑ r : ZMod q, F (r.val:ℤ) = ∑ j ∈ Ico (0:ℤ) q, F j := by
  refine sum_bij (fun r _ => (r.val:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun r _ => mem_Ico.mpr ⟨by positivity,by exact_mod_cast ZMod.val_lt r⟩
  · exact fun _ _ _ _ h => ZMod.val_injective q (by exact_mod_cast h)
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    refine ⟨(j.toNat:ZMod q),mem_univ _,?_⟩
    rw [ZMod.val_natCast_of_lt (by omega), Int.toNat_of_nonneg hl]

theorem sum_chi_period {q B : ℕ} [NeZero q] (hqB : q ≤ B) (F : ZMod q → ℂ) :
    ∑ r : ZMod q, F r =
      ∑ j ∈ Icc (-B:ℤ) B, (chi ((q:ℝ)/3) j:ℂ) * F (j:ZMod q) := by
  let f (j : ℤ) := (chi ((q:ℝ)/3) j:ℂ) * F (j:ZMod q)
  have hq := NeZero.pos q
  calc
    _ = ∑ r : ZMod q, (f (r.val:ℤ) + f (r.val-q:ℤ)) := by
      refine sum_congr rfl fun r _ => ?_
      dsimp only [f]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
        ZMod.natCast_zmod_val, ← add_mul, ← Complex.ofReal_add,
        chi_period hq (by positivity) (by exact_mod_cast (ZMod.val_lt r).le),
        Complex.ofReal_one, one_mul]
    _ = ∑ j ∈ Ico (0:ℤ) q, (f j + f (j - q)) :=
      sum_zmod_Ico (fun j => f j + f (j-q))
    _ = ∑ j ∈ Ico (-(q:ℤ)) q, f j := by
      rw [sum_add_distrib]
      simp_rw [sub_eq_add_neg]
      rw [sum_Ico_add' f, zero_add, add_neg_cancel, ← sum_union]
      · congr 1
        ext j
        simp only [mem_union, mem_Ico]
        omega
      · exact disjoint_left.mpr fun j hj hj' =>
          (not_lt.mpr (mem_Ico.mp hj).1) (mem_Ico.mp hj').2
    _ = _ := by
      refine sum_subset (fun j hj => ?_) ?_
      · rw [mem_Ico] at hj
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro j _ hj
        rw [mem_Ico] at hj
        have h : (q:ℤ) ≤ |j| := by
          have hh₁ := le_abs_self j
          have hh₂ := neg_le_abs j
          omega
        have hh : (q:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast h
        dsimp only [f]
        rw [chi_vanish (by linarith [abs_nonneg (j:ℝ)] : 2*(q/3:ℝ) ≤ |(j:ℝ)|),
          Complex.ofReal_zero, zero_mul]

theorem band_card_le {T : ℝ} (hT : 1 / 2 ≤ T) : ((band T).card:ℝ) ≤ 6*T := by
  have hcard : (band T).card = 2*⌊2*T⌋₊+1 := by
    rw [band, Int.card_Icc]; omega
  rw [hcard]
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*T)]

theorem norm_hat_le {T : ℝ} (hT : 1 / 2 ≤ T) (ξ : ℝ) : ‖hat T ξ‖ ≤ 6*T := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
  · intro x _
    rw [norm_mul, norm_expo, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact chi_abs_le_one (by linarith) _
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact band_card_le hT

theorem norm_twHat_le {Q T : ℝ} (hQ : 0 < Q) (hT : 1 / 2 ≤ T) (α : ℝ) (u : ℤ) :
    ‖twHat Q T α u‖ ≤ 6*T := by
  rw [twHat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one (by positivity) _)).trans
    (norm_hat_le hT _)

end Dwork.FKM
