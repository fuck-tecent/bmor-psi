import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.CollapseBounds

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open scoped Classical

section ThreeDirCore

def BadDir1 (m L J0 : ℕ) (h : Fin L → F2Poly) (b1 : F2Poly) (y : Polynomial.degreeLT F2 m) : Prop :=
  ∃ i : Fin L, TinyBadPoly m L J0 (b1 + split1K (h i) + y.1) ∨
    HasLargePrime m (4 * J0) (b1 + split1K (h i) + y.1)

def BadDir2 (m L J0 : ℕ) (h : Fin L → F2Poly) (b0 : F2Poly) (x : Polynomial.degreeLT F2 m) : Prop :=
  ∃ i : Fin L, TinyBadPoly m L J0 (b0 + split0K (h i) + x.1) ∨
    HasLargePrime m (4 * J0) (b0 + split0K (h i) + x.1)

def BadDir3 (m L J0 : ℕ) (h : Fin L → F2Poly) (b0 b1 : F2Poly) (z : Polynomial.degreeLT F2 m) : Prop :=
  ∃ i : Fin L, TinyBadPoly m L J0 (sigmaEquiv (b0 + b1 + split0K (h i) + split1K (h i) + z.1)) ∨
    HasLargePrime m (4 * J0) (sigmaEquiv (b0 + b1 + split0K (h i) + split1K (h i) + z.1))

noncomputable def sqPhi {L m : ℕ} (h : Fin L → F2Poly) (b0 b1 : F2Poly)
    (x y : Polynomial.degreeLT F2 m) : ℝ :=
  ((∏ i : Fin L, muK ((b0 + x.1) ^ 2 + Polynomial.X * (b1 + y.1) ^ 2 + h i) : ℤ) : ℝ)

private theorem split0_deg_le {L : ℕ} (h : Fin L → F2Poly) (i : Fin L) :
    (split0K (h i)).natDegree ≤ shiftMaxDegK h :=
  (le_max_left _ _).trans
    (Finset.le_sup (f := fun j => max (split0K (h j)).natDegree (split1K (h j)).natDegree) (Finset.mem_univ i))

private theorem split1_deg_le {L : ℕ} (h : Fin L → F2Poly) (i : Fin L) :
    (split1K (h i)).natDegree ≤ shiftMaxDegK h :=
  (le_max_right _ _).trans
    (Finset.le_sup (f := fun j => max (split0K (h j)).natDegree (split1K (h j)).natDegree) (Finset.mem_univ i))

private theorem deg_add_le_m {m : ℕ} {a b : F2Poly} (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    (a + b).natDegree ≤ m :=
  (Polynomial.natDegree_add_le a b).trans (max_le ha hb)

private theorem deg_mem_degreeLT_le {m : ℕ} (x : Polynomial.degreeLT F2 m) : x.1.natDegree ≤ m := by
  by_cases h0 : x.1 = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · exact (natDegree_lt_of_mem_degreeLTK x.2 h0).le

private theorem abs_mul_le_one_of {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private theorem abs_sqPhi_le_one {L m : ℕ} (h : Fin L → F2Poly) (b0 b1 : F2Poly)
    (x y : Polynomial.degreeLT F2 m) : |sqPhi h b0 b1 x y| ≤ 1 := by
  unfold sqPhi
  have hZ : |∏ i : Fin L, muK ((b0 + x.1) ^ 2 + Polynomial.X * (b1 + y.1) ^ 2 + h i)| ≤ 1 :=
    abs_finset_prod_le_one_int Finset.univ _ (fun _ _ => by unfold muK; split_ifs <;> simp)
  exact_mod_cast hZ

private theorem same_slot_noncoll {J0 : ℕ} {F1 F2' : F2Poly}
    (hne : F1 ≠ F2') (hdeg : (F1 + F2').natDegree ≤ J0)
    {P : F2Poly} (_hP : Irreducible P) (hPgt : J0 < P.natDegree) :
    ¬ (P ∣ F1 ∧ P ∣ F2') := by
  rintro ⟨h1, h2⟩
  have hsum : F1 + F2' ≠ 0 := by
    intro h0; exact hne ((add_eq_zero_iff_eq_polyK).mp h0)
  have hdvd : P ∣ F1 + F2' := dvd_add h1 h2
  have hle := Polynomial.natDegree_le_of_dvd hdvd hsum
  omega

private theorem frob_add_shift_eq (b0 b1 x y hi : F2Poly) :
    (b0 + x) ^ 2 + Polynomial.X * (b1 + y) ^ 2 + hi =
      (x + (b0 + split0K hi)) ^ 2 + Polynomial.X * (b1 + split1K hi + y) ^ 2 := by
  conv_lhs => rw [frobenius_split_exists_K hi]
  simp only [CharTwo.add_sq]; ring

private theorem frob_add_shift_tdual_eq (b0 b1 x y hi : F2Poly) :
    (b0 + x) ^ 2 + Polynomial.X * (b1 + y) ^ 2 + hi =
      (b0 + split0K hi + x) ^ 2 + Polynomial.X * (y + (b1 + split1K hi)) ^ 2 := by
  conv_lhs => rw [frobenius_split_exists_K hi]
  simp only [CharTwo.add_sq]; ring

private theorem muK_frob_sigma_slot (b0 b1 z s y hi : F2Poly) :
    muK ((b0 + (z + y)) ^ 2 + Polynomial.X * (b1 + (y + s)) ^ 2 + hi) =
      muK ((sigmaEquiv (b0 + b1 + split0K hi + split1K hi + (z + s))) ^ 2 +
        Polynomial.X * (sigmaEquiv y + sigmaEquiv (b1 + split1K hi + s)) ^ 2) := by
  have h1 : (b0 + (z + y)) ^ 2 + Polynomial.X * (b1 + (y + s)) ^ 2 + hi =
      (b0 + split0K hi + (z + y)) ^ 2 + Polynomial.X * (b1 + split1K hi + (y + s)) ^ 2 := by
    conv_lhs => rw [frobenius_split_exists_K hi]
    simp only [CharTwo.add_sq]; ring
  rw [h1, ← muK_sigmaEquiv, sigmaEquiv_frob]
  have hAB : (b0 + split0K hi + (z + y)) + (b1 + split1K hi + (y + s)) =
      b0 + b1 + split0K hi + split1K hi + (z + s) := by
    have h2y := add_self_polyK (K := F2) y
    calc (b0 + split0K hi + (z + y)) + (b1 + split1K hi + (y + s))
        = (b0 + b1 + split0K hi + split1K hi + (z + s)) + (y + y) := by ring
      _ = b0 + b1 + split0K hi + split1K hi + (z + s) := by rw [h2y, add_zero]
  have hB : sigmaEquiv (b1 + split1K hi + (y + s)) =
      sigmaEquiv y + sigmaEquiv (b1 + split1K hi + s) := by
    have heq : b1 + split1K hi + (y + s) = y + (b1 + split1K hi + s) := by ring
    rw [heq, map_add]
  rw [hAB, hB]

private theorem m_ge_one_of_big {L J0 m : ℕ} (hL : 1 ≤ L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) : 1 ≤ m := by
  have : 1 ≤ J0 ^ 2 := Nat.one_le_pow 2 J0 hJ0
  nlinarith

private theorem J0_le_m_of_big {L J0 m : ℕ} (hL : 1 ≤ L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) : J0 ≤ m := by
  have : J0 ≤ J0 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) J0
  nlinarith

private theorem four00_K_J0_le_m_of_big {L K J0 m : ℕ} (hL : 1 ≤ L) (hKL : K ≤ 4 * L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) : 400 * K * J0 ≤ m := by
  have : J0 ≤ J0 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) J0
  nlinarith

private theorem sixteen_J0_add_16_le_m_of_big {L J0 m : ℕ} (hL : 1 ≤ L) (hJ0 : 1 ≤ J0)
    (hm : 4000 * L * J0 ^ 2 ≤ m) : 4 * (4 * J0) + 16 ≤ m := by
  have : J0 ≤ J0 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) J0
  nlinarith

private theorem six_L2_m_two_neg_J0_le {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (6 : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0_param L m : ℤ)) ≤ (m : ℝ) ^ (-16 : ℤ) := by
  set J0 := J0_param L m
  set lg := Nat.log 2 (m + 2) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hL_le : (6 : ℝ) * (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L + 3) := by
    have h1 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have h2 : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L) := by
      calc (L : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 2
        _ = (2 : ℝ) ^ (2 * L) := by rw [← pow_mul, mul_comm]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by positivity
    rw [pow_add]; norm_num; linarith
  have hm17 : (m : ℝ) ^ (17 : ℕ) ≤ (2 : ℝ) ^ (17 * lg) := by
    calc (m : ℝ) ^ (17 : ℕ) ≤ ((2 : ℝ) ^ lg) ^ (17 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (m_le_two_pow_log m) 17
      _ = (2 : ℝ) ^ (lg * 17) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (17 * lg) := by ring_nf
  have hexp : (2 * L + 3) + 17 * lg ≤ J0 := by
    have hlt : 240 * L + 12 < 2 ^ (240 * L + 12) := Nat.lt_two_pow_self
    have hlg1 : 1 ≤ lg := Nat.succ_le_succ (Nat.zero_le _)
    have h1a : 2 * L + 3 ≤ (240 * L + 12) * lg := le_trans (by omega) (Nat.le_mul_of_pos_right _ hlg1)
    have h1b : 17 * lg ≤ 17 * ((240 * L + 12) * lg) :=
      le_trans (Nat.mul_le_mul_left 17 (Nat.le_mul_of_pos_left lg (by omega : 0 < 240 * L + 12))) le_rfl
    have h1 : (2 * L + 3) + 17 * lg ≤ 100 * (240 * L + 12) * lg := by
      have h18 : 18 * ((240 * L + 12) * lg) ≤ 100 * ((240 * L + 12) * lg) :=
        Nat.mul_le_mul_right _ (by decide)
      have hassoc : 100 * (240 * L + 12) * lg = 100 * ((240 * L + 12) * lg) := by ring
      omega
    have h2 : 100 * (240 * L + 12) * lg ≤ 100 * 2 ^ (240 * L + 12) * lg :=
      Nat.mul_le_mul_right lg (Nat.mul_le_mul_left 100 hlt.le)
    dsimp only [J0, J0_param, lg]
    exact h1.trans h2
  rw [show (-16 : ℤ) = -((16 : ℕ) : ℤ) by rfl, zpow_neg (m : ℝ), zpow_natCast (m : ℝ),
    ← one_div, le_div_iff₀ (by positivity)]
  have hrew : (6 : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) * (m : ℝ) ^ (16 : ℕ) =
      ((6 : ℝ) * (L : ℝ) ^ 2) * (m : ℝ) ^ (17 : ℕ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    rw [pow_succ]; ring
  rw [hrew]
  calc ((6 : ℝ) * (L : ℝ) ^ 2) * (m : ℝ) ^ (17 : ℕ) * (2 : ℝ) ^ (-(J0 : ℤ))
      ≤ (2 : ℝ) ^ (2 * L + 3) * (2 : ℝ) ^ (17 * lg) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hL_le hm17 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((2 * L + 3) + 17 * lg) * (2 : ℝ) ^ (-(J0 : ℤ)) := by rw [← pow_add]
    _ ≤ (2 : ℝ) ^ J0 * (2 : ℝ) ^ (-(J0 : ℤ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp) (by positivity)
    _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

private theorem card_degreeLT_F2_eq (m : ℕ) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (Fintype.card (Polynomial.degreeLT F2 m) : ℝ) = (2 : ℝ) ^ m := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  rw [card_degreeLTK]; unfold qK; norm_num

theorem term1_bound {L m : ℕ} (hL : 1 ≤ L)
    {h : Fin L → F2Poly} (hinj : Function.Injective h)
    {b0 b1 : F2Poly} (hb0 : b0.natDegree ≤ m) (hb1 : b1.natDegree ≤ m)
    (hm_big : 4000 * L * (J0_param L m) ^ 2 ≤ m)
    (hshift_le : shiftMaxDegK h ≤ J0_param L m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    let J0 := J0_param L m
    let N : ℝ := Fintype.card (Polynomial.degreeLT F2 m)
    |(1 / N ^ 2) * ∑ y : Polynomial.degreeLT F2 m,
      if ¬ BadDir1 m L J0 h b1 y then ∑ x : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y else 0| ≤
      (m : ℝ) ^ (-16 : ℤ) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  intro J0 N
  have hN : N = (2 : ℝ) ^ m := card_degreeLT_F2_eq m
  have hJ0_pos : 1 ≤ J0 := J0_param_pos L m
  have hm1 : 1 ≤ m := m_ge_one_of_big hL hJ0_pos hm_big
  have hJ0_le_m : J0 ≤ m := J0_le_m_of_big hL hJ0_pos hm_big
  have hfib : ∀ y : Polynomial.degreeLT F2 m, ¬ BadDir1 m L J0 h b1 y →
      |∑ x : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y| ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (-16 : ℤ) := by
    intro y hy
    unfold BadDir1 at hy; push Not at hy
    let M : Fin L → F2Poly := fun k => b1 + split1K (h k) + y.1
    let w : Fin L → F2Poly := fun k => b0 + split0K (h k)
    have hg : GoodFibreTuple L m J0 M w :=
      { hK1 := hL
        hJ0 := J0_param_ge hL (by omega)
        hm := four00_K_J0_le_m_of_big hL (by omega) hJ0_pos hm_big
        hM_mon := fun k => monic_of_ne_zero_F2 (fun h0 => (hy k).1 (Or.inl h0))
        hM_lo := fun k => by
          have hnt := (hy k).1; unfold TinyBadPoly at hnt; push Not at hnt; exact hnt.2.1
        hM_hi := fun k =>
          deg_add_le_m (deg_add_le_m hb1 ((split1_deg_le h k).trans (hshift_le.trans hJ0_le_m)))
            (deg_mem_degreeLT_le y)
        hw_deg := fun k => deg_add_le_m hb0 ((split0_deg_le h k).trans (hshift_le.trans hJ0_le_m))
        hsqf := fun k => by
          have hnt := (hy k).1; unfold TinyBadPoly at hnt; push Not at hnt; exact hnt.2.2.1
        hsmooth := fun k => by
          have hnt := (hy k).1; unfold TinyBadPoly at hnt; push Not at hnt
          exact hnt.2.2.2.trans (Nat.div_le_div_left (by omega) (by omega))
        hmaxP := fun k => no_large_prime_of_not_hasLargePrime
          (monic_of_ne_zero_F2 (fun h0 => (hy k).1 (Or.inl h0)))
          (deg_add_le_m (deg_add_le_m hb1 ((split1_deg_le h k).trans (hshift_le.trans hJ0_le_m)))
            (deg_mem_degreeLT_le y))
          (hy k).2
        hnoncoll := fun k1 k2 hne P hPirr hPgt => by
          refine same_slot_noncoll hne ?_ hPirr hPgt
          have hsum : M k1 + M k2 = split1K (h k1) + split1K (h k2) := by
            dsimp only [M]
            have h2b := add_self_polyK (K := F2) b1
            have h2y := add_self_polyK (K := F2) y.1
            calc (b1 + split1K (h k1) + y.1) + (b1 + split1K (h k2) + y.1)
                = (b1 + b1) + (y.1 + y.1) + (split1K (h k1) + split1K (h k2)) := by ring
              _ = split1K (h k1) + split1K (h k2) := by rw [h2b, h2y, zero_add, zero_add]
          rw [hsum]
          exact deg_add_le_m ((split1_deg_le h k1).trans hshift_le) ((split1_deg_le h k2).trans hshift_le)
        hshift := fun k1 k2 hne heq => by
          have hs1 : split1K (h k1) = split1K (h k2) := by
            dsimp only [M] at heq
            exact add_left_cancel (add_right_cancel heq)
          have hne0 : split0K (h k1) ≠ split0K (h k2) := by
            intro hs0
            apply hne; apply hinj
            rw [frobenius_split_exists_K (h k1), frobenius_split_exists_K (h k2), hs0, hs1]
          have hwsum : w k1 + w k2 = split0K (h k1) + split0K (h k2) := by
            dsimp only [w]
            have h2b := add_self_polyK (K := F2) b0
            calc (b0 + split0K (h k1)) + (b0 + split0K (h k2))
                = (b0 + b0) + (split0K (h k1) + split0K (h k2)) := by ring
              _ = split0K (h k1) + split0K (h k2) := by rw [h2b, zero_add]
          refine ⟨fun hw => hne0 (add_left_cancel hw), ?_⟩
          rw [hwsum]
          exact deg_add_le_m ((split0_deg_le h k1).trans hshift_le) ((split0_deg_le h k2).trans hshift_le) }
    have hdir := direct_fibre_avg_bound hg
    have hinv := good_fibre_to_inv_m16 hL hL (by omega) hm1 (by positivity) hdir
    have heq_sum : (∑ x : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y) =
        ((∑ u : Polynomial.degreeLT F2 m, ∏ k : Fin L, muK ((u.1 + w k) ^ 2 + Polynomial.X * (M k) ^ 2) : ℤ) : ℝ) := by
      unfold sqPhi; rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => congrArg Int.cast (Finset.prod_congr rfl (fun k _ => ?_)))
      dsimp only [M, w]; rw [frob_add_shift_eq]
    rw [heq_sum]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hinv
    linarith
  rw [hN, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ m) ^ 2)]
  calc (1 / ((2 : ℝ) ^ m) ^ 2) * |∑ y : Polynomial.degreeLT F2 m,
          if ¬ BadDir1 m L J0 h b1 y then ∑ x : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y else 0|
      ≤ (1 / ((2 : ℝ) ^ m) ^ 2) * ∑ y : Polynomial.degreeLT F2 m,
          |if ¬ BadDir1 m L J0 h b1 y then ∑ x : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y else 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((2 : ℝ) ^ m) ^ 2) * ∑ _y : Polynomial.degreeLT F2 m, (2 : ℝ) ^ m * (m : ℝ) ^ (-16 : ℤ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => ?_)) (by positivity)
        by_cases hy : BadDir1 m L J0 h b1 y
        · rw [ite_eq_right (not_not.mpr hy), abs_zero]; positivity
        · rw [ite_eq_left hy]; exact hfib y hy
    _ = (m : ℝ) ^ (-16 : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_degreeLT_F2_eq m]
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2m]

set_option maxHeartbeats 800000 in
theorem term2_bound {L m : ℕ} (hL : 1 ≤ L)
    {h : Fin L → F2Poly} (hinj : Function.Injective h)
    {b0 b1 : F2Poly} (hb0 : b0.natDegree ≤ m) (hb1 : b1.natDegree ≤ m)
    (hm_big : 4000 * L * (J0_param L m) ^ 2 ≤ m)
    (hshift_le : shiftMaxDegK h ≤ J0_param L m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    let J0 := J0_param L m
    let N : ℝ := Fintype.card (Polynomial.degreeLT F2 m)
    |(1 / N ^ 2) * ∑ y : Polynomial.degreeLT F2 m,
      if BadDir1 m L J0 h b1 y then
        ∑ x : Polynomial.degreeLT F2 m, if ¬ BadDir2 m L J0 h b0 x then sqPhi h b0 b1 x y else 0
      else 0| ≤ (2 : ℝ) * (m : ℝ) ^ (-8 : ℤ) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  intro J0 N
  have hN : N = (2 : ℝ) ^ m := card_degreeLT_F2_eq m
  have hJ0_pos : 1 ≤ J0 := J0_param_pos L m
  have hm1 : 1 ≤ m := m_ge_one_of_big hL hJ0_pos hm_big
  have hJ0_le_m : J0 ≤ m := J0_le_m_of_big hL hJ0_pos hm_big
  set T2 : ℝ := (1 / N ^ 2) * ∑ y : Polynomial.degreeLT F2 m,
    if BadDir1 m L J0 h b1 y then
      ∑ x : Polynomial.degreeLT F2 m, if ¬ BadDir2 m L J0 h b0 x then sqPhi h b0 b1 x y else 0
    else 0
  have hcs := term2_cs_bound (sqPhi h b0 b1) (BadDir1 m L J0 h b1) (BadDir2 m L J0 h b0)
  have hd1_le : (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card : ℝ) / N ≤ 1 := by
    rw [div_le_one (by rw [hN]; positivity)]
    dsimp only [N]
    have hle : ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card ≤
        Fintype.card (Polynomial.degreeLT F2 m) := Finset.card_filter_le _ _
    exact_mod_cast hle
  let Coll2 : Polynomial.degreeLT F2 m → Polynomial.degreeLT F2 m → Prop := fun x x' =>
    ∃ i1 i2 : Fin L, ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
      P ∣ (b0 + split0K (h i1) + x.1) ∧ P ∣ (b0 + split0K (h i2) + x'.1)
  have hgood_pair : ∀ x x' : Polynomial.degreeLT F2 m,
      ¬ BadDir2 m L J0 h b0 x → ¬ BadDir2 m L J0 h b0 x' → ¬ Coll2 x x' →
      |(1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y| ≤
        (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by
    intro x x' hx hx' hnc
    unfold BadDir2 at hx hx'; push Not at hx hx'
    let idxI : Fin (2 * L) → Fin L := fun k => ⟨k.1 % L, Nat.mod_lt _ (by omega)⟩
    let M : Fin (2 * L) → F2Poly := fun k =>
      b0 + split0K (h (idxI k)) + (if k.1 < L then x.1 else x'.1)
    let w : Fin (2 * L) → F2Poly := fun k => b1 + split1K (h (idxI k))
    have hnotBad : ∀ k : Fin (2 * L), ¬ TinyBadPoly m L J0 (M k) ∧ ¬ HasLargePrime m (4 * J0) (M k) := fun k => by
      dsimp only [M]
      by_cases hlt : k.1 < L
      · rw [ite_eq_left hlt]; exact hx (idxI k)
      · rw [ite_eq_right hlt]; exact hx' (idxI k)
    have hM_hi : ∀ k : Fin (2 * L), (M k).natDegree ≤ m := fun k => by
      dsimp only [M]
      refine deg_add_le_m (deg_add_le_m hb0 ((split0_deg_le h (idxI k)).trans (hshift_le.trans hJ0_le_m))) ?_
      split_ifs <;> exact deg_mem_degreeLT_le _
    have hg : GoodFibreTuple (2 * L) m J0 M w :=
      { hK1 := by omega
        hJ0 := J0_param_ge hL (by omega)
        hm := four00_K_J0_le_m_of_big hL (by omega) hJ0_pos hm_big
        hM_mon := fun k => monic_of_ne_zero_F2 (fun h0 => (hnotBad k).1 (Or.inl h0))
        hM_lo := fun k => by
          have hnt := (hnotBad k).1; unfold TinyBadPoly at hnt; push Not at hnt; exact hnt.2.1
        hM_hi := hM_hi
        hw_deg := fun k => deg_add_le_m hb1 ((split1_deg_le h (idxI k)).trans (hshift_le.trans hJ0_le_m))
        hsqf := fun k => by
          have hnt := (hnotBad k).1; unfold TinyBadPoly at hnt; push Not at hnt; exact hnt.2.2.1
        hsmooth := fun k => by
          have hnt := (hnotBad k).1; unfold TinyBadPoly at hnt; push Not at hnt
          exact hnt.2.2.2.trans (Nat.div_le_div_left (by omega) (by omega))
        hmaxP := fun k => no_large_prime_of_not_hasLargePrime
          (monic_of_ne_zero_F2 (fun h0 => (hnotBad k).1 (Or.inl h0))) (hM_hi k) (hnotBad k).2
        hnoncoll := fun k1 k2 hne P hPirr hPgt => by
          by_cases h1 : k1.1 < L <;> by_cases h2 : k2.1 < L
          · refine same_slot_noncoll hne ?_ hPirr hPgt
            have hsum : M k1 + M k2 = split0K (h (idxI k1)) + split0K (h (idxI k2)) := by
              dsimp only [M]; rw [ite_eq_left h1, ite_eq_left h2]
              have h2b := add_self_polyK (K := F2) b0; have h2x := add_self_polyK (K := F2) x.1
              calc (b0 + split0K (h (idxI k1)) + x.1) + (b0 + split0K (h (idxI k2)) + x.1)
                  = (b0 + b0) + (x.1 + x.1) + (split0K (h (idxI k1)) + split0K (h (idxI k2))) := by ring
                _ = split0K (h (idxI k1)) + split0K (h (idxI k2)) := by rw [h2b, h2x, zero_add, zero_add]
            rw [hsum]
            exact deg_add_le_m ((split0_deg_le h _).trans hshift_le) ((split0_deg_le h _).trans hshift_le)
          · rintro ⟨hd1, hd2⟩; apply hnc
            dsimp only [M] at hd1 hd2; rw [ite_eq_left h1] at hd1; rw [ite_eq_right h2] at hd2
            exact ⟨idxI k1, idxI k2, P, hPirr, hPgt, hd1, hd2⟩
          · rintro ⟨hd1, hd2⟩; apply hnc
            dsimp only [M] at hd1 hd2; rw [ite_eq_right h1] at hd1; rw [ite_eq_left h2] at hd2
            exact ⟨idxI k2, idxI k1, P, hPirr, hPgt, hd2, hd1⟩
          · refine same_slot_noncoll hne ?_ hPirr hPgt
            have hsum : M k1 + M k2 = split0K (h (idxI k1)) + split0K (h (idxI k2)) := by
              dsimp only [M]; rw [ite_eq_right h1, ite_eq_right h2]
              have h2b := add_self_polyK (K := F2) b0; have h2x := add_self_polyK (K := F2) x'.1
              calc (b0 + split0K (h (idxI k1)) + x'.1) + (b0 + split0K (h (idxI k2)) + x'.1)
                  = (b0 + b0) + (x'.1 + x'.1) + (split0K (h (idxI k1)) + split0K (h (idxI k2))) := by ring
                _ = split0K (h (idxI k1)) + split0K (h (idxI k2)) := by rw [h2b, h2x, zero_add, zero_add]
            rw [hsum]
            exact deg_add_le_m ((split0_deg_le h _).trans hshift_le) ((split0_deg_le h _).trans hshift_le)
        hshift := fun k1 k2 hne heq => by
          by_cases h1 : k1.1 < L <;> by_cases h2 : k2.1 < L
          · have hidx_ne : idxI k1 ≠ idxI k2 := by
              intro hi; apply hne; apply Fin.ext
              have := congrArg Fin.val hi; dsimp only [idxI] at this
              rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; exact this
            have hs0 : split0K (h (idxI k1)) = split0K (h (idxI k2)) := by
              dsimp only [M] at heq; rw [ite_eq_left h1, ite_eq_left h2] at heq
              exact add_left_cancel (add_right_cancel heq)
            have hne1 : split1K (h (idxI k1)) ≠ split1K (h (idxI k2)) := by
              intro hs1; apply hidx_ne; apply hinj
              rw [frobenius_split_exists_K (h (idxI k1)), frobenius_split_exists_K (h (idxI k2)), hs0, hs1]
            have hwsum : w k1 + w k2 = split1K (h (idxI k1)) + split1K (h (idxI k2)) := by
              dsimp only [w]; have h2b := add_self_polyK (K := F2) b1
              calc (b1 + split1K (h (idxI k1))) + (b1 + split1K (h (idxI k2)))
                  = (b1 + b1) + (split1K (h (idxI k1)) + split1K (h (idxI k2))) := by ring
                _ = split1K (h (idxI k1)) + split1K (h (idxI k2)) := by rw [h2b, zero_add]
            exact ⟨fun hw => hne1 (add_left_cancel hw), by rw [hwsum]; exact deg_add_le_m ((split1_deg_le h _).trans hshift_le) ((split1_deg_le h _).trans hshift_le)⟩
          · exfalso
            obtain ⟨P, hPirr, hPgt, hPM⟩ := exists_gt_J0_prime_of_not_tinyBad hL hJ0_pos hm_big (hnotBad k1).1
            apply hnc
            have hPM2 : P ∣ M k2 := heq ▸ hPM
            dsimp only [M] at hPM hPM2; rw [ite_eq_left h1] at hPM; rw [ite_eq_right h2] at hPM2
            exact ⟨idxI k1, idxI k2, P, hPirr, hPgt, hPM, hPM2⟩
          · exfalso
            obtain ⟨P, hPirr, hPgt, hPM⟩ := exists_gt_J0_prime_of_not_tinyBad hL hJ0_pos hm_big (hnotBad k1).1
            apply hnc
            have hPM2 : P ∣ M k2 := heq ▸ hPM
            dsimp only [M] at hPM hPM2; rw [ite_eq_right h1] at hPM; rw [ite_eq_left h2] at hPM2
            exact ⟨idxI k2, idxI k1, P, hPirr, hPgt, hPM2, hPM⟩
          · have hidx_ne : idxI k1 ≠ idxI k2 := by
              intro hi; apply hne; apply Fin.ext
              have hval := congrArg Fin.val hi; dsimp only [idxI] at hval
              have hk1 : k1.1 = L + (k1.1 - L) := by omega
              have hk2 : k2.1 = L + (k2.1 - L) := by omega
              have hm1' : k1.1 % L = k1.1 - L := by
                conv_lhs => rw [hk1]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              have hm2' : k2.1 % L = k2.1 - L := by
                conv_lhs => rw [hk2]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              omega
            have hs0 : split0K (h (idxI k1)) = split0K (h (idxI k2)) := by
              dsimp only [M] at heq; rw [ite_eq_right h1, ite_eq_right h2] at heq
              exact add_left_cancel (add_right_cancel heq)
            have hne1 : split1K (h (idxI k1)) ≠ split1K (h (idxI k2)) := by
              intro hs1; apply hidx_ne; apply hinj
              rw [frobenius_split_exists_K (h (idxI k1)), frobenius_split_exists_K (h (idxI k2)), hs0, hs1]
            have hwsum : w k1 + w k2 = split1K (h (idxI k1)) + split1K (h (idxI k2)) := by
              dsimp only [w]; have h2b := add_self_polyK (K := F2) b1
              calc (b1 + split1K (h (idxI k1))) + (b1 + split1K (h (idxI k2)))
                  = (b1 + b1) + (split1K (h (idxI k1)) + split1K (h (idxI k2))) := by ring
                _ = split1K (h (idxI k1)) + split1K (h (idxI k2)) := by rw [h2b, zero_add]
            exact ⟨fun hw => hne1 (add_left_cancel hw), by rw [hwsum]; exact deg_add_le_m ((split1_deg_le h _).trans hshift_le) ((split1_deg_le h _).trans hshift_le)⟩ }
    have htd := tdual_fibre_avg_bound hg
    have hinv := good_fibre_to_inv_m16 hL (by omega) (by omega) hm1 (by positivity) htd
    have hsum_eq : (∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y) =
        ((∑ u : Polynomial.degreeLT F2 m, ∏ k : Fin (2 * L), muK ((M k) ^ 2 + Polynomial.X * (u.1 + w k) ^ 2) : ℤ) : ℝ) := by
      unfold sqPhi; rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Int.cast_mul]; refine congrArg Int.cast ?_
      let e : Fin 2 × Fin L ≃ Fin (2 * L) :=
        { toFun := fun p => ⟨p.1.1 * L + p.2.1, lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _)
            (by rw [show p.1.1 * L + L = (p.1.1 + 1) * L by ring]; exact Nat.mul_le_mul_right L (by have := p.1.2; omega))⟩
          invFun := fun k => (⟨k.1 / L, Nat.div_lt_of_lt_mul (Nat.mul_comm 2 L ▸ k.2)⟩, ⟨k.1 % L, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun p => by
            apply Prod.ext <;> apply Fin.ext
            · change (p.1.1 * L + p.2.1) / L = p.1.1
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.2, add_zero]
            · change (p.1.1 * L + p.2.1) % L = p.2.1
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
          right_inv := fun k => Fin.ext (by
            change (k.1 / L) * L + k.1 % L = k.1
            rw [mul_comm]; exact Nat.div_add_mod k.1 L) }
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fin.prod_univ_two]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun i _ => ?_)) (Finset.prod_congr rfl (fun i _ => ?_))
      · have hlt : (e (0, i)).1 < L := by change 0 * L + i.1 < L; simp [i.2]
        have hidx : idxI (e (0, i)) = i := Fin.ext (by change (0 * L + i.1) % L = i.1; simp [Nat.mod_eq_of_lt i.2])
        dsimp only [M, w]; rw [ite_eq_left hlt, hidx, frob_add_shift_tdual_eq]
      · have hge : ¬ (e (1, i)).1 < L := by change ¬ (1 * L + i.1 < L); omega
        have hidx : idxI (e (1, i)) = i := Fin.ext (by change (1 * L + i.1) % L = i.1; rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt i.2])
        dsimp only [M, w]; rw [ite_eq_right hge, hidx, frob_add_shift_tdual_eq]
    rw [hN, hsum_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m), one_div_mul_eq_div]
    rw [pow_succ, ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hinv
    linarith
  -- Bound the inner double sum over (x, x')
  have hdouble_le : (1 / N ^ 2) * ∑ x : Polynomial.degreeLT F2 m, ∑ x' : Polynomial.degreeLT F2 m,
      (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
        (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y
      else 0) ≤ (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    have hper_x : ∀ x : Polynomial.degreeLT F2 m,
        (1 / N) * ∑ x' : Polynomial.degreeLT F2 m,
          (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
            (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y
          else 0) ≤ (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
      intro x
      by_cases hx : BadDir2 m L J0 h b0 x
      · have h0 : ∀ x', (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
            (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y else 0) = 0 :=
          fun x' => ite_eq_right (fun h => h.1 hx)
        simp_rw [h0]; simp; positivity
      · have hsplit : ∀ x' : Polynomial.degreeLT F2 m,
            (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
              (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y else 0) ≤
            (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (if Coll2 x x' then (1 : ℝ) else 0) := fun x' => by
          by_cases hx' : BadDir2 m L J0 h b0 x'
          · rw [ite_eq_right (fun h => h.2 hx')]; positivity
          · rw [ite_eq_left ⟨hx, hx'⟩]
            by_cases hc : Coll2 x x'
            · rw [ite_eq_left hc]
              have htriv : (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y ≤ 1 := by
                have h1 : ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y ≤
                    ∑ _y : Polynomial.degreeLT F2 m, (1 : ℝ) := Finset.sum_le_sum (fun y _ => by
                  have ha := abs_sqPhi_le_one h b0 b1 x y
                  have hb := abs_sqPhi_le_one h b0 b1 x' y
                  exact (le_abs_self _).trans (abs_mul_le_one_of ha hb))
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
                have hNpos : 0 < N := by rw [hN]; positivity
                rw [one_div_mul_eq_div, div_le_one hNpos]; exact h1
              have hnn : (0 : ℝ) ≤ (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by positivity
              linarith
            · rw [ite_eq_right hc, add_zero]
              exact (le_abs_self _).trans (hgood_pair x x' hx hx' hc)
        have hcoll_card : (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' => Coll2 x x')).card : ℝ) / N ≤
            (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
          unfold BadDir2 at hx; push Not at hx
          set T := (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' => Coll2 x x')
          have hcov : T ⊆ (Finset.univ : Finset (Fin L × Fin L)).biUnion (fun p =>
              (Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' =>
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
                  P ∣ (b0 + split0K (h p.1) + x.1) ∧ P ∣ (b0 + split0K (h p.2) + x'.1))) := by
            intro x' hx'
            obtain ⟨i1, i2, P, hPi, hPg, hd1, hd2⟩ := (Finset.mem_filter.mp hx').2
            exact Finset.mem_biUnion.mpr ⟨(i1, i2), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hPi, hPg, hd1, hd2⟩⟩
          have h1 : (T.card : ℝ) / N ≤ ∑ p : Fin L × Fin L,
              (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' =>
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
                  P ∣ (b0 + split0K (h p.1) + x.1) ∧ P ∣ (b0 + split0K (h p.2) + x'.1))).card : ℝ) / N := by
            rw [← Finset.sum_div]
            refine div_le_div_of_nonneg_right ?_ (by rw [hN]; positivity)
            exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          refine h1.trans ?_
          have hterm : ∀ p : Fin L × Fin L,
              (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' =>
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
                  P ∣ (b0 + split0K (h p.1) + x.1) ∧ P ∣ (b0 + split0K (h p.2) + x'.1))).card : ℝ) / N ≤
                (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := fun p => by
            rw [hN]
            exact collision_density_le (b0 + split0K (h p.1) + x.1) (b0 + split0K (h p.2))
              (fun h0 => (hx p.1).1 (Or.inl h0))
              (deg_add_le_m (deg_add_le_m hb0 ((split0_deg_le h p.1).trans (hshift_le.trans hJ0_le_m)))
                (deg_mem_degreeLT_le x))
          calc _ ≤ ∑ _p : Fin L × Fin L, (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := Finset.sum_le_sum (fun p _ => hterm p)
            _ = (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Polynomial.degreeLT F2 m))) (fun x' _ => hsplit x')
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole] at hsum_le
        have hNpos : 0 < N := by rw [hN]; positivity
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / N)
        have hrew : (1 / N) * ((Fintype.card (Polynomial.degreeLT F2 m) : ℝ) * ((2 : ℝ) * (m : ℝ) ^ (-16 : ℤ)) +
            (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' => Coll2 x x')).card : ℝ)) =
            (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) +
            (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x' => Coll2 x x')).card : ℝ) / N := by
          have hcardN : (Fintype.card (Polynomial.degreeLT F2 m) : ℝ) = N := rfl
          rw [hcardN, mul_add, ← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul, one_div_mul_eq_div]
        rw [hrew] at hmul; linarith
    have hNpos : 0 < N := by rw [hN]; positivity
    have hrew2 : (1 / N ^ 2) * ∑ x : Polynomial.degreeLT F2 m, ∑ x' : Polynomial.degreeLT F2 m,
        (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
          (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y else 0) =
        (1 / N) * ∑ x : Polynomial.degreeLT F2 m,
          ((1 / N) * ∑ x' : Polynomial.degreeLT F2 m,
            (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
              (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y else 0)) := by
      rw [← Finset.mul_sum]; ring
    rw [hrew2]
    calc _ ≤ (1 / N) * ∑ _x : Polynomial.degreeLT F2 m, ((2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hper_x x)) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show (Fintype.card (Polynomial.degreeLT F2 m) : ℝ) = N from rfl,
            ← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul]
  have hL2_le : (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) ≤ (m : ℝ) ^ (-16 : ℤ) := by
    have h6 := six_L2_m_two_neg_J0_le hL hm1
    have hnn : (0 : ℝ) ≤ (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by positivity
    linarith
  have hT2_sq : T2 ^ 2 ≤ ((2 : ℝ) * (m : ℝ) ^ (-8 : ℤ)) ^ 2 := by
    dsimp only at hcs
    have hsq2 : ((2 : ℝ) * (m : ℝ) ^ (-8 : ℤ)) ^ 2 = (4 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by
      rw [mul_pow, ← zpow_natCast ((m : ℝ) ^ _) 2, ← zpow_mul]; norm_num
    rw [hsq2]
    by_cases h0 : (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card : ℝ) / N = 0
    · rw [h0, zero_mul] at hcs; exact hcs.trans (by positivity)
    · have hdpos : 0 < (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card : ℝ) / N :=
        lt_of_le_of_ne (by rw [hN]; positivity) (Ne.symm h0)
      have hsum_nn := nonneg_of_mul_nonneg_right ((sq_nonneg T2).trans hcs) hdpos
      have hsq1 : T2 ^ 2 ≤ (3 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by
        calc T2 ^ 2
            ≤ (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card : ℝ) / N *
                ((1 / N ^ 2) * ∑ x : Polynomial.degreeLT F2 m, ∑ x' : Polynomial.degreeLT F2 m,
                  (if ¬ BadDir2 m L J0 h b0 x ∧ ¬ BadDir2 m L J0 h b0 x' then
                    (1 / N) * ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y * sqPhi h b0 b1 x' y else 0)) := hcs
          _ ≤ 1 * ((2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) :=
                mul_le_mul hd1_le hdouble_le hsum_nn (by norm_num)
          _ ≤ (3 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by linarith
      linarith [show (0 : ℝ) ≤ (m : ℝ) ^ (-16 : ℤ) by positivity]
  have habs2 : |T2| ^ 2 ≤ ((2 : ℝ) * (m : ℝ) ^ (-8 : ℤ)) ^ 2 := by rwa [sq_abs]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) habs2

private noncomputable def gowersSlot {m : ℕ} (s z z' : Polynomial.degreeLT F2 m) : Fin 4 → Polynomial.degreeLT F2 m
  | ⟨0, _⟩ => z
  | ⟨1, _⟩ => z + s
  | ⟨2, _⟩ => z'
  | ⟨3, _⟩ => z' + s

private theorem degLT_add_self {m : ℕ} (a : Polynomial.degreeLT F2 m) : a + a = 0 :=
  Subtype.ext (add_self_polyK (K := F2) a.1)

private theorem exists_slot_pair_equiv {m : ℕ} {q1 q2 : Fin 4} (hlt : q1 < q2) :
    ∃ e : (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m) ≃
      (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m),
      ∀ p, gowersSlot (e p).1 (e p).2.1 (e p).2.2 q1 = p.1 ∧
           gowersSlot (e p).1 (e p).2.1 (e p).2.2 q2 = p.2.1 := by
  have hcancel : ∀ a b : Polynomial.degreeLT F2 m, a + (a + b) = b := fun a b => by
    rw [← add_assoc, degLT_add_self, zero_add]
  have hcancelR : ∀ a b : Polynomial.degreeLT F2 m, (a + b) + b = a := fun a b => by
    rw [add_assoc, degLT_add_self, add_zero]
  fin_cases q1 <;> fin_cases q2
  all_goals try exact absurd hlt (by decide)
  · -- (0, 1): z = u, z + s = v => s = u + v, z = u, z' = w
    refine ⟨{ toFun := fun p => (p.1 + p.2.1, p.1, p.2.2)
              invFun := fun q => (q.2.1, q.2.1 + q.1, q.2.2)
              left_inv := fun p => by apply Prod.ext <;> [rfl; exact Prod.ext (hcancel p.1 p.2.1) rfl]
              right_inv := fun q => by apply Prod.ext <;> [exact hcancel q.2.1 q.1; exact Prod.ext rfl rfl] },
      fun p => ⟨rfl, hcancel p.1 p.2.1⟩⟩
  · -- (0, 2): z = u, z' = v => s = w, z = u, z' = v
    refine ⟨{ toFun := fun p => (p.2.2, p.1, p.2.1)
              invFun := fun q => (q.2.1, q.2.2, q.1)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl },
      fun _ => ⟨rfl, rfl⟩⟩
  · -- (0, 3): z = u, z' + s = v => s = w, z = u, z' = v + w
    refine ⟨{ toFun := fun p => (p.2.2, p.1, p.2.1 + p.2.2)
              invFun := fun q => (q.2.1, q.2.2 + q.1, q.1)
              left_inv := fun p => by apply Prod.ext <;> [rfl; exact Prod.ext (hcancelR p.2.1 p.2.2) rfl]
              right_inv := fun q => by apply Prod.ext <;> [rfl; exact Prod.ext rfl (hcancelR q.2.2 q.1)] },
      fun p => ⟨rfl, hcancelR p.2.1 p.2.2⟩⟩
  · -- (1, 2): z + s = u, z' = v => s = w, z = u + w, z' = v
    refine ⟨{ toFun := fun p => (p.2.2, p.1 + p.2.2, p.2.1)
              invFun := fun q => (q.2.1 + q.1, q.2.2, q.1)
              left_inv := fun p => by apply Prod.ext <;> [exact hcancelR p.1 p.2.2; exact Prod.ext rfl rfl]
              right_inv := fun q => by apply Prod.ext <;> [rfl; exact Prod.ext (hcancelR q.2.1 q.1) rfl] },
      fun p => ⟨hcancelR p.1 p.2.2, rfl⟩⟩
  · -- (1, 3): z + s = u, z' + s = v => s = w, z = u + w, z' = v + w
    refine ⟨{ toFun := fun p => (p.2.2, p.1 + p.2.2, p.2.1 + p.2.2)
              invFun := fun q => (q.2.1 + q.1, q.2.2 + q.1, q.1)
              left_inv := fun p => by apply Prod.ext <;> [exact hcancelR p.1 p.2.2; exact Prod.ext (hcancelR p.2.1 p.2.2) rfl]
              right_inv := fun q => by apply Prod.ext <;> [rfl; exact Prod.ext (hcancelR q.2.1 q.1) (hcancelR q.2.2 q.1)] },
      fun p => ⟨hcancelR p.1 p.2.2, hcancelR p.2.1 p.2.2⟩⟩
  · -- (2, 3): z' = u, z' + s = v => s = u + v, z = w, z' = u
    refine ⟨{ toFun := fun p => (p.1 + p.2.1, p.2.2, p.1)
              invFun := fun q => (q.2.2, q.2.2 + q.1, q.2.1)
              left_inv := fun p => by apply Prod.ext <;> [rfl; exact Prod.ext (hcancel p.1 p.2.1) rfl]
              right_inv := fun q => by apply Prod.ext <;> [exact hcancel q.2.2 q.1; exact Prod.ext rfl rfl] },
      fun p => ⟨rfl, hcancel p.1 p.2.1⟩⟩

set_option maxHeartbeats 1200000 in
theorem term3_bound {L m : ℕ} (hL : 1 ≤ L)
    {h : Fin L → F2Poly} (hinj : Function.Injective h)
    {b0 b1 : F2Poly} (hb0 : b0.natDegree ≤ m) (hb1 : b1.natDegree ≤ m)
    (hm_big : 4000 * L * (J0_param L m) ^ 2 ≤ m)
    (hshift_le : shiftMaxDegK h ≤ J0_param L m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    let J0 := J0_param L m
    let N : ℝ := Fintype.card (Polynomial.degreeLT F2 m)
    |(1 / N ^ 2) * ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
      if BadDir2 m L J0 h b0 x ∧ BadDir1 m L J0 h b1 y ∧ ¬ BadDir3 m L J0 h b0 b1 (x + y)
      then sqPhi h b0 b1 x y else 0| ≤ (2 : ℝ) * (m : ℝ) ^ (-4 : ℤ) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  intro J0 N
  have hN : N = (2 : ℝ) ^ m := card_degreeLT_F2_eq m
  have hNpos : 0 < N := by rw [hN]; positivity
  have hJ0_pos : 1 ≤ J0 := J0_param_pos L m
  have hm1 : 1 ≤ m := m_ge_one_of_big hL hJ0_pos hm_big
  have hJ0_le_m : J0 ≤ m := J0_le_m_of_big hL hJ0_pos hm_big
  set T3 : ℝ := (1 / N ^ 2) * ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
    if BadDir2 m L J0 h b0 x ∧ BadDir1 m L J0 h b1 y ∧ ¬ BadDir3 m L J0 h b0 b1 (x + y)
    then sqPhi h b0 b1 x y else 0
  have hcs := term3_gowers_cs_bound (fun g : Polynomial.degreeLT F2 m => degLT_add_self g)
    (sqPhi h b0 b1) (BadDir1 m L J0 h b1) (BadDir2 m L J0 h b0) (BadDir3 m L J0 h b0 b1)
  have hd1_le : (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]; dsimp only [N]; rw [← Finset.card_univ]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Polynomial.degreeLT F2 m)) (BadDir1 m L J0 h b1))
  have hd2_le : (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir2 m L J0 h b0)).card : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]; dsimp only [N]; rw [← Finset.card_univ]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Polynomial.degreeLT F2 m)) (BadDir2 m L J0 h b0))
  let F3 : Fin L → Polynomial.degreeLT F2 m → F2Poly := fun i u =>
    sigmaEquiv (b0 + b1 + split0K (h i) + split1K (h i) + u.1)
  have hF3_deg : ∀ i u, (F3 i u).natDegree ≤ m := fun i u => by
    dsimp only [F3]; rw [sigmaEquiv_natDegree]
    exact deg_add_le_m (deg_add_le_m (deg_add_le_m (deg_add_le_m hb0 hb1)
      ((split0_deg_le h i).trans (hshift_le.trans hJ0_le_m)))
      ((split1_deg_le h i).trans (hshift_le.trans hJ0_le_m))) (deg_mem_degreeLT_le u)
  let Coll3 : Polynomial.degreeLT F2 m → Polynomial.degreeLT F2 m → Polynomial.degreeLT F2 m → Prop := fun s z z' =>
    ∃ q1 q2 : Fin 4, q1 < q2 ∧ ∃ i1 i2 : Fin L, ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
      P ∣ F3 i1 (gowersSlot s z z' q1) ∧ P ∣ F3 i2 (gowersSlot s z z' q2)
  have hgood_triple : ∀ s z z' : Polynomial.degreeLT F2 m,
      (∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot s z z' q)) → ¬ Coll3 s z z' →
      |(1 / N) * ∑ y : Polynomial.degreeLT F2 m,
        sqPhi h b0 b1 (z + y) y * sqPhi h b0 b1 (z + y) (y + s) *
        sqPhi h b0 b1 (z' + y) y * sqPhi h b0 b1 (z' + y) (y + s)| ≤
        (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by
    intro s z z' hgood4 hnc
    let idxQ : Fin (4 * L) → Fin 4 := fun k => ⟨k.1 / L, Nat.div_lt_of_lt_mul (Nat.mul_comm 4 L ▸ k.2)⟩
    let idxI : Fin (4 * L) → Fin L := fun k => ⟨k.1 % L, Nat.mod_lt _ (by omega)⟩
    let M : Fin (4 * L) → F2Poly := fun k => F3 (idxI k) (gowersSlot s z z' (idxQ k))
    let w : Fin (4 * L) → F2Poly := fun k =>
      sigmaEquiv (b1 + split1K (h (idxI k)) + (if (idxQ k).1 % 2 = 1 then s.1 else 0))
    have hnotBad : ∀ k : Fin (4 * L), ¬ TinyBadPoly m L J0 (M k) ∧ ¬ HasLargePrime m (4 * J0) (M k) := fun k => by
      have hq := hgood4 (idxQ k)
      unfold BadDir3 at hq; push Not at hq
      exact hq (idxI k)
    have hM_hi : ∀ k : Fin (4 * L), (M k).natDegree ≤ m := fun k => hF3_deg _ _
    have hw_deg : ∀ k : Fin (4 * L), (w k).natDegree ≤ m := fun k => by
      dsimp only [w]; rw [sigmaEquiv_natDegree]
      refine deg_add_le_m (deg_add_le_m hb1 ((split1_deg_le h (idxI k)).trans (hshift_le.trans hJ0_le_m))) ?_
      split_ifs
      · exact deg_mem_degreeLT_le s
      · simp
    have hg : GoodFibreTuple (4 * L) m J0 M w :=
      { hK1 := by omega
        hJ0 := J0_param_ge hL (by omega)
        hm := four00_K_J0_le_m_of_big hL (by omega) hJ0_pos hm_big
        hM_mon := fun k => monic_of_ne_zero_F2 (fun h0 => (hnotBad k).1 (Or.inl h0))
        hM_lo := fun k => by
          have hnt := (hnotBad k).1; unfold TinyBadPoly at hnt; push Not at hnt; exact hnt.2.1
        hM_hi := hM_hi
        hw_deg := hw_deg
        hsqf := fun k => by
          have hnt := (hnotBad k).1; unfold TinyBadPoly at hnt; push Not at hnt; exact hnt.2.2.1
        hsmooth := fun k => by
          have hnt := (hnotBad k).1; unfold TinyBadPoly at hnt; push Not at hnt
          exact hnt.2.2.2.trans (Nat.div_le_div_left (by omega) (by omega))
        hmaxP := fun k => no_large_prime_of_not_hasLargePrime
          (monic_of_ne_zero_F2 (fun h0 => (hnotBad k).1 (Or.inl h0))) (hM_hi k) (hnotBad k).2
        hnoncoll := fun k1 k2 hne P hPirr hPgt => by
          by_cases hq : idxQ k1 = idxQ k2
          · refine same_slot_noncoll hne ?_ hPirr hPgt
            have hsum : M k1 + M k2 = sigmaEquiv (split0K (h (idxI k1)) + split1K (h (idxI k1)) +
                (split0K (h (idxI k2)) + split1K (h (idxI k2)))) := by
              dsimp only [M, F3]; rw [hq, ← map_add]
              congr 1
              have h2b0 := add_self_polyK (K := F2) b0
              have h2b1 := add_self_polyK (K := F2) b1
              have h2u := add_self_polyK (K := F2) (gowersSlot s z z' (idxQ k2)).1
              calc (b0 + b1 + split0K (h (idxI k1)) + split1K (h (idxI k1)) + (gowersSlot s z z' (idxQ k2)).1) +
                    (b0 + b1 + split0K (h (idxI k2)) + split1K (h (idxI k2)) + (gowersSlot s z z' (idxQ k2)).1)
                  = (b0 + b0) + (b1 + b1) + ((gowersSlot s z z' (idxQ k2)).1 + (gowersSlot s z z' (idxQ k2)).1) +
                      (split0K (h (idxI k1)) + split1K (h (idxI k1)) + (split0K (h (idxI k2)) + split1K (h (idxI k2)))) := by ring
                _ = _ := by rw [h2b0, h2b1, h2u, zero_add, zero_add, zero_add]
            rw [hsum, sigmaEquiv_natDegree]
            exact deg_add_le_m
              (deg_add_le_m ((split0_deg_le h _).trans hshift_le) ((split1_deg_le h _).trans hshift_le))
              (deg_add_le_m ((split0_deg_le h _).trans hshift_le) ((split1_deg_le h _).trans hshift_le))
          · rintro ⟨hd1, hd2⟩; apply hnc
            rcases lt_or_gt_of_ne hq with hlt | hgt
            · exact ⟨idxQ k1, idxQ k2, hlt, idxI k1, idxI k2, P, hPirr, hPgt, hd1, hd2⟩
            · exact ⟨idxQ k2, idxQ k1, hgt, idxI k2, idxI k1, P, hPirr, hPgt, hd2, hd1⟩
        hshift := fun k1 k2 hne heq => by
          by_cases hq : idxQ k1 = idxQ k2
          · have hidx_ne : idxI k1 ≠ idxI k2 := by
              intro hi; apply hne; apply Fin.ext
              have hq' := congrArg Fin.val hq; have hi' := congrArg Fin.val hi
              dsimp only [idxQ, idxI] at hq' hi'
              have h1 := Nat.div_add_mod k1.1 L; have h2 := Nat.div_add_mod k2.1 L
              rw [← h1, ← h2, hq', hi']
            have hinner : b0 + b1 + split0K (h (idxI k1)) + split1K (h (idxI k1)) + (gowersSlot s z z' (idxQ k2)).1 =
                b0 + b1 + split0K (h (idxI k2)) + split1K (h (idxI k2)) + (gowersSlot s z z' (idxQ k2)).1 :=
              sigmaEquiv.injective (by dsimp only [M, F3] at heq; rwa [hq] at heq)
            have hsum_eq : split0K (h (idxI k1)) + split1K (h (idxI k1)) =
                split0K (h (idxI k2)) + split1K (h (idxI k2)) := by
              have h1 := add_right_cancel hinner
              have h2 : (b0 + b1) + (split0K (h (idxI k1)) + split1K (h (idxI k1))) =
                  (b0 + b1) + (split0K (h (idxI k2)) + split1K (h (idxI k2))) := by
                linear_combination h1
              exact add_left_cancel h2
            have hne1 : split1K (h (idxI k1)) ≠ split1K (h (idxI k2)) := by
              intro hs1
              have hs0 : split0K (h (idxI k1)) = split0K (h (idxI k2)) := add_right_cancel (hs1 ▸ hsum_eq)
              apply hidx_ne; apply hinj
              rw [frobenius_split_exists_K (h (idxI k1)), frobenius_split_exists_K (h (idxI k2)), hs0, hs1]
            have hwsum : w k1 + w k2 = sigmaEquiv (split1K (h (idxI k1)) + split1K (h (idxI k2))) := by
              dsimp only [w]; rw [hq, ← map_add]; congr 1
              have h2b1 := add_self_polyK (K := F2) b1
              have h2s := add_self_polyK (K := F2) (if (idxQ k2).1 % 2 = 1 then s.1 else 0)
              calc (b1 + split1K (h (idxI k1)) + (if (idxQ k2).1 % 2 = 1 then s.1 else 0)) +
                    (b1 + split1K (h (idxI k2)) + (if (idxQ k2).1 % 2 = 1 then s.1 else 0))
                  = (b1 + b1) + ((if (idxQ k2).1 % 2 = 1 then s.1 else 0) + (if (idxQ k2).1 % 2 = 1 then s.1 else 0)) +
                      (split1K (h (idxI k1)) + split1K (h (idxI k2))) := by ring
                _ = _ := by rw [h2b1, h2s, zero_add, zero_add]
            refine ⟨fun hw => ?_, ?_⟩
            · have h0 : w k1 + w k2 = 0 := by rw [hw, add_self_polyK]
              rw [hwsum] at h0
              have hs0 : split1K (h (idxI k1)) + split1K (h (idxI k2)) = 0 :=
                sigmaEquiv.injective (h0.trans (map_zero _).symm)
              exact hne1 ((add_eq_zero_iff_eq_polyK).mp hs0)
            · rw [hwsum, sigmaEquiv_natDegree]
              exact deg_add_le_m ((split1_deg_le h _).trans hshift_le) ((split1_deg_le h _).trans hshift_le)
          · exfalso
            obtain ⟨P, hPirr, hPgt, hPM⟩ := exists_gt_J0_prime_of_not_tinyBad hL hJ0_pos hm_big (hnotBad k1).1
            have hPM2 : P ∣ M k2 := heq ▸ hPM
            apply hnc
            rcases lt_or_gt_of_ne hq with hlt | hgt
            · exact ⟨idxQ k1, idxQ k2, hlt, idxI k1, idxI k2, P, hPirr, hPgt, hPM, hPM2⟩
            · exact ⟨idxQ k2, idxQ k1, hgt, idxI k2, idxI k1, P, hPirr, hPgt, hPM2, hPM⟩ }
    have htd := tdual_fibre_avg_bound hg
    have hinv := good_fibre_to_inv_m16 hL (by omega) (by omega) hm1 (by positivity) htd
    have hsum_eq : (∑ y : Polynomial.degreeLT F2 m,
        sqPhi h b0 b1 (z + y) y * sqPhi h b0 b1 (z + y) (y + s) *
        sqPhi h b0 b1 (z' + y) y * sqPhi h b0 b1 (z' + y) (y + s)) =
        ((∑ u : Polynomial.degreeLT F2 m, ∏ k : Fin (4 * L), muK ((M k) ^ 2 + Polynomial.X * (u.1 + w k) ^ 2) : ℤ) : ℝ) := by
      rw [← Equiv.sum_comp (sigmaDegLTEquiv m) (fun u => ∏ k : Fin (4 * L), muK ((M k) ^ 2 + Polynomial.X * (u.1 + w k) ^ 2)),
        Int.cast_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold sqPhi
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul]
      refine congrArg Int.cast ?_
      let e : Fin 4 × Fin L ≃ Fin (4 * L) :=
        { toFun := fun p => ⟨p.1.1 * L + p.2.1, lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _)
            (by rw [show p.1.1 * L + L = (p.1.1 + 1) * L by ring]; exact Nat.mul_le_mul_right L (by have := p.1.2; omega))⟩
          invFun := fun k => (idxQ k, idxI k)
          left_inv := fun p => by
            apply Prod.ext <;> apply Fin.ext
            · change (p.1.1 * L + p.2.1) / L = p.1.1
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.2, add_zero]
            · change (p.1.1 * L + p.2.1) % L = p.2.1
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
          right_inv := fun k => Fin.ext (by
            change (k.1 / L) * L + k.1 % L = k.1
            rw [mul_comm]; exact Nat.div_add_mod k.1 L) }
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fin.prod_univ_four]
      have hslot : ∀ (q : Fin 4) (i : Fin L), idxQ (e (q, i)) = q ∧ idxI (e (q, i)) = i := fun q i =>
        ⟨Fin.ext (by change (q.1 * L + i.1) / L = q.1; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]),
         Fin.ext (by change (q.1 * L + i.1) % L = i.1; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])⟩
      have hf0 : (∏ i : Fin L, muK ((b0 + (z + y).1) ^ 2 + Polynomial.X * (b1 + y.1) ^ 2 + h i)) =
          ∏ i : Fin L, muK ((M (e (0, i))) ^ 2 + Polynomial.X * ((sigmaDegLTEquiv m y).1 + w (e (0, i))) ^ 2) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hs := hslot 0 i; dsimp only [M, w, F3, sigmaDegLTEquiv]; rw [hs.1, hs.2]
        have h := muK_frob_sigma_slot b0 b1 z.1 0 y.1 (h i)
        simpa [gowersSlot] using h
      have hf1 : (∏ i : Fin L, muK ((b0 + (z + y).1) ^ 2 + Polynomial.X * (b1 + (y + s).1) ^ 2 + h i)) =
          ∏ i : Fin L, muK ((M (e (1, i))) ^ 2 + Polynomial.X * ((sigmaDegLTEquiv m y).1 + w (e (1, i))) ^ 2) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hs := hslot 1 i; dsimp only [M, w, F3, sigmaDegLTEquiv]; rw [hs.1, hs.2]
        have h := muK_frob_sigma_slot b0 b1 z.1 s.1 y.1 (h i)
        simpa [gowersSlot] using h
      have hf2 : (∏ i : Fin L, muK ((b0 + (z' + y).1) ^ 2 + Polynomial.X * (b1 + y.1) ^ 2 + h i)) =
          ∏ i : Fin L, muK ((M (e (2, i))) ^ 2 + Polynomial.X * ((sigmaDegLTEquiv m y).1 + w (e (2, i))) ^ 2) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hs := hslot 2 i; dsimp only [M, w, F3, sigmaDegLTEquiv]; rw [hs.1, hs.2]
        have h := muK_frob_sigma_slot b0 b1 z'.1 0 y.1 (h i)
        simpa [gowersSlot] using h
      have hf3 : (∏ i : Fin L, muK ((b0 + (z' + y).1) ^ 2 + Polynomial.X * (b1 + (y + s).1) ^ 2 + h i)) =
          ∏ i : Fin L, muK ((M (e (3, i))) ^ 2 + Polynomial.X * ((sigmaDegLTEquiv m y).1 + w (e (3, i))) ^ 2) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hs := hslot 3 i; dsimp only [M, w, F3, sigmaDegLTEquiv]; rw [hs.1, hs.2]
        have h := muK_frob_sigma_slot b0 b1 z'.1 s.1 y.1 (h i)
        simpa [gowersSlot] using h
      rw [hf0, hf1, hf2, hf3]
    rw [hN, hsum_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m), one_div_mul_eq_div]
    rw [pow_succ, ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hinv
    linarith
  -- Bound the collision triple set density <= 6 * L^2 * m * 2^(-J0)
  set G3 := (Finset.univ : Finset (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m))
  set C3 := G3.filter (fun p => (∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 q)) ∧ Coll3 p.1 p.2.1 p.2.2)
  have hC3_le : (C3.card : ℝ) / N ^ 3 ≤ (6 : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    set Qpairs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2)
    have hQpairs_card : Qpairs.card = 6 := by decide
    have hcov : C3 ⊆ (Qpairs ×ˢ (Finset.univ : Finset (Fin L × Fin L))).biUnion (fun idx =>
        G3.filter (fun p => ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
          ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
            P ∣ F3 idx.2.1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
            P ∣ F3 idx.2.2 (gowersSlot p.1 p.2.1 p.2.2 idx.1.2))) := by
      intro p hp
      obtain ⟨hgood4, q1, q2, hlt, i1, i2, P, hPi, hPg, hd1, hd2⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨((q1, q2), (i1, i2)),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood4 q1, P, hPi, hPg, hd1, hd2⟩⟩
    have h1 : (C3.card : ℝ) / N ^ 3 ≤ ∑ idx ∈ Qpairs ×ˢ (Finset.univ : Finset (Fin L × Fin L)),
        ((G3.filter (fun p => ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
          ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
            P ∣ F3 idx.2.1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
            P ∣ F3 idx.2.2 (gowersSlot p.1 p.2.1 p.2.2 idx.1.2))).card : ℝ) / N ^ 3 := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hterm : ∀ idx ∈ Qpairs ×ˢ (Finset.univ : Finset (Fin L × Fin L)),
        ((G3.filter (fun p => ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
          ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
            P ∣ F3 idx.2.1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
            P ∣ F3 idx.2.2 (gowersSlot p.1 p.2.1 p.2.2 idx.1.2))).card : ℝ) / N ^ 3 ≤
          (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := fun idx hidx => by
      have hlt : idx.1.1 < idx.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
      obtain ⟨e, he⟩ := exists_slot_pair_equiv hlt
      have hbij : (G3.filter (fun p => ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
          ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
            P ∣ F3 idx.2.1 (gowersSlot p.1 p.2.1 p.2.2 idx.1.1) ∧
            P ∣ F3 idx.2.2 (gowersSlot p.1 p.2.1 p.2.2 idx.1.2))).card =
          (G3.filter (fun p => ¬ BadDir3 m L J0 h b0 b1 p.1 ∧
            ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
              P ∣ F3 idx.2.1 p.1 ∧ P ∣ F3 idx.2.2 p.2.1)).card := by
        refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
        · intro p hp
          have h := (Finset.mem_filter.mp hp).2
          have heq := he (e.symm p); rw [e.apply_symm_apply] at heq
          rw [heq.1, heq.2] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · intro _ _ _ _ h; exact e.symm.injective h
        · intro p hp
          refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
          have h := (Finset.mem_filter.mp hp).2
          rw [(he p).1, (he p).2]; exact h
      rw [hbij]
      have hsum_card : ((G3.filter (fun p => ¬ BadDir3 m L J0 h b0 b1 p.1 ∧
            ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧
              P ∣ F3 idx.2.1 p.1 ∧ P ∣ F3 idx.2.2 p.2.1)).card : ℝ) ≤
          N ^ 3 * ((m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) := by
        rw [← Finset.sum_boole]
        have hrew : (∑ p ∈ G3, if ¬ BadDir3 m L J0 h b0 b1 p.1 ∧
              ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 p.1 ∧ P ∣ F3 idx.2.2 p.2.1
            then (1 : ℝ) else 0) =
            ∑ u : Polynomial.degreeLT F2 m, ∑ v : Polynomial.degreeLT F2 m, ∑ _w : Polynomial.degreeLT F2 m,
              if ¬ BadDir3 m L J0 h b0 b1 u ∧
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v
              then (1 : ℝ) else 0 := by
          dsimp only [G3]; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun u _ => Fintype.sum_prod_type _)
        rw [hrew]
        have hper_u : ∀ u : Polynomial.degreeLT F2 m,
            (∑ v : Polynomial.degreeLT F2 m, ∑ _w : Polynomial.degreeLT F2 m,
              if ¬ BadDir3 m L J0 h b0 b1 u ∧
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v
              then (1 : ℝ) else 0) ≤ N ^ 2 * ((m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) := fun u => by
          by_cases hu : BadDir3 m L J0 h b0 b1 u
          · have h0 : ∀ v : Polynomial.degreeLT F2 m, (if ¬ BadDir3 m L J0 h b0 b1 u ∧
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v
              then (1 : ℝ) else 0) = 0 := fun _ => ite_eq_right (fun h => h.1 hu)
            simp_rw [h0]; simp; positivity
          · have hinner : (∑ v : Polynomial.degreeLT F2 m, ∑ _w : Polynomial.degreeLT F2 m,
                if ¬ BadDir3 m L J0 h b0 b1 u ∧
                  ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v
                then (1 : ℝ) else 0) =
                N * (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun v =>
                  ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v)).card : ℝ) := by
              rw [← Finset.sum_boole, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              by_cases hv : ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v
              · rw [ite_eq_left ⟨hu, hv⟩, ite_eq_left hv]
              · rw [ite_eq_right (fun h => hv h.2), ite_eq_right hv]
            rw [hinner]
            have hbijs : ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun v =>
                ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧ P ∣ F3 idx.2.2 v)).card =
                ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun v' =>
                  ∃ P : F2Poly, Irreducible P ∧ J0 < P.natDegree ∧ P ∣ F3 idx.2.1 u ∧
                    P ∣ sigmaEquiv (b0 + b1 + split0K (h idx.2.2) + split1K (h idx.2.2)) + v'.1)).card := by
              refine Finset.card_bij (fun v _ => sigmaDegLTEquiv m v) ?_ ?_ ?_
              · intro v hv
                have hmem := (Finset.mem_filter.mp hv).2
                have hval : (sigmaDegLTEquiv m v).1 = sigmaEquiv v.1 := rfl
                have heq : F3 idx.2.2 v = sigmaEquiv (b0 + b1 + split0K (h idx.2.2) + split1K (h idx.2.2)) + (sigmaDegLTEquiv m v).1 := by
                  dsimp only [F3]; rw [hval, map_add]
                rw [heq] at hmem; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
              · intro _ _ _ _ heq; exact (sigmaDegLTEquiv m).injective heq
              · intro v' hv'
                refine ⟨(sigmaDegLTEquiv m).symm v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (sigmaDegLTEquiv m).apply_symm_apply v'⟩
                have hmem := (Finset.mem_filter.mp hv').2
                have hsym : ((sigmaDegLTEquiv m).symm v').1 = sigmaEquiv v'.1 := rfl
                have heq : F3 idx.2.2 ((sigmaDegLTEquiv m).symm v') =
                    sigmaEquiv (b0 + b1 + split0K (h idx.2.2) + split1K (h idx.2.2)) + v'.1 := by
                  dsimp only [F3]; rw [hsym, map_add, sigmaEquiv_invol]
                rw [heq]; exact hmem
            rw [hbijs]
            unfold BadDir3 at hu; push Not at hu
            have hcoll := collision_density_le (J0 := J0) (F3 idx.2.1 u) (sigmaEquiv (b0 + b1 + split0K (h idx.2.2) + split1K (h idx.2.2)))
              (fun h0 => (hu idx.2.1).1 (Or.inl h0)) (hF3_deg idx.2.1 u)
            rw [← hN, div_le_iff₀ hNpos] at hcoll
            calc N * _ ≤ N * ((m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) * N) := mul_le_mul_of_nonneg_left hcoll hNpos.le
              _ = N ^ 2 * ((m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) := by ring
        calc _ ≤ ∑ _u : Polynomial.degreeLT F2 m, N ^ 2 * ((m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) :=
              Finset.sum_le_sum (fun u _ => hper_u u)
          _ = N ^ 3 * ((m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [N]; ring
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < N ^ 3)]
      linarith
    calc (C3.card : ℝ) / N ^ 3
        ≤ ∑ _idx ∈ Qpairs ×ˢ (Finset.univ : Finset (Fin L × Fin L)), (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) :=
          h1.trans (Finset.sum_le_sum hterm)
      _ = (6 : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
          rw [Finset.sum_const, Finset.card_product, hQpairs_card, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- Bound the triple sum in hcs
  have htriple_le : (1 / N ^ 3) * ∑ s : Polynomial.degreeLT F2 m, ∑ z : Polynomial.degreeLT F2 m, ∑ z' : Polynomial.degreeLT F2 m,
      (if ¬ BadDir3 m L J0 h b0 b1 z ∧ ¬ BadDir3 m L J0 h b0 b1 (z + s) ∧
          ¬ BadDir3 m L J0 h b0 b1 z' ∧ ¬ BadDir3 m L J0 h b0 b1 (z' + s) then
        (1 / N) * ∑ y : Polynomial.degreeLT F2 m,
          sqPhi h b0 b1 (z + y) y * sqPhi h b0 b1 (z + y) (y + s) *
          sqPhi h b0 b1 (z' + y) y * sqPhi h b0 b1 (z' + y) (y + s) else 0) ≤
      (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (6 : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    have hrew : (∑ s : Polynomial.degreeLT F2 m, ∑ z : Polynomial.degreeLT F2 m, ∑ z' : Polynomial.degreeLT F2 m,
        (if ¬ BadDir3 m L J0 h b0 b1 z ∧ ¬ BadDir3 m L J0 h b0 b1 (z + s) ∧
            ¬ BadDir3 m L J0 h b0 b1 z' ∧ ¬ BadDir3 m L J0 h b0 b1 (z' + s) then
          (1 / N) * ∑ y : Polynomial.degreeLT F2 m,
            sqPhi h b0 b1 (z + y) y * sqPhi h b0 b1 (z + y) (y + s) *
            sqPhi h b0 b1 (z' + y) y * sqPhi h b0 b1 (z' + y) (y + s) else 0)) =
        ∑ p ∈ G3,
          (if (∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 q)) then
            (1 / N) * ∑ y : Polynomial.degreeLT F2 m,
              sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1) *
              sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1) else 0) := by
      dsimp only [G3]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun z' _ => ?_))
      have hiff : (¬ BadDir3 m L J0 h b0 b1 z ∧ ¬ BadDir3 m L J0 h b0 b1 (z + s) ∧
          ¬ BadDir3 m L J0 h b0 b1 z' ∧ ¬ BadDir3 m L J0 h b0 b1 (z' + s)) ↔
          ∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot s z z' q) := by
        constructor
        · rintro ⟨h0, h1, h2, h3⟩ q; fin_cases q <;> assumption
        · intro hq; exact ⟨hq 0, hq 1, hq 2, hq 3⟩
      by_cases hcond : ∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot s z z' q)
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      · rw [ite_eq_right (fun hc => hcond (hiff.mp hc)), ite_eq_right hcond]
    rw [hrew]
    have hpt : ∀ p ∈ G3,
        (if (∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 q)) then
          (1 / N) * ∑ y : Polynomial.degreeLT F2 m,
            sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1) *
            sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1) else 0) ≤
        (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (if p ∈ C3 then (1 : ℝ) else 0) := fun p _ => by
      by_cases h4 : ∀ q : Fin 4, ¬ BadDir3 m L J0 h b0 b1 (gowersSlot p.1 p.2.1 p.2.2 q)
      · rw [ite_eq_left h4]
        by_cases hc : Coll3 p.1 p.2.1 p.2.2
        · have hmem : p ∈ C3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, hc⟩
          rw [ite_eq_left hmem]
          have htriv : (1 / N) * ∑ y : Polynomial.degreeLT F2 m,
              sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1) *
              sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1) ≤ 1 := by
            have h1 : ∑ y : Polynomial.degreeLT F2 m,
                sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1) *
                sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1) ≤
                ∑ _y : Polynomial.degreeLT F2 m, (1 : ℝ) := Finset.sum_le_sum (fun y _ => by
              have h12 := abs_mul_le_one_of (abs_sqPhi_le_one h b0 b1 (p.2.1 + y) y)
                (abs_sqPhi_le_one h b0 b1 (p.2.1 + y) (y + p.1))
              have h34 := abs_mul_le_one_of (abs_sqPhi_le_one h b0 b1 (p.2.2 + y) y)
                (abs_sqPhi_le_one h b0 b1 (p.2.2 + y) (y + p.1))
              have hall : |sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1) *
                  sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1)| ≤ 1 := by
                rw [show sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1) *
                    sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1) =
                    (sqPhi h b0 b1 (p.2.1 + y) y * sqPhi h b0 b1 (p.2.1 + y) (y + p.1)) *
                    (sqPhi h b0 b1 (p.2.2 + y) y * sqPhi h b0 b1 (p.2.2 + y) (y + p.1)) by ring]
                exact abs_mul_le_one_of h12 h34
              exact (le_abs_self _).trans hall)
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
            rw [one_div_mul_eq_div, div_le_one hNpos]; exact h1
          have hnn : (0 : ℝ) ≤ (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by positivity
          linarith
        · have hnmem : p ∉ C3 := fun hm => hc (Finset.mem_filter.mp hm).2.2
          rw [ite_eq_right hnmem, add_zero]
          exact (le_abs_self _).trans (hgood_triple p.1 p.2.1 p.2.2 h4 hc)
      · rw [ite_eq_right h4]; positivity
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hG3_card : (G3.card : ℝ) = N ^ 3 := by
      dsimp only [G3, N]; rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]; push_cast; ring
    have hC3_sum : (∑ x ∈ G3, if x ∈ C3 then (1 : ℝ) else 0) = (C3.card : ℝ) := by
      have h1 : (∑ x ∈ C3, (1 : ℝ)) = ∑ x ∈ G3, if x ∈ C3 then (1 : ℝ) else 0 := by
        have h2 : (∑ x ∈ C3, (1 : ℝ)) = ∑ x ∈ C3, if x ∈ C3 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun x hx => (ite_eq_left hx).symm)
        rw [h2]
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ite_eq_right hx)
      rw [← h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hG3_card, hC3_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / N ^ 3)
    have hrew2 : (1 / N ^ 3) * (N ^ 3 * ((2 : ℝ) * (m : ℝ) ^ (-16 : ℤ)) + (C3.card : ℝ)) =
        (2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (C3.card : ℝ) / N ^ 3 := by
      rw [mul_add, ← mul_assoc, one_div_mul_cancel (by positivity : N ^ 3 ≠ 0), one_mul, one_div_mul_eq_div]
    rw [hrew2] at hmul; linarith
  have h6L2 := six_L2_m_two_neg_J0_le hL hm1
  have hT3_4 : T3 ^ 4 ≤ ((2 : ℝ) * (m : ℝ) ^ (-4 : ℤ)) ^ 4 := by
    dsimp only at hcs
    set d1 := (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir1 m L J0 h b1)).card : ℝ) / N
    set d2 := (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (BadDir2 m L J0 h b0)).card : ℝ) / N
    have hd12_le : d2 ^ 2 * d1 ^ 2 ≤ 1 := by
      have hd1_nn : 0 ≤ d1 := by dsimp only [d1]; positivity
      have hd2_nn : 0 ≤ d2 := by dsimp only [d2]; positivity
      have h1 : d1 ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hd1_nn hd1_le 2
      have h2 : d2 ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hd2_nn hd2_le 2
      exact (mul_le_mul h2 h1 (sq_nonneg d1) (by norm_num)).trans_eq (one_mul 1)
    have h4eq : ((2 : ℝ) * (m : ℝ) ^ (-4 : ℤ)) ^ 4 = (16 : ℝ) * (m : ℝ) ^ (-16 : ℤ) := by
      rw [mul_pow, ← zpow_natCast ((m : ℝ) ^ _) 4, ← zpow_mul]; norm_num
    rw [h4eq]
    by_cases h0 : d2 ^ 2 * d1 ^ 2 = 0
    · rw [h0, zero_mul] at hcs; exact hcs.trans (by positivity)
    · have hsum_nn' : 0 ≤ (1 / N ^ 3) * ∑ s : Polynomial.degreeLT F2 m, ∑ z : Polynomial.degreeLT F2 m, ∑ z' : Polynomial.degreeLT F2 m,
          (if ¬ BadDir3 m L J0 h b0 b1 z ∧ ¬ BadDir3 m L J0 h b0 b1 (z + s) ∧
              ¬ BadDir3 m L J0 h b0 b1 z' ∧ ¬ BadDir3 m L J0 h b0 b1 (z' + s) then
            (1 / N) * ∑ y : Polynomial.degreeLT F2 m,
              sqPhi h b0 b1 (z + y) y * sqPhi h b0 b1 (z + y) (y + s) *
              sqPhi h b0 b1 (z' + y) y * sqPhi h b0 b1 (z' + y) (y + s) else 0) :=
        nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ T3 ^ 4).trans hcs)
          (lt_of_le_of_ne (by positivity) (Ne.symm h0))
      have h1 : T3 ^ 4 ≤ 1 * ((2 : ℝ) * (m : ℝ) ^ (-16 : ℤ) + (6 : ℝ) * (L : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) :=
        hcs.trans (mul_le_mul hd12_le htriple_le hsum_nn' (by norm_num))
      linarith [show (0 : ℝ) ≤ (m : ℝ) ^ (-16 : ℤ) by positivity]
  have habs4 : |T3| ^ 4 ≤ ((2 : ℝ) * (m : ℝ) ^ (-4 : ℤ)) ^ 4 := by
    rw [show |T3| ^ 4 = (|T3| ^ 2) ^ 2 by ring, sq_abs, show (T3 ^ 2) ^ 2 = T3 ^ 4 by ring]
    exact hT3_4
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) habs4

theorem term4_bound {L m : ℕ} (hL : 1 ≤ L)
    {h : Fin L → F2Poly}
    {b0 b1 : F2Poly} (hb0 : b0.natDegree ≤ m) (hb1 : b1.natDegree ≤ m)
    (hm_big : 4000 * L * (J0_param L m) ^ 2 ≤ m)
    (hshift_le : shiftMaxDegK h ≤ J0_param L m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    let J0 := J0_param L m
    let N : ℝ := Fintype.card (Polynomial.degreeLT F2 m)
    |(1 / N ^ 2) * ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
      if BadDir2 m L J0 h b0 x ∧ BadDir1 m L J0 h b1 y ∧ BadDir3 m L J0 h b0 b1 (x + y)
      then sqPhi h b0 b1 x y else 0| ≤
      (48 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) +
      (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(m : ℤ)) +
        (2 : ℝ) * 10 ^ 8 * ((4 * J0 + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  intro J0 N
  have hN : N = (2 : ℝ) ^ m := card_degreeLT_F2_eq m
  have hN2 : N ^ 2 = (2 : ℝ) ^ (2 * m) := by rw [hN, ← pow_mul, mul_comm]
  have hJ0_pos : 1 ≤ J0 := J0_param_pos L m
  have hJ0_le_m : J0 ≤ m := J0_le_m_of_big hL hJ0_pos hm_big
  have h4 := term4_abs_bound (sqPhi h b0 b1) (abs_sqPhi_le_one h b0 b1)
    (BadDir1 m L J0 h b1) (BadDir2 m L J0 h b0) (BadDir3 m L J0 h b0 b1)
  refine h4.trans ?_
  rw [hN2]
  set G2 := (Finset.univ : Finset (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m))
  set Eall := G2.filter (fun p => BadDir2 m L J0 h b0 p.1 ∧ BadDir1 m L J0 h b1 p.2 ∧ BadDir3 m L J0 h b0 b1 (p.1 + p.2))
  set E1 := (Finset.univ : Finset (Fin L)).biUnion (fun i => G2.filter (fun p => TinyBadPoly m L J0 (b0 + split0K (h i) + p.1.1)))
  set E2 := (Finset.univ : Finset (Fin L)).biUnion (fun j => G2.filter (fun p => TinyBadPoly m L J0 (b1 + split1K (h j) + p.2.1)))
  set E3 := (Finset.univ : Finset (Fin L)).biUnion (fun k => G2.filter (fun p =>
    TinyBadPoly m L J0 (sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k) + (p.1 + p.2).1))))
  set E4 := (Finset.univ : Finset (Fin L × Fin L × Fin L)).biUnion (fun t => G2.filter (fun p =>
    HasLargePrime m (4 * J0) ((b0 + split0K (h t.1)) + p.1.1) ∧
    HasLargePrime m (4 * J0) ((b1 + split1K (h t.2.1)) + p.2.1) ∧
    HasLargePrime m (4 * J0) ((b0 + b1 + split0K (h t.2.2) + split1K (h t.2.2)) + p.1.1 + p.2.1)))
  have hcov : Eall ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro p hp
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩ := (Finset.mem_filter.mp hp).2
    rcases hi with hti | hli
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩⟩)))
    · rcases hj with htj | hlj
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩⟩)))
      · rcases hk with htk | hlk
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩⟩))
        · rw [hasLargePrime_sigmaEquiv_iff] at hlk
          have heq : (b0 + b1 + split0K (h k) + split1K (h k)) + p.1.1 + p.2.1 =
              b0 + b1 + split0K (h k) + split1K (h k) + (p.1 + p.2).1 := by
            change _ = _ + (p.1.1 + p.2.1); ring
          have hlk' : HasLargePrime m (4 * J0) ((b0 + b1 + split0K (h k) + split1K (h k)) + p.1.1 + p.2.1) :=
            heq.symm ▸ hlk
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j, k), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli, hlj, hlk'⟩⟩)
  have hE1_le : (E1.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ (16 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
    have h1 : (E1.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ ∑ i : Fin L,
        ((G2.filter (fun p => TinyBadPoly m L J0 (b0 + split0K (h i) + p.1.1))).card : ℝ) / (2 : ℝ) ^ (2 * m) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
    refine h1.trans ?_
    have hterm : ∀ i : Fin L,
        ((G2.filter (fun p => TinyBadPoly m L J0 (b0 + split0K (h i) + p.1.1))).card : ℝ) / (2 : ℝ) ^ (2 * m) ≤
          (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := fun i => by
      have hprod : G2.filter (fun p => TinyBadPoly m L J0 (b0 + split0K (h i) + p.1.1)) =
          ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun x => TinyBadPoly m L J0 (b0 + split0K (h i) + x.1))) ×ˢ
          (Finset.univ : Finset (Polynomial.degreeLT F2 m)) := by
        ext p; simp [G2]
      rw [hprod, Finset.card_product, Finset.card_univ, Nat.cast_mul, card_degreeLT_F2_eq m,
        show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul],
        mul_div_mul_right _ _ (by positivity)]
      exact card_tinyBad_le hL hJ0_pos hm_big (deg_add_le_m hb0 ((split0_deg_le h i).trans (hshift_le.trans hJ0_le_m)))
    calc _ ≤ ∑ _i : Fin L, (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (16 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE2_le : (E2.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ (16 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
    have h1 : (E2.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ ∑ j : Fin L,
        ((G2.filter (fun p => TinyBadPoly m L J0 (b1 + split1K (h j) + p.2.1))).card : ℝ) / (2 : ℝ) ^ (2 * m) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
    refine h1.trans ?_
    have hterm : ∀ j : Fin L,
        ((G2.filter (fun p => TinyBadPoly m L J0 (b1 + split1K (h j) + p.2.1))).card : ℝ) / (2 : ℝ) ^ (2 * m) ≤
          (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := fun j => by
      have hprod : G2.filter (fun p => TinyBadPoly m L J0 (b1 + split1K (h j) + p.2.1)) =
          (Finset.univ : Finset (Polynomial.degreeLT F2 m)) ×ˢ
          ((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun y => TinyBadPoly m L J0 (b1 + split1K (h j) + y.1))) := by
        ext p; simp [G2]
      rw [hprod, Finset.card_product, Finset.card_univ, Nat.cast_mul, card_degreeLT_F2_eq m,
        show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul],
        mul_div_mul_left _ _ (by positivity)]
      exact card_tinyBad_le hL hJ0_pos hm_big (deg_add_le_m hb1 ((split1_deg_le h j).trans (hshift_le.trans hJ0_le_m)))
    calc _ ≤ ∑ _j : Fin L, (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = (16 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE3_le : (E3.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ (16 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
    have h1 : (E3.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ ∑ k : Fin L,
        ((G2.filter (fun p => TinyBadPoly m L J0 (sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k) + (p.1 + p.2).1)))).card : ℝ) /
          (2 : ℝ) ^ (2 * m) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
    refine h1.trans ?_
    have hterm : ∀ k : Fin L,
        ((G2.filter (fun p => TinyBadPoly m L J0 (sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k) + (p.1 + p.2).1)))).card : ℝ) /
          (2 : ℝ) ^ (2 * m) ≤ (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := fun k => by
      set c0 := sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k))
      have hbij : (G2.filter (fun p => TinyBadPoly m L J0 (sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k) + (p.1 + p.2).1)))).card =
          (((Finset.univ : Finset (Polynomial.degreeLT F2 m)).filter (fun z => TinyBadPoly m L J0 (c0 + z.1))) ×ˢ
            (Finset.univ : Finset (Polynomial.degreeLT F2 m))).card := by
        refine Finset.card_bij (fun p _ => (sigmaDegLTEquiv m (p.1 + p.2), p.2)) ?_ ?_ ?_
        · intro p hp
          have hmem := (Finset.mem_filter.mp hp).2
          have hval : (sigmaDegLTEquiv m (p.1 + p.2)).1 = sigmaEquiv (p.1 + p.2).1 := rfl
          have heq : sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k) + (p.1 + p.2).1) = c0 + (sigmaDegLTEquiv m (p.1 + p.2)).1 := by
            dsimp only [c0]; rw [hval, map_add]
          rw [heq] at hmem
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, Finset.mem_univ _⟩
        · intro p1 _ p2 _ heq
          have h2 : p1.2 = p2.2 := (Prod.mk.inj heq).2
          have h1' : p1.1 + p1.2 = p2.1 + p2.2 := (sigmaDegLTEquiv m).injective (Prod.mk.inj heq).1
          rw [h2] at h1'; exact Prod.ext (add_right_cancel h1') h2
        · intro q hq
          have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
          refine ⟨((sigmaDegLTEquiv m).symm q.1 + q.2, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hadd : ((sigmaDegLTEquiv m).symm q.1 + q.2) + q.2 = (sigmaDegLTEquiv m).symm q.1 := by
              rw [add_assoc, degLT_add_self, add_zero]
            rw [hadd]
            have hsym : ((sigmaDegLTEquiv m).symm q.1).1 = sigmaEquiv q.1.1 := rfl
            have heq : sigmaEquiv (b0 + b1 + split0K (h k) + split1K (h k) + ((sigmaDegLTEquiv m).symm q.1).1) = c0 + q.1.1 := by
              dsimp only [c0]; rw [hsym, map_add, sigmaEquiv_invol]
            rw [heq]; exact hq1
          · apply Prod.ext
            · have hadd : ((sigmaDegLTEquiv m).symm q.1 + q.2) + q.2 = (sigmaDegLTEquiv m).symm q.1 := by
                rw [add_assoc, degLT_add_self, add_zero]
              rw [hadd, (sigmaDegLTEquiv m).apply_symm_apply]
            · rfl
      rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul, card_degreeLT_F2_eq m,
        show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul],
        mul_div_mul_right _ _ (by positivity)]
      have hc0_deg : c0.natDegree ≤ m := by
        dsimp only [c0]; rw [sigmaEquiv_natDegree]
        exact deg_add_le_m (deg_add_le_m (deg_add_le_m hb0 hb1)
          ((split0_deg_le h k).trans (hshift_le.trans hJ0_le_m)))
          ((split1_deg_le h k).trans (hshift_le.trans hJ0_le_m))
      exact card_tinyBad_le hL hJ0_pos hm_big hc0_deg
    calc _ ≤ ∑ _k : Fin L, (16 : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := Finset.sum_le_sum (fun k _ => hterm k)
      _ = (16 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE4_le : (E4.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤
      (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(m : ℤ)) +
        (2 : ℝ) * 10 ^ 8 * ((4 * J0 + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) := by
    have h1 : (E4.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ ∑ t : Fin L × Fin L × Fin L,
        ((G2.filter (fun p =>
          HasLargePrime m (4 * J0) ((b0 + split0K (h t.1)) + p.1.1) ∧
          HasLargePrime m (4 * J0) ((b1 + split1K (h t.2.1)) + p.2.1) ∧
          HasLargePrime m (4 * J0) ((b0 + b1 + split0K (h t.2.2) + split1K (h t.2.2)) + p.1.1 + p.2.1))).card : ℝ) /
          (2 : ℝ) ^ (2 * m) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
    refine h1.trans ?_
    have hm_sel : 4 * (4 * J0) + 16 ≤ m := sixteen_J0_add_16_le_m_of_big hL hJ0_pos hm_big
    have hterm : ∀ t : Fin L × Fin L × Fin L,
        ((G2.filter (fun p =>
          HasLargePrime m (4 * J0) ((b0 + split0K (h t.1)) + p.1.1) ∧
          HasLargePrime m (4 * J0) ((b1 + split1K (h t.2.1)) + p.2.1) ∧
          HasLargePrime m (4 * J0) ((b0 + b1 + split0K (h t.2.2) + split1K (h t.2.2)) + p.1.1 + p.2.1))).card : ℝ) /
          (2 : ℝ) ^ (2 * m) ≤
        (2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) * 10 ^ 8 * ((4 * J0 + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3 := fun t =>
      card_triple_almost_prime_le hm_sel
        (deg_add_le_m hb0 ((split0_deg_le h t.1).trans (hshift_le.trans hJ0_le_m)))
        (deg_add_le_m hb1 ((split1_deg_le h t.2.1).trans (hshift_le.trans hJ0_le_m)))
        (deg_add_le_m (deg_add_le_m (deg_add_le_m hb0 hb1)
          ((split0_deg_le h t.2.2).trans (hshift_le.trans hJ0_le_m)))
          ((split1_deg_le h t.2.2).trans (hshift_le.trans hJ0_le_m)))
    calc _ ≤ ∑ _t : Fin L × Fin L × Fin L, ((2 : ℝ) ^ (-(m : ℤ)) +
            (2 : ℝ) * 10 ^ 8 * ((4 * J0 + 1 : ℕ) : ℝ) ^ 3 *
              ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) :=
          Finset.sum_le_sum (fun t _ => hterm t)
      _ = (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(m : ℤ)) +
            (2 : ℝ) * 10 ^ 8 * ((4 * J0 + 1 : ℕ) : ℝ) ^ 3 *
              ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hcard_tot : (Eall.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤
      (E1.card : ℝ) / (2 : ℝ) ^ (2 * m) + (E2.card : ℝ) / (2 : ℝ) ^ (2 * m) +
      (E3.card : ℝ) / (2 : ℝ) ^ (2 * m) + (E4.card : ℝ) / (2 : ℝ) ^ (2 * m) := by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnat : Eall.card ≤ E1.card + E2.card + E3.card + E4.card := by
      calc Eall.card ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := Finset.card_le_card hcov
        _ ≤ (E1 ∪ E2 ∪ E3).card + E4.card := Finset.card_union_le _ _
        _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by linarith [Finset.card_union_le (E1 ∪ E2) E3]
        _ ≤ E1.card + E2.card + E3.card + E4.card := by linarith [Finset.card_union_le E1 E2]
    exact_mod_cast hnat
  linarith

theorem square_avg_bound {L m : ℕ} (hL : 1 ≤ L)
    {h : Fin L → F2Poly} (hinj : Function.Injective h)
    {b0 b1 : F2Poly} (hb0 : b0.natDegree ≤ m) (hb1 : b1.natDegree ≤ m)
    (hm_big : 4000 * L * (J0_param L m) ^ 2 ≤ m)
    (hshift_le : shiftMaxDegK h ≤ J0_param L m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    |(1 / (2 : ℝ) ^ (2 * m)) *
      ((∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        ∏ i : Fin L, muK ((b0 + x.1) ^ 2 + Polynomial.X * (b1 + y.1) ^ 2 + h i) : ℤ) : ℝ)| ≤
      (5 : ℝ) * (m : ℝ) ^ (-4 : ℤ) +
      (48 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0_param L m / 2 : ℕ) : ℤ)) +
      (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(m : ℤ)) +
        (2 : ℝ) * 10 ^ 8 * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  set J0 := J0_param L m
  have hN : (Fintype.card (Polynomial.degreeLT F2 m) : ℝ) = (2 : ℝ) ^ m := card_degreeLT_F2_eq m
  have hN2 : ((Fintype.card (Polynomial.degreeLT F2 m) : ℝ)) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    rw [hN, ← pow_mul, mul_comm]
  have hm1 : 1 ≤ m := m_ge_one_of_big hL (J0_param_pos L m) hm_big
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hdec := four_term_decomp (sqPhi h b0 b1) (BadDir1 m L J0 h b1) (BadDir2 m L J0 h b0) (BadDir3 m L J0 h b0 b1)
  have ht1 := term1_bound hL hinj hb0 hb1 hm_big hshift_le
  have ht2 := term2_bound hL hinj hb0 hb1 hm_big hshift_le
  have ht3 := term3_bound hL hinj hb0 hb1 hm_big hshift_le
  have ht4 := term4_bound hL hb0 hb1 hm_big hshift_le
  have hm16_le : (m : ℝ) ^ (-16 : ℤ) ≤ (m : ℝ) ^ (-4 : ℤ) :=
    zpow_le_zpow_right₀ hm1R (by omega)
  have hm8_le : (m : ℝ) ^ (-8 : ℤ) ≤ (m : ℝ) ^ (-4 : ℤ) :=
    zpow_le_zpow_right₀ hm1R (by omega)
  have hlhs : ((∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        ∏ i : Fin L, muK ((b0 + x.1) ^ 2 + Polynomial.X * (b1 + y.1) ^ 2 + h i) : ℤ) : ℝ) =
      ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m, sqPhi h b0 b1 x y := by
    unfold sqPhi; simp only [Int.cast_sum]
  rw [hlhs, ← hN2]
  linarith

theorem full_space_corr_subquadratic :
    ∀ (L : ℕ), 1 ≤ L →
      ∀ (h : Fin L → F2Poly), Function.Injective h →
      ∀ (ε : ℝ), 0 < ε →
      ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
        |(1 / (2 : ℝ) ^ n) * ((∑ c : Fin n → F2, ∏ i : Fin L, muK (monicPolyF2 n c + h i) : ℤ) : ℝ)| ≤
          ε / (n : ℝ) ^ 2 := by
  intro L hL h hinj ε hε
  obtain ⟨M0, hM0_16, hM0_spec⟩ := exists_M0_for_params L (shiftMaxDegK h) hL
  set A0 : ℕ := 500 * 2 ^ (240 * L + 12)
  set Clog : ℕ := L ^ 3 * (2 * 10 ^ 8) * A0 ^ 3
  -- Pick D large enough that all error terms <= ε / (2 * m + 1)^2
  obtain ⟨Kε, hKε⟩ := exists_nat_gt (54 / ε)
  set D : ℕ := (Kε + 1) * (Clog + 48 * L + L ^ 3 + 100)
  obtain ⟨M1, hM1_16, hM1_spec⟩ := exists_M1_for_log6_over_m D
  set M := max M0 (max M1 (D + 100))
  refine ⟨2 * M, fun n hn => ?_⟩
  set m := n / 2
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  have hm_ge_M : M ≤ m := by omega
  have hm_ge_M0 : M0 ≤ m := le_trans (le_max_left _ _) hm_ge_M
  have hm_ge_M1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_M
  have hm_ge_D : D + 100 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_M
  have hm_16 : 16 ≤ m := le_trans hM0_16 hm_ge_M0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hm_big, hshift_le⟩ := hM0_spec m hm_ge_M0
  have hlog_bound := hM1_spec m hm_ge_M1
  -- Show the common square bound <= ε / (2 * m + 1)^2
  have hsq_eps : (5 : ℝ) * (m : ℝ) ^ (-4 : ℤ) +
      (48 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0_param L m / 2 : ℕ) : ℤ)) +
      (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(m : ℤ)) +
        (2 : ℝ) * 10 ^ 8 * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) ≤
      ε / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
    have h2m1_le : ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have h1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by push_cast; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (3 * (m : ℝ)) ^ 2 = 9 * (m : ℝ) ^ 2 by ring]
    have hKε_inv : (54 : ℝ) / ((Kε + 1 : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hlt : (54 : ℝ) / ε < ((Kε + 1 : ℕ) : ℝ) := lt_trans hKε (by push_cast; linarith)
      have h1 := (div_lt_iff₀ hε).mp hlt
      linarith
    have hε9 : (6 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) ≤ ε / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (6 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 54 * (m : ℝ) ^ 2 := by linarith
      have h2 : 54 * (m : ℝ) ^ 2 ≤ ε * (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
        have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((Kε + 1 : ℕ) : ℝ))).mp hKε_inv
        exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg (m : ℝ))).trans_eq (by ring)
      linarith
    refine le_trans ?_ hε9
    have hm_inv16 : (m : ℝ) ^ (-16 : ℤ) ≤ (m : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
    have hm_inv4 : (m : ℝ) ^ (-4 : ℤ) ≤ (m : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
    have h2m_inv : (2 : ℝ) ^ (-(m : ℤ)) ≤ (m : ℝ) ^ (-3 : ℤ) := by
      have hm3_le : m ^ 3 ≤ 2 ^ m := by
        have h := pow3_le_two_pow (r := m) hm_16
        have h1 : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
        omega
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hm3_le)
    have hJ0_le : 4 * J0_param L m + 1 ≤ A0 * (Nat.log 2 (2 * m + 2) + 1) := by
      have hlg : Nat.log 2 (m + 2) + 1 ≤ Nat.log 2 (2 * m + 2) + 1 := Nat.succ_le_succ (Nat.log_mono_right (by omega))
      have h2pos : 1 ≤ 2 ^ (240 * L + 12) := Nat.one_le_pow _ _ (by decide)
      have h1 : 4 * J0_param L m ≤ 400 * 2 ^ (240 * L + 12) * (Nat.log 2 (2 * m + 2) + 1) := by
        unfold J0_param
        calc 4 * (100 * 2 ^ (240 * L + 12) * (Nat.log 2 (m + 2) + 1))
            = (400 * 2 ^ (240 * L + 12)) * (Nat.log 2 (m + 2) + 1) := by ring
          _ ≤ (400 * 2 ^ (240 * L + 12)) * (Nat.log 2 (2 * m + 2) + 1) := Nat.mul_le_mul_left _ hlg
      have h2 : 1 ≤ 100 * 2 ^ (240 * L + 12) * (Nat.log 2 (2 * m + 2) + 1) := by
        exact le_trans (by decide : 1 ≤ 100) (le_trans (Nat.le_mul_of_pos_right 100 (by omega))
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      have h3 : A0 * (Nat.log 2 (2 * m + 2) + 1) =
          400 * 2 ^ (240 * L + 12) * (Nat.log 2 (2 * m + 2) + 1) +
          100 * 2 ^ (240 * L + 12) * (Nat.log 2 (2 * m + 2) + 1) := by dsimp only [A0]; ring
      omega
    have hlog6_R : ((Clog : ℕ) : ℝ) * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 6 / (m : ℝ) ^ 3 ≤
        (1 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (Kε + 1) * Clog * (Nat.log 2 (2 * m + 2) + 1) ^ 6 ≤ D * (Nat.log 2 (2 * m + 2) + 1) ^ 6 := by
        refine Nat.mul_le_mul_right _ ?_
        dsimp only [D]; exact Nat.mul_le_mul_left (Kε + 1) (by omega)
      have h2 : ((Kε + 1 : ℕ) : ℝ) * (Clog : ℝ) * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 6 ≤ (m : ℝ) := by
        exact_mod_cast h1.trans hlog_bound
      calc (Clog : ℝ) * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 6 * (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)
          = (((Kε + 1 : ℕ) : ℝ) * (Clog : ℝ) * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 6) * (m : ℝ) ^ 2 := by ring
        _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = 1 * (m : ℝ) ^ 3 := by ring
    have htermC : (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8 * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
        ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) ≤
        (1 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
      have h3 : ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 ≤
          (A0 : ℝ) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 := by
        have h1 : ((4 * J0_param L m + 1 : ℕ) : ℝ) ≤ (A0 : ℝ) * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hJ0_le
        calc _ ≤ ((A0 : ℝ) * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = _ := mul_pow _ _ 3
      have hCeq : ((Clog : ℕ) : ℝ) = (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8) * (A0 : ℝ) ^ 3 := by
        dsimp only [Clog]; push_cast; ring
      refine le_trans ?_ hlog6_R
      rw [hCeq]
      have hrew : (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8 * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) =
          (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8) * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
            ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3 := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3)
      linarith [show (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8) * ((A0 : ℝ) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3) *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 =
          (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8) * (A0 : ℝ) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 6 by ring]
    have hrem_le : ((5 : ℝ) + (48 : ℝ) * (L : ℝ) + (L : ℝ) ^ 3) * (m : ℝ) ^ (-3 : ℤ) ≤
        (1 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (Kε + 1) * (5 + 48 * L + L ^ 3) ≤ D := by
        dsimp only [D]; exact Nat.mul_le_mul_left (Kε + 1) (by omega)
      have h2 : ((Kε + 1 : ℕ) : ℝ) * (5 + 48 * (L : ℝ) + (L : ℝ) ^ 3) ≤ (m : ℝ) := by
        have : (Kε + 1) * (5 + 48 * L + L ^ 3) ≤ m := le_trans h1 (by omega)
        exact_mod_cast this
      calc ((5 : ℝ) + 48 * (L : ℝ) + (L : ℝ) ^ 3) * (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)
          = (((Kε + 1 : ℕ) : ℝ) * (5 + 48 * (L : ℝ) + (L : ℝ) ^ 3)) * (m : ℝ) ^ 2 := by ring
        _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = 1 * (m : ℝ) ^ 3 := by ring
    have hJhalf := (two_neg_half_J0_le_inv_m16 hL (by omega : 1 ≤ m)).trans hm_inv16
    have h1 : (5 : ℝ) * (m : ℝ) ^ (-4 : ℤ) ≤ 5 * (m : ℝ) ^ (-3 : ℤ) := by linarith
    have h2 : (48 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((J0_param L m / 2 : ℕ) : ℤ)) ≤
        48 * (L : ℝ) * (m : ℝ) ^ (-3 : ℤ) := mul_le_mul_of_nonneg_left hJhalf (by positivity)
    have h3 : (L : ℝ) ^ 3 * (2 : ℝ) ^ (-(m : ℤ)) ≤ (L : ℝ) ^ 3 * (m : ℝ) ^ (-3 : ℤ) :=
      mul_le_mul_of_nonneg_left h2m_inv (by positivity)
    have hsplit_lhs : (L : ℝ) ^ 3 * ((2 : ℝ) ^ (-(m : ℤ)) +
        (2 : ℝ) * 10 ^ 8 * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) =
        (L : ℝ) ^ 3 * (2 : ℝ) ^ (-(m : ℤ)) +
        (L : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8 * ((4 * J0_param L m + 1 : ℕ) : ℝ) ^ 3 *
          ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) := by ring
    have hpos_div : (0 : ℝ) ≤ (1 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by positivity
    linarith [show (6 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) =
        6 * ((1 : ℝ) / (((Kε + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)) by ring]
  -- Split by parity of n
  rw [sum_monicPolyF2_eq_sum_monicDeg n (fun F => ∏ i : Fin L, muK (F + h i))]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hkm : k = m := by dsimp only [m]; omega
    rw [hkm]
    rw [sum_monicDeg_even_eq_sq m (fun F => ∏ i : Fin L, muK (F + h i))]
    have hsq := (square_avg_bound hL hinj (b0 := Polynomial.X ^ m) (b1 := 0)
      (by rw [Polynomial.natDegree_X_pow]) (by simp) hm_big hshift_le).trans hsq_eps
    have hconv : (∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        ∏ i : Fin L, muK ((Polynomial.X ^ m + x.1) ^ 2 + Polynomial.X * y.1 ^ 2 + h i)) =
        ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
          ∏ i : Fin L, muK ((Polynomial.X ^ m + x.1) ^ 2 + Polynomial.X * (0 + y.1) ^ 2 + h i) := by
      simp
    rw [hconv]
    refine hsq.trans ?_
    refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
    have hle : ((2 * m : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (2 * m)
    exact pow_le_pow_left₀ (by positivity) hle 2
  · have hkm : k = m := by dsimp only [m]; omega
    rw [hkm]
    rw [sum_monicDeg_odd_eq_two_sq m (fun F => ∏ i : Fin L, muK (F + h i))]
    have hsq1 := (square_avg_bound hL hinj (b0 := 0) (b1 := Polynomial.X ^ m)
      (by simp) (by rw [Polynomial.natDegree_X_pow]) hm_big hshift_le).trans hsq_eps
    have hsq2 := (square_avg_bound hL hinj (b0 := Polynomial.X ^ m) (b1 := Polynomial.X ^ m)
      (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X_pow]) hm_big hshift_le).trans hsq_eps
    have hconv1 : (∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
        ∏ i : Fin L, muK (x.1 ^ 2 + Polynomial.X * (Polynomial.X ^ m + y.1) ^ 2 + h i)) =
        ∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
          ∏ i : Fin L, muK ((0 + x.1) ^ 2 + Polynomial.X * (Polynomial.X ^ m + y.1) ^ 2 + h i) := by
      simp
    rw [hconv1, Int.cast_add]
    set S1 : ℝ := ((∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
      ∏ i : Fin L, muK ((0 + x.1) ^ 2 + Polynomial.X * (Polynomial.X ^ m + y.1) ^ 2 + h i) : ℤ) : ℝ)
    set S2 : ℝ := ((∑ x : Polynomial.degreeLT F2 m, ∑ y : Polynomial.degreeLT F2 m,
      ∏ i : Fin L, muK ((Polynomial.X ^ m + x.1) ^ 2 + Polynomial.X * (Polynomial.X ^ m + y.1) ^ 2 + h i) : ℤ) : ℝ)
    have hrew : (1 / (2 : ℝ) ^ (2 * m + 1)) * (S1 + S2) =
        (1 / 2) * ((1 / (2 : ℝ) ^ (2 * m)) * S1) + (1 / 2) * ((1 / (2 : ℝ) ^ (2 * m)) * S2) := by
      rw [pow_succ]; ring
    rw [hrew]
    calc |(1 / 2) * ((1 / (2 : ℝ) ^ (2 * m)) * S1) + (1 / 2) * ((1 / (2 : ℝ) ^ (2 * m)) * S2)|
        ≤ |(1 / 2) * ((1 / (2 : ℝ) ^ (2 * m)) * S1)| + |(1 / 2) * ((1 / (2 : ℝ) ^ (2 * m)) * S2)| := abs_add_le _ _
      _ = (1 / 2) * |(1 / (2 : ℝ) ^ (2 * m)) * S1| + (1 / 2) * |(1 / (2 : ℝ) ^ (2 * m)) * S2| := by
          rw [abs_mul (1 / 2 : ℝ), abs_mul (1 / 2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2) * (ε / ((2 * m + 1 : ℕ) : ℝ) ^ 2) + (1 / 2) * (ε / ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
          linarith
      _ = ε / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by ring

end ThreeDirCore

end F2tQ4b1
