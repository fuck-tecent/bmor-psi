import Conjectures.Goldbach.Ogp12ErdosDistinct.SmallHarmonics
import Conjectures.Goldbach.Ogp12ErdosDistinct.DivisorSum

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset GaussianChen ArithmeticFunction JacobiTwoSquaresPort Filter
open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux (quadRootCount quadRootCount_mul)
open scoped Classical
noncomputable section

lemma roots_quad {d M : ℕ} (_hd : 0 < d) (hm : d ∣ M) (hM : 0 < M) :
    roots d = quadRootCount (M - 1) d := by
  unfold roots quadRootCount
  congr 1
  ext v
  rw [mem_filter, mem_filter]
  refine and_congr_right' ?_
  change Nat.ModEq d (form 1 v) 0 ↔ Nat.ModEq d (v * v) (M - 1)
  have he : Nat.ModEq d M 0 := Nat.modEq_zero_iff_dvd.mpr hm
  rw [show form 1 v = v * v + 1 by simp [form, sq, add_comm]]
  constructor
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hM]
    exact h.trans he.symm
  · intro h
    have h' := h.add_right 1
    rw [Nat.sub_add_cancel hM] at h'
    exact h'.trans he

theorem roots_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    roots (a * b) = roots a * roots b := by
  have hm := Nat.mul_pos ha hb
  rw [roots_quad hm dvd_rfl hm, roots_quad ha (dvd_mul_right _ b) hm,
    roots_quad hb (dvd_mul_left _ a) hm, quadRootCount_mul _ _ _ ha hb hc]

theorem roots_of_squarefree {n : ℕ} (hn : Squarefree n) : roots n = r2Pos n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn.ne_zero rfl).elim
  | one =>
    have h := r2Pos_eq_sum_chi4 (n := 1) le_rfl
    norm_num at h
    rw [show roots 1 = 1 by decide]; omega
  | prime_pow p j hp hj =>
    have hj' := (hn.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit).resolve_left hj.ne'
    subst j
    rw [pow_one]
    apply Nat.cast_injective (R := ℤ)
    rw [roots_eq hp, r2Pos_eq_sum_chi4 hp.pos, show p.divisors = {1, p} by
      ext d; simp [Nat.mem_divisors, Nat.dvd_prime hp, hp.ne_zero]]
    simp [Ne.symm hp.ne_one, add_comm]
  | coprime a b ha hb hab ia ib =>
    rw [roots_mul ha.le hb.le hab, r2Pos_mul_of_coprime ha.le hb.le hab,
      ia (hn.squarefree_of_dvd (dvd_mul_right _ _)), ib (hn.squarefree_of_dvd (dvd_mul_left _ _))]

lemma disk_fiber {n Y : ℕ} (hn : n ∈ Icc 1 Y) :
    ((gBallPos Y).filter fun z => gnorm z = n).card = 4 * r2Pos n := by
  obtain ⟨hn, hy⟩ := mem_Icc.mp hn
  rw [← repTwoSquares_eq_four_mul_r2Pos hn, repTwoSquares]
  refine card_bij' (fun z _ => (z.re, z.im)) (fun p _ => (⟨p.1, p.2⟩ : GaussianInt)) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_repTwoSquaresFinset.mpr ((gnorm_eq_int z).symm.trans
      (congrArg Nat.cast (mem_filter.mp hz).2))
  · intro p hp
    have he : gnorm (⟨p.1, p.2⟩ : GaussianInt) = n := Int.ofNat_injective
      ((gnorm_eq_int _).trans (mem_repTwoSquaresFinset.mp hp))
    exact mem_filter.mpr ⟨mem_gBallPos.mpr ⟨(gnorm_pos_iff _).mp (he.symm ▸ hn), he.le.trans hy⟩, he⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

def rootMu (q n : ℕ) : ℝ := if n.Coprime q then (moebius n : ℝ) * roots n else 0

def diskMask (q : ℕ) (z : GaussianInt) : ℂ := if (gnorm z).Coprime q then 1 else 0

lemma diskMask_periodic (q : ℕ) : PeriodicWeight q (diskMask q) := by
  have he (z : GaussianInt) : (gnorm z).Coprime q ↔ IsUnit (gModMk (q : GaussianInt) z) := by
    rw [isUnit_gModMk_iff]
    refine ⟨fun h => isCoprime_of_coprime_gnorm ?_, coprime_scalar⟩
    rw [gnorm_natCast]; exact h.pow_right 2
  refine ⟨fun z => by unfold diskMask; split <;> simp, ?_⟩
  intro z w h
  simp only [diskMask, he z, he w, h]

theorem rootMu_disk (Y q : ℕ) :
    (∑ z ∈ gBallPos Y, muAngle 0 z * diskMask q z) =
      4 * ((∑ n ∈ Icc 1 Y, rootMu q n : ℝ) : ℂ) := by
  have hm : ∀ z ∈ gBallPos Y, gnorm z ∈ Icc 1 Y := fun z hz =>
    mem_Icc.mpr ⟨(gnorm_pos_iff _).mpr (mem_gBallPos.mp hz).1, (mem_gBallPos.mp hz).2⟩
  rw [← sum_fiberwise_of_maps_to hm, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  calc
    _ = ∑ _z ∈ (gBallPos Y).filter (fun z => gnorm z = n),
        if n.Coprime q then (moebius n : ℂ) else 0 := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      simp only [muAngle, diskMask, gAngCharM_zero_freq (mem_gBallPos.mp hz).1, he,
        mul_one, mul_ite, mul_zero]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, disk_fiber hn, rootMu]
      by_cases hs : Squarefree n
      · rw [roots_of_squarefree hs]
        split <;> push_cast <;> ring
      · simp [moebius_eq_zero_of_not_squarefree hs]

theorem rootMu_saving (E J : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ N : ℕ, (N : ℝ) ≤ X → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log X ^ E →
      |∑ n ∈ Icc 1 N, rootMu q n| ≤ X / Real.log X ^ J := by
  filter_upwards [periodic_disk_saving E J, log_large 1] with X hx hl
  intro N hn q hq hq'
  have h := hx N hn q hq hq' 0 (by simp; positivity) (diskMask q) (diskMask_periodic q)
  rw [rootMu_disk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ‖(4 : ℂ)‖ = 4 by norm_num] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)).trans h

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
