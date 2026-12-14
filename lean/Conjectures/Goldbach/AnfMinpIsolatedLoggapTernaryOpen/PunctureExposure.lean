import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CollisionAverage
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.SingleResidueCount
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PuncturePatch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Goldbach.IsolatedLoggap

open Finset Filter


def badCenterPrimes (P : Finset ℕ) (b N : ℤ) : Finset ℕ :=
  P.filter (fun p => (p : ℤ) ∣ b ∨ (p : ℤ) ∣ N - b)


theorem mem_sdiff_badCenterPrimes {P : Finset ℕ} {b N : ℤ} {p : ℕ} :
    p ∈ P \ badCenterPrimes P b N ↔ p ∈ P ∧ ¬(p : ℤ) ∣ b ∧ ¬(p : ℤ) ∣ N - b := by
  constructor
  · intro hp
    obtain ⟨hpP, hnot⟩ := mem_sdiff.mp hp
    exact ⟨hpP, fun h => hnot (mem_filter.mpr ⟨hpP, Or.inl h⟩),
      fun h => hnot (mem_filter.mpr ⟨hpP, Or.inr h⟩)⟩
  · rintro ⟨hp, hb, hN⟩
    exact mem_sdiff.mpr ⟨hp, fun h => (mem_filter.mp h).2.elim hb hN⟩



private theorem card_filter_dvd_add_le {U : Finset ℤ} {a c : ℤ} {Y p : ℕ}
    (hU : ∀ v ∈ U, a ≤ v ∧ v ≤ a + (Y : ℤ)) (hp : 0 < p) :
    ((U.filter (fun v => (p : ℤ) ∣ c + v)).card : ℝ) ≤ (Y : ℝ) / p + 1 := by
  let shift (v : ℤ) := (v - a).toNat
  let T := U.image shift
  have hshift (v : ℤ) (hv : v ∈ U) : (shift v : ℤ) = v - a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hU v hv).1)
  have hT : ∀ q ∈ T, q ≤ Y := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    exact_mod_cast (show (shift v : ℤ) ≤ Y by rw [hshift v hv]; linarith [(hU v hv).2])
  have hcount := card_filter_affine_dvd_le (d := p) (r := 1) (s := c + a) hT hp
    (by simp : Int.gcd 1 p = 1)
  have hcard : (U.filter (fun v => (p : ℤ) ∣ c + v)).card ≤
      (T.filter (fun q : ℕ => (p : ℤ) ∣ (q : ℤ) * 1 + (c + a))).card := by
    apply card_le_card_of_injOn shift
    · intro v hv
      obtain ⟨hvU, hvp⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_image.mpr ⟨v, hvU, rfl⟩, ?_⟩
      rw [hshift v hvU]
      convert hvp using 1
      ring
    · intro v hv w hw he
      have he' : (shift v : ℤ) = (shift w : ℤ) := congrArg (fun q : ℕ => (q : ℤ)) he
      rw [hshift v (mem_filter.mp hv).1, hshift w (mem_filter.mp hw).1] at he'
      linarith
  calc
    _ ≤ ((Y / p + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hcard.trans hcount)
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (show ((Y / p : ℕ) : ℝ) ≤ (Y : ℝ) / p from Nat.cast_div_le) le_rfl


theorem punctureHoles_card_le_deleted {P D : Finset ℕ} {U : Finset ℤ} {a b : ℤ} {Y : ℕ}
    (hU : ∀ v ∈ U, a ≤ v ∧ v ≤ a + (Y : ℤ))
    (hP : ∀ p ∈ D, 0 < p)
    (hcover : ∀ v ∈ U, v ≠ 0 → ∃ p ∈ P, (p : ℤ) ∣ b + v) :
    ((punctureHoles (P \ D) U b).card : ℝ) ≤ ∑ p ∈ D, ((Y : ℝ) / p + 1) := by
  classical
  let hit (p : ℕ) := U.filter (fun v => (p : ℤ) ∣ b + v)
  have hsub : punctureHoles (P \ D) U b ⊆ D.biUnion hit := by
    intro v hv
    have h := mem_filter.mp (show v ∈ U.filter _ from hv)
    obtain ⟨p, hpP, hpd⟩ := hcover v h.1 h.2.1
    have hpD : p ∈ D := by
      by_contra hpD
      exact h.2.2 p (mem_sdiff.mpr ⟨hpP, hpD⟩) hpd
    exact mem_biUnion.mpr ⟨p, hpD, mem_filter.mpr ⟨h.1, hpd⟩⟩
  calc
    _ ≤ ((D.biUnion hit).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ p ∈ D, ((hit p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := D) (t := hit))
    _ ≤ _ := sum_le_sum (fun p hp => card_filter_dvd_add_le hU (hP p hp))


private theorem badShift_card_le {P : Finset ℕ} {S : Finset ℤ} {a b N : ℤ} {Y p : ℕ}
    (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ a + (Y : ℤ)) (hp : 0 < p) :
    ((S.filter (fun t => p ∈ badCenterPrimes P (b + t) N)).card : ℝ) ≤
      2 * ((Y : ℝ) / p + 1) := by
  let L := S.filter (fun t => (p : ℤ) ∣ b + t)
  let R := S.filter (fun t => (p : ℤ) ∣ b - N + t)
  have hsub : S.filter (fun t => p ∈ badCenterPrimes P (b + t) N) ⊆ L ∪ R := by
    intro t ht
    obtain ⟨htS, htbad⟩ := mem_filter.mp ht
    rcases (mem_filter.mp htbad).2 with h | h
    · exact mem_union_left R (mem_filter.mpr ⟨htS, h⟩)
    · apply mem_union_right L (mem_filter.mpr ⟨htS, ?_⟩)
      convert dvd_neg.mpr h using 1
      ring
  calc
    _ ≤ ((L ∪ R).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (L.card : ℝ) + R.card := by exact_mod_cast card_union_le L R
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (card_filter_dvd_add_le hS hp) (card_filter_dvd_add_le hS hp)


private theorem sum_exposure_cost_le {E P : Finset ℕ} {Y Z : ℕ} (hEP : E ⊆ P)
    (hZ : 0 < Z) (hE : ∀ p ∈ E, Z < p) :
    ∑ p ∈ E, 4 * ((Y : ℝ) / p + 1)^2 ≤ 8 * ((Y : ℝ)^2 / Z + P.card) := by
  have hInv : ∑ p ∈ E, (1 : ℝ) / (p : ℝ)^2 ≤ 1 / (Z : ℝ) := by
    refine (sum_le_sum (fun p hp => ?_)).trans (sum_inverse_mul_pred_le hZ hE)
    have hp' : (1 : ℝ) < p := by
      have hpZ := hE p hp
      exact_mod_cast (show 1 < p by omega)
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (by linarith))
    nlinarith
  calc
    _ ≤ ∑ p ∈ E, 8 * ((Y : ℝ)^2 * (1 / (p : ℝ)^2) + 1) := by
      apply sum_le_sum
      intro p hp
      rw [show (Y : ℝ)^2 * (1 / (p : ℝ)^2) = ((Y : ℝ) / p)^2 by
        rw [div_pow, div_eq_mul_one_div ((Y : ℝ)^2) ((p : ℝ)^2)]]
      nlinarith [sq_nonneg ((Y : ℝ) / p - 1)]
    _ = 8 * ((Y : ℝ)^2 * (∑ p ∈ E, 1 / (p : ℝ)^2) + (E.card : ℝ)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      simp
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      gcongr



theorem exists_shift_punctureHoles_card_le {P : Finset ℕ} {S U : Finset ℤ}
    {a d b N : ℤ} {Y Z : ℕ} {B : ℝ}
    (hS₀ : S.Nonempty) (hZ : 0 < Z)
    (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ a + (Y : ℤ))
    (hU : ∀ v ∈ U, d ≤ v ∧ v ≤ d + (Y : ℤ))
    (hsmall : ∀ t ∈ S, ∀ p ∈ badCenterPrimes P (b + t) N, Z < p)
    (hcover : ∀ t ∈ S, ∀ v ∈ U, v ≠ 0 →
      (∃ p ∈ P, (p : ℤ) ∣ b + t + v) ∧ (∃ p ∈ P, (p : ℤ) ∣ N - (b + t) + v))
    (hbudget : 8 * ((Y : ℝ)^2 / Z + P.card) ≤ S.card * B) :
    ∃ t ∈ S,
      let R := P \ badCenterPrimes P (b + t) N
      ((punctureHoles R U (b + t)).card : ℝ) + (punctureHoles R U (N - (b + t))).card ≤ B := by
  classical
  let E := P.filter (fun p => Z < p)
  let D (t : ℤ) := badCenterPrimes P (b + t) N
  let cost (p : ℕ) := (Y : ℝ) / p + 1
  let holes (t : ℤ) := ((punctureHoles (P \ D t) U (b + t)).card : ℝ) +
    (punctureHoles (P \ D t) U (N - (b + t))).card
  have hsub (t : ℤ) (ht : t ∈ S) : D t ⊆ E := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hsmall t ht p hp⟩
  have hsum : ∑ t ∈ S, holes t ≤ 8 * ((Y : ℝ)^2 / Z + P.card) := calc
    _ ≤ ∑ t ∈ S, ∑ p ∈ E, if p ∈ D t then 2 * cost p else 0 := by
      apply sum_le_sum
      intro t ht
      have hp (p : ℕ) (hp : p ∈ D t) : 0 < p := hZ.trans (hsmall t ht p hp)
      have hL := punctureHoles_card_le_deleted hU hp (fun v hv hn => (hcover t ht v hv hn).1)
      have hR := punctureHoles_card_le_deleted hU hp (fun v hv hn => (hcover t ht v hv hn).2)
      have hfilter : E.filter (fun p => p ∈ D t) = D t := by
        ext p
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hp => hsub t ht hp
      rw [← sum_filter, hfilter, ← mul_sum, two_mul]
      exact add_le_add hL hR
    _ = ∑ p ∈ E, ((S.filter (fun t => p ∈ D t)).card : ℝ) * (2 * cost p) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ E, 4 * (cost p)^2 := by
      apply sum_le_sum
      intro p hp
      have hp' := hZ.trans (mem_filter.mp hp).2
      calc
        _ ≤ (2 * cost p) * (2 * cost p) :=
          mul_le_mul_of_nonneg_right (badShift_card_le hS hp') (by dsimp [cost]; positivity)
        _ = _ := by ring
    _ ≤ _ := sum_exposure_cost_le (filter_subset _ _) hZ (fun p hp => (mem_filter.mp hp).2)
  by_contra! h
  have hlt : (S.card : ℝ) * B < ∑ t ∈ S, holes t := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hS₀ (fun t ht => lt_of_not_ge (h t ht))
  exact (not_lt_of_ge (hsum.trans hbudget)) hlt

private theorem eventually_log_sq_le_mul {k : ℝ} (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^2 ≤ k * x := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound hk,
    eventually_gt_atTop (0 : ℝ)] with x h hx
  simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
    abs_of_pos hx] using h




theorem eventually_puncture_exposure_budget {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, let Z := ⌊(Real.log x)^10⌋₊
      0 < Z ∧ ∀ (y : ℝ) (Y m n : ℕ), x ≤ y → y ≤ 2 * x * Real.log x → (Y : ℝ) ≤ y →
        (m : ℝ) ≤ C * x → c * y / Real.log x ≤ (n : ℝ) →
        8 * ((Y : ℝ)^2 / (Z : ℝ) + (m : ℝ)) ≤ (n : ℝ) * (ε * x / Real.log x) := by
  let k := c * ε / 16
  have hk : 0 < k := by dsimp [k]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 / k),
    eventually_log_sq_le_mul (div_pos hk hC)] with x hx hL₂ hLk hlog
  let L := Real.log x
  let Z := ⌊L^10⌋₊
  have hL : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hL₄ : 1 ≤ L^4 := one_le_pow₀ hL₁
  have hL₆ : 2 ≤ L^6 := hL₂.trans (le_self_pow₀ hL₁ (by norm_num))
  have hpow : L^4 + 1 ≤ L^10 := by
    rw [show (10 : ℕ) = 4 + 6 by decide, pow_add]
    linarith [mul_le_mul_of_nonneg_left hL₆ (show 0 ≤ L^4 by positivity)]
  have hfloor : L^4 ≤ (Z : ℝ) := by linarith [Nat.lt_floor_add_one (L^10)]
  have hZ : 0 < Z := Nat.cast_pos.mp ((show (0 : ℝ) < L^4 by positivity).trans_le hfloor)
  refine ⟨hZ, ?_⟩
  intro y Y m n hxy hylog hY hm hn
  have hy : 0 < y := hx.trans_le hxy
  have hkle : 2 / L ≤ k := by
    apply (div_le_iff₀ hL).mpr
    have hh : 2 ≤ L * k := (div_le_iff₀ hk).mp hLk
    exact hh.trans_eq (mul_comm L k)
  have hfirst : (Y : ℝ)^2 / (Z : ℝ) ≤ k * (y * x / L^2) := calc
    _ ≤ y^2 / L^4 := by gcongr
    _ ≤ ((2 * x * L) * y) / L^4 := by
      rw [pow_two y]
      gcongr
    _ = (2 / L) * (y * x / L^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hkle (by positivity)
  have hsecond : (m : ℝ) ≤ k * (y * x / L^2) := calc
    _ ≤ C * x := hm
    _ ≤ k * (x * x / L^2) := by
      have hlog' : L^2 ≤ (k / C) * x := hlog
      have hbound : C * L^2 ≤ k * x := by
        calc
          _ ≤ C * ((k / C) * x) := by gcongr
          _ = _ := by field_simp
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
      linear_combination x * hbound
    _ ≤ _ := by gcongr
  calc
    _ ≤ 8 * (k * (y * x / L^2) + k * (y * x / L^2)) := by gcongr
    _ = (c * y / L) * (ε * x / L) := by dsimp only [k]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

end Goldbach.IsolatedLoggap
