import Conjectures.Goldbach.Ogp12SmallPrimes.Rows

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset ArithmeticFunction
noncomputable section

def twistRoot (q d ν : ℕ) := ((q : ZMod d)⁻¹ * (ν : ZMod d)).val

def diskCost (q D Y : ℕ) (A L : ℝ) := ((Nat.log 2 D : ℝ) + 1) *
  (6100000 * rangeCost q Y A L) + 2 * (1 + Real.log D) ^ 2 * (2 * Y * tau q * L)

lemma leading_bound (V d : ℕ) : |leading V d| ≤ 1 := by
  rw [leading]; split
  · exact_mod_cast abs_moebius_le_one (n := d)
  · norm_num

lemma weight_bound {U V d n : ℕ} {L : ℝ} (hd : 1 ≤ d) (hdl : Real.log d ≤ L)
    (hn : 1 ≤ n) (hnl : Real.log n ≤ L) : |divisorWeight U V n d| ≤ 3 * L := by
  have he (k : ℕ) (hk : 1 ≤ k) (hl : Real.log k ≤ L) : |leading V d * Real.log k| ≤ L := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk))]
    exact (mul_le_of_le_one_left (Real.log_nonneg (Nat.one_le_cast.mpr hk)) (leading_bound V d)).trans hl
  rw [divisorWeight, constantPart]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (he n hn hnl) ((abs_add_le _ _).trans
    (add_le_add (he d hd hdl) ((shortCoeff_bound U V d).trans hdl)))).trans_eq (by ring)

def logStep (j : ℕ) := Real.log (j + 1 : ℕ) - Real.log j

lemma logStep_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ logStep j := sub_nonneg.mpr
  (Real.log_le_log (Nat.cast_pos.mpr hj) (Nat.cast_le.mpr (Nat.le_succ _)))

lemma weight_telescope (U V d : ℕ) {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    divisorWeight U V n d = divisorWeight U V N d -
      ∑ j ∈ Ico 1 N, if n ≤ j then leading V d * logStep j else 0 := by
  have he : (Ico 1 N).filter (fun j => n ≤ j) = Ico n N := by
    ext j; rw [mem_filter, mem_Ico, mem_Ico]; omega
  rw [← sum_filter, he, ← mul_sum, logStep_sum, divisorWeight, divisorWeight]; ring
where
  logStep_sum : ∑ j ∈ Ico n N, logStep j = Real.log N - Real.log n :=
    sum_Ico_sub (fun j => Real.log j) hnN

def oddModulus (q : ℕ) := parityScale q * q

lemma oddModulus_bounds {q : ℕ} (hq : 0 < q) : q ≤ oddModulus q ∧ oddModulus q ≤ 2 * q ∧
    tau (oddModulus q) ≤ 2 * tau q := by
  have ht : tau (parityScale q) ≤ 2 := by
    unfold parityScale; split
    · rw [tau, show (2 : ℕ).divisors.card = 2 by decide]; norm_num
    · simp [tau]
  refine ⟨Nat.le_mul_of_pos_left _ (parityScale_pos _), Nat.mul_le_mul_right q ?_,
    (tau_submul _ _).trans (mul_le_mul_of_nonneg_right ht (zero_le_one.trans
      (one_le_tau hq)))⟩
  unfold parityScale; split <;> decide

lemma oddModulus_lift {q c : ℕ} (hc : c.Coprime q) : ∃ b : ℕ, b.Coprime (oddModulus q) ∧
    ∀ n : ℕ, Nat.ModEq (oddModulus q) n b ↔ Nat.ModEq q n c ∧ Odd n := by
  unfold oddModulus parityScale
  split
  next ho =>
    let b := Nat.chineseRemainder (Nat.coprime_two_left.mpr ho) 1 c
    have h1 : b.val.Coprime 2 := b.property.1.gcd_eq.trans (Nat.coprime_one_left _)
    have h2 : b.val.Coprime q := b.property.2.gcd_eq.trans hc
    refine ⟨b, h1.mul_right h2, fun n => ?_⟩
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho), Nat.odd_iff]
    exact ⟨fun h => ⟨h.2.trans b.property.2, h.1.trans b.property.1⟩,
      fun h => ⟨Nat.ModEq.trans (show Nat.ModEq 2 n 1 from h.2) b.property.1.symm,
        h.1.trans b.property.2.symm⟩⟩
  next ho =>
    rw [one_mul]
    refine ⟨c, hc, fun n => ⟨fun h => ⟨h, ?_⟩, And.left⟩⟩
    have hcop : n.Coprime q := h.gcd_eq.trans hc
    exact Nat.coprime_two_right.mp (hcop.of_dvd_right (by rw [Nat.odd_iff] at ho; omega))

lemma label_oddModulus {d q : ℕ} (ho : Odd d) (hd : d.Coprime q) : d.Coprime (oddModulus q) := by
  rw [oddModulus, Nat.coprime_mul_iff_right]
  refine ⟨?_, hd⟩
  unfold parityScale; split
  · exact Nat.coprime_two_right.mpr ho
  · exact Nat.coprime_one_right _

def diskPrimes (X : ℝ) := (Icc 1 ⌊Real.sqrt X⌋₊).filter fun n : ℕ =>
  n.Prime ∧ X ^ (3 / 8 : ℝ) < (n : ℝ)

def excludedCost (X : ℝ) := 120 * 2 ^ 16 * Real.log X ^ 20 * X ^ (13 / 16 : ℝ)

def typeIGain (θ : ℝ) := (1 / 8 - θ) / 4

lemma typeIGain_pos {θ : ℝ} (hθ : θ < 1 / 8) : 0 < typeIGain θ := by unfold typeIGain; linarith

lemma typeI_cut_bounds {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    1 ≤ smallCut X θ * largeCut X ∧
    ((smallCut X θ * largeCut X : ℕ) : ℝ) ≤ X ^ (3 / 4 - θ) ∧ smallCut X θ * largeCut X ≤ ⌊X⌋₊ := by
  have hx0 : 0 < X := by linarith
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ'.le))
  have hv : 1 ≤ largeCut X := Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 5 / 8))
  have he : ((smallCut X θ * largeCut X : ℕ) : ℝ) ≤ X ^ (3 / 4 - θ) := by
    rw [Nat.cast_mul, show 3 / 4 - θ = 1 / 8 - θ + 5 / 8 by ring, Real.rpow_add hx0]
    exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
  exact ⟨Nat.mul_pos hu hv, he, Nat.le_floor (he.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : 3 / 4 - θ ≤ 1)).trans_eq (Real.rpow_one X)))⟩

lemma typeI_floor_sqrt {X : ℝ} (hx : 4 ≤ X) :
    (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X ∧ Real.sqrt X ≤ 2 * (⌊Real.sqrt X⌋₊ : ℝ) ∧
    Nat.sqrt ⌊X⌋₊ ≤ ⌊Real.sqrt X⌋₊ := by
  refine ⟨Nat.floor_le (Real.sqrt_nonneg _), ?_, Nat.le_floor ?_⟩
  · linarith [(sqrt_bounds hx).1, Nat.lt_floor_add_one (Real.sqrt X)]
  · rw [Real.le_sqrt (by positivity) (by linarith), ← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.le_sqrt'.mp le_rfl)).trans (Nat.floor_le (by linarith))

set_option maxHeartbeats 600000 in
lemma typeI_block_range {X θ : ℝ} (hx : 4 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (ha : 32 ≤ X ^ typeIGain θ) {q D : ℕ} (hq : (q : ℝ) ≤ 2 * X ^ θ)
    (hd : (D : ℝ) ≤ X ^ (3 / 4 - θ)) :
    (q : ℝ) * X ^ typeIGain θ ≤ ⌊Real.sqrt X⌋₊ ∧ (q : ℝ) ≤ X ^ (3 / 8 : ℝ) ∧
    (q : ℝ) ^ 3 * D * (X ^ typeIGain θ) ^ 4 ≤ (⌊Real.sqrt X⌋₊ : ℝ) ^ 2 ∧
    4 * X ^ typeIGain θ * q * D ≤ X ^ (3 / 8 : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hY := (typeI_floor_sqrt hx).2.1
  have hδ := typeIGain_pos hθ'
  have he : X ^ (1 / 2 : ℝ) ≤ 2 * (⌊Real.sqrt X⌋₊ : ℝ) := by rwa [← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : 2 * ((q : ℝ) * X ^ typeIGain θ) ≤ X ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (2 * X ^ θ * X ^ typeIGain θ) := by gcongr
        _ ≤ X ^ typeIGain θ * X ^ θ * X ^ typeIGain θ := by
          linarith only [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ X ^ typeIGain θ)
            (by positivity : 0 ≤ X ^ θ * X ^ typeIGain θ)]
        _ ≤ _ := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1; unfold typeIGain; linarith
    linarith only [hb, he]
  · refine hq.trans ((mul_le_mul_of_nonneg_right (by linarith : 2 ≤ X ^ typeIGain θ)
      (by positivity : 0 ≤ X ^ θ)).trans ?_)
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1; unfold typeIGain; linarith
  · have hb : 4 * ((q : ℝ) ^ 3 * D * (X ^ typeIGain θ) ^ 4) ≤ X := by
      calc
        _ ≤ 4 * ((2 * X ^ θ) ^ 3 * X ^ (3 / 4 - θ) * (X ^ typeIGain θ) ^ 4) := by gcongr
        _ = 32 * X ^ (θ * 3 + (3 / 4 - θ) + typeIGain θ * 4) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0]
          norm_num [Real.rpow_mul hx0.le]; ring
        _ ≤ X ^ typeIGain θ * X ^ (θ * 3 + (3 / 4 - θ) + typeIGain θ * 4) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add hx0]
          exact (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold typeIGain; linarith :
            typeIGain θ + (θ * 3 + (3 / 4 - θ) + typeIGain θ * 4) ≤ 1)).trans_eq (Real.rpow_one _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg X) hY 2
    rw [Real.sq_sqrt hx0.le] at hsq
    linarith only [hb, hsq]
  · have hb : 2 * (4 * X ^ typeIGain θ * q * D) ≤ X ^ (3 / 8 : ℝ) * X ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (4 * X ^ typeIGain θ * (2 * X ^ θ) * X ^ (3 / 4 - θ)) := by gcongr
        _ = 16 * (X ^ typeIGain θ * X ^ θ * X ^ (3 / 4 - θ)) := by ring
        _ ≤ X ^ typeIGain θ * (X ^ typeIGain θ * X ^ θ * X ^ (3 / 4 - θ)) := by gcongr; linarith
        _ ≤ _ := by
          simp only [← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1; unfold typeIGain; linarith
    linarith only [hb, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ X ^ (3 / 8 : ℝ))]

lemma typeI_disk_budget {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {D q : ℕ}
    (hd : 1 ≤ D) (hdx : D ≤ ⌊X⌋₊) (hq : 0 < q)
    (hh : (oddModulus q : ℝ) * X ^ typeIGain θ ≤ ⌊Real.sqrt X⌋₊) :
    4 * Real.log X * diskCost (oddModulus q) D ⌊Real.sqrt X⌋₊ (X ^ typeIGain θ) (Real.log X) ≤
    200000000 * Real.log X ^ 4 * X ^ (1 - typeIGain θ) * (tau q / q) := by
  let Q := oddModulus q
  let Y := ⌊Real.sqrt X⌋₊
  let L := Real.log X
  let A := X ^ typeIGain θ
  have hx0 : 0 < X := by linarith
  have hL : 0 < L := by unfold L; linarith
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨hqQ, _, ht⟩ := oddModulus_bounds hq
  have hQ : 0 < Q := hq.trans_le hqQ
  have htQ : 0 ≤ tau Q := zero_le_one.trans (one_le_tau hQ)
  have htq : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  have hdX := (Nat.cast_le.mpr hdx).trans (Nat.floor_le hx0.le)
  have hlog : Real.log D ≤ L := Real.log_le_log (Nat.cast_pos.mpr hd) hdX
  have hn : (Nat.log 2 D : ℝ) + 1 ≤ 3 * L := by
    have hpow : (2 : ℝ) ^ Nat.log 2 D ≤ X := le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : D ≠ 0)) hdX
    have he := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at he
    unfold L; nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 D)]
  have hlog' : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hd)
  let R := rangeCost Q Y A L
  have hr : 0 ≤ R := by unfold R rangeCost; positivity
  have hh' : (Y : ℝ) * tau Q * L ≤ R := by
    unfold R rangeCost
    rw [le_div_iff₀ (by positivity)]
    change (Q : ℝ) * A ≤ Y at hh
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (Y : ℝ) * tau Q * L)]
  have hR : R ≤ 2 * L * X ^ (1 - typeIGain θ) * (tau q / q) := by
    have hy : (Y : ℝ) ^ 2 ≤ X := (Real.le_sqrt (by positivity) hx0.le).mp (typeI_floor_sqrt hx).1
    refine le_trans (b := X * (2 * tau q) * L / (q * A)) ?_ ?_
    · unfold R rangeCost Q
      gcongr
    · unfold A; rw [Real.rpow_sub hx0, Real.rpow_one]; exact le_of_eq (by ring)
  have hL1 : 1 ≤ L := hl
  have h1 : 1 + Real.log D ≤ 2 * L := by linarith
  have h2 : 2 * Y * tau Q * L ≤ 2 * R := by linarith only [hh']
  change 4 * L * diskCost Q D Y A L ≤ _
  rw [diskCost]
  calc
    _ ≤ 4 * L * (3 * L * (6100000 * R) + 2 * (2 * L) ^ 2 * (2 * R)) := by
      change 4 * L * (((Nat.log 2 D : ℝ) + 1) * (6100000 * R) + _) ≤ _
      gcongr
    _ ≤ 100000000 * L ^ 3 * R := by
      linarith only [mul_le_mul_of_nonneg_right hL1 (by positivity : 0 ≤ L ^ 2 * R),
        show 0 ≤ L ^ 3 * R by positivity]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 100000000 * L ^ 3)).trans_eq
      (by unfold L; ring)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian
