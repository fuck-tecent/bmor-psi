import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack078
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean03

section PartLiMass

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean01,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset Erdos287.ClassicalDI.IntervalMean
open scoped Classical

namespace Chen1715.Li

noncomputable section

theorem regular_size {K e : ℕ} (he : e ≤ K) {p : ℤ × ℤ}
    (hp : p ∈ (signedRange K) ×ˢ (signedRange K)) :
    (p.1 * p.2 - (e:ℤ)^2).natAbs ≤ 5 * K ^ 2 := by
  have ha := (mem_signedRange.mp (mem_product.mp hp).1).2
  have hb := (mem_signedRange.mp (mem_product.mp hp).2).2
  have h := Int.natAbs_sub_le (p.1 * p.2) ((e:ℤ)^2)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  nlinarith [Nat.mul_le_mul ha hb]

theorem regular_mean {e K : ℕ} (he : 0 < e) (S : Finset ℕ+)
    (hhi : ∀ q ∈ S, (q : ℕ) ≤ K) {U : ℝ}
    (hU : 0 ≤ U) (hdiv : ∀ j : ℕ, 0 < j → j ≤ 5*K^2 → (j.divisors.card:ℝ) ≤ U) :
    (∑ x ∈ regular e S, inversePairWeight (pair e x.2)) ≤
      4 * (U * e) * (1 + Real.log K) ^ 2 := by
  let D := signedRange K
  let T := (D ×ˢ D).filter (fun p => p.1 * p.2 ≠ (e:ℤ)^2 ∧ e ≤ K)
  have hmap (x : Cell) (hx : x ∈ regular e S) : pair e x.2 ∈ T := by
    obtain ⟨hx₀,hx'⟩ := mem_filter.mp hx
    have hqS := (mem_sigma.mp hx₀).1
    have hqe : e < x.1.val := lt_of_not_ge (fun h => hx' (Or.inl h))
    have hqK := hhi x.1 hqS
    have hn := pair_nonzero he hqe x.2
    have hb := pair_bound e x.2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,fun h => hx' (Or.inr h),by omega⟩
    · exact mem_signedRange.mpr ⟨Int.natAbs_pos.mpr hn.1,by omega⟩
    · exact mem_signedRange.mpr ⟨Int.natAbs_pos.mpr hn.2,by omega⟩
  have hcard (p : ℤ × ℤ) (hp : p ∈ T) :
      (((regular e S).filter (fun x => pair e x.2 = p)).card:ℝ) ≤ U * e := by
    obtain ⟨hp',hneq,he'⟩ := mem_filter.mp hp
    have hc := Nat.cast_le (α := ℝ) |>.mpr (regular_fibre he S p hneq)
    rw [Nat.cast_mul] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right
      (hdiv _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hneq)) (regular_size he' hp'))
      (Nat.cast_nonneg _))
  have hsum := fibre_sum_le (regular e S) T (fun x => pair e x.2) inversePairWeight
    hmap (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))) hcard
  have hT : (∑ p ∈ T, inversePairWeight p) ≤ ∑ p ∈ D ×ˢ D, inversePairWeight p := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have he : (∑ p ∈ D ×ˢ D, inversePairWeight p) = (∑ a ∈ D, (a.natAbs : ℝ)⁻¹) ^ 2 := by
    rw [sum_product, pow_two, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    rfl
  have hr := signedRange_reciprocal_bound K
  have hs0 : 0 ≤ ∑ a ∈ D, (a.natAbs : ℝ)⁻¹ := sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hp := pow_le_pow_left₀ hs0 hr 2
  calc
    _ ≤ (U * e) * ∑ p ∈ T, inversePairWeight p := hsum
    _ ≤ (U * e) * ∑ p ∈ D ×ˢ D, inversePairWeight p := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = (U * e) * (∑ a ∈ D, (a.natAbs : ℝ)⁻¹) ^ 2 := by rw [he]
    _ ≤ (U * e) * (2 * (1 + Real.log K)) ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem exceptional_mean {e K : ℕ} (he : 0 < e) (S : Finset ℕ+)
    (hK : ∀ q ∈ S, (q:ℕ) ≤ K) :
    (∑ x ∈ exceptional e S, (((x.1:ℕ):ℝ)⁻¹)) ≤ 4 * (e:ℝ)^3 * (1 + Real.log K) := by
  have hmap (x : Cell) (hx : x ∈ exceptional e S) : x.1 ∈ S :=
    (mem_sigma.mp (mem_filter.mp hx).1).1
  have h := fibre_sum_le (C := 4*(e:ℝ)^3) (exceptional e S) S (fun x => x.1)
    (fun q : ℕ+ => ((q : ℕ) : ℝ)⁻¹) hmap
    (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun q _ => by exact_mod_cast exceptional_fibre he S q)
  exact h.trans (mul_le_mul_of_nonneg_left
    ((positive_modulus_reciprocal_le S hK).trans (harmonic_le_one_add_log K)) (by positivity))

set_option maxHeartbeats 1200000 in
theorem weighted_inverse {K e : ℕ} (hK : 0 < K) (he : 0 < e) (S : Finset ℕ+)
    (hhi : ∀ q ∈ S, (q : ℕ) ≤ K) (F G : Cell → ℝ)
    {gain M N : ℝ} (hgain : 0 ≤ gain) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hF : ∀ x ∈ inverseIndices S, 0 ≤ F x ∧ 0 ≤ G x)
    (hlen : ∀ x ∈ inverseIndices S,
      F x ≤ (gain / (2*(e:ℝ)^2))*M ∧ G x ≤ (gain / (2*(e:ℝ)^2))*N)
    (hrep : ∀ x ∈ regular e S,
      F x ≤ (gain / e) * ((x.1:ℕ):ℝ) / ((pair e x.2).1.natAbs:ℝ) ∧
      G x ≤ (gain / e) * ((x.1:ℕ):ℝ) / ((pair e x.2).2.natAbs:ℝ)) :
    (∑ x ∈ inverseIndices S, (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) * F x * G x) ≤
      gain ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let T : ℝ := divisorMaximum K
  let U : ℝ := divisorMaximum (5 * K ^ 2)
  let W := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ =>
    (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) * F x * G x
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hdivq (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      (((x.1 : ℕ).divisors.card : ℝ)) ≤ T := by
    dsimp only [T]
    exact_mod_cast divisor_card_le_maximum x.1.pos (hhi x.1 (mem_sigma.mp hx).1)
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have he0 : (0:ℝ) < e := by positivity
  have hbad (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ exceptional e S) :
      W x ≤ ((gain / (2*(e:ℝ)^2)) ^ 2 * T * M * N) * (((x.1 : ℕ) : ℝ)⁻¹) := by
    have hx' := (mem_filter.mp hx).1
    have hq : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hp := mul_le_mul (hlen x hx').1 (hlen x hx').2 (hF x hx').2 (by positivity)
    have hd := div_le_div_of_nonneg_right (hdivq x hx') hq.le
    have hprod := mul_le_mul hd hp (mul_nonneg (hF x hx').1 (hF x hx').2)
      (div_nonneg hT hq.le)
    dsimp only [W]
    convert hprod using 1 <;> simp only [div_eq_mul_inv, pow_two] <;> ring
  have hgood (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ regular e S) :
      W x ≤ ((gain / e) ^ 2 * T * (K : ℝ)) * inversePairWeight (pair e x.2) := by
    have hx' := (mem_filter.mp hx).1
    have hqS := (mem_sigma.mp hx').1
    have hq0 : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hqK : ((x.1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hhi x.1 hqS
    have hz := pair_nonzero he
      (lt_of_not_ge (fun h => (mem_filter.mp hx).2 (Or.inl h)) : e < (x.1 : ℕ)) x.2
    have ha : (0 : ℝ) < (pair e x.2).1.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.1
    have hb : (0 : ℝ) < (pair e x.2).2.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.2
    have hp := mul_le_mul (hrep x hx).1 (hrep x hx).2 (hF x hx').2 (by positivity : 0 ≤ (gain / e) * ((x.1 : ℕ) : ℝ) / ((pair e x.2).1.natAbs : ℝ))
    have hm := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)))
    have he : (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) *
        (((gain / e) * ((x.1 : ℕ) : ℝ) / ((pair e x.2).1.natAbs : ℝ)) *
          ((gain / e) * ((x.1 : ℕ) : ℝ) / ((pair e x.2).2.natAbs : ℝ))) =
        (gain / e) ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (pair e x.2) := by
      unfold inversePairWeight
      field_simp
    rw [he] at hm
    have hm2 : (gain / e) ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (pair e x.2) ≤
        ((gain / e) ^ 2 * T * (K : ℝ)) * inversePairWeight (pair e x.2) := by
      apply mul_le_mul_of_nonneg_right _ (by unfold inversePairWeight; positivity)
      gcongr
      exact hdivq x hx'
    have hm1 : W x ≤ (gain / e) ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (pair e x.2) := by
      simpa only [W, mul_assoc] using hm
    exact hm1.trans hm2
  have hb := exceptional_mean he S hhi
  have hg := regular_mean he S hhi hU
    (fun j hj hjK => by dsimp only [U]; exact_mod_cast divisor_card_le_maximum hj hjK)
  have hs : (∑ x ∈ inverseIndices S, W x) =
      (∑ x ∈ exceptional e S, W x) + ∑ x ∈ regular e S, W x :=
    (sum_filter_add_sum_filter_not _ (bad e) W).symm
  rw [hs]
  have hlog : 0 ≤ 1 + Real.log K :=
    (add_nonneg) zero_le_one (Real.log_nonneg (by exact_mod_cast hK))
  calc
    _ ≤ ((gain / (2*(e:ℝ)^2)) ^ 2 * T * M * N) * (∑ x ∈ exceptional e S, (((x.1 : ℕ) : ℝ)⁻¹)) +
        ((gain/e) ^ 2 * T * K) * (∑ x ∈ regular e S, inversePairWeight (pair e x.2)) := by
      rw [mul_sum,mul_sum]
      exact add_le_add (sum_le_sum hbad) (sum_le_sum hgood)
    _ ≤ ((gain / (2*(e:ℝ)^2)) ^ 2 * T * M * N) * (4 * (e:ℝ)^3 * (1 + Real.log K)) +
        ((gain/e) ^ 2 * T * K) * (4 * (U*e) * (1 + Real.log K) ^ 2) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hb (by positivity))
        (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = (gain ^ 2 * T * (M * N * (1 + Real.log K) +
          4 * K * U * (1 + Real.log K) ^ 2)) / e := by field_simp; ring
    _ ≤ gain ^ 2 * T * (M * N * (1 + Real.log K) +
          4 * K * U * (1 + Real.log K) ^ 2) := div_le_self (by positivity) he'
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith only [hM] : M ≤ 2*M) hN) hlog) _) (by positivity)

end
end Chen1715.Li

end PartLiMass

section PartLiFourier

open Finset Erdos287 Erdos287.Kloosterman Erdos287.ClassicalDI.IntervalMean
open scoped Classical

namespace Chen1715.Li.Row

noncomputable section

def adj (a : Row) : Row where
  e := a.e
  pos := a.pos
  coeff n := star (a.coeff n)
  period n := by rw [a.period]
  small n := by simpa only [norm_star] using a.small n

theorem norm_le (a : Row) (n : ℤ) : ‖a.coeff n‖ ≤ 1 :=
  (a.small n).trans ((div_le_self (by norm_num) (by
    have : (1:ℝ) ≤ a.e := by exact_mod_cast a.pos
    nlinarith)))

def atom (a : Row) {q : ℕ} [NeZero q] (A : ℤ) (u : ZMod q) (j : ℕ) : ℂ :=
  a.coeff (A + j) * ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))

theorem atom_norm (a : Row) {q : ℕ} [NeZero q] (A : ℤ) (u : ZMod q) (j : ℕ) :
    ‖a.atom A u j‖ ≤ 1 / (2 * (a.e:ℝ)^2) := by
  rw [atom,norm_mul,stdAddChar_norm,mul_one]
  exact a.small _

theorem atom_shift (a : Row) {q : ℕ} [NeZero q] (A : ℤ) (u : ZMod q) (j : ℕ) :
    a.atom A u (a.e+j) = a.atom A u j * ZMod.stdAddChar ((a.e:ZMod q)*u) := by
  unfold atom
  rw [Nat.add_comm a.e j,Nat.cast_add,Nat.cast_add,← add_assoc,a.period]
  rw [← add_assoc, mul_add u, mul_comm u (a.e:ZMod q), AddChar.map_add_eq_mul, mul_assoc]

theorem atom_sum_mul (a : Row) {q : ℕ} [NeZero q] (A : ℤ) (u : ZMod q) (k : ℕ) :
    ‖∑ j ∈ range k, a.atom A u j‖ * ‖ZMod.stdAddChar ((a.e:ZMod q)*u) - 1‖ ≤ 1 / (a.e:ℝ) := by
  let f := a.atom A u
  have he : (0:ℝ) < a.e := Nat.cast_pos.mpr a.pos
  have hb (m : ℕ) : ‖∑ j ∈ range a.e, f (m+j)‖ ≤ a.e * (1 / (2 * (a.e:ℝ)^2)) := by
    apply (norm_sum_le _ _).trans
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range a.e) (fun j _ => a.atom_norm A u (m+j)))
  have ht := (sum_range_add f a.e k).symm.trans
    ((congrArg (fun m => ∑ j ∈ range m, f j) (Nat.add_comm a.e k)).trans (sum_range_add f k a.e))
  have eq : (∑ j ∈ range k, f j) * (ZMod.stdAddChar ((a.e:ZMod q)*u) - 1) =
      (∑ j ∈ range a.e, f (k+j)) - (∑ j ∈ range a.e, f (0+j)) := by
    rw [mul_sub,mul_one,sum_mul]
    simp only [f,← atom_shift,Nat.zero_add] at ht ⊢
    linear_combination ht
  rw [← norm_mul,eq]
  refine (norm_sub_le _ _).trans ((add_le_add (hb k) (hb 0)).trans_eq ?_)
  field_simp
  ring

theorem atom_sum_bound (a : Row) {q : ℕ} [NeZero q] (A : ℤ) (u : ZMod q) (k : ℕ)
    (hu : (a.e:ZMod q)*u ≠ 0) :
    ‖∑ j ∈ range k, a.atom A u j‖ ≤
      (1 / (a.e:ℝ)) * q / (((a.e:ZMod q)*u).valMinAbs.natAbs:ℝ) := by
  let v := (a.e:ZMod q)*u
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr : 0 < v.valMinAbs.natAbs := Int.natAbs_pos.mpr ((ZMod.valMinAbs_eq_zero v).not.mpr hu)
  have hr0 : (0:ℝ) < v.valMinAbs.natAbs := by exact_mod_cast hr
  have he : (v.valMinAbs.natAbs:ℝ) = min (v.val:ℝ) ((q:ℝ)-v.val) := by
    rw [ZMod.valMinAbs_natAbs_eq_min, Nat.cast_min, Nat.cast_sub (ZMod.val_lt v).le]
  have hl := stdAddChar_sub_one_lower v.val (ZMod.val_lt v).le
  rw [ZMod.natCast_zmod_val,← he] at hl
  have h₁ := mul_le_mul_of_nonneg_left hl (norm_nonneg (∑ j ∈ range k, a.atom A u j))
  have h₂ := mul_le_mul_of_nonneg_left (a.atom_sum_mul A u k) hq.le
  apply (le_div_iff₀ hr0).mpr
  dsimp only [v] at *
  nlinarith only [h₁,h₂, mul_nonneg (norm_nonneg (∑ j ∈ range k, a.atom A u j)) hr0.le]

def column (a : Row) (q : ℕ+) (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod (q:ℕ)) : ℂ :=
  ∑ j ∈ range M, logPhase t ((A:ℝ) + j) * a.atom A u j

theorem column_length (a : Row) (q : ℕ+) (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod (q:ℕ)) :
    ‖a.column q A M t u‖ ≤ (twistFactor t / (2 * (a.e:ℝ)^2)) * M := by
  apply (norm_sum_le _ _).trans
  have hb (j : ℕ) : ‖logPhase t ((A:ℝ) + j) * a.atom A u j‖ ≤ twistFactor t / (2 * (a.e:ℝ)^2) := by
    rw [norm_mul,logPhase_norm,one_mul]
    exact (a.atom_norm A u j).trans (div_le_div_of_nonneg_right (twistFactor_ge_one _) (by positivity))
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm (M:ℝ)] using
    sum_le_sum (s := range M) (fun j _ => hb j)

set_option maxHeartbeats 600000 in
theorem column_bound (a : Row) {q : ℕ+} (hq : a.e < q.val) {A : ℤ} (hA : 0 < A)
    (M : ℕ) (t : ℝ) (u : (ZMod (q:ℕ))ˣ)
    (hM : (A:ℝ) + ((M-1:ℕ):ℝ) ≤ 2*(A:ℝ)) :
    ‖a.column q A M t u‖ ≤ (twistFactor t / a.e) * ((q:ℕ):ℝ) /
      (((a.e:ZMod (q:ℕ))*u).valMinAbs.natAbs:ℝ) := by
  let C := (1/(a.e:ℝ))*((q:ℕ):ℝ)/(((a.e:ZMod (q:ℕ))*u).valMinAbs.natAbs:ℝ)
  have hp (k : ℕ) (_ : k ≤ M) : ‖∑ j ∈ range k, a.atom A (u:ZMod (q:ℕ)) j‖ ≤ C :=
    a.atom_sum_bound (q := (q:ℕ)) A (u:ZMod (q:ℕ)) k (scaled_unit_ne_zero a.pos hq u)
  have h := norm_sum_range_logPhase_smul_le (a.atom A (u:ZMod (q:ℕ))) t
    (show 0 < (A:ℝ) by exact_mod_cast hA) M hM (show 0 ≤ C by unfold C; positivity) hp
  simp only [smul_eq_mul] at h
  apply h.trans_eq
  unfold C twistFactor
  ring

end
end Chen1715.Li.Row

end PartLiFourier

section PartLiRect

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean01,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe (positiveLevelRange mem_positiveLevelRange)
open scoped Classical

namespace Chen1715.Li.Row

noncomputable section

variable (a : Row)

def periodicRectangle (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) : ℂ :=
  ∑ u ∈ modulusUnits q,
    a.adj.column q A M t (u : ZMod (q:ℕ)) *
      a.column q B N t (↑u⁻¹ : ZMod (q:ℕ))

theorem rectangle_modulus_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hhi : ∀ q ∈ S, (q : ℕ) ≤ K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ S, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖periodicRectangle a q A B M N t‖) ≤
      (twistFactor t) ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let F := fun x : Cell => ‖a.adj.column x.1 A M t x.2‖
  let G := fun x : Cell => ‖a.column x.1 B N t (↑x.2⁻¹ : ZMod (x.1:ℕ))‖
  have hgain := zero_le_one.trans (twistFactor_ge_one t)
  have hlength (x : Cell) (_ : x ∈ inverseIndices S) :
      F x ≤ (twistFactor t / (2*(a.e:ℝ)^2))*M ∧ G x ≤ (twistFactor t / (2*(a.e:ℝ)^2))*N :=
    ⟨a.adj.column_length x.1 A M t x.2, a.column_length x.1 B N t _⟩
  have hrep (x : Cell) (hx : x ∈ regular a.e S) :
      F x ≤ (twistFactor t / a.e) * ((x.1:ℕ):ℝ) / ((pair a.e x.2).1.natAbs : ℝ) ∧
      G x ≤ (twistFactor t / a.e) * ((x.1:ℕ):ℝ) / ((pair a.e x.2).2.natAbs : ℝ) := by
    have hq : a.e < x.1.val := lt_of_not_ge (fun h => (mem_filter.mp hx).2 (Or.inl h))
    exact ⟨a.adj.column_bound (q := x.1) hq hA M t x.2 hM,
      a.column_bound (q := x.1) hq hB N t x.2⁻¹ hN⟩
  have h := weighted_inverse hK a.pos S hhi F G hgain (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (fun _ _ => ⟨norm_nonneg _, norm_nonneg _⟩) hlength hrep
  apply le_trans _ h
  unfold inverseIndices
  rw [sum_sigma]
  apply sum_le_sum
  intro q hq
  simp only [F, G, mul_assoc]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold periodicRectangle
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  simp only [norm_mul]
  exact le_rfl

theorem rectangle_frequency_bound {K : ℕ} (hK : 0 < K) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ SpectralProbe.positiveLevelRange K, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖periodicRectangle a q A B M N (-(t / 2))‖) ≤
      (1 + |t|) ^ 2 * rectangleBudget K M N := by
  have h := rectangle_modulus_mean a hK (positiveLevelRange K)
    (fun q hq => (mem_positiveLevelRange _ _).mp hq) hA hB M N (-(t / 2)) hM hN
  have ht : 0 ≤ twistFactor (-(t / 2)) := zero_le_one.trans (twistFactor_ge_one _)
  have hp := pow_le_pow_left₀ ht (twistFactor_half_le t) 2
  have hpoly : 1 ≤ (1 + |t|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg t])
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  apply h.trans
  unfold rectangleBudget
  have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (M : ℝ) * N)
  have hb := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (divisorMaximum K : ℝ) *
      (2 * M * N * (1 + Real.log K) + 4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2))
  nlinarith

theorem periodicRectangle_eq_sum (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    periodicRectangle a q A B M N t =
      ∑ j ∈ range M, ∑ k ∈ range N,
        star (a.coeff (A+j)) * a.coeff (B+k) *
          logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k) *
          (by
            let : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
            exact Kloosterman.sum (q : ℕ)
              ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ)))
              ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ)))) := by
  let : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  unfold periodicRectangle column atom adj modulusUnits Kloosterman.sum
  simp only [sum_mul, mul_sum, AddChar.map_add_eq_mul]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro u hu
  rw [mul_comm (u : ZMod (q : ℕ)) ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ))),
    mul_comm (↑u⁻¹ : ZMod (q : ℕ)) ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ)))]
  ring

end
end Chen1715.Li.Row

end PartLiRect

section PartLiSmooth

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean02,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe (positiveLevelRange mem_positiveLevelRange)
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open scoped Classical

namespace Chen1715.Li.Row

noncomputable section

variable (a : Row)

set_option maxHeartbeats 800000 in
def periodicSmoothRectangle (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) : ℂ :=
  ∑ j ∈ range M, ∑ k ∈ range N,
    (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
      (Tests.phi Y (4 * Real.pi * Real.sqrt (((A : ℝ) + j) * ((B : ℝ) + k)) / (q : ℝ)) : ℂ)

set_option maxHeartbeats 800000 in
theorem periodicConjugated_rectangle_eq (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    star (periodicRectangle a q A B M N (-t)) =
      ∑ j ∈ range M, ∑ k ∈ range N,
        a.coeff (A+j) * star (a.coeff (B+k)) * logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k) *
          (by
            let : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
            exact star (Kloosterman.sum (q : ℕ)
              ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ)))
              ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ))))) := by
  rw [periodicRectangle_eq_sum]
  simp only [star_sum, star_mul', star_logPhase, neg_neg, star_star]

set_option maxHeartbeats 800000 in
theorem periodicNormalized_rectangle_eq (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    (∑ j ∈ range M, ∑ k ∈ range N,
      (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
        (logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) =
      (((q : ℕ) : ℂ)⁻¹) * star (periodicRectangle a q A B M N (-t)) := by
  let : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  rw [periodicConjugated_rectangle_eq a, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  unfold positiveKloostermanCoefficient SpectralProbe.positiveKloostermanCoefficient
  simp only [Int.cast_add, Int.cast_natCast, div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
theorem periodicNormalized_rectangle_factor (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) (z : ℂ) :
    (∑ j ∈ range M, ∑ k ∈ range N,
      (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
        (z * logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) =
      (((q : ℕ) : ℂ)⁻¹) * z * star (periodicRectangle a q A B M N (-t)) := by
  calc
    _ = z * (∑ j ∈ range M, ∑ k ∈ range N,
        (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
          (logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [periodicNormalized_rectangle_eq a]; ring

set_option maxHeartbeats 800000 in
theorem periodicSmoothRectangle_fourier {Y : ℝ} (hY : 0 < Y) (q : ℕ+) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) :
    periodicSmoothRectangle a q Y A B M N =
      ∫ t : ℝ, (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
        star (periodicRectangle a q A B M N (-(t / 2))) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hF (j k : ℕ) : Integrable (fun t : ℝ =>
      (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
        (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
          logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) :=
    (phi_fourier_integrable Y q ((A : ℝ) + j) ((B : ℝ) + k)).const_mul _
  calc
    _ = ∑ j ∈ range M, ∑ k ∈ range N, ∫ t : ℝ,
        (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
          (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
            logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k)) := by
      unfold periodicSmoothRectangle
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      rw [phi_fourier_separation hY (by positivity) (by positivity) q, integral_const_mul]
    _ = ∫ t : ℝ, ∑ j ∈ range M, ∑ k ∈ range N,
        (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
          (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
            logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k)) := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hF j k))]
      apply sum_congr rfl
      intro j hj
      exact (integral_finsetSum _ (fun k _ => hF j k)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      calc
        _ = (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q)) *
            (∑ j ∈ range M, ∑ k ∈ range N,
              (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
                (logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [mul_sum]
          apply sum_congr rfl
          intro k hk
          ring
        _ = _ := by rw [periodicNormalized_rectangle_eq a]; ring

set_option maxHeartbeats 800000 in
theorem periodicSmoothRectangle_fourier_integrable (Y : ℝ) (q : ℕ+) (A B : ℤ) (M N : ℕ) :
    Integrable (fun t : ℝ => (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      star (periodicRectangle a q A B M N (-(t / 2)))) := by
  have hF (j k : ℕ) : Integrable (fun t : ℝ =>
      (a.coeff (A+j) * star (a.coeff (B+k)) * positiveKloostermanCoefficient q (A + (j : ℤ)) (B + (k : ℤ))) *
        (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
          logPhase (t / 2) ((A : ℝ) + j) * logPhase (t / 2) ((B : ℝ) + k))) :=
    (phi_fourier_integrable Y q ((A : ℝ) + j) ((B : ℝ) + k)).const_mul _
  apply (integrable_finsetSum (range M) (fun j _ => integrable_finsetSum (range N) (fun k _ => hF j k))).congr
  apply Filter.Eventually.of_forall
  intro t
  simpa only [mul_assoc] using periodicNormalized_rectangle_factor a q A B M N (t / 2)
    (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q))

set_option maxHeartbeats 800000 in
def periodicRectangleFrequency (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) (t : ℝ) : ℂ :=
  (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
    star (periodicRectangle a q A B M N (-(t / 2)))

set_option maxHeartbeats 800000 in
theorem periodicRectangleFrequency_norm (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    ‖periodicRectangleFrequency a q Y A B M N t‖ = ((q : ℕ) : ℝ)⁻¹ * ‖Tests.densityFourierDensity t‖ *
      ‖periodicRectangle a q A B M N (-(t / 2))‖ := by
  simp only [periodicRectangleFrequency, norm_mul, norm_inv, Complex.norm_natCast, unitPhase_norm, norm_star, mul_one]

set_option maxHeartbeats 800000 in
theorem periodicSmooth_mean_integrand_integrable (Y : ℝ) (q : ℕ+) (A B : ℤ) (M N : ℕ) :
    Integrable (fun t : ℝ => ‖Tests.densityFourierDensity t‖ *
      ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
        ‖periodicRectangle a q A B M N (-(t / 2))‖)) := by
  have h := (periodicSmoothRectangle_fourier_integrable a Y q A B M N).norm.const_mul
    (((q : ℕ).divisors.card : ℝ))
  apply h.congr
  apply Filter.Eventually.of_forall
  intro t
  have he := periodicRectangleFrequency_norm a q Y A B M N t
  change (((q : ℕ).divisors.card : ℝ)) * ‖periodicRectangleFrequency a q Y A B M N t‖ = _
  rw [he]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
theorem periodicSmooth_rectangle_norm_integral {Y : ℝ} (hY : 0 < Y) (q : ℕ+) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) :
    (((q : ℕ).divisors.card : ℝ)) * ‖periodicSmoothRectangle a q Y A B M N‖ ≤
      ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖periodicRectangle a q A B M N (-(t / 2))‖) := by
  rw [periodicSmoothRectangle_fourier a hY q hA hB M N]
  calc
    _ ≤ (((q : ℕ).divisors.card : ℝ)) *
        (∫ t : ℝ, ‖periodicRectangleFrequency a q Y A B M N t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
    _ = ∫ t : ℝ, (((q : ℕ).divisors.card : ℝ)) * ‖periodicRectangleFrequency a q Y A B M N t‖ :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (((q : ℕ).divisors.card : ℝ)) * ‖periodicRectangleFrequency a q Y A B M N t‖ =
        ‖Tests.densityFourierDensity t‖ *
          ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
            ‖periodicRectangle a q A B M N (-(t / 2))‖)
      rw [periodicRectangleFrequency_norm a]
      simp only [div_eq_mul_inv]
      ring

set_option maxHeartbeats 800000 in
theorem periodicComplete_smooth_rectangle_mean {Y : ℝ} (hY : 0 < Y) {K : ℕ} (hK : 0 < K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ positiveLevelRange K, (((q : ℕ).divisors.card : ℝ)) *
      ‖periodicSmoothRectangle a q Y A B M N‖) ≤ (10 : ℝ) ^ (15 : ℕ) * rectangleBudget K M N := by
  have hI := integrable_finsetSum (positiveLevelRange K)
    (fun q _ => periodicSmooth_mean_integrand_integrable a Y q A B M N)
  have hBudget := rectangleBudget_nonneg hK M N
  have hR : Integrable (fun t : ℝ => ‖Tests.densityFourierDensity t‖ * (1 + |t|) ^ 2 * rectangleBudget K M N) := by
    apply (Tests.densityFourierDensity_second_integrable.mul_const (rectangleBudget K M N)).congr
    apply Filter.Eventually.of_forall
    intro t
    ring
  calc
    _ ≤ ∑ q ∈ positiveLevelRange K, ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖periodicRectangle a q A B M N (-(t / 2))‖) :=
      sum_le_sum (fun q _ => periodicSmooth_rectangle_norm_integral a hY q hA hB M N)
    _ = ∫ t : ℝ, ∑ q ∈ positiveLevelRange K, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖periodicRectangle a q A B M N (-(t / 2))‖) :=
      (integral_finsetSum _ (fun q _ => periodicSmooth_mean_integrand_integrable a Y q A B M N)).symm
    _ ≤ ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ * (1 + |t|) ^ 2 * rectangleBudget K M N := by
      apply integral_mono hI hR
      intro t
      change (∑ q ∈ positiveLevelRange K, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖periodicRectangle a q A B M N (-(t / 2))‖)) ≤ _
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left
        (rectangle_frequency_bound a hK hA hB M N t hM hN) (norm_nonneg (Tests.densityFourierDensity t))
      convert h using 1; ring
    _ = rectangleBudget K M N * ∫ t : ℝ, (1 + |t|) ^ 2 * ‖Tests.densityFourierDensity t‖ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      ring
    _ ≤ rectangleBudget K M N * (10 : ℝ) ^ (15 : ℕ) :=
      mul_le_mul_of_nonneg_left Tests.densityFourierDensity_second_moment_le hBudget
    _ = _ := by ring

set_option maxHeartbeats 800000 in
def periodicPhysicalRectangle (q : ℕ+) (Y : ℝ) (I : Finset ℤ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, (a.coeff n * star (a.coeff m) * positiveKloostermanCoefficient q n m) *
    (Tests.phi Y (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (q : ℝ)) : ℂ)

set_option maxHeartbeats 800000 in
theorem periodicSourceGeometry_eq_rectangles {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (hIP : InWindow I P) :
    sourceGeometry hY L I a.coeff (fun n hnI => (hn n hnI).ne') =
      ∑ p ∈ (positiveLevelRange ⌊9 * L⌋₊) ×ˢ (sourceExchangeLevels L P Y),
        Tests.levelWeight (Real.log ((p.1 : ℝ) / L)) * periodicPhysicalRectangle a (p.1 * p.2) Y I := by
  classical
  unfold sourceGeometry physicalBilinear
  rw [sum_product]
  apply sum_congr rfl
  intro l hl
  simp only [mul_sum]
  have he (n m : I) := weighted_physical_sum_eq hL hP hY l (hn n n.property) (hn m m.property)
    (hIP n n.property).1 (hIP n n.property).2 (hIP m m.property).1 (hIP m m.property).2
  have he' (n m : I) :
      Tests.levelWeight (Real.log ((l : ℝ) / L)) *
        (star (a.coeff m) * a.coeff n *
          ordinaryPhysicalGeometricSum (l : ℕ) (hn n n.property).ne' (hn m m.property).ne'
            (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (Tests.logTest Y hY).physical) =
      ∑ c ∈ sourceExchangeLevels L P Y,
        star (a.coeff m) * a.coeff n *
          (Tests.levelWeight (Real.log ((l : ℝ) / L)) * levelKloostermanCoefficient l c n m *
            (Tests.logTest Y hY).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) := by
    rw [mul_left_comm,he n m,mul_sum]
  simp_rw [he']
  conv_lhs =>
    arg 2
    ext n
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  unfold periodicPhysicalRectangle
  simp only [mul_sum]
  rw [← sum_coe_sort I]
  apply sum_congr rfl
  intro n hnI
  rw [← sum_coe_sort I]
  apply sum_congr rfl
  intro m hmI
  rw [Tests.logTest_physical]
  simp only [levelKloostermanCoefficient, SpectralProbe.levelKloostermanCoefficient,
    PNat.mul_coe, Nat.cast_mul]
  ring

set_option maxHeartbeats 800000 in
theorem periodicNorm_sourceGeometry_le_product_divisors {L P Y : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y) (I : Finset ℤ)
    (hn : ∀ n∈I,0<n) (hIP : InWindow I P) :
    ‖sourceGeometry hY L I a.coeff (fun n hnI => (hn n hnI).ne')‖ ≤
      ∑ q∈positiveLevelRange ⌈1000000*(P*Y)⌉₊,
        ((q : ℕ).divisors.card : ℝ)*‖periodicPhysicalRectangle a q Y I‖ := by
  rw [periodicSourceGeometry_eq_rectangles a hL hP hY I hn hIP]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p∈(positiveLevelRange ⌊9*L⌋₊) ×ˢ sourceExchangeLevels L P Y,
        ‖periodicPhysicalRectangle a (p.1*p.2) Y I‖ := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul,Tests.levelWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Tests.levelWeightReal_bounds _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (Tests.levelWeightReal_bounds _).2
    _ ≤ _ := SpectralProbe.TwoExchange.sum_product_levels_le_divisors _ _ _
      (fun q=>‖periodicPhysicalRectangle a q Y I‖)
      (source_product_moduli_bound hL hP (zero_lt_one.trans_le hY)) (fun _ _=>norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem periodicPhysicalRectangle_Icc_eq_smoothRectangle (q : ℕ+) (Y : ℝ) (A B : ℤ) :
    periodicPhysicalRectangle a q Y (Icc A B)=
      periodicSmoothRectangle a q Y A A (Icc A B).card (Icc A B).card := by
  unfold periodicPhysicalRectangle periodicSmoothRectangle
  rw [Int.card_Icc,Int.Icc_eq_finset_map]
  simp only [sum_map,Function.Embedding.trans_apply,Nat.castEmbedding_apply,
    addLeftEmbedding_apply,Int.cast_add,Int.cast_natCast]

set_option maxHeartbeats 800000 in
theorem periodicNorm_sourceGeometry_initial_Icc {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {A B : ℤ} (hab : A≤B) (hIP : InWindow (Icc A B) P)
    (hn : ∀ n∈Icc A B,0<n) :
    ‖sourceGeometry hY L (Icc A B) a.coeff (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  let M := (Icc A B).card
  let K := initialModulus P Y
  have hK : 0<K := initialModulus_pos hP hY
  have hbox := Icc_rectangle_dyadic (zero_lt_one.trans_le hP) hab hIP
  have hm := periodicComplete_smooth_rectangle_mean a (zero_lt_one.trans_le hY) hK hbox.1 hbox.1 M M hbox.2 hbox.2
  have hg := periodicNorm_sourceGeometry_le_product_divisors a (zero_lt_one.trans_le hL)
    (zero_lt_one.trans_le hP) hY (Icc A B) hn hIP
  simp only [periodicPhysicalRectangle_Icc_eq_smoothRectangle] at hg
  have hstart : ‖sourceGeometry hY L (Icc A B) a.coeff (fun n hnI => (hn n hnI).ne')‖ ≤
      (10 : ℝ)^15*rectangleBudget K M M := hg.trans hm
  have hM : (M : ℝ)≤2*P := interval_card_le hP ⟨A,B,rfl⟩ hIP
  calc
    _ ≤ (10 : ℝ)^15*(4*(divisorMaximum K : ℝ)*(divisorMaximum (5*K^2) : ℝ)*
        ((M : ℝ)*M+K)*(1+Real.log K)^2) :=
      hstart.trans (mul_le_mul_of_nonneg_left (rectangleBudget_bound hK M M) (by positivity))
    _ ≤ _ := initial_rectangle_budget_absorption hL hP hY hM

set_option maxHeartbeats 800000 in
theorem periodicNorm_sourceGeometry_initial {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n) :
    ‖sourceGeometry hY L I a.coeff (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  obtain ⟨A,B,rfl⟩ := hI
  by_cases hab : A≤B
  · exact periodicNorm_sourceGeometry_initial_Icc a hL hP hY hab hIP hn
  · have he : Icc A B=∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    have hz : sourceGeometry hY L (Icc A B) a.coeff (fun n hnI => (hn n hnI).ne')=0 := by
      unfold sourceGeometry physicalBilinear
      apply Finset.sum_eq_zero
      intro l hl
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro n hnI
      have hh := Finset.mem_Icc.mp n.property
      omega
    rw [hz,norm_zero]
    have hC := initialConstant_pos
    positivity

end
end Chen1715.Li.Row

end PartLiSmooth
