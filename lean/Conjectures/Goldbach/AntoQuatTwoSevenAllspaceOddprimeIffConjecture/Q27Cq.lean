import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Gauss
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Coeff

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Cq.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27

open Finset Q27MaxCore
open scoped Classical

private lemma paD (P : Params) (p : ℕ) (hp : p.Prime) (hd : p ∣ P.A) : p ∣ P.D :=
  P.hsupp p hp (dvd_mul_of_dvd_right hd _)

private lemma intUnit (n : ℕ) (x : ℤ) :
    IsUnit (x : ZMod n) ↔ n.Coprime x.natAbs := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

private lemma unitRed (B D q : ℕ) (c n : ℤ) (hc : D.Coprime c.natAbs)
    (hb : ∀ p, Nat.Prime p → p ∣ B → p ∣ D) :
    IsUnit ((c + D*n : ℤ) : ZMod (B*q)) ↔ IsUnit ((c : ZMod q) + D * (n : ZMod q)) := by
  have h : B.Coprime (c + D*n).natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hd he
    have hv := hb _ hp hd
    have hx : (p : ℤ) ∣ c + D*n := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he)
    have hy : (p : ℤ) ∣ D*n := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hv) _
    have hz : (p : ℤ) ∣ c := (dvd_add_left hy).mp hx
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hv
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz)) hc
  rw [intUnit, Nat.coprime_mul_iff_left, and_iff_right h, ← intUnit]
  push_cast
  rfl

variable {q : ℕ} [NeZero q]

lemma totient_DA (P : Params) :
    (P.D*P.A*q).totient = P.A * (P.D*q).totient := by
  have hd : 0 < P.D*q := Nat.mul_pos P.hD (NeZero.pos q)
  have he : (P.D * P.A * q).primeFactors = (P.D*q).primeFactors := by
    rw [show P.D*P.A*q = (P.D*q)*P.A by ring,
      Nat.primeFactors_mul hd.ne' P.hA.ne', Finset.union_eq_left]
    intro p hp
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp', dvd_mul_of_dvd_left (paD P p hp' hd') _, hd.ne'⟩
  have h := Nat.totient_mul_prod_primeFactors (P.D * P.A * q)
  rw [he] at h
  apply Nat.mul_right_cancel (show 0 < ∏ p ∈ (P.D*q).primeFactors, p from
    Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos))
  rw [h, mul_assoc P.A, Nat.totient_mul_prod_primeFactors]
  ring

lemma e_eq_std (a : ℕ) (n : ℤ) :
    Q27MaxCore.e ((a:ℝ) * (n:ℝ) / (q:ℝ)) = ZMod.stdAddChar ((a:ZMod q) * (n:ZMod q)) := by
  rw [show (a:ZMod q) * (n:ZMod q) = ((a*n : ℤ) : ZMod q) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold Q27MaxCore.e
  push_cast
  congr 1
  ring

lemma sum_range_zmod (f : ZMod q → ℂ) :
    (∑ i ∈ range q, f i) = ∑ i : ZMod q, f i := by
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.val_lt
  · exact fun _ _ _ _ he => ZMod.val_injective q he
  · intro i hi
    exact ⟨(i : ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro i _
    rw [ZMod.natCast_zmod_val]

lemma sum_range_units (f : ℕ → ℂ) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q).val)
  · intro a _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime a⟩
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective q he)
  · intro a ha
    obtain ⟨hr,hc⟩ := mem_filter.mp ha
    obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hc
    exact ⟨u,mem_univ _, by rw [hu,ZMod.val_natCast_of_lt (mem_range.mp hr)]⟩
  · exact fun _ _ => rfl

lemma gsum_spec (W : QuadParams) (b : ℤ) (a : ℕ) :
    W.Gsum b a q = quadComplete (W.A : ZMod q) b a := by
  unfold QuadParams.Gsum quadComplete
  rw [← sum_range_zmod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e_eq_std]
  simp only [QuadParams.fInt, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

private lemma phase_split (P : Params) (a i j : ℕ) :
    e ((a:ℝ) / q * ((P.g j:ℝ) - (i:ℝ))) =
      ZMod.stdAddChar ((a:ZMod q)*((P.d:ZMod q)*(j:ZMod q)^2+(P.bt:ZMod q)*(j:ZMod q))) *
      ZMod.stdAddChar (-(a:ZMod q)*(i:ZMod q)) := by
  rw [show (a:ℝ) / q * ((P.g j:ℝ) - (i:ℝ)) =
    (a:ℝ) * ((P.g j - i : ℤ):ℝ) / q by push_cast; ring,
    e_eq_std, ← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  unfold Params.g
  push_cast
  ring

private lemma phasesNF (a b c : ℂ) (X Y : Prop) [Decidable X] [Decidable Y] [Decidable (X ∧ Y)] :
    a * b * (if Y then c else 0) * (if X then c else 0) =
      c^2 * (a * (if X ∧ Y then b else 0)) := by
  by_cases h : X <;> by_cases h' : Y <;> simp [h,h']
  ring

lemma M_spec (P : Params) (a : ℕ) :
    M P q a = ((P.D:ℂ)/(P.D*q).totient)^2 *
      ∑ t : ZMod q, ZMod.stdAddChar ((a:ZMod q)*((P.d:ZMod q)*t^2+(P.bt:ZMod q)*t)) *
          primeComplete P t (-(a:ZMod q)) := by
  have hA : (P.A:ℂ) ≠ 0 := by exact_mod_cast P.hA.ne'
  have hφ : ((P.D:ℂ)*P.A)/(P.D*P.A*q).totient = (P.D:ℂ)/(P.D*q).totient := by
    rw [totient_DA, Nat.cast_mul, mul_comm (P.D:ℂ), mul_div_mul_left _ _ hA]
  unfold M
  rw [Finset.sum_comm, ← sum_range_zmod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold primeComplete
  rw [← sum_range_zmod, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := unitRed P.D P.D q P.c i P.hcop (fun _ _ h => h)
  have h2 := unitRed (P.D*P.A) P.D q P.c' (i-P.A*(j:ℤ)) P.hcop'
    (fun p hp hd => (hp.dvd_mul.mp hd).elim id (paD P p hp))
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h1 h2
  simp only [phase_split (q:=q), hφ, h1, h2]
  exact phasesNF _ _ _ _ _

lemma cq_spec (P : Params) (w : ℕ → ℤ → ℂ) :
    (P.plan w).cq (M P) q =
      ((P.D : ℂ) / P.D.totient)^2 * arcCoeff P q := by
  rw [QuadParams.cq, sum_range_units, arcCoeff_spec, Finset.sum_comm
    (s := (Finset.univ : Finset (ZMod q))) (t := (Finset.univ : Finset (ZMod q)ˣ)),
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [gsum_spec, ZMod.natCast_zmod_val, QuadParams.b₁, QuadParams.trip, QuadParams.trip4,
    QuadParams.A, Params.plan, Int.cast_one]
  by_cases h : q.Coprime P.D
  · rw [M_spec, Nat.totient_mul h.symm, Nat.cast_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_div,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ZMod.natCast_zmod_val]
    unfold arcNumerator
    ring
  · have hz (t : ZMod q) : arcNumerator P t k = 0 :=
      arcNumerator_bad P t k k.isUnit (.inl h)
    simp only [firstGauss_zero P k k.isUnit h, hz, Finset.sum_const_zero,
      zero_div, zero_mul, mul_zero]

theorem cq_lower (P : Params) (w : ℕ → ℤ → ℂ) (Q : ℕ) (hQ : 1 ≤ Q) :
    (1/2 : ℝ) ≤ (∑ q ∈ Icc 1 Q, (P.plan w).cq (M P) q).re := by
  let s : ℝ := P.D / (P.D.totient : ℝ)
  have hs : 1 ≤ s := (one_le_div (show (0:ℝ) < (P.D.totient:ℝ) by
    exact_mod_cast Nat.totient_pos.mpr P.hD)).mpr (by exact_mod_cast Nat.totient_le P.D)
  have he : (∑ q ∈ Icc 1 Q, (P.plan w).cq (M P) q) =
      ((s^2:ℝ):ℂ) * (∑ q ∈ Icc 1 Q, arcCoeff P q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : NeZero n := ⟨by have := (mem_Icc.mp hn).1; omega⟩
    rw [cq_spec]
    dsimp only [s]
    push_cast
    rfl
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp := majorSeries_pos P Q hQ
  exact (le_trans (by norm_num : (1/2:ℝ) ≤ 9997/10000) hp).trans
    (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hs))

theorem cq_eventually (P : Params) (w : ℕ → ℤ → ℂ) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (1/2 : ℝ) ≤ (∑ q ∈ Icc 1 (Qcut T), (P.plan w).cq (M P) q).re := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with T hT
  apply cq_lower
  unfold Qcut
  apply Nat.le_floor
  rw [Nat.cast_one]
  apply one_le_pow₀
  unfold L
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  linarith [Real.exp_one_lt_d9, show (2:ℝ) ≤ T by exact_mod_cast hT]

end Q27
