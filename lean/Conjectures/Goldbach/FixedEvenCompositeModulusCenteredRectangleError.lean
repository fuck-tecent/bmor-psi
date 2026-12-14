import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section

private def rectHit (A : ℤ) (d n m : ℕ) : ℝ :=
  if (d:ℤ) ∣ ((n:ℤ)*m-A) then 1 else 0

private def rectU (d n m : ℕ) : ℝ :=
  if (n*m).Coprime d then (d.totient:ℝ)⁻¹ else 0

private def rectL (A : ℤ) (q s n m : ℕ) : ℝ :=
  rectHit A (q*s) n m - rectU (q*s) n m -
  (if n.Coprime s then rectHit A (q*s) n m - rectHit A q n m/(s:ℝ) else 0) -
  (rectHit A q n m - rectU q n m)/(s:ℝ)

private def rectMark (s n : ℕ) : ℝ := if s ∣ n then 1 else 0

private theorem rectMark_nonneg (s n : ℕ) : 0 ≤ rectMark s n := by
  unfold rectMark
  split <;> norm_num

private theorem rectUnit {q s d n m : ℕ} {A : ℤ}
    (hA : Int.gcd A ((q*s:ℕ):ℤ) = 1) (hd : d ∣ q*s)
    (h : (d:ℤ) ∣ ((n:ℤ)*m-A)) : n.Coprime d := by
  have hg : ((n.gcd d:ℕ):ℤ) ∣ (d:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hn : ((n.gcd d:ℕ):ℤ) ∣ (n:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have ha := (dvd_sub_right (dvd_mul_of_dvd_left hn (m:ℤ))).mp (dvd_trans hg h)
  have hh := Int.dvd_gcd ha (dvd_trans hg (Int.natCast_dvd_natCast.mpr hd))
  rw [hA] at hh
  exact Nat.eq_one_of_dvd_one hh

private theorem rectHits {q s : ℕ} {A : ℤ} (hA : Int.gcd A ((q*s:ℕ):ℤ) = 1)
    (K n : ℕ) : (∑ m ∈ Icc 1 K, rectHit A q n m) ≤ (K:ℝ)/q + 1 := by
  let T := (Icc 1 K).filter (fun m : ℕ => (q:ℤ) ∣ ((n:ℤ)*m-A))
  have hc : T.card ≤ (range (K/q+1)).card := by
    apply card_le_card_of_injOn (fun m => m/q)
    · intro m hm
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hm).1).2))
    · intro i hi j hj hij
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hj).2
      have hu := rectUnit hA (dvd_mul_right q s) h1
      have hm : n*i ≡ n*j [MOD q] := by
        apply Nat.modEq_iff_dvd.mpr
        rw [Int.natCast_mul,Int.natCast_mul,← sub_sub_sub_cancel_right _ _ A]
        exact dvd_sub h2 h1
      have hr : i % q = j % q := Nat.ModEq.cancel_left_of_coprime hu.symm hm
      change i/q = j/q at hij
      calc
        i = i % q + q*(i/q) := (Nat.mod_add_div i q).symm
        _ = j % q + q*(j/q) := by rw [hr,hij]
        _ = j := Nat.mod_add_div j q
  rw [card_range] at hc
  unfold rectHit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (T.card:ℝ) ≤ _
  exact (show (T.card:ℝ) ≤ (↑(K/q:ℕ):ℝ) + 1 by exact_mod_cast hc).trans
    (add_le_add_left Nat.cast_div_le _)

private theorem rectMarks (s H : ℕ) :
    (∑ n ∈ Icc 1 H, rectMark s n) ≤ (H:ℝ)/s := by
  have hs : (Icc 1 H).filter (fun n => s ∣ n) =
      (range H.succ).filter (fun n => n ≠ 0 ∧ s ∣ n) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  unfold rectMark
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hs,Nat.card_multiples']
  exact Nat.cast_div_le

private theorem rectSplit {q s : ℕ} {A : ℤ} (hs : s.Prime)
    (hA : Int.gcd A ((q*s:ℕ):ℤ) = 1) (n m : ℕ) :
    rectL A q s n m = (rectU q n m/(s:ℝ) - rectU (q*s) n m)
      - rectMark s n * rectHit A q n m/(s:ℝ) := by
  unfold rectL rectMark
  by_cases h : s ∣ n
  · have hc : ¬n.Coprime s := fun h' => (hs.coprime_iff_not_dvd.mp h'.symm) h
    have hz : rectHit A (q*s) n m = 0 := by
      unfold rectHit
      refine ite_eq_right ?_
      intro he
      exact hc ((rectUnit hA (dvd_refl _) he).of_dvd_right (dvd_mul_left _ _))
    rw [ite_eq_right hc,ite_eq_left h,hz]
    ring
  · have hc := (hs.coprime_iff_not_dvd.mpr h).symm
    rw [ite_eq_left hc,ite_eq_right h]
    ring

private theorem rectZero {q s : ℕ} {A : ℤ} (hs : s.Prime)
    (hA : Int.gcd A ((q*s:ℕ):ℤ) = 1) (hsq : s ∣ q) (n m : ℕ) :
    rectL A q s n m = 0 := by
  have hz : rectMark s n * rectHit A q n m = 0 := by
    by_cases h : s ∣ n
    · have hc : ¬n.Coprime s := fun h' => (hs.coprime_iff_not_dvd.mp h'.symm) h
      have he : ¬ (q:ℤ) ∣ ((n:ℤ)*m-A) :=
        fun he => hc ((rectUnit hA (dvd_mul_right q s) he).of_dvd_right hsq)
      simp [rectHit,he]
    · simp [rectMark,h]
  have htot : (q*s).totient = s*q.totient := by
    rw [Nat.mul_comm q s,Nat.totient_mul_of_dvd hsq]
  have hcop : (n*m).Coprime (q*s) ↔ (n*m).Coprime q := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.left,fun h => ⟨h,h.of_dvd_right hsq⟩⟩
  rw [rectSplit hs hA,hz]
  unfold rectU
  simp only [hcop,htot,Nat.cast_mul]
  split <;> simp [div_eq_mul_inv,mul_comm]

private theorem rectDensity {q s : ℕ} (hq : 0 < q) (hs : s.Prime) (hsq : ¬ s ∣ q)
    (n m : ℕ) :
    |rectU q n m/(s:ℝ) - rectU (q*s) n m| ≤
      1/((s:ℝ)*((s:ℝ)-1)*q.totient) +
      (rectMark s n + rectMark s m)*(1/((s:ℝ)*q.totient)) := by
  have hp : (1:ℝ) < s := by exact_mod_cast hs.one_lt
  have hs0 : (0:ℝ) < s := zero_lt_one.trans hp
  have hs1 : (0:ℝ) < (s:ℝ)-1 := sub_pos.mpr hp
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h0 := rectMark_nonneg s n
  have h1 := rectMark_nonneg s m
  by_cases hc : (n*m).Coprime q
  · by_cases hu : (n*m).Coprime s
    · have hqs := Nat.coprime_mul_iff_right.mpr ⟨hc,hu⟩
      have ht' : ((q*s).totient:ℝ) = (q.totient:ℝ)*((s:ℝ)-1) := by
        rw [Nat.totient_mul (hs.coprime_iff_not_dvd.mpr hsq).symm,
          Nat.totient_prime hs,Nat.cast_mul,Nat.cast_sub hs.one_le,Nat.cast_one]
      unfold rectU
      rw [ite_eq_left hc,ite_eq_left hqs,ht']
      have he : (q.totient:ℝ)⁻¹ / (s:ℝ) - ((q.totient:ℝ)*((s:ℝ)-1))⁻¹ =
          -(1/((s:ℝ)*((s:ℝ)-1)*q.totient)) := by field_simp; ring
      rw [he,abs_neg,abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    · have hqs : ¬(n*m).Coprime (q*s) := fun h => hu (Nat.coprime_mul_iff_right.mp h).2
      have hd : s ∣ n*m := by
        by_contra h
        exact hu (hs.coprime_iff_not_dvd.mpr h).symm
      have hmark : 1 ≤ rectMark s n + rectMark s m := by
        rcases hs.dvd_mul.mp hd with hn|hm
        · have he : rectMark s n = 1 := ite_eq_left hn
          linarith
        · have he : rectMark s m = 1 := ite_eq_left hm
          linarith
      unfold rectU
      rw [ite_eq_left hc,ite_eq_right hqs,sub_zero,abs_of_nonneg (by positivity)]
      calc
        _ = 1/((s:ℝ)*q.totient) := by ring
        _ ≤ (rectMark s n + rectMark s m)*(1/((s:ℝ)*q.totient)) :=
          le_mul_of_one_le_left (by positivity) hmark
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hqs : ¬(n*m).Coprime (q*s) := fun h => hc (Nat.coprime_mul_iff_right.mp h).1
    unfold rectU
    rw [ite_eq_right hc,ite_eq_right hqs,zero_div,sub_zero,abs_zero]
    positivity

private theorem rectPoint {q s : ℕ} {A : ℤ} (hq : 0 < q) (hs : s.Prime)
    (hA : Int.gcd A ((q*s:ℕ):ℤ) = 1) (hsq : ¬ s ∣ q)
    {a b : ℕ → ℂ} (hw : ∀ n, ‖a n‖ ≤ 1 ∧ ‖b n‖ ≤ 1) (n m : ℕ) :
    ‖a n*b m*(rectL A q s n m : ℂ)‖ ≤
      rectMark s n * rectHit A q n m / (s:ℝ) +
      1/((s:ℝ)*((s:ℝ)-1)*q.totient) +
      (rectMark s n + rectMark s m)*(1/((s:ℝ)*q.totient)) := by
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hw' : ‖a n‖ * ‖b m‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) (hw n).1).trans (hw m).2
  refine (mul_le_of_le_one_left (abs_nonneg _) hw').trans ?_
  rw [rectSplit hs hA]
  have h0 := rectMark_nonneg s n
  have hh : 0 ≤ rectHit A q n m := by unfold rectHit; split <;> norm_num
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ rectMark s n * rectHit A q n m / (s:ℝ) by positivity)]
  linarith only [rectDensity hq hs hsq n m]

private theorem rectRow {q s : ℕ} {A : ℤ} (hq : 0 < q) (hs : s.Prime)
    (hA : Int.gcd A ((q*s:ℕ):ℤ) = 1) (hsq : ¬ s ∣ q)
    {a b : ℕ → ℂ} (hw : ∀ n, ‖a n‖ ≤ 1 ∧ ‖b n‖ ≤ 1) (K n : ℕ) :
    ‖∑ m ∈ Icc 1 K, a n*b m*(rectL A q s n m : ℂ)‖ ≤
      rectMark s n * ((K:ℝ)/q + 1) / (s:ℝ) +
      (K:ℝ)*(1/((s:ℝ)*((s:ℝ)-1)*q.totient)) +
      ((K:ℝ)*rectMark s n + (K:ℝ)/s)*(1/((s:ℝ)*q.totient)) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun m _ => rectPoint hq hs hA hsq hw n m)).trans ?_)
  simp only [sum_add_distrib,← sum_div,← mul_sum,← sum_mul,sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  refine add_le_add (add_le_add ?_ (le_of_eq (by ring))) ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rectHits hA K n) (rectMark_nonneg s n)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (rectMarks s K)) (by positivity)

theorem Conjectures.Goldbach.FixedEvenCompositeModulusCenteredRectangleError : (
by
  classical
  exact ∀ (q s H K : ℕ) (A : ℤ) (a b : ℕ → ℂ),
    0 < q → s.Prime → Int.gcd A ((q*s : ℕ) : ℤ) = 1 →
    (∀ n, ‖a n‖ ≤ 1 ∧ ‖b n‖ ≤ 1) →
    let hit := fun (d n m : ℕ) => if (d : ℤ) ∣ ((n : ℤ)*m-A) then (1 : ℝ) else 0
    let U := fun (d n m : ℕ) => if Nat.Coprime (n*m) d then (d.totient : ℝ)⁻¹ else 0
    let L := fun (n m : ℕ) =>
      hit (q*s) n m-U (q*s) n m -
      (if Nat.Coprime n s then hit (q*s) n m-hit q n m/(s : ℝ) else 0) -
      (hit q n m-U q n m)/(s : ℝ)
    ‖∑ n ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 K, a n*b m*(L n m : ℂ)‖ ≤
      if s ∣ q then 0 else
        (H : ℝ)/(s : ℝ)*((K : ℝ)/(q : ℝ)+1)/(s : ℝ) +
        (H : ℝ)*(K : ℝ)/((s : ℝ)*((s : ℝ)-1)*(q.totient : ℝ)) +
        2*(H : ℝ)*(K : ℝ)/((s : ℝ)^2*(q.totient : ℝ))
) := by
  classical
  intro q s H K A a b hq hs hA hw
  dsimp only
  change ‖∑ n ∈ Icc 1 H, ∑ m ∈ Icc 1 K, a n*b m*(rectL A q s n m : ℂ)‖ ≤ _
  split
  · rename_i hsq
    simp [rectZero hs hA hsq]
  · rename_i hsq
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => rectRow hq hs hA hsq hw K n)).trans ?_)
    simp only [sum_add_distrib,← sum_div,← mul_sum,← sum_mul,sum_const,
      Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    have hm := rectMarks s H
    refine add_le_add (add_le_add ?_ (le_of_eq (by ring))) ?_
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (K:ℝ)/q + 1))
        (Nat.cast_nonneg s)
    · refine (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) K)) le_rfl)
        (by positivity : 0 ≤ 1/((s:ℝ)*q.totient))).trans_eq ?_
      ring
