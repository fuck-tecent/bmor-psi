import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Mathlib
import Mathlib.Data.ZMod.QuotientRing

/- Dec12RowEuler.  -/
section
open Finset Filter
namespace HalfGapEuler

noncomputable def momentWeight (k p : ℕ) : ℝ := correction p ^ k - 1

theorem momentWeight_bounds {p : ℕ} (hp : 5 ≤ p) (k : ℕ) :
    0 ≤ momentWeight k p ∧ momentWeight k p ≤ 5 * 3^k / (p : ℝ) := by
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : (0 : ℝ) < p := by linarith
  have hl := one_le_correction hp
  have hu : correction p ≤ 2 := by
    unfold correction
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hd : correction p - 1 ≤ 5 / (p : ℝ) := by
    unfold correction
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    field_simp
    linarith
  unfold momentWeight
  refine ⟨sub_nonneg.mpr (one_le_pow₀ hl), ?_⟩
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    have h3 : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    calc
      _ = correction p * (correction p ^ k - 1) + (correction p - 1) := by
        rw [pow_succ]; ring
      _ ≤ 2 * (5 * 3^k / (p:ℝ)) + 5 / (p:ℝ) := by
        exact add_le_add (mul_le_mul hu ih (sub_nonneg.mpr (one_le_pow₀ hl)) (by norm_num)) hd
      _ ≤ _ := by rw [pow_succ]; field_simp; linarith

theorem Z_pow_divisor_sum (X k m : ℕ) :
    Z X m ^ k = ∑ T ∈ (primeSupport X 0).powerset,
      if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, momentWeight k p else 0 := by
  have hs : (primeSupport X 0).powerset.filter (fun T => (∏ p ∈ T, p) ∣ m) =
      (primeSupport X m).powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hT, hd⟩ p hp
      obtain ⟨hl,hu,hr,_⟩ := mem_primeSupport.mp (hT hp)
      exact mem_primeSupport.mpr ⟨hl,hu,hr,(dvd_prod_of_mem id hp).trans hd⟩
    · intro hT
      constructor
      · intro p hp
        obtain ⟨hl,hu,hr,_⟩ := mem_primeSupport.mp (hT hp)
        exact mem_primeSupport.mpr ⟨hl,hu,hr,dvd_zero _⟩
      · exact (HalfGapDivisors.prod_dvd_iff T m
          (fun _ hp => (mem_primeSupport.mp (hT hp)).2.2.1)).mpr
            (fun _ hp => (mem_primeSupport.mp (hT hp)).2.2.2)
  rw [← sum_filter,hs,← prod_one_add]
  unfold Z momentWeight
  rw [← prod_pow]
  simp

theorem momentWeight_rankin (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      ∑ T ∈ (primeSupport X 0).powerset, (∏ p ∈ T, momentWeight k p) /
        ((∏ p ∈ T, p : ℕ):ℝ)^(1/4:ℝ) ≤ C := by
  let A := (5:ℝ)*3^k
  let b (p : ℕ) := momentWeight k p / (p:ℝ)^(1/4:ℝ)
  have ha : 0 < A := by dsimp [A]; positivity
  refine ⟨Real.exp (A * ∑' n : ℕ, (n:ℝ)^(-(5/4):ℝ)), Real.exp_pos _, ?_⟩
  intro X
  let P := primeSupport X 0
  have hb (p : ℕ) (hp : p ∈ P) : 0 ≤ b p ∧ b p ≤ A * (p:ℝ)^(-(5/4):ℝ) := by
    have hp5 := (mem_primeSupport.mp hp).1
    have h₀ : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    obtain ⟨hl,hu⟩ := momentWeight_bounds hp5 k
    refine ⟨div_nonneg hl (by positivity), ?_⟩
    apply (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (p:ℝ)^(1/4:ℝ))).trans
    rw [show (-(5/4):ℝ) = -1-1/4 by norm_num, Real.rpow_sub h₀, Real.rpow_neg_one]
    dsimp only [A]
    exact le_of_eq (by ring)
  have hm := sum_le_sum (s:=P) (fun p hp => (hb p hp).2)
  have ht : ∑ p ∈ P, b p ≤ A * ∑' n : ℕ, (n:ℝ)^(-(5/4):ℝ) := by
    rw [← tsum_mul_left]
    exact hm.trans (((Real.summable_nat_rpow.mpr
      (by norm_num : (-(5/4):ℝ) < -1)).mul_left A).sum_le_tsum P (fun n _ => by positivity))
  let q : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^(1/4:ℝ)
    map_one' := by simp
    map_mul' := fun a b => by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] }
  calc
    _ = ∏ p ∈ P, (1 + b p) := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro T _
      change (∏ p ∈ T, momentWeight k p) / q (∏ p ∈ T, p) =
        ∏ p ∈ T, momentWeight k p / q p
      rw [map_prod,prod_div_distrib]
    _ ≤ ∏ p ∈ P, Real.exp (b p) :=
      prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hb p hp).1)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p))
    _ = Real.exp (∑ p ∈ P, b p) := (Real.exp_sum P b).symm
    _ ≤ _ := Real.exp_le_exp.mpr ht

theorem Z_window_powers (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X M H : ℕ, M ≤ 2*X → H ≤ X → (3*(X:ℝ))^(1/4:ℝ) ≤ H →
      ∑ m ∈ Ioc M (M+H), Z X m ^ k ≤ C * H := by
  obtain ⟨C,hC,hbound⟩ := momentWeight_rankin k
  refine ⟨2*C,by positivity,?_⟩
  intro X M H hM hH hR
  let A := (primeSupport X 0).powerset
  let D (T : Finset ℕ) := ∏ p ∈ T, p
  let W (T : Finset ℕ) := ∏ p ∈ T, momentWeight k p
  let U := A.filter (fun T => D T ≤ 3*X)
  have hw (T : Finset ℕ) (hT : T ∈ A) : 0 ≤ W T :=
    prod_nonneg fun _ hp =>
      (momentWeight_bounds (mem_primeSupport.mp (mem_powerset.mp hT hp)).1 k).1
  have hd (T : Finset ℕ) (hT : T ∈ A) : 0 < D T :=
    prod_pos fun _ hp => (mem_primeSupport.mp (mem_powerset.mp hT hp)).2.2.1.pos
  have hu : U ⊆ A := filter_subset _ _
  have hterm (T : Finset ℕ) (hT : T ∈ U) :
      W T * ((H:ℝ)/D T + 1) ≤ (2*(H:ℝ)) * (W T / (D T:ℝ)^(1/4:ℝ)) := by
    have h1 : (1:ℝ) ≤ D T := by exact_mod_cast (show 1 ≤ D T from hd T (hu hT))
    have hpos : (0:ℝ) < D T := zero_lt_one.trans_le h1
    have hsmall : (D T:ℝ)^(1/4:ℝ) ≤ D T :=
      Real.rpow_le_self_of_one_le h1 (by norm_num)
    have hbig : (D T:ℝ)^(1/4:ℝ) ≤ H :=
      (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show D T ≤ 3*X from (mem_filter.mp hT).2) :
          (D T:ℝ) ≤ 3*(X:ℝ)) (by norm_num)).trans hR
    have hterm₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity) hsmall
    have hterm₂ := (one_le_div (by positivity : 0 < (D T:ℝ)^(1/4:ℝ))).mpr hbig
    exact (mul_le_mul_of_nonneg_left (add_le_add hterm₁ hterm₂) (hw T (hu hT))).trans_eq
      (by ring)
  calc
    _ = ∑ m ∈ Ioc M (M+H), ∑ T ∈ A, if D T ∣ m then W T else 0 :=
      sum_congr rfl (fun m _ => Z_pow_divisor_sum X k m)
    _ = ∑ m ∈ Ioc M (M+H), ∑ T ∈ U, if D T ∣ m then W T else 0 :=
      HalfGapDivisors.truncate_weighted A D W hM hH
    _ ≤ ∑ T ∈ U, W T * ((H:ℝ)/D T + 1) :=
      (HalfGapDivisors.weighted_bounds U D W M H
        (fun T hT => hd T (hu hT)) (fun T hT => hw T (hu hT))).2
    _ ≤ ∑ T ∈ U, (2*(H:ℝ)) * (W T / (D T:ℝ)^(1/4:ℝ)) := sum_le_sum hterm
    _ ≤ (2*(H:ℝ))*C := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hu
        (fun T hT _ => div_nonneg (hw T hT) (by positivity))).trans (hbound X)
    _ = _ := by ring

end HalfGapEuler
end

/- ForbiddenResidues.  -/
section
namespace HalfGapEuler

def forbidden (q m : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun d => d = 0 ∨ (m : ZMod q) - d = 0 ∨ (m : ZMod q) + d = 0)

theorem forbidden_eq (q m : ℕ) [NeZero q] :
    forbidden q m = {0, (m : ZMod q), -(m : ZMod q)} := by
  ext d
  simp only [forbidden, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h).symm)
    · right; right; linear_combination h
  · rintro (h | h | h)
    · exact Or.inl h
    · right; left; rw [h, sub_self]
    · right; right; rw [h, add_neg_cancel]

theorem forbidden_count_of_dvd {q m : ℕ} [NeZero q] (h : q ∣ m) :
    (forbidden q m).card = 1 := by
  rw [forbidden_eq, (ZMod.natCast_eq_zero_iff _ _).2 h]
  simp

theorem forbidden_count (q m : ℕ) [Fact q.Prime] (hq : 3 < q) :
    (forbidden q m).card = if q ∣ m then 1 else 3 := by
  by_cases h : q ∣ m
  · simpa [h] using forbidden_count_of_dvd h
  have hm : (m : ZMod q) ≠ 0 := fun h0 => h ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  have ht : (2 : ZMod q) ≠ 0 := by
    have : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    change ((2 : ℕ) : ZMod q) ≠ 0
    exact fun hh => this ((ZMod.natCast_eq_zero_iff 2 q).1 hh)
  have hdiff : (m : ZMod q) ≠ -(m : ZMod q) := by
    intro he
    have hz : (2 : ZMod q) * m = 0 := by linear_combination he
    exact hm ((mul_eq_zero.mp hz).resolve_left ht)
  rw [forbidden_eq]
  simp [h, hm, Ne.symm hm, hdiff]

end HalfGapEuler
end

/- LocalPairs.  -/
section
namespace HalfGapEuler

def admissible {q : ℕ} (m : ℕ) (d : ZMod q) : Prop :=
  d ≠ 0 ∧ (m : ZMod q) - d ≠ 0 ∧ (m : ZMod q) + d ≠ 0

noncomputable def localPairs (q m : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) := by
  classical
  exact Finset.univ.filter (fun de => admissible m de.1 ∧ admissible m de.2)

theorem localPairs_product (q m : ℕ) [NeZero q] :
    localPairs q m = (forbidden q m)ᶜ ×ˢ (forbidden q m)ᶜ := by
  classical
  ext de
  simp [localPairs, admissible, forbidden, not_or, and_assoc]

theorem localPairs_count (q m : ℕ) [Fact q.Prime] (hq : 3 < q) :
    (localPairs q m).card = (q - (if q ∣ m then 1 else 3))^2 := by
  classical
  rw [localPairs_product, Finset.card_product, Finset.card_compl, ZMod.card,
    forbidden_count q m hq, pow_two]

theorem localPairs_normalized (q m : ℕ) [Fact q.Prime] (hq : 3 < q) :
    (((localPairs q m).card : ℝ) / (q : ℝ)^2) / (1 - 1 / (q : ℝ))^6 =
    ((1 - (if q ∣ m then 1 else 3 : ℝ) / (q : ℝ)) /
      (1 - 1 / (q : ℝ))^3)^2 := by
  rw [localPairs_count q m hq]
  have h : (3 : ℝ) < q := by exact_mod_cast hq
  have h0 : (q : ℝ) ≠ 0 := by linarith
  by_cases hm : q ∣ m
  · simp only [ite_eq_left hm, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp
  · simp only [ite_eq_right hm, Nat.cast_pow, Nat.cast_sub (by omega : 3 ≤ q), Nat.cast_ofNat]
    field_simp

end HalfGapEuler
end

/- WheelCRT.  -/
section
open Finset
open scoped BigOperators

namespace HalfGapWheelCRT

theorem count_prescribed (P : Finset ℕ) (C : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ P, 0 < p)
    (hcop : (P : Set ℕ).Pairwise Nat.Coprime) :
    ((Finset.range (∏ p ∈ P, p)).filter (fun d => ∀ p ∈ P, (d : ZMod p) ∈ C p)).card =
      ∏ p ∈ P, (C p).card := by
  classical
  let moduli := fun i : P => (i : ℕ)
  let W := ∏ i : P, moduli i
  have hW : W = ∏ p ∈ P, p := Finset.prod_coe_sort P id
  let : NeZero W := ⟨ne_of_gt (Finset.prod_pos fun i _ => hpos i i.property)⟩
  have cop : Pairwise (fun i j : P => (moduli i).Coprime (moduli j)) :=
    fun i j h => hcop i.property j.property (fun e => h (Subtype.ext e))
  let crt := ZMod.prodEquivPi moduli cop
  have nat_image (n : ℕ) (i : P) : crt (n : ZMod W) i = (n : ZMod (moduli i)) := by
    change (crt (n : ZMod (∏ i, moduli i))) i = _
    rw [map_natCast]
    rfl
  let F := (Finset.range W).filter (fun d => ∀ p ∈ P, (d : ZMod p) ∈ C p)
  let e : F ≃ ((i : P) → C (moduli i)) := {
    toFun := fun d i => ⟨(d.1 : ZMod (moduli i)), (Finset.mem_filter.mp d.2).2 i i.2⟩
    invFun := fun g =>
      let z : ZMod W := crt.symm fun i => (g i).1
      ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.val_lt, by
        intro p hp
        let i : P := ⟨p, hp⟩
        have hz : crt (z.val : ZMod W) i = (g i).1 := by
          rw [ZMod.natCast_zmod_val]
          exact congrFun (crt.apply_symm_apply _) i
        rw [nat_image] at hz
        exact hz ▸ (g i).property⟩⟩
    left_inv := by
      intro d
      apply Subtype.ext
      change (crt.symm (fun i => (d.1 : ZMod (moduli i)))).val = d.1
      have hz : crt (d.1 : ZMod W) = fun i => (d.1 : ZMod (moduli i)) := funext (nat_image d.1)
      rw [← hz, crt.symm_apply_apply]
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp d.2).1)
    right_inv := by
      intro g
      funext i
      apply Subtype.ext
      let z : ZMod W := crt.symm fun i => (g i).1
      change (z.val : ZMod (moduli i)) = (g i).1
      rw [← nat_image, ZMod.natCast_zmod_val]
      exact congrFun (crt.apply_symm_apply _) i }
  rw [← hW]
  change F.card = _
  calc
    _ = Fintype.card F := (Fintype.card_coe F).symm
    _ = Fintype.card ((i : P) → C (moduli i)) := Fintype.card_congr e
    _ = ∏ i : P, (C (moduli i)).card := by simp [Fintype.card_pi]
    _ = ∏ p ∈ P, (C p).card := Finset.prod_coe_sort P (fun p => (C p).card)

open scoped Classical

noncomputable def localClasses (m p : ℕ) : Finset (ZMod p) :=
  if hp : p = 0 then ∅ else
    letI : NeZero p := ⟨hp⟩
    (HalfGapEuler.forbidden p m)ᶜ

theorem mem_localClasses {p m : ℕ} (hp : p ≠ 0) (d : ZMod p) :
    d ∈ localClasses m p ↔ HalfGapEuler.admissible m d := by
  let : NeZero p := ⟨hp⟩
  simp [localClasses, hp, HalfGapEuler.forbidden, HalfGapEuler.admissible, not_or]

theorem wheel_count (P : Finset ℕ) (m : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hsmall : ∀ p ∈ P, p ≤ 3 → p ∣ m) :
    ((Finset.range (∏ p ∈ P, p)).filter
      (fun d => ∀ p ∈ P, HalfGapEuler.admissible m (d : ZMod p))).card =
        ∏ p ∈ P, (p - (if p ∣ m then 1 else 3)) := by
  classical
  have hcop : (P : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  calc
    _ = ((Finset.range (∏ p ∈ P, p)).filter (fun d =>
        ∀ p ∈ P, (d : ZMod p) ∈ localClasses m p)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro d _
      exact forall₂_congr (fun p hp => (mem_localClasses (hprime p hp).ne_zero (d : ZMod p)).symm)
    _ = ∏ p ∈ P, (localClasses m p).card :=
      count_prescribed P _ (fun p hp => (hprime p hp).pos) hcop
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have : Fact p.Prime := ⟨hprime p hp⟩
      rw [localClasses, dite_eq_right (hprime p hp).ne_zero, Finset.card_compl, ZMod.card]
      by_cases h : p ∣ m
      · rw [HalfGapEuler.forbidden_count_of_dvd h, ite_eq_left h]
      · rw [HalfGapEuler.forbidden_count p m (by by_contra! hle; exact h (hsmall p hp hle))]

end HalfGapWheelCRT
end

/- WheelNormalization.  -/
section
open Finset

namespace PrimeHalfGap.Wheel

theorem small_prime_dvd {p m : ℕ} (hp : p.Prime) (hle : p ≤ 3) (hm : 6 ∣ m) :
    p ∣ m := by
  have hlo := hp.two_le
  interval_cases p
  · exact dvd_trans (by decide : 2 ∣ 6) hm
  · exact dvd_trans (by decide : 3 ∣ 6) hm

private theorem prime_set_split {w : ℕ} (hw : 5 ≤ w) :
    (Icc 2 w).filter Nat.Prime = insert 2 (insert 3 ((Icc 5 w).filter Nat.Prime)) := by
  ext p
  simp only [mem_filter, mem_Icc, mem_insert]
  constructor
  · rintro ⟨⟨_, hi⟩, hp⟩
    by_cases ht : p = 2
    · exact Or.inl ht
    by_cases hthree : p = 3
    · exact Or.inr (Or.inl hthree)
    exact Or.inr (Or.inr ⟨⟨hp.five_le_of_ne_two_of_ne_three ht hthree, hi⟩, hp⟩)
  · rintro (rfl | rfl | ⟨⟨lo, hi⟩, hp⟩)
    · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
    · exact ⟨⟨by decide, by omega⟩, Nat.prime_three⟩
    · exact ⟨⟨by omega, hi⟩, hp⟩

private theorem normalized_factor {p m : ℕ} (hp : 2 ≤ p) (hm : p ≤ 3 → p ∣ m) :
    ((1 - 1 / (p : ℝ))⁻¹)^3 * ((p - (if p ∣ m then 1 else 3) : ℕ) : ℝ) / p =
      HalfGapEuler.factor p m := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have pPos : (0 : ℝ) < (p : ℝ) := by linarith
  have denom : 1 - 1 / (p : ℝ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr ((div_lt_iff₀ pPos).2 (by linarith)))
  unfold HalfGapEuler.factor
  by_cases hd : p ∣ m
  · simp only [ite_eq_left hd, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    field_simp [pPos.ne', denom]
  · have hthree : 3 ≤ p := by
      by_contra! h
      exact hd (hm (by omega))
    simp only [ite_eq_right hd, Nat.cast_sub hthree, Nat.cast_ofNat]
    field_simp [pPos.ne', denom]

theorem normalized_count {w m : ℕ} (hw : 5 ≤ w) (hm : 6 ∣ m) :
    let P := (Icc 2 w).filter Nat.Prime
    let c : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹
    let W : ℕ := ∏ p ∈ P, p
    c^3 * ((∏ p ∈ P, (p - (if p ∣ m then 1 else 3)) : ℕ) : ℝ) / W =
      PrimeHalfGap.localModel w m := by
  dsimp only
  simp only [Nat.cast_prod]
  rw [← prod_pow, ← prod_mul_distrib, ← prod_div_distrib]
  calc
    _ = ∏ p ∈ (Icc 2 w).filter Nat.Prime, HalfGapEuler.factor p m := by
      apply prod_congr rfl
      intro p hp
      have ih := mem_filter.mp hp
      exact normalized_factor (mem_Icc.mp ih.1).1 (fun h => small_prime_dvd ih.2 h hm)
    _ = PrimeHalfGap.localModel w m := by
      have h2 : 2 ∉ insert 3 ((Icc 5 w).filter Nat.Prime) := by simp
      have h3 : 3 ∉ (Icc 5 w).filter Nat.Prime := by simp
      rw [prime_set_split hw, prod_insert h2, prod_insert h3, ← mul_assoc,
        HalfGapEuler.small_factors hm]
      rfl

theorem factor_two_of_six_dvd {m : ℕ} (hm : 6 ∣ m) : HalfGapEuler.factor 2 m = 4 := by
  norm_num [HalfGapEuler.factor, small_prime_dvd Nat.prime_two (by decide) hm]

theorem factor_three_of_six_dvd {m : ℕ} (hm : 6 ∣ m) : HalfGapEuler.factor 3 m = (9 : ℝ)/4 := by
  norm_num [HalfGapEuler.factor, small_prime_dvd Nat.prime_three (by decide) hm]

theorem localModel_five (m : ℕ) :
    PrimeHalfGap.localModel 5 m = if 5 ∣ m then (225 : ℝ)/16 else 225/32 := by
  have primes : (Icc 5 5).filter Nat.Prime = ({5} : Finset ℕ) := by decide
  unfold PrimeHalfGap.localModel
  rw [primes, prod_singleton]
  by_cases h : 5 ∣ m <;> norm_num [h]

end PrimeHalfGap.Wheel
end

/- WheelPeriod.  -/
section
open Filter Finset

namespace PrimeHalfGap.Wheel

theorem period_count (p : ℕ → Prop) [DecidablePred p] {W : ℕ}
    (hp : Function.Periodic p W) (a k : ℕ) :
    ((Ico a (a+k*W)).filter p).card = k * (Nat.count p W) := by
  have hmult : Function.Periodic p (k*W) := by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  rw [Nat.filter_Ico_card_eq_of_periodic a (k*W) p hmult]
  clear hmult
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.count_add' p (k*W) W, Nat.succ_mul]
    have he : Nat.count (fun x => p (x+W)) (k*W) = Nat.count p (k*W) := by
      simp only [Nat.count_eq_card_filter_range]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => (hp x).to_iff)
    rw [he, ih]

theorem periodic_window (p : ℕ → Prop) [DecidablePred p] {W : ℕ} (hW : 0 < W)
    (hp : Function.Periodic p W) (a H : ℕ) :
    |(((Ioc a (a+H)).filter p).card : ℝ) - H * (Nat.count p W : ℝ) / W| ≤ Nat.count p W := by
  let k := H / W
  have h₁ : k * W ≤ H := Nat.div_mul_le_self H W
  have h₂ : H ≤ (k+1)*W := by
    have h := Nat.mod_add_div H W
    have := Nat.mod_lt H hW
    change H % W + W*k = H at h
    rw [Nat.mul_comm W k] at h
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let N (s : ℕ) := ((Ico (a+1) (a+1+s)).filter p).card
  have mono : Monotone N := by
    intro s t h
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega))
  have hn (j : ℕ) : N (j*W) = j * Nat.count p W := period_count p hp (a+1) j
  have hlo := mono h₁
  have hhi := mono h₂
  rw [hn] at hlo hhi
  have eqN : N H = ((Ioc a (a+H)).filter p).card := by
    dsimp [N]
    rw [show a+1+H=a+H+1 by omega, Ico_add_one_add_one_eq_Ioc]
  rw [← eqN]
  let C : ℝ := Nat.count p W
  have hx : 0 < (W : ℝ) := by exact_mod_cast hW
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have nlo : (k : ℝ)*C ≤ N H := by dsimp [C]; exact_mod_cast hlo
  have nhi : (N H : ℝ) ≤ (k+1)*C := by dsimp [C]; exact_mod_cast hhi
  have hlo' : (k : ℝ)*W ≤ H := by exact_mod_cast h₁
  have hhi' : (H : ℝ) ≤ (k+1)*W := by exact_mod_cast h₂
  have dlo : (k : ℝ)*C ≤ H*C/W := (le_div_iff₀ hx).2 (by nlinarith only [mul_le_mul_of_nonneg_right hlo' hc])
  have dhi : (H : ℝ)*C/W ≤ (k+1)*C := (div_le_iff₀ hx).2 (by nlinarith only [mul_le_mul_of_nonneg_right hhi' hc])
  change |(N H : ℝ) - H*C/W| ≤ C
  rw [abs_le]
  constructor <;> nlinarith only [nlo,nhi,dlo,dhi]

theorem residues_window {W : ℕ} (hW : 0 < W) (G : Finset (ZMod W)) (a H : ℕ) :
    |(((Ioc a (a+H)).filter (fun d : ℕ => (d : ZMod W) ∈ G)).card : ℝ) -
      H * (G.card : ℝ) / W| ≤ W := by
  let : NeZero W := ⟨hW.ne'⟩
  have hp : Function.Periodic (fun d : ℕ => (d : ZMod W) ∈ G) W := by
    intro d
    simp
  have hcard : Nat.count (fun d : ℕ => (d : ZMod W) ∈ G) W = G.card := by
    rw [Nat.count_eq_card_filter_range]
    apply card_bij (fun (d : ℕ) _ => (d : ZMod W))
    · intro d hd
      exact (mem_filter.mp hd).2
    · intro d hd e he h
      have heq := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hd).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp he).1)] at heq
    · intro g hg
      exact ⟨g.val, mem_filter.mpr ⟨mem_range.mpr g.val_lt, by simpa using hg⟩, ZMod.natCast_zmod_val g⟩
  have hc : G.card ≤ W := by rw [← hcard]; exact Nat.count_le _
  have h := periodic_window _ hW hp a H
  rw [hcard] at h
  exact h.trans (by exact_mod_cast hc)

theorem square_sum_of_pointwise {M H w : ℕ} {B : ℝ} (f : ℕ → ℝ)
    (hf : ∀ m ∈ centers M H, |f m - (H : ℝ) * localModel w m| ≤ B) :
    (∑ m ∈ centers M H, (f m - (H : ℝ) * localModel w m)^2) ≤ B^2 * H := by
  have hc : (centers M H).card ≤ H := (Finset.card_filter_le ..).trans (by simp)
  calc
    _ ≤ ∑ _m ∈ centers M H, B^2 := by
      apply Finset.sum_le_sum
      intro m hm
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf m hm) 2
    _ = ((centers M H).card : ℝ) * B^2 := by simp
    _ ≤ (H : ℝ) * B^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg B)
    _ = _ := mul_comm _ _

theorem width_tendsto_atTop : Tendsto width atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11/20)).comp tendsto_natCast_atTop_atTop)

theorem square_sum_eventually (B δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (M w : ℕ) (f : ℕ → ℝ),
      (∀ m ∈ centers M (width X), |f m - (width X : ℝ) * localModel w m| ≤ B) →
      (∑ m ∈ centers M (width X), (f m - (width X : ℝ) * localModel w m)^2)
        ≤ δ * (width X : ℝ)^3 := by
  have hw : Tendsto (fun X : ℕ => (width X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp width_tendsto_atTop
  filter_upwards [hw.eventually_ge_atTop (B^2 / δ), hw.eventually_ge_atTop 1] with X hB h1
  intro M w f hf
  have hlinear : B^2 ≤ (width X : ℝ) * δ := (div_le_iff₀ hδ).mp hB
  have hpow : (width X : ℝ) ≤ (width X : ℝ)^2 := by
    change 1 ≤ (width X : ℝ) at h1
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α := ℝ) (width X))]
  calc
    _ ≤ B^2 * (width X : ℝ) := square_sum_of_pointwise f hf
    _ ≤ ((width X : ℝ)^2 * δ) * (width X : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact hlinear.trans (mul_le_mul_of_nonneg_right hpow hδ.le)
    _ = _ := by ring

theorem weighted_periodic_error {W w : ℕ} (hW : 0 < W)
    (p : ℕ → Prop) [DecidablePred p] (hp : Function.Periodic p W)
    (c : ℝ) (m a H : ℕ)
    (hav : c * (Nat.count p W : ℝ) / W = localModel w m) :
    |c * (((Ioc a (a+H)).filter p).card : ℝ) - H * localModel w m| ≤ |c| * W := by
  rw [← hav]
  have f := periodic_window p hW hp a H
  have hW' : (Nat.count p W : ℝ) ≤ W := by exact_mod_cast (Nat.count_le p : Nat.count p W ≤ W)
  calc
    _ = |c| * |(((Ioc a (a+H)).filter p).card : ℝ) - H * (Nat.count p W : ℝ) / W| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |c| * W := mul_le_mul_of_nonneg_left (f.trans hW') (abs_nonneg _)

theorem periodic_model_eventually {W w : ℕ} (hW : 0 < W)
    (p : ℕ → ℕ → Prop) [∀ m, DecidablePred (p m)]
    (hper : ∀ m, Function.Periodic (p m) W) (c : ℝ)
    (hav : ∀ m, 6 ∣ m → c * (Nat.count (p m) W : ℝ) / W = localModel w m)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ,
      (∑ m ∈ centers M (width X),
        (c * (((Ioc (width X) (2*width X)).filter (p m)).card : ℝ) -
          (width X : ℝ) * localModel w m)^2) ≤ δ * (width X : ℝ)^3 := by
  filter_upwards [square_sum_eventually (|c| * W) δ hδ] with X hX
  intro M
  apply hX M w
  intro m hm
  simpa only [two_mul] using weighted_periodic_error hW (p m) (hper m)
    c m (width X) (width X) (hav m (Finset.mem_filter.mp hm).2)

end PrimeHalfGap.Wheel
end

/- WheelComparison.  -/
section
open Filter Finset
open scoped Classical

namespace PrimeHalfGap.Wheel

def wheelPass (P : Finset ℕ) (m d : ℕ) : Prop :=
  ∀ p ∈ P, HalfGapEuler.admissible m (d : ZMod p)

theorem wheelPass_periodic (P : Finset ℕ) (m : ℕ) :
    Function.Periodic (wheelPass P m) (∏ p ∈ P, p) := by
  intro d
  have h (p : ℕ) (hp : p ∈ P) : ((d + ∏ r ∈ P, r : ℕ) : ZMod p) = (d : ZMod p) := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp), add_zero]
  apply propext
  constructor
  · intro ht p hp
    simpa only [h p hp] using ht p hp
  · intro ht p hp
    simpa only [h p hp] using ht p hp

theorem wheelPass_count (P : Finset ℕ) (m : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hsmall : ∀ p ∈ P, p ≤ 3 → p ∣ m) :
    Nat.count (wheelPass P m) (∏ p ∈ P, p) = ∏ p ∈ P, (p - (if p ∣ m then 1 else 3)) := by
  rw [Nat.count_eq_card_filter_range]
  convert HalfGapWheelCRT.wheel_count P m hprime hsmall using 2
  ext d
  constructor
  · intro hd
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  · intro hd
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨h1, h2⟩

def primes (w : ℕ) := (Icc 2 w).filter Nat.Prime

noncomputable def normalizer (w : ℕ) : ℝ := ∏ p ∈ primes w, (1 - 1 / (p : ℝ))⁻¹

def wheelModulus (w : ℕ) : ℕ := ∏ p ∈ primes w, p

noncomputable def wheelCount (w H m : ℕ) : ℝ :=
  (normalizer w)^3 * (((Ioc H (2*H)).filter (wheelPass (primes w) m)).card : ℝ)

noncomputable def wheelError (w : ℕ) : ℝ := |(normalizer w)^3| * wheelModulus w

theorem weighted_period_density {w m : ℕ} (hw : 5 ≤ w) (hm : 6 ∣ m) :
    (normalizer w)^3 * (Nat.count (wheelPass (primes w) m) (wheelModulus w) : ℝ) /
      wheelModulus w = PrimeHalfGap.localModel w m := by
  have hp : ∀ p ∈ primes w, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  rw [wheelModulus, wheelPass_count _ _ hp (fun p h hl => small_prime_dvd (hp p h) hl hm)]
  exact normalized_count hw hm

theorem wheelCount_pointwise {w m : ℕ} (H : ℕ) (hw : 5 ≤ w) (hm : 6 ∣ m) :
    |wheelCount w H m - (H : ℝ)*localModel w m| ≤ wheelError w := by
  have hW : 0 < wheelModulus w := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  simpa only [wheelCount, wheelError, two_mul] using
    weighted_periodic_error hW (wheelPass (primes w) m) (wheelPass_periodic _ _)
      ((normalizer w)^3) m H H (weighted_period_density hw hm)

theorem wheelCount_eventually {w : ℕ} (hw : 5 ≤ w) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ,
      (∑ m ∈ centers M (width X), (wheelCount w (width X) m -
        (width X : ℝ)*localModel w m)^2) ≤ δ*(width X : ℝ)^3 := by
  filter_upwards [square_sum_eventually (wheelError w) δ hδ] with X hX
  intro M
  apply hX M w
  intro m hm
  exact wheelCount_pointwise _ hw (Finset.mem_filter.mp hm).2

end PrimeHalfGap.Wheel
end

/- FourPrimeLocalModel.  -/
section
open Finset
namespace PrimeHalfGap.Dispersion

noncomputable def missing {p : ℕ} [NeZero p] (d e : ZMod p) : ℕ :=
  ({d,-d,e,-e} : Finset (ZMod p)).card

private theorem unequal_neg {p : ℕ} [Fact p.Prime] (hp : 5≤p) (x : ZMod p) (hx : x ≠ 0) :
    x ≠ -x := by
  intro he
  have ht : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact (mul_ne_zero ht hx) (by linear_combination he)

theorem missing_formula {p : ℕ} [Fact p.Prime] (hp : 5≤p) (d e : ZMod p) :
    missing d e = if e = 0 then (if d = 0 then 1 else 3)
      else if d = 0 then 3 else if d=e ∨ d= -e then 2 else 4 := by
  by_cases he : e=0
  · subst e
    by_cases hd : d=0
    · simp [missing,hd]
    · simp [missing,hd, unequal_neg hp d hd, Ne.symm hd]
  have hex := unequal_neg hp e he
  by_cases hd : d=0
  · simp [missing,hd,he,Ne.symm he,hex]
  have hdx := unequal_neg hp d hd
  by_cases h₁ : d = e
  · subst d
    simp [missing,he,hex, Ne.symm hex]
  by_cases h₂ : d = -e
  · subst d
    simp [missing,he,hex, Ne.symm hex]
  have h₃ : -d ≠ e := by intro h; exact h₂ (by rw [←h,neg_neg])
  simp [missing,he,hd,hex,hdx,h₁,h₂,h₃]

noncomputable def localDensity (p d e : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (1-(missing (d:ZMod p) (e:ZMod p):ℝ)/p)*(1-1/(p:ℝ))⁻¹^4
  else 1

noncomputable def residueMask (p : ℕ) (r : ZMod p) (d:ℕ) : ℝ :=
  if (d:ZMod p)=r then 1 else 0

theorem local_density_formula {p : ℕ} [Fact p.Prime] (hp:5≤p) (e d : ℕ) :
    localDensity p d e = (1-1/(p:ℝ))⁻¹^4 *
      (if (e:ZMod p)=0 then (1-3/(p:ℝ)) + 2/(p:ℝ)*residueMask p 0 d
       else ((1-4/(p:ℝ)) + 1/(p:ℝ)*residueMask p 0 d +
         2/(p:ℝ)*residueMask p (e:ZMod p) d) +
         2/(p:ℝ)*residueMask p (-(e:ZMod p)) d) := by
  have hpr := Fact.out (p:=p.Prime)
  rw [localDensity,dif_pos hpr, missing_formula hp]
  have h0 : (p:ℝ)≠0 := by exact_mod_cast hpr.ne_zero
  by_cases he : (e:ZMod p)=0
  · by_cases hd : (d:ZMod p)=0 <;> simp [he,hd,residueMask] <;> ring
  have hex := unequal_neg hp (e:ZMod p) he
  by_cases hd : (d:ZMod p)=0
  · simp [he,hd,Ne.symm he,residueMask] <;> ring
  by_cases h₁ : (d:ZMod p) = (e:ZMod p)
  · simp [he,hd,h₁,hex,residueMask] <;> ring
  by_cases h₂ : (d:ZMod p) = -(e:ZMod p)
  · simp [he,hd,h₂,hex,Ne.symm hex,residueMask] <;> ring
  simp [he,hd,h₁,h₂,residueMask] <;> ring

theorem local_mass_bound {p : ℕ} (hp:5≤p) :
    (1-1/(p:ℝ))⁻¹^4 * ((1-4/(p:ℝ))+1/(p:ℝ)+2/(p:ℝ)+2/(p:ℝ)) ≤
    (1-1/(p:ℝ))⁻¹^5 := by
  have hp' : (5:ℝ)≤p := by exact_mod_cast hp
  have h0 : 0<(p:ℝ) := by linarith
  have h1 : 0<1-1/(p:ℝ) := by rw [sub_pos,div_lt_one h0];linarith
  rw [pow_succ _ 4]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←one_div]
  apply (le_div_iff₀ h1).mpr
  field_simp
  nlinarith

def rowPrimes (z : ℕ) := (Icc 5 z).filter Nat.Prime

noncomputable def coprimeMask (d : ℕ) : ℝ := residueMask 6 1 d + residueMask 6 5 d

noncomputable def predicted (z H d e : ℕ) : ℝ :=
  (H:ℝ)/6*81*(if e.Coprime 6 then 1 else 0)*coprimeMask d *
    ∏ p ∈ rowPrimes z, localDensity p d e

theorem row_primes_normalizer {z:ℕ} (hz:5≤z) :
    Wheel.normalizer z = 3 * ∏ p ∈ rowPrimes z, (1-1/(p:ℝ))⁻¹ := by
  have hp : Wheel.primes z = insert 2 (insert 3 (rowPrimes z)) := by
    ext p
    simp only [Wheel.primes,rowPrimes,mem_filter,mem_Icc,mem_insert]
    constructor
    · rintro ⟨⟨hp₂,hpz⟩,hprime⟩
      by_cases h : p=2
      · exact Or.inl h
      by_cases h' : p=3
      · exact Or.inr (Or.inl h')
      have h4 : p≠4 := by intro h;subst p;norm_num at hprime
      exact Or.inr (Or.inr ⟨⟨by omega,hpz⟩,hprime⟩)
    · rintro (rfl|rfl|⟨⟨h₁,h₂⟩,h₃⟩)
      · exact ⟨⟨le_rfl, by omega⟩,by decide⟩
      · exact ⟨⟨by decide,by omega⟩,by decide⟩
      · exact ⟨⟨by omega,h₂⟩,h₃⟩
  have h2 : 2 ∉ insert 3 (rowPrimes z) := by simp [rowPrimes]
  have h3 : 3 ∉ rowPrimes z := by simp [rowPrimes]
  rw [Wheel.normalizer,hp,prod_insert h2,prod_insert h3]
  norm_num; ring

end PrimeHalfGap.Dispersion
end
