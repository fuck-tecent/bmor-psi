import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part006
import Mathlib

/- SieveLayers.  -/
section
open Finset
namespace PrimeHalfGap.Wheel.Sieve

private lemma harm_prod (z : ℕ) : ∏ p ∈ Icc 1 z, (1+1/(p:ℝ)) = z+1 := by
  induction z with
  | zero => simp
  | succ z ih =>
    have h : insert (z+1) (Icc 1 z) = Icc 1 (z+1) := insert_Icc_right_eq_Icc_succ (show 1 ≤ z+1 by omega)
    rw [← h, prod_insert (by simp), ih]
    push_cast
    have hpos : (0:ℝ)<z+1 := by positivity
    field_simp

theorem tail_layers (z k : ℕ) (P : Finset ℕ) (b : ℕ → ℝ) (hP : P ⊆ Icc 1 z)
    (hb : ∀ p ∈ P, 0 ≤ b p ∧ b p ≤ 3/(p:ℝ)) :
    (∑ T ∈ P.powerset.filter (fun T => k ≤ T.card), ∏ p ∈ T, b p) ≤
        ((z:ℝ)+1)^6 / (2:ℝ)^k := by
  classical
  rw [le_div_iff₀ (by positivity)]
  rw [sum_mul]
  calc
    _ ≤ ∑ T ∈ P.powerset.filter (fun T => k ≤ T.card), ∏ p ∈ T, (2*b p) := by
      apply sum_le_sum
      intro T hT
      rw [prod_mul_distrib, prod_const, mul_comm (∏ p ∈ T, b p)]
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hT).2)
      exact prod_nonneg (fun p hp => (hb p ((mem_powerset.mp (mem_filter.mp hT).1) hp)).1)
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, (2*b p) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro T hT _
      exact prod_nonneg (fun p hp => mul_nonneg (by norm_num) (hb p ((mem_powerset.mp hT) hp)).1)
    _ = ∏ p ∈ P, (1+2*b p) := (prod_one_add ..).symm
    _ ≤ ∏ p ∈ P, (1+1/(p:ℝ))^6 := by
      apply prod_le_prod₀
      · intro p hp; linarith [(hb p hp).1]
      · intro p hp
        have h : 0 ≤ 1/(p:ℝ) := by positivity
        have hh := pow_add_mul_le_add_pow (a := (1:ℝ)) (b := 1/(p:ℝ)) (by norm_num) (by linarith) 6
        norm_num at hh
        have hbp := (hb p hp).2
        rw [div_eq_mul_inv] at hbp
        rw [one_div]
        exact (by linarith only [hbp] : 1+2*b p ≤ 1+6*(p:ℝ)⁻¹).trans hh
    _ ≤ ∏ p ∈ Icc 1 z, (1+1/(p:ℝ))^6 :=
      prod_le_prod_of_subset_of_one_le₀ hP (fun p _ => by positivity)
        (fun p _ _ => one_le_pow₀ (by linarith [one_div_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]))
    _ = _ := by rw [prod_pow, harm_prod]

theorem short_layers (z k : ℕ) (hz : 1 ≤ z) (P : Finset ℕ) (hP : P ⊆ Icc 1 z) :
    (∑ T ∈ P.powerset.filter (fun T => T.card ≤ k), (3:ℝ)^T.card) ≤
        (z:ℝ)^k * Real.exp 3 := by
  classical
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0:ℝ) < z := by linarith
  have hcard : (P.card:ℝ) ≤ z := by exact_mod_cast (card_le_card hP).trans (by simp)
  have hterm (T : Finset ℕ) (hT : T.card ≤ k) :
      (3:ℝ)^T.card ≤ (z:ℝ)^k * (3/(z:ℝ))^T.card := by
    rw [div_pow]
    apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz' hT) (by positivity))
    field_simp
  calc
    _ ≤ ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k), (z:ℝ)^k*(3/z)^T.card :=
      sum_le_sum (fun T hT => hterm T (mem_filter.mp hT).2)
    _ ≤ ∑ T ∈ P.powerset, (z:ℝ)^k*(3/z)^T.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    _ = (z:ℝ)^k * ∏ _p ∈ P, (1+3/(z:ℝ)) := by rw [← mul_sum,prod_one_add]; simp only [prod_const]
    _ ≤ (z:ℝ)^k * ∏ _p ∈ P, Real.exp (3/(z:ℝ)) := by
      gcongr with p hp
      linarith only [Real.add_one_le_exp (3/(z:ℝ))]
    _ ≤ _ := by
      rw [prod_const, ← Real.exp_nat_mul]
      gcongr
      calc
        _ ≤ (z:ℝ)*(3/(z:ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3 := by field_simp

end PrimeHalfGap.Wheel.Sieve
end

/- WheelSieveCounts.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Sieve

def residues (m p : ℕ) : Finset (ZMod p) := {0, (m : ZMod p), -(m : ZMod p)}

def nu (m p : ℕ) : ℕ := (residues m p).card

def hit (T : Finset ℕ) (m d : ℕ) : Prop :=
  ∀ p ∈ T, (d : ZMod p) ∈ residues m p

theorem residues_eq_forbidden (m p : ℕ) [NeZero p] :
    residues m p = HalfGapEuler.forbidden p m := (HalfGapEuler.forbidden_eq p m).symm

theorem nu_le_three (m p : ℕ) : nu m p ≤ 3 := by
  exact Finset.card_le_three

theorem hit_iff (T : Finset ℕ) (m d : ℕ) (hT : ∀ p ∈ T, p.Prime) :
    hit T m d ↔ ∀ p ∈ T, ¬HalfGapEuler.admissible m (d : ZMod p) := by
  refine forall₂_congr fun p hp => ?_
  have : NeZero p := ⟨(hT p hp).ne_zero⟩
  rw [residues_eq_forbidden]
  simp [HalfGapEuler.forbidden, HalfGapEuler.admissible]
  tauto

theorem intersection_error (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (a H m : ℕ) :
    |(((Ioc a (a+H)).filter (hit T m)).card : ℝ) -
      H * ∏ p ∈ T, ((nu m p : ℝ) / p)| ≤ ∏ p ∈ T, (nu m p : ℝ) := by
  let W := ∏ p ∈ T, p
  have hpos : 0 < W := prod_pos (fun p hp => (hT p hp).pos)
  have hper : Function.Periodic (hit T m) W := by
    intro d
    have h (p : ℕ) (hp : p ∈ T) : ((d+W : ℕ) : ZMod p) = (d : ZMod p) := by
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem (fun i : ℕ => i) hp), add_zero]
    apply propext
    constructor
    · intro e p hp
      simpa only [h p hp] using e p hp
    · intro e p hp
      simpa only [h p hp] using e p hp
  have cop : (T : Set ℕ).Pairwise Nat.Coprime :=
    fun p hp q hq hpq => (Nat.coprime_primes (hT p hp) (hT q hq)).mpr hpq
  have hcount : Nat.count (hit T m) W = ∏ p ∈ T, nu m p := by
    rw [Nat.count_eq_card_filter_range]
    convert HalfGapWheelCRT.count_prescribed T (residues m) (fun p hp => (hT p hp).pos) cop using 2
    ext d
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,h₂⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,h₂⟩
    rfl
  have bound := periodic_window (hit T m) hpos hper a H
  rw [hcount, Nat.cast_prod] at bound
  simpa only [Finset.prod_div_distrib, W, Nat.cast_prod, mul_div_assoc] using bound

theorem intersection_error_three_pow (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (a H m : ℕ) :
    |(((Ioc a (a+H)).filter (hit T m)).card : ℝ) -
      H * ∏ p ∈ T, ((nu m p : ℝ) / p)| ≤ (3 : ℝ) ^ T.card := by
  refine (intersection_error T hT a H m).trans ?_
  calc
    _ ≤ ∏ _p ∈ T, (3 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p _
        positivity
      · intro p _
        exact_mod_cast nu_le_three m p
    _ = _ := by simp

end PrimeHalfGap.Wheel.Sieve
end

/- MovingWheel.  -/
section
open Finset
open scoped Classical

namespace PrimeHalfGap.Wheel.Sieve

def badSet (P : Finset ℕ) (m d : ℕ) :=
  P.filter fun p => (d : ZMod p) ∈ residues m p

private theorem subset_bad_iff {T P : Finset ℕ} (ht : T ⊆ P) (m d : ℕ) :
    T ⊆ badSet P m d ↔ hit T m d := by
  constructor
  · exact fun h p hp => (mem_filter.mp (h hp)).2
  · exact fun h p hp => mem_filter.mpr ⟨ht hp,h p hp⟩

theorem intersection_eq_hit (D P T : Finset ℕ) (ht : T ⊆ P) (m : ℕ) :
    Bonferroni.intersectionCount D (badSet P m) T = ((D.filter (hit T m)).card : ℝ) := by
  unfold Bonferroni.intersectionCount
  congr 2
  exact filter_congr fun d _ => subset_bad_iff ht m d

theorem unhit_iff (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (m d : ℕ) :
    (P ∩ badSet P m d).card = 0 ↔ wheelPass P m d := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h p hmem
    by_contra ha
    have : (d : ZMod p) ∈ residues m p := by
      have hsg := (hit_iff {p} m d (by simpa using hp p hmem)).mpr (by simpa using ha)
      exact hsg p (by simp)
    exact h p (mem_inter.mpr ⟨hmem, mem_filter.mpr ⟨hmem,this⟩⟩)
  · intro h p hm
    obtain ⟨hmem,hbad⟩ := mem_inter.mp hm
    have hh : hit {p} m d := by
      intro q hq
      obtain rfl : q = p := mem_singleton.mp hq
      exact (mem_filter.mp hbad).2
    exact ((hit_iff {p} m d (by simpa using hp p hmem)).mp hh p (by simp)) (h p hmem)

private theorem hit_periodic (T : Finset ℕ) (m : ℕ) :
    Function.Periodic (hit T m) (∏ p ∈ T, p) := by
  intro d
  have h (p : ℕ) (hp : p ∈ T) : ((d+∏ r ∈ T,r : ℕ) : ZMod p) = (d : ZMod p) := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem (fun r : ℕ => r) hp), add_zero]
  apply propext
  constructor
  · intro e p hp
    simpa only [h p hp] using e p hp
  · intro e p hp
    simpa only [h p hp] using e p hp

private theorem hit_period_count (T : Finset ℕ) (hm : ∀ p ∈ T, p.Prime) (m : ℕ) :
    Nat.count (hit T m) (∏ p ∈ T,p) = ∏ p ∈ T, nu m p := by
  rw [Nat.count_eq_card_filter_range]
  have cop : (T : Set ℕ).Pairwise Nat.Coprime :=
    fun p hp q hq hpq => (Nat.coprime_primes (hm p hp) (hm q hq)).mpr hpq
  convert HalfGapWheelCRT.count_prescribed T (residues m) (fun p hp => (hm p hp).pos) cop using 2
  · ext d
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,h₂⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h₁,h₂⟩
  · rfl

theorem reference_intersection (P T : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (ht : T ⊆ P) (m : ℕ) :
    Bonferroni.intersectionCount (range (∏ p ∈ P, p)) (badSet P m) T =
      (∏ p ∈ P, (p : ℝ)) * ∏ p ∈ T, ((nu m p : ℝ) / p) := by
  rw [intersection_eq_hit _ _ _ ht]
  have htpos : 0 < ∏ p ∈ T, (p : ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (hP p (ht hp)).pos
  have hd : (∏ p ∈ T,p) ∣ (∏ p ∈ P,p) := prod_dvd_prod_of_subset T P id ht
  obtain ⟨k,hk⟩ := hd
  have hc := period_count (hit T m) (hit_periodic T m) 0 k
  simp only [zero_add, Nat.Ico_zero_eq_range, hit_period_count T (fun p hp => hP p (ht hp))] at hc
  have hmul : (∏ p ∈ P, (p : ℝ)) = (∏ p ∈ T, (p : ℝ)) * k := by
    simpa only [Nat.cast_prod, Nat.cast_mul] using congrArg (fun n : ℕ => (n : ℝ)) hk
  rw [hk, Nat.mul_comm _ k, hc, Nat.cast_mul, Nat.cast_prod, hmul, prod_div_distrib]
  field_simp

private theorem count_good_eq (D P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    Bonferroni.goodCount D P (badSet P m) = ((D.filter (wheelPass P m)).card : ℝ) := by
  unfold Bonferroni.goodCount
  congr 2
  exact Finset.filter_congr fun d _ => unhit_iff P hP m d

private theorem layers_eq (P : Finset ℕ) (f : Finset ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), Bonferroni.layer P f j =
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k), f T := by
  unfold Bonferroni.layer
  simp only [powersetCard_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp

theorem moving_count_error {z m : ℕ} (hz : 5 ≤ z) (hm : 6 ∣ m) (H k : ℕ) :
    |wheelCount z H m - (H : ℝ)*localModel z m| ≤
      (normalizer z)^3 * (2 * (H : ℝ) * ((z : ℝ)+1)^6 / (2:ℝ)^k +
        (z : ℝ)^k * Real.exp 3) := by
  classical
  let P := primes z
  let W := wheelModulus z
  let θ : Finset ℕ → ℝ := fun T => ∏ p ∈ T, ((nu m p : ℝ) / p)
  let e : Finset ℕ → ℝ := fun T => (3 : ℝ)^T.card
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hPI : P ⊆ Icc 1 z := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hW : 0 < W := prod_pos (fun p hp => (hP p hp).pos)
  have hcast : (W : ℝ) = ∏ p ∈ P, (p : ℝ) := by simp [W,wheelModulus,P]
  have he := Bonferroni.compare_window_period (Ioc H (H+H)) (range W) P
    (badSet P m) (badSet P m) k θ e (H := H) (W := (W : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast hW)
    (fun T ht _ => by rw [hcast]; exact reference_intersection P T hP ht m)
    (fun T ht _ => by rw [intersection_eq_hit _ _ _ ht]; exact
      intersection_error_three_pow T (fun p hp => hP p (ht hp)) H H m)
  rw [count_good_eq _ _ hP, count_good_eq _ _ hP, ← Nat.count_eq_card_filter_range, layers_eq] at he
  have hk : Bonferroni.layer P θ k ≤ ((z : ℝ)+1)^6 / (2:ℝ)^k := by
    refine (sum_le_sum_of_subset_of_nonneg (t := P.powerset.filter (fun T => k ≤ T.card)) ?_ ?_).trans
      (tail_layers z k P (fun p => (nu m p : ℝ)/p) hPI ?_)
    · intro T ht
      exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp ht).1, (mem_powersetCard.mp ht).2.ge⟩
    · intro _ _ _
      exact prod_nonneg fun _ _ => by positivity
    · intro p hp
      exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast nu_le_three m p) (by positivity)⟩
  have hshort := short_layers z k (by omega) P hPI
  have hbase : 0 ≤ normalizer z := by
    apply prod_nonneg
    intro p hp
    have hpp : 1 ≤ (p : ℝ) := by exact_mod_cast (hP p hp).one_le
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by positivity : 0 < (p : ℝ))).mpr hpp))
  have hc := weighted_period_density (w := z) hz hm
  have hc' : (normalizer z)^3 * (Nat.count (wheelPass P m) W : ℝ) / W = localModel z m := hc
  have he' : |(((Ioc H (2*H)).filter (wheelPass P m)).card : ℝ) -
        (H : ℝ)/W * (Nat.count (wheelPass P m) W : ℝ)| ≤
      2 * (H : ℝ) * (((z : ℝ)+1)^6 / (2:ℝ)^k) + (z : ℝ)^k * Real.exp 3 := by
    rw [two_mul H]
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) hshort)
  calc
    _ = (normalizer z)^3 * |(((Ioc H (2*H)).filter (wheelPass P m)).card : ℝ) -
        (H : ℝ)/W * (Nat.count (wheelPass P m) W : ℝ)| := by
      rw [← hc', wheelCount, ← abs_of_nonneg (pow_nonneg hbase 3), ← abs_mul]
      congr 1
      rw [abs_of_nonneg (pow_nonneg hbase 3)]
      dsimp only [P, W]
      ring
    _ ≤ _ := by
      rw [mul_div_assoc (2 * (H : ℝ))]
      exact mul_le_mul_of_nonneg_left he' (pow_nonneg hbase 3)

end PrimeHalfGap.Wheel.Sieve
end

/- Replacement.  -/
section
open Finset Filter
namespace PrimeHalfGap

noncomputable def triple (u v t : ℕ → ℝ) (H m : ℕ) : ℝ :=
  ∑ d ∈ Ioc H (2*H), u d * v (m-d) * t (m+d)

theorem count_is_triple (H m : ℕ) : count H m = triple weight weight weight H m := rfl

theorem split_prime_error (g : ℕ → ℝ) (H m : ℕ) :
    count H m - triple g g g H m =
      triple (weight-g) weight weight H m +
      triple g (weight-g) weight H m +
      triple g g (weight-g) H m := by
  unfold count triple term; rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _; simp only [Pi.sub_apply]; ring

noncomputable def meanSquare (M H : ℕ) (f : ℕ → ℝ) : ℝ := ∑ m ∈ centers M H, (f m)^2

theorem three_replacements (g : ℕ → ℝ) (M H : ℕ) :
    meanSquare M H (fun m => count H m - triple g g g H m) ≤ 3*(
      meanSquare M H (triple (weight-g) weight weight H) +
      meanSquare M H (triple g (weight-g) weight H) +
      meanSquare M H (triple g g (weight-g) H)) := by
  unfold meanSquare
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum; intro m _
  dsimp only
  rw [split_prime_error]
  generalize triple (weight - g) weight weight H m = x
  generalize triple g (weight - g) weight H m = y
  generalize triple g g (weight - g) H m = z
  nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

def Approximation (A : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ w ≥ 5, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      meanSquare M (width X) (fun m => A w (width X) m - (width X : ℝ)*localModel w m)
        ≤ δ*(width X : ℝ)^3

def CorrelationEstimate (A : ℕ → ℕ → ℕ → ℝ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ W : ℕ, ∃ w ≥ W,
      ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
        meanSquare M (width X) (fun m => count (width X) m - A w (width X) m)
        ≤ ε*(width X : ℝ)^3

theorem change_comparator (M H : ℕ) (f g k : ℕ → ℝ) :
    meanSquare M H (f-k) ≤ 2*meanSquare M H (f-g) + 2*meanSquare M H (g-k) := by
  unfold meanSquare
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro m _; simp only [Pi.sub_apply]; nlinarith only [sq_nonneg (f m-2*g m+k m)]

theorem fixed_iff_correlation (A : ℕ → ℕ → ℕ → ℝ) (ha : Approximation A) :
    FixedModelEstimate ↔ CorrelationEstimate A := by
  constructor
  · intro h ε he W
    obtain ⟨w,hw,hb⟩ := h (ε/4) (by positivity) (max 5 W)
    refine ⟨w,(le_max_right _ _).trans hw,?_⟩
    filter_upwards [hb, ha w ((le_max_left _ _).trans hw) (ε/4) (by positivity)] with X hX hA
    intro M hM hm
    let H := width X
    have h := change_comparator M H (count H) (fun m => (H:ℝ)*localModel w m) (A w H)
    have hw' := hX M hM hm
    have hA' := hA M hM hm
    change meanSquare M H (fun m => count H m - (H:ℝ)*localModel w m) ≤ _ at hw'
    have hs : meanSquare M H ((fun m => (H:ℝ)*localModel w m)-A w H) =
        meanSquare M H (fun m => A w H m - (H:ℝ)*localModel w m) := by
      unfold meanSquare; apply sum_congr rfl; intro m _; simp only [Pi.sub_apply]; ring
    rw [hs] at h
    change meanSquare M H (fun m => count H m - A w H m) ≤ ε*(H:ℝ)^3
    apply h.trans
    change 2*meanSquare M (width X) (fun m => count (width X) m - (width X:ℝ)*localModel w m) + 2*meanSquare M (width X) (fun m => A w (width X) m-(width X:ℝ)*localModel w m) ≤ ε*(width X:ℝ)^3
    dsimp only [H] at hw'
    linarith only [hw',hA']
  · intro h ε he W
    obtain ⟨w,hw,hb⟩ := h (ε/4) (by positivity) (max 5 W)
    refine ⟨w,(le_max_right _ _).trans hw,?_⟩
    filter_upwards [hb, ha w ((le_max_left _ _).trans hw) (ε/4) (by positivity)] with X hX hA
    intro M hM hm
    let H := width X
    have h := change_comparator M H (count H) (A w H) (fun m => (H:ℝ)*localModel w m)
    have h₁ := hX M hM hm
    have h₂ := hA M hM hm
    apply h.trans
    change 2*meanSquare M (width X) (fun m => count (width X) m-A w (width X) m)
      +2*meanSquare M (width X) (fun m => A w (width X) m-(width X:ℝ)*localModel w m) ≤ _
    linarith only [h₁,h₂]

end PrimeHalfGap
end

/- WheelWeights.  -/
section
open Filter Finset
open scoped Classical

namespace PrimeHalfGap.Wheel

theorem twice_width_le {X : ℕ} (hX : 16 ≤ X) : 2 * width X ≤ X := by
  have hx16 : 16 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx : (0 : ℝ) < X := by linarith
  have q : (2 : ℝ) ≤ (X : ℝ) ^ (1/4 : ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ)^4 by norm_num)
      (show (2 : ℝ)^4 ≤ X by norm_num; exact hX) (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹ by norm_num)
    rw [Real.pow_rpow_inv_natCast (by norm_num : 0 ≤ (2 : ℝ)) (by decide : 4 ≠ 0)] at h
    norm_num at h ⊢
    exact h
  have hcomp := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (X : ℝ) by linarith)
    (show (11 / 20 : ℝ) ≤ 3 / 4 by norm_num)
  have hfloor := Nat.floor_le (show 0 ≤ (X : ℝ)^(11/20 : ℝ) by positivity)
  have hreal : 2 * (width X : ℝ) ≤ X := by
    calc
      _ ≤ (X : ℝ)^(1/4 : ℝ) * (X : ℝ)^(3/4 : ℝ) :=
        mul_le_mul q (hfloor.trans hcomp) (by positivity) (by positivity)
      _ = X := by
        rw [← Real.rpow_add hx, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast hreal

theorem centers_above_twice_width {X M m : ℕ} (hX : 16 ≤ X)
    (hM : X ≤ M) (hm : m ∈ centers M (width X)) : 2 * width X ≤ m := by
  exact (twice_width_le hX).trans (hM.trans (mem_Ioc.mp (mem_filter.mp hm).1).1.le)

private theorem three_residues_iff (P : Finset ℕ) {m d : ℕ} (hd : d ≤ m) :
    (∀ p ∈ P, HalfGapEuler.admissible m (d : ZMod p)) ↔
      (∀ p ∈ P, ¬ p ∣ d) ∧ (∀ p ∈ P, ¬ p ∣ m - d) ∧ (∀ p ∈ P, ¬ p ∣ m + d) := by
  have hp (p : ℕ) : HalfGapEuler.admissible m (d : ZMod p) ↔
        (¬ p ∣ d) ∧ (¬ p ∣ m - d) ∧ (¬ p ∣ m + d) := by
    unfold HalfGapEuler.admissible
    rw [← Nat.cast_sub hd, ← Nat.cast_add]
    simp only [ne_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · exact fun h => ⟨fun p hpP => ((hp p).mp (h p hpP)).1,
      fun p hpP => ((hp p).mp (h p hpP)).2.1, fun p hpP => ((hp p).mp (h p hpP)).2.2⟩
  · rintro ⟨ha,hb,hc⟩ p hpP
    exact (hp p).mpr ⟨ha p hpP, hb p hpP, hc p hpP⟩

noncomputable def weight (w n : ℕ) : ℝ :=
  if ∀ p ∈ primes w, ¬p ∣ n then normalizer w else 0

theorem weight_periodic (w : ℕ) : Function.Periodic (weight w) (wheelModulus w) := by
  intro n
  have h (p : ℕ) (hp : p ∈ primes w) : p ∣ n + wheelModulus w ↔ p ∣ n := by
    exact Nat.dvd_add_left (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp)
  have good : (∀ p ∈ primes w, ¬p ∣ n + wheelModulus w) ↔ (∀ p ∈ primes w, ¬p ∣ n) :=
    forall₂_congr fun p hp => not_congr (h p hp)
  unfold weight
  by_cases hn : ∀ p ∈ primes w, ¬p ∣ n
  · rw [ite_eq_left hn, ite_eq_left (good.mpr hn)]
  · rw [ite_eq_right hn, ite_eq_right (mt good.mp hn)]

theorem abs_weight_le (w n : ℕ) : |weight w n| ≤ |normalizer w| := by
  unfold weight
  split_ifs
  · rfl
  · simp

theorem wheelCount_eq_three_weights (w H m : ℕ) (hHm : 2 * H ≤ m) :
    wheelCount w H m = ∑ d ∈ Ioc H (2 * H), weight w d * weight w (m - d) *
      weight w (m + d) := by
  classical
  unfold wheelCount
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm := (mem_Ioc.mp hd).2.trans hHm
  have h := three_residues_iff (primes w) hdm
  change (wheelPass (primes w) m d ↔ _) at h
  simp only [weight]
  by_cases h₀ : ∀ p ∈ primes w, ¬p ∣ d
  · by_cases h₁ : ∀ p ∈ primes w, ¬p ∣ m-d
    · by_cases h₂ : ∀ p ∈ primes w, ¬p ∣ m+d
      · rw [ite_eq_left (h.mpr ⟨h₀,h₁,h₂⟩), ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂]
        ring
      · simp [mt (fun e => (h.mp e).2.2) h₂, h₂]
    · simp [mt (fun e => (h.mp e).2.1) h₁, h₁]
  · simp [mt (fun e => (h.mp e).1) h₀, h₀]

theorem wheelCount_on_centers (w : ℕ) {X M m : ℕ} (hX : 16 ≤ X) (hM : X ≤ M)
    (hm : m ∈ centers M (width X)) :
    wheelCount w (width X) m =
      ∑ d ∈ Ioc (width X) (2 * width X), weight w d * weight w (m - d) *
        weight w (m + d) :=
  wheelCount_eq_three_weights w _ m (centers_above_twice_width hX hM hm)

end PrimeHalfGap.Wheel
end

/- WheelGoal.  -/
section
open Finset Filter
namespace PrimeHalfGap

noncomputable def screened (w H m : ℕ) : ℝ := triple (Wheel.weight w) (Wheel.weight w) (Wheel.weight w) H m

theorem screened_approximation : Approximation screened := by
  intro w hw δ hδ
  filter_upwards [Wheel.wheelCount_eventually hw δ hδ, eventually_ge_atTop (16 : ℕ)] with X hx h16
  intro M hM _
  calc
    _ = ∑ m ∈ centers M (width X), (Wheel.wheelCount w (width X) m -
          (width X:ℝ)*localModel w m)^2 := by
      unfold meanSquare
      apply sum_congr rfl
      intro m hm
      rw [Wheel.wheelCount_on_centers w h16 hM hm]
      rfl
    _ ≤ _ := hx M

theorem exact_prime_comparison :
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      variance X M (width X) ≤ ε*(width X : ℝ)^3) ↔ CorrelationEstimate screened :=
  (frozen_iff_fixed_model unconditional_truncation).trans (fixed_iff_correlation screened screened_approximation)

end PrimeHalfGap
end

/- MovingGoal.  -/
section
open Filter Finset
namespace PrimeHalfGap

theorem cutoff_growth {B : ℕ} (hB : 1 ≤ B) :
    Tendsto (MovingScale.cutoff B) atTop atTop ∧ ∀ᶠ X : ℕ in atTop, MovingScale.cutoff B X ≤ X := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  constructor
  · exact tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (α:=ℝ) (by omega : B ≠ 0)).comp hl)
  · have h := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : 0 < (1:ℝ))).bound zero_lt_one
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hx
    change ‖Real.log (X:ℝ) ^ (B:ℝ)‖ ≤ 1 * ‖(X:ℝ) ^ (1:ℝ)‖ at hx
    rw [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hx
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (Real.log (X:ℝ))^B)).trans hx

theorem dynamic_wheel_pointwise {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 6 ∣ m →
      |Wheel.wheelCount (MovingScale.cutoff B X) (width X) m -
        (width X:ℝ)*localModel (MovingScale.cutoff B X) m| ≤ δ*(width X:ℝ) := by
  let τ := δ/(2+Real.exp 3)
  have ht : 0 < τ := by dsimp [τ]; positivity
  filter_upwards [MovingScale.errors_eventually hB ht,(cutoff_growth hB).1.eventually_ge_atTop 5,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hx hz hH
  intro m hm
  let z := MovingScale.cutoff B X
  let k := MovingScale.depth X
  let H := width X
  have hn := Wheel.normalizer_bounds (z:=z) (by omega)
  have hhn : (0:ℝ)<H := by exact_mod_cast (show 0 < H from hH)
  have h₁ : (z:ℝ)^3 * ((z:ℝ)+1)^6 /(2:ℝ)^k ≤ τ := hx.1
  have h₂ : (z:ℝ)^(k+3) ≤ τ*(H:ℝ) := (div_le_iff₀ hhn).mp hx.2
  calc
    _ ≤ _ := Wheel.Sieve.moving_count_error hz hm H k
    _ ≤ (z:ℝ)^3 * (2*(H:ℝ)*((z:ℝ)+1)^6/(2:ℝ)^k + (z:ℝ)^k * Real.exp 3) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.1 hn.2 3) (by positivity)
    _ = 2*(H:ℝ)*((z:ℝ)^3*((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^(k+3)*Real.exp 3 := by
      rw [pow_add]; ring
    _ ≤ 2*(H:ℝ)*τ + (τ*(H:ℝ))*Real.exp 3 := add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _))
    _ = _ := by dsimp [τ,H]; field_simp

theorem dynamic_model_mean_square {B : ℕ} (hB : 1 ≤ B) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      meanSquare M (width X) (fun m => screened (MovingScale.cutoff B X) (width X) m -
        (width X:ℝ)*localModel X m) ≤ η*(width X:ℝ)^3 := by
  let z := MovingScale.cutoff B
  have hd : 0 < η/4 := by linarith
  filter_upwards [moving_model z (cutoff_growth hB).1 (cutoff_growth hB).2 _ hd,
    dynamic_wheel_pointwise hB (Real.sqrt_pos.mpr hd), eventually_ge_atTop (16:ℕ)] with X ha hp h16
  intro M hXM hMX
  let H := width X
  have hc : ((centers M H).card:ℝ) ≤ H := by exact_mod_cast
    (show (centers M H).card ≤ H from (card_filter_le ..).trans (by simp))
  let S := fun m => (H:ℝ)*localModel X m
  let Sw := fun m => (H:ℝ)*localModel (z X) m
  have hb : meanSquare M H (screened (z X) H - Sw) ≤ (η/4)*(H:ℝ)^3 := by
    calc
      _ ≤ ∑ _m ∈ centers M H, (Real.sqrt (η/4)*(H:ℝ))^2 := by
        apply sum_le_sum; intro m hm
        have he : screened (z X) H m = Wheel.wheelCount (z X) H m :=
          (Wheel.wheelCount_on_centers _ h16 hXM hm).symm
        change (screened (z X) H m - (H:ℝ)*localModel (z X) m)^2 ≤ _
        rw [he,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp m (mem_filter.mp hm).2) 2
      _ = ((centers M H).card:ℝ)*(Real.sqrt (η/4)*(H:ℝ))^2 := by simp
      _ ≤ (H:ℝ)*(Real.sqrt (η/4)*(H:ℝ))^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by rw [mul_pow,Real.sq_sqrt hd.le]; ring
  have hh : meanSquare M H (Sw-S) = (H:ℝ)^2*modelDifference X (z X) M H := by
    unfold meanSquare modelDifference; rw [mul_sum]
    apply sum_congr rfl; intro m _; dsimp [Sw,S]; ring
  have hscale := mul_le_mul_of_nonneg_left (ha M hXM hMX) (sq_nonneg (H:ℝ))
  have h := change_comparator M H (screened (z X) H) Sw S
  rw [hh] at h
  exact h.trans (by dsimp only [H,z] at hb hscale ⊢; linarith only [hb,hscale])

end PrimeHalfGap
end

/- Dec12MixedEuler.  -/
section
open Finset Filter HalfGapEuler
namespace PrimeHalfGap.Wheel.Sieve

private theorem pairFactor_le {p : ℕ} (hp : 5 ≤ p) (m : ℕ) :
    let f := (1 - (if p ∣ m then 1 else 2 : ℝ)/(p:ℝ)) / (1-1/(p:ℝ))^2
    0 ≤ f ∧ f ≤ if p ∣ m then correction p else 1 := by
  intro f
  have hl : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ) - 1 := by linarith
  have h₃ : 0 < (p:ℝ) - 3 := by linarith
  have h₂ : 0 < 1 - 1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  dsimp only [f,correction]
  split_ifs
  · exact ⟨div_nonneg h₂.le (sq_nonneg _), by field_simp; nlinarith⟩
  · refine ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hp').mpr (by linarith))) (sq_nonneg _),?_⟩
    rw [div_le_iff₀ (sq_pos_of_pos h₂)]
    field_simp; nlinarith

theorem mixedEuler_upper {w z X : ℕ} (hw : 5 ≤ w) (hwz : w ≤ z)
    (hzX : z ≤ X) (m : ℕ) :
    localModel w m * (∏ p ∈ (Ioc w z).filter Nat.Prime,
      (1 - (if p ∣ m then 1 else 2 : ℝ) / (p:ℝ)) / (1 - 1 / (p:ℝ)) ^ 2) ≤
      localModel X m + (54/(w:ℝ))*Z X m := by
  let S := (Ioc w z).filter Nat.Prime
  let F (p : ℕ) := (1 - (if p ∣ m then 1 else 2 : ℝ)/(p:ℝ))/(1-1/(p:ℝ))^2
  have hp {p : ℕ} (hx : p ∈ S) : 5 ≤ p := hw.trans (mem_Ioc.mp (mem_filter.mp hx).1).1.le
  have ht : (∏ p ∈ S, F p) ≤ ∏ p ∈ S.filter (fun p => p ∣ m), correction p := by
    conv_rhs => rw [prod_filter]
    exact prod_le_prod₀ (fun p h => (pairFactor_le (hp h) m).1)
      (fun p h => (pairFactor_le (hp h) m).2)
  have he : S.filter (fun p => p ∣ m) = primeSupport z m \ primeSupport w m := by
    ext p
    simp only [S,mem_filter,mem_Ioc,Finset.mem_sdiff,mem_primeSupport]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,hd⟩
      exact ⟨⟨by omega,h₂,h₃,hd⟩,fun h => h₁.not_ge h.2.1⟩
    · rintro ⟨⟨ha,hb,hc,hd⟩,hn⟩
      exact ⟨⟨⟨lt_of_not_ge (fun hl => hn ⟨ha,hl,hc,hd⟩),hb⟩,hc⟩,hd⟩
  rw [he] at ht
  have hZ : Z w m * (∏ p ∈ S,F p) ≤ Z X m := by
    apply le_trans _ (Z_mono hzX m)
    apply (mul_le_mul_of_nonneg_left ht (zero_le_one.trans (one_le_Z w m))).trans_eq
    rw [mul_comm]
    exact prod_sdiff (primeSupport_mono hwz m)
  have hb := (B_diff_simple hw (hwz.trans hzX)).2
  rw [localModel_eq_Z, localModel_eq_Z, mul_assoc]
  apply (mul_le_mul_of_nonneg_left hZ (mul_nonneg (by norm_num : (0:ℝ)≤9) (B_bounds w).1)).trans
  change 9*B w*Z X m ≤ 9*B X*Z X m + 54/(w:ℝ)*Z X m
  have h := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (one_le_Z X m))
  rw [show (54:ℝ)/(w:ℝ) = 9*(6/(w:ℝ)) by ring]
  linarith only [h]

end PrimeHalfGap.Wheel.Sieve
end
