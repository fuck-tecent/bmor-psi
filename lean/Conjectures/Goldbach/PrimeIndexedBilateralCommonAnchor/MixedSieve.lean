import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Sieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Transfer
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WingReduction

open Finset

namespace BilateralAnchor

-- The two auxiliary inequalities are the private truncation lemmas from
-- PrimeIndexedBilateralCommonAnchor.Sieve. The final summation allows weights.
private theorem weighted_indicator {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (b : ι → Prop) [DecidablePred b] (k : ℕ) (ho : Odd k) :
    (∑ T ∈ P.powerset.filter (fun T => T.card ≤ k),
      (-1 : ℝ) ^ T.card * (if ∀ i ∈ T, b i then 1 else 0)) ≤
      if ∀ i ∈ P, ¬ b i then 1 else 0 := by
  by_cases h : ∀ i ∈ P, ¬ b i
  · rw [ite_eq_left h, sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro T hT hne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
      have hn : ¬ ∀ j ∈ T, b j := fun ht =>
        h i (mem_powerset.mp (mem_filter.mp hT).1 hi) (ht i hi)
      simp [hn]
  rw [ite_eq_right h, sum_filter]
  push Not at h
  obtain ⟨i, hi, hb⟩ := h
  have hp := sum_powerset_insert (notMem_erase i P) (fun T =>
    if T.card ≤ k then (-1 : ℝ) ^ T.card * (if ∀ j ∈ T, b j then 1 else 0) else 0)
  rw [insert_erase hi] at hp
  rw [hp, ← sum_add_distrib]
  apply sum_nonpos
  intro T hT
  have hne : i ∉ T := fun ht => notMem_erase i P (mem_powerset.mp hT ht)
  simp only [card_insert_of_notMem hne, forall_mem_insert, hb, true_and]
  rcases lt_trichotomy T.card k with hlt | heq | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt), pow_succ]
    ring_nf
    exact le_rfl
  · simp only [heq, ho.neg_one_pow, le_refl, ↓reduceIte, Nat.not_succ_le_self]
    split_ifs <;> norm_num
  · rw [ite_eq_right (by omega : ¬ T.card ≤ k), ite_eq_right (by omega : ¬ T.card + 1 ≤ k)]
    simp

private theorem weighted_product {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (r : ι → ℝ) (k : ℕ) (hr : ∀ i ∈ P, 0 ≤ r i) :
    (∏ i ∈ P, (1 - r i)) - (∏ i ∈ P, (1 + 2 * r i)) / 2 ^ k ≤
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k),
        (-1 : ℝ) ^ T.card * ∏ i ∈ T, r i := by
  simp only [sub_eq_add_neg (1 : ℝ), prod_one_add]
  rw [sum_div, ← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun T hT => ?_
  rw [prod_neg, prod_mul_distrib, prod_const]
  have hprod : 0 ≤ ∏ i ∈ T, r i :=
    prod_nonneg fun i hi => hr i (mem_powerset.mp hT hi)
  by_cases h : T.card ≤ k
  · rw [ite_eq_left h]
    exact sub_le_self _ (by positivity)
  rw [ite_eq_right h, sub_nonpos, le_div_iff₀ (by positivity)]
  have hsign : (-1 : ℝ) ^ T.card ≤ 1 := by
    simpa using le_abs_self ((-1 : ℝ) ^ T.card)
  calc
    _ ≤ (1 * ∏ i ∈ T, r i) * 2 ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsign hprod) (by positivity)
    _ = 2 ^ k * ∏ i ∈ T, r i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_ge h)) hprod


/-- An odd Bonferroni lower bound with nonnegative weights and a prescribed
model mass, allowing a common error for the intersections up to order k. -/
theorem weighted_sieve {ι α : Type*} [DecidableEq ι] (P : Finset ι) (S : Finset α)
    (bad : ι → α → Prop) [∀ i x, Decidable (bad i x)] (r : ι → ℝ)
    (k : ℕ) (ho : Odd k) (hr : ∀ i ∈ P, 0 ≤ r i) (E : ℝ) (he : 0 ≤ E)
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ T ∈ P.powerset, T.card ≤ k →
      |(∑ x ∈ S with ∀ i ∈ T, bad i x, w x) - A * ∏ i ∈ T, r i| ≤ E) :
    A * ((∏ i ∈ P, (1 - r i)) - (∏ i ∈ P, (1 + 2 * r i)) / 2 ^ k) -
      (P.powerset.filter (fun T => T.card ≤ k)).card * E ≤
        ∑ x ∈ S with ∀ i ∈ P, ¬ bad i x, w x := by
  let F := P.powerset.filter (fun T => T.card ≤ k)
  calc
    _ ≤ A * (∑ T ∈ F, (-1 : ℝ) ^ T.card * ∏ i ∈ T, r i) - F.card * E :=
      sub_le_sub (mul_le_mul_of_nonneg_left (weighted_product P r k hr) ha) le_rfl
    _ = ∑ T ∈ F, ((-1 : ℝ) ^ T.card * (A * ∏ i ∈ T, r i) - E) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ T ∈ F, (-1 : ℝ) ^ T.card * (∑ x ∈ S with ∀ i ∈ T, bad i x, w x) := by
      refine sum_le_sum fun T hT => ?_
      have ht := h T (mem_filter.mp hT).1 (mem_filter.mp hT).2
      have hs : |(-1 : ℝ) ^ T.card * ((∑ x ∈ S with ∀ i ∈ T, bad i x, w x) -
          A * ∏ i ∈ T, r i)| ≤ E := by
        rw [abs_mul]
        calc
          _ ≤ |(-1 : ℝ) ^ T.card| * E := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
          _ ≤ 1 * E := mul_le_mul_of_nonneg_right (by simp) he
          _ = E := one_mul E
      rw [mul_sub] at hs
      linarith only [(abs_le.mp hs).1]
    _ = ∑ x ∈ S, (∑ T ∈ F,
        (-1 : ℝ) ^ T.card * (if ∀ i ∈ T, bad i x then 1 else 0)) * w x := by
      simp_rw [sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      simp only [sum_filter, mul_sum, mul_assoc, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ x ∈ S, (if ∀ i ∈ P, ¬ bad i x then (1 : ℝ) else 0) * w x :=
      sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (weighted_indicator P (fun i => bad i x) k ho) (hw x)
    _ = _ := by simp only [sum_filter, ite_mul, one_mul, zero_mul]

end BilateralAnchor

open Finset

namespace BilateralAnchor

def mixBans (X p : ℕ) : Finset (ZMod p) :=
  if p ≤ 3 then {0}
  else ({0, (X : ZMod p) * 6⁻¹} : Finset (ZMod p)).filter fun z => (X : ZMod p) + 6*z ≠ 0

def mixDen (p : ℕ) : ℕ := if p ≤ 3 then p else p-1

noncomputable def mixRate (X p : ℕ) : ℝ := (mixBans X p).card / (mixDen p : ℝ)

private lemma mix_large_rate (X p : ℕ) (hp : 3 < p) :
    mixRate X p ≤ 2 / ((p : ℝ) - 1) := by
  have hc : (mixBans X p).card ≤ 2 := by
    rw [mixBans, ite_eq_right (not_le.mpr hp)]
    exact (card_filter_le _ _).trans ((card_insert_le _ _).trans (by simp))
  have h3 : (3 : ℝ) < p := by exact_mod_cast hp
  rw [mixRate, mixDen, ite_eq_right (not_le.mpr hp), Nat.cast_sub (by omega), Nat.cast_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by linarith)

theorem mix_rate (X p : ℕ) (hp : p.Prime) :
    0 ≤ mixRate X p ∧ mixRate X p ≤ 3 / p := by
  refine ⟨by unfold mixRate; positivity, ?_⟩
  by_cases h : p ≤ 3
  · simp only [mixRate, mixBans, mixDen, ite_eq_left h, card_singleton, Nat.cast_one]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have h3 : (3 : ℝ) < p := by exact_mod_cast (lt_of_not_ge h)
  refine (mix_large_rate X p (lt_of_not_ge h)).trans ?_
  apply (div_le_div_iff₀ (by linarith) (Nat.cast_pos.mpr hp.pos)).mpr
  linarith

theorem mix_unit (X p : ℕ) (hp : p.Prime) (h2 : (X : ZMod 2) ≠ 0)
    (h3 : (X : ZMod 3) ≠ 0) (z : ZMod p) (hz : z ∈ mixBans X p) :
    (X : ZMod p) + 6*z ≠ 0 := by
  by_cases h : p ≤ 3
  · rw [mixBans, ite_eq_left h, mem_singleton] at hz
    rw [hz, mul_zero, add_zero]
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · exact h2
    · exact h3
  rw [mixBans, ite_eq_right h] at hz
  exact (mem_filter.mp hz).2

theorem mix_avoids (X v p : ℕ) (hp : p.Prime) (h2 : (X : ZMod 2) ≠ 0)
    (h3 : (X : ZMod 3) ≠ 0) (hx : 6*v ≤ X) (hn : (v : ZMod p) ∉ mixBans X p)
    (hu : ((X + 6*v : ℕ) : ZMod p) ≠ 0) :
    (v : ZMod p) ≠ 0 ∧ ((X - 6*v : ℕ) : ZMod p) ≠ 0 := by
  rw [Nat.cast_sub hx, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h : p ≤ 3
  · rw [mixBans, ite_eq_left h, mem_singleton] at hn
    refine ⟨hn, ?_⟩
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · simpa only [show (6 : ZMod 2) = 0 by decide, zero_mul, sub_zero] using h2
    · simpa only [show (6 : ZMod 3) = 0 by decide, zero_mul, sub_zero] using h3
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hu
  rw [mixBans, ite_eq_right h, mem_filter, and_iff_left hu, mem_insert, mem_singleton,
    not_or] at hn
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 6), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by exact hd) with h' | h'
    · exact h ((Nat.le_of_dvd (by decide : 0 < 2) h').trans (by decide))
    · exact h (Nat.le_of_dvd (by decide : 0 < 3) h')
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨hn.1, fun he => hn.2 ?_⟩
  rw [sub_eq_zero.mp he, mul_comm (6 : ZMod p), mul_inv_cancel_right₀ h6]

private noncomputable def mixLower (p : ℕ) : ℝ :=
  (p : ℝ)^2 * ((p : ℝ) - 3) / ((p : ℝ) - 1)^3

private lemma mixLower_range (p : ℕ) (hp : 4 ≤ p) :
    0 ≤ mixLower p ∧ mixLower p ≤ 1 := by
  have h : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h3 : 0 < (p : ℝ) - 3 := by linarith
  unfold mixLower
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  ring_nf
  linarith

private lemma mixLower_prod (R : ℕ) (hR : 3 ≤ R) :
    (∏ p ∈ Icc 4 R, mixLower p) =
      2 * (R : ℝ)^2 / (9 * ((R : ℝ) - 1) * ((R : ℝ) - 2)) := by
  induction R, hR using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt]
  | succ m hm ih =>
    rw [prod_Icc_succ_top (by omega), ih, mixLower]
    have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : 0 < (m : ℝ) := by linarith
    have h1 : 0 < (m : ℝ) - 1 := by linarith
    have h2 : 0 < (m : ℝ) - 2 := by linarith
    push_cast
    rw [show (m : ℝ) + 1 - 3 = (m : ℝ) - 2 by ring, add_sub_cancel_right,
      show (m : ℝ) + 1 - 2 = (m : ℝ) - 1 by ring]
    field_simp

private noncomputable def mixFactor (X p : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) - 1))^2 * (1 - mixRate X p)

private lemma mixLower_le (X p : ℕ) (hp : 4 ≤ p) :
    mixLower p ≤ mixFactor X p := by
  have h : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  calc
    mixLower p = ((p : ℝ) / ((p : ℝ) - 1))^2 * (1 - 2 / ((p : ℝ) - 1)) := by
      unfold mixLower
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (mix_large_rate X p hp)) (sq_nonneg _)

theorem mix_factor (X R : ℕ) (hR : 3 ≤ R) :
    1 / 16 ≤ scaleM R ^ 2 * ∏ p ∈ primesTo R, (1 - mixRate X p) := by
  rw [scaleM, ← prod_pow, ← prod_mul_distrib]
  change 1 / 16 ≤ ∏ p ∈ primesTo R, mixFactor X p
  let S := (primesTo R).filter fun p => 4 ≤ p
  have hsub : S ⊆ Icc 4 R := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2,
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2⟩
  have hb (p : ℕ) (hp : p ∈ Icc 4 R) := mixLower_range p (mem_Icc.mp hp).1
  have hsmall : 1 ≤ ∏ p ∈ (primesTo R).filter (fun p => ¬ 4 ≤ p), mixFactor X p := by
    refine one_le_prod₀ fun p hp => ?_
    have h2 := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
    have hl := (mem_filter.mp hp).2
    interval_cases p <;> norm_num [mixFactor, mixRate, mixDen, mixBans]
  calc
    (1 : ℝ) / 16 ≤ ∏ p ∈ Icc 4 R, mixLower p := by
      rw [mixLower_prod R hR]
      have h : (3 : ℝ) ≤ R := by exact_mod_cast hR
      have h1 : 0 < (R : ℝ) - 1 := by linarith
      have h2 : 0 < (R : ℝ) - 2 := by linarith
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    _ ≤ ∏ p ∈ S, mixLower p :=
      prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => (hb p hp).1)
        (fun p hp _ => (hb p hp).2)
    _ ≤ ∏ p ∈ S, mixFactor X p :=
      prod_le_prod₀ (fun p hp => (hb p (hsub hp)).1)
        (fun p hp => mixLower_le X p (mem_filter.mp hp).2)
    _ ≤ _ := by
      rw [← prod_filter_mul_prod_filter_not (primesTo R) (fun p => 4 ≤ p) (mixFactor X)]
      exact le_mul_of_one_le_right (prod_nonneg fun p hp =>
        (hb p (hsub hp)).1.trans (mixLower_le X p (mem_filter.mp hp).2)) hsmall

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem mixed_class (X v m : ℕ) [NeZero m] (z : ZMod m) :
    (v : ZMod m) = z ↔ (X + 6*v) % (6*m) = (X + 6*z.val) % (6*m) := by
  have hz : (v : ZMod m) = z ↔ v ≡ z.val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [hz]
  exact ⟨fun h => (h.mul_left' 6).add_left X, fun h =>
    Nat.ModEq.mul_left_cancel' (by decide : 6 ≠ 0) (Nat.ModEq.add_left_cancel' X h)⟩

private theorem mixed_reindex (X h m : ℕ) [NeZero m] (z : ZMod m) :
    (∑ v ∈ Ioc h (2*h) with ((v : ℕ) : ZMod m) = z, w (X + 6*v)) =
      ∑ n ∈ Icc (X + 6*h + 1) (X + 12*h) with n % (6*m) = (X + 6*z.val) % (6*m), w n := by
  refine sum_bij (fun v _ => X + 6*v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    obtain ⟨hv, hz⟩ := mem_filter.mp hv
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (mixed_class X v m z).mp hz⟩
  · intro v _ v' _ he
    omega
  · intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    have h6 : n ≡ X + 6*z.val [MOD 6] :=
      Nat.ModEq.of_dvd (dvd_mul_right 6 m) he
    unfold Nat.ModEq at h6
    have hv : X + 6*((n-X)/6) = n := by omega
    refine ⟨(n-X)/6, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, hv⟩
    exact (mixed_class X _ m z).mpr (by rw [hv]; exact he)

theorem mixed_ap (N L j D t X m : ℕ) [NeZero m] (hn : 2 ≤ N) (hj : 0 < j)
    (hd : 6*m ≤ D) (hwin : Icc (X + 6*H N + 1) (X + 12*H N) ⊆ windows N L t)
    (A : Finset (ZMod m)) (ha : ∀ z ∈ A, (X + 6*z.val).Coprime (6*m)) :
    |(∑ v ∈ Ioc (H N) (2*H N) with ((v : ℕ) : ZMod m) ∈ A, w (X + 6*v)) -
        A.card * ((6 * (H N : ℝ)) / ((6*m).totient : ℝ))| ≤
      (m : ℝ) * apCost N L D j t := by
  have hm : 0 < 6*m := Nat.mul_pos (by decide) (NeZero.pos m)
  have hcard : (Icc (X + 6*H N + 1) (X + 12*H N)).card = 6 * H N := by
    rw [Nat.card_Icc]
    omega
  have herr (z : ZMod m) (hz : z ∈ A) :
      |(∑ v ∈ Ioc (H N) (2*H N) with ((v : ℕ) : ZMod m) = z, w (X + 6*v)) -
        6 * (H N : ℝ) / ((6*m).totient : ℝ)| ≤ apCost N L D j t := by
    have hcop := ha z hz
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hcop
    have h := apCost_spec N L D j t (6*m) ((X + 6*z.val) % (6*m)) _ _ hn hj
      (mem_Icc.mpr ⟨hm, hd⟩) (Nat.mod_lt _ hm) hcop hwin
    rw [mixed_reindex]
    simpa only [hcard, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [← sum_fiberwise_eq_sum_filter (Ioc (H N) (2*H N)) A (fun v : ℕ => (v : ZMod m))
    (fun v => w (X + 6*v)), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum herr).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ A).trans_eq (ZMod.card m)) (apCost_nonneg _ _ _ _ _)

end BilateralAnchor

open Finset

namespace BilateralAnchor

/- CRT induction from WingSieve.wing_crt, itself adapted from bans_crt. -/
private theorem mix_crt (bad : ∀ p : ℕ, Finset (ZMod p)) (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p)
    (m : ℕ) [NeZero m] (hm : m = ∏ p ∈ T, p) :
    ∃ R : Finset (ZMod m), R.card = ∏ p ∈ T, (bad p).card ∧
      ∀ x : ℕ, (x : ZMod m) ∈ R ↔ ∀ p ∈ T, (x : ZMod p) ∈ bad p := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty] at hm
    subst m
    exact ⟨univ, by simp, by simp only [mem_univ, notMem_empty, false_implies, implies_true]⟩
  | @insert p T hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have ht' (q : ℕ) (hq : q ∈ T) := ht q (mem_insert_of_mem hq)
    let d := ∏ q ∈ T, q
    have hc : Nat.Coprime p d := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp (ht' q hq)).mpr (fun he => hn (he.symm ▸ hq))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero d := ⟨(prod_pos fun q hq => (ht' q hq).pos).ne'⟩
    rw [prod_insert hn] at hm
    subst m
    obtain ⟨R,hr,hr'⟩ := ih ht' d rfl
    let e := ZMod.chineseRemainder hc
    refine ⟨univ.filter (fun x => e x ∈ bad p ×ˢ R), ?_, ?_⟩
    · rw [prod_insert hn, ← hr, ← card_product]
      apply card_equiv e.toEquiv
      intro z
      simp only [mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe]
      rfl
    · intro x
      simp only [mem_filter, mem_univ, true_and, map_natCast, mem_product,
        Prod.fst_natCast, Prod.snd_natCast, hr', forall_mem_insert]

private theorem mix_totient (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) :
    (6 * ∏ p ∈ T, p).totient = 2 * ∏ p ∈ T, mixDen p := by
  induction T using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; decide
  | @insert p T hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have ht' (q : ℕ) (hq : q ∈ T) := ht q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hp (ht' q hq)).mpr (fun he => hn (he.symm ▸ hq))
    rw [prod_insert hn, prod_insert hn, mul_left_comm 6 p, mul_left_comm 2 (mixDen p)]
    by_cases hs : p ≤ 3
    · have hd : p ∣ 6 := by
        have := hp.two_le
        interval_cases p <;> decide
      rw [Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hd _), ih ht', mixDen, ite_eq_left hs]
    · have hd : ¬p ∣ 6 := by
        intro he
        rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from he) with h | h
        · exact hs ((Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide))
        · exact hs (Nat.le_of_dvd (by decide : 0 < 3) h)
      have hnd := hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hd).mul_right hcop)
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hnd, ih ht', mixDen, ite_eq_right hs]

private theorem mix_coprime (X v : ℕ) (h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime) (hv : ∀ p ∈ T, (v : ZMod p) ∈ mixBans X p) :
    (X + 6*v).Coprime (6 * ∏ p ∈ T, p) := by
  apply Nat.Coprime.mul_right
  · have h₂ : ¬2 ∣ X := fun hd => h2 ((ZMod.natCast_eq_zero_iff X 2).mpr hd)
    have h₃ : ¬3 ∣ X := fun hd => h3 ((ZMod.natCast_eq_zero_iff X 3).mpr hd)
    change (X + 6*v).Coprime (2 * 3)
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ X + 6*v)).symm).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ X + 6*v)).symm
  · refine Nat.coprime_prod_right_iff.mpr fun p hp => Nat.Coprime.symm ?_
    apply (ht p hp).coprime_iff_not_dvd.mpr
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hz
    exact mix_unit X p (ht p hp) h2 h3 _ (hv p hp) hz

theorem mix_residues (N L j D t X R k : ℕ) (hn : 2 ≤ N) (hj : 0 < j) (hd : 6*R^k ≤ D)
    (hwin : Icc (X + 6*H N + 1) (X + 12*H N) ⊆ windows N L t)
    (hR : 3 ≤ R) (h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (T : Finset ℕ) (ht : T ∈ (primesTo R).powerset) (htk : T.card ≤ k) :
    |(∑ v ∈ Ioc (H N) (2*H N) with ∀ p ∈ T, ((v : ℕ) : ZMod p) ∈ mixBans X p,
        w (X + 6*v)) - 3 * (H N : ℝ) * ∏ p ∈ T, mixRate X p| ≤
      (R : ℝ)^k * apCost N L D j t := by
  have hsub := mem_powerset.mp ht
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := (mem_filter.mp (hsub h)).2
  let m := ∏ p ∈ T, p
  have hm : m ≤ R ^ k := by
    calc
      _ ≤ ∏ _p ∈ T, R := prod_le_prod (fun p h => (mem_Icc.mp (mem_filter.mp (hsub h)).1).2)
      _ = R ^ T.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) htk
  let _ : NeZero m := ⟨(prod_pos fun p h => (hp p h).pos).ne'⟩
  obtain ⟨A, hA, he⟩ := mix_crt (mixBans X) T hp m rfl
  have ha (z : ZMod m) (hz : z ∈ A) : (X + 6*z.val).Coprime (6*m) :=
    mix_coprime X z.val h2 h3 T hp ((he z.val).mp (by rwa [ZMod.natCast_zmod_val]))
  have h := mixed_ap N L j D t X m hn hj ((Nat.mul_le_mul_left 6 hm).trans hd) hwin A ha
  have hφ : (6*m).totient = 2 * ∏ p ∈ T, mixDen p := mix_totient T hp
  have heq : (A.card : ℝ) * (6 * (H N : ℝ) / ((6*m).totient : ℝ)) =
      3 * (H N : ℝ) * ∏ p ∈ T, mixRate X p := by
    rw [hA, hφ, Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
    simp only [mixRate, prod_div_distrib, div_mul_eq_div_div]
    ring
  rw [heq] at h
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (apCost_nonneg _ _ _ _ _))

end BilateralAnchor

open Finset
namespace BilateralAnchor

private theorem mixed_compatible {X R v : ℕ} (h2 : (X : ZMod 2) ≠ 0)
    (h3 : (X : ZMod 3) ≠ 0) (hx : 6*v ≤ X) (hv : R < X+6*v)
    (h : ∀ p ∈ primesTo R, (v : ZMod p) ∉ mixBans X p) :
    (scaleM R)^2 * w (X+6*v) =
      roughWeight R v * roughWeight R (X-6*v) * w (X+6*v) := by
  by_cases hp : (X+6*v).Prime
  · have hs (p : ℕ) (hpr : p ∈ primesTo R) :
        (v : ZMod p) ≠ 0 ∧ ((X-6*v : ℕ) : ZMod p) ≠ 0 := by
      obtain ⟨hm, hpp⟩ := mem_filter.mp hpr
      have he : p < X+6*v := (mem_Icc.mp hm).2.trans_lt hv
      refine mix_avoids X v p hpp h2 h3 hx (h p hpr) ?_
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with heq | heq
      · exact hpp.ne_one heq
      · exact he.ne heq
    rw [roughWeight, roughWeight, ite_eq_left (fun p hpr => (hs p hpr).1),
      ite_eq_left (fun p hpr => (hs p hpr).2), sq]
  · simp [w, hp]

theorem mixed_count (X H R k : ℕ) (hR : 3 ≤ R) (hRH : R ≤ 6*H)
    (ho : Odd k) (hsize : 128 * (R : ℝ)^8 ≤ 2^k)
    (hx : 12*H ≤ X) (h2 : (X : ZMod 2) ≠ 0) (h3 : (X : ZMod 3) ≠ 0)
    (E : ℝ) (he : 0 ≤ E)
    (hres : ∀ T ∈ (primesTo R).powerset, T.card ≤ k →
      |(∑ v ∈ Ioc H (2*H) with ∀ p ∈ T, ((v:ℕ) : ZMod p) ∈ mixBans X p,
        w (X+6*v)) - 3 * (H : ℝ) * ∏ p ∈ T, mixRate X p| ≤ (R:ℝ)^k * E) :
    (H : ℝ)/8 - (scaleM R)^2 * ((R:ℝ)^k)^2 * E ≤
      ∑ v ∈ Ioc H (2*H), roughWeight R v * roughWeight R (X-6*v) * w (X+6*v) := by
  have hr (p : ℕ) (hp : p ∈ primesTo R) := mix_rate X p (mem_filter.mp hp).2
  let A := scaleM R ^ 2
  let P := primesTo R
  let T := (P.powerset.filter fun s => s.card ≤ k)
  let Y := (R : ℝ)^k
  let B := (∏ p ∈ P, (1 - mixRate X p))
  let D := (∏ p ∈ P, (1 + 2 * mixRate X p)) / 2^k
  have hs := weighted_sieve P (Ioc H (2*H)) (fun p v => (v : ZMod p) ∈ mixBans X p)
    (mixRate X) k ho (fun p hp => (hr p hp).1) (Y*E) (by positivity)
    (fun v => w (X+6*v)) (fun _ => w_nonneg _) (3*H) (by positivity) hres
  have ha : A ≤ (R:ℝ)^2 := pow_le_pow_left₀
    (zero_le_one.trans (scaleM_bound R hR).1) (scaleM_bound R hR).2 _
  have ht : A * D ≤ 1/128 := by
    unfold D
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have ht' : 0 ≤ ∏ p ∈ P, (1 + 2 * mixRate X p) := prod_nonneg fun p hp =>
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (hr p hp).1))
    have h := mul_le_mul ha (tail_bound R hR _ hr) ht' (by positivity)
    exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 128)).trans
      (by ring_nf at hsize ⊢; exact hsize)
  have hm : 1/16 ≤ A * B := mix_factor X R hR
  have hl : 1/8 ≤ 3 * (A * (B-D)) := by rw [mul_sub]; linarith only [ht,hm]
  have hcard : (T.card : ℝ) ≤ Y := by unfold Y; exact_mod_cast subset_bound R k hR
  have hA : 0 ≤ A := sq_nonneg _
  calc
    _ ≤ A * (3 * H * (B-D) - T.card * (Y*E)) := by
      rw [mul_sub]
      refine sub_le_sub ?_ ?_
      · exact (show (H : ℝ)/8 = (H:ℝ)*(1/8) by ring).le.trans
          ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_eq (by ring))
      · refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Y*E)) hA).trans_eq ?_
        unfold A Y
        ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hs hA).trans ?_
      rw [mul_sum]
      refine (sum_le_sum (fun v hv => (mixed_compatible h2 h3
        (show 6*v ≤ X by have := (mem_Ioc.mp (mem_filter.mp hv).1).2; omega)
        (show R < X+6*v by have := (mem_Ioc.mp (mem_filter.mp hv).1).1; omega)
        (mem_filter.mp hv).2).le)).trans ?_
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => ?_)
      exact mul_nonneg (mul_nonneg (roughWeight_nonneg hR _) (roughWeight_nonneg hR _))
        (w_nonneg _)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def mixDepth (N : ℕ) := 3 * (8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊) + 1

theorem mix_odd (N : ℕ) : Odd (mixDepth N) := by
  unfold mixDepth
  refine ⟨12 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊, ?_⟩
  omega

theorem mix_sizes : ∀ᶠ N : ℕ in atTop,
    let R := expCut N
    let k := mixDepth N
    3 ≤ R ∧ 128 * (R : ℝ)^8 ≤ 2^k ∧ 6 * (R : ℝ)^k ≤ arcScale N ∧
    6 * R^k ≤ N ∧ R ≤ 6 * H N := by
  filter_upwards [scale_bounds, expCut_bounds_strong, eventually_height,
    scale_tendsto.eventually_ge_atTop 1000] with N hs he hn hT
  let R := expCut N
  let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
  let Y := (Real.log N)^(1 / 4 : ℝ)
  let T := arcScale N
  obtain ⟨hR, h₁, h₂⟩ := he
  obtain ⟨_,_,_,hx,_,_,hb,_,_,_,hh,_⟩ := hs
  change 3 ≤ R at hR
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have ht : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 1000).trans hT
  have hx3 : 1 ≤ (Real.log N)^3 := one_le_pow₀ hx
  have hlow : 128 * (R : ℝ)^3 ≤ 2^k :=
    (le_mul_of_one_le_right (by positivity) hx3).trans h₁
  have hi : 6 * ((R : ℝ)^k * R) ≤ Real.exp (Y/10) := by
    refine le_trans ?_ h₂
    exact (mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 100000)
      (by positivity : 0 ≤ (R : ℝ)^k * R)).trans (le_mul_of_one_le_right (by positivity) hx3)
  have hband : 6 * (R : ℝ)^(mixDepth N) ≤ T := by
    have hY : 0 ≤ Y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
    calc
      _ = 6 * ((R : ℝ)^k)^3 * R := by
        change 6 * (R : ℝ)^(3*k+1) = _
        rw [pow_succ, mul_comm 3 k, pow_mul]; ring
      _ ≤ 6^3 * ((R : ℝ)^k)^3 * (R : ℝ)^3 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (le_self_pow₀ hr (by decide)) (by positivity) (by positivity)
      _ = (6 * ((R : ℝ)^k * R))^3 := by ring
      _ ≤ (Real.exp (Y/10))^3 := pow_le_pow_left₀ (by positivity) hi 3
      _ ≤ Real.exp Y := by rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num; linarith
      _ ≤ T := hb
  have hband' : 6 * R^(mixDepth N) ≤ H N := by
    exact_mod_cast hband.trans ((le_self_pow₀ ht (by decide : 99 ≠ 0)).trans hh)
  have hm : R ≤ R^(mixDepth N) := le_self_pow₀ (by omega) (by unfold mixDepth; omega)
  refine ⟨hR, ?_, hband, by change 6 * R^(mixDepth N) ≤ N; have := hn.1; omega, by omega⟩
  calc
    _ ≤ 128^3 * (R : ℝ)^9 := mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)
    _ = (128 * (R : ℝ)^3)^3 := by ring
    _ ≤ ((2 : ℝ)^k)^3 := pow_le_pow_left₀ (by positivity) hlow 3
    _ ≤ (2 : ℝ)^mixDepth N := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by change k*3 ≤ 3*k+1; omega)

end BilateralAnchor


open Filter Finset
namespace BilateralAnchor

theorem mix_packet {C : ℝ} (hc : 0 < C) (hms : WindowMS C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ 50 * H N →
      let R := expCut N
      let k := mixDepth N
      (Real.log N)^3 * ((R : ℝ)^k)^2 *
        (∑ t ∈ range (N / H N + 1), apCost N L (6*R^k) (arcWidth N) t) ≤ ε * N := by
  let V := max 1 (1 / ε)
  filter_upwards [mix_sizes, eventually_height, scale_bounds, scale_tendsto.eventually_ge_atTop 1000,
    scale_tendsto.eventually_ge_atTop (130 * Real.sqrt C), scale_tendsto.eventually_ge_atTop V]
    with N hm hn hb ht hC hv
  intro L hL
  let T := arcScale N
  let D := 6 * (expCut N)^(mixDepth N)
  let P := ((expCut N : ℝ)^(mixDepth N))
  obtain ⟨hm_p,hd,hH⟩ := hm.2.2
  obtain ⟨hn, hn2, hh⟩ := hn
  obtain ⟨_, hj, hj', hx, hx', _, _, _, _, _, hh', hs, hjt, hq⟩ := hb
  have hV : 1 ≤ V := le_max_left _ _
  have ht' : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 1000).trans ht
  have hhn : (H N : ℝ) ≤ N := by exact_mod_cast (show H N ≤ N by omega)
  have hD : (D : ℝ) ≤ T := by unfold D; push_cast; exact hm.2.2.1
  have hP : P ≤ T := by
    change 6 * P ≤ T at hm_p
    linarith only [hm_p, show 0 ≤ P by unfold P; positivity]
  have hD4 := hD.trans (le_self_pow₀ ht' (by decide : 4 ≠ 0))
  have hcost := sum_apCost N L D (arcWidth N) hL hh hn2 hd hj hj' C hc hms
  have hpay := pay_packet ht hhn hh' (Nat.cast_nonneg D) hD4 (by positivity) hq
    hx hx' (Nat.cast_pos.mpr hj) hjt hs hC hV hv
  have hfactor : V * ((Real.log N)^3 * P^2) ≤ V * ((D : ℝ) + 65 * (H N : ℝ) * (T^8 / H N)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hV])
    calc
      _ ≤ T^3 * T^2 := mul_le_mul (pow_le_pow_left₀ (by linarith) hx' _)
        (pow_le_pow_left₀ (by unfold P; positivity) hP _) (sq_nonneg _) (by positivity)
      _ ≤ T^8 := by rw [← pow_add]; exact pow_le_pow_right₀ ht' (by decide)
      _ ≤ _ := by
        have hpos : 0 < (H N : ℝ) := Nat.cast_pos.mpr hh
        rw [mul_assoc, mul_div_cancel₀ _ hpos.ne']
        linarith only [Nat.cast_nonneg (α := ℝ) D, show 0 ≤ T^8 by positivity]
  have htotal := (mul_le_mul hfactor hcost
    (sum_nonneg fun t _ => apCost_nonneg _ _ _ _ _) ((by unfold P; positivity :
      0 ≤ V * ((Real.log N)^3 * P^2)).trans hfactor)).trans hpay
  have hv' : 1 ≤ ε * V := (div_le_iff₀' he).mp (le_max_right _ _)
  let U := (Real.log N)^3 * P^2 * (∑ t ∈ range (N / H N + 1), apCost N L D (arcWidth N) t)
  have hu : 0 ≤ U := mul_nonneg (by positivity) (sum_nonneg fun t _ => apCost_nonneg _ _ _ _ _)
  refine (le_mul_of_one_le_left hu hv').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    unfold U
    rw [← mul_assoc]
    exact htotal.trans (div_le_self (Nat.cast_nonneg _) (by norm_num))) he.le

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

theorem mix_row_window {N L u : ℕ} (hh : 1 ≤ H N) (hn : 36 * H N + 6 ≤ N)
    (hl : 25 * H N < L) (hu : u ∈ rows N) :
    Icc (N-u+6*H N+1) (N-u+12*H N) ⊆ windows N L ((N-u)/H N) := by
  intro v hv
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hu
  obtain ⟨h₃, h₄⟩ := mem_Icc.mp hv
  have hm := Nat.mod_lt (N-u) hh
  have hd := Nat.div_add_mod (N-u) (H N)
  rw [Nat.mul_comm (H N)] at hd
  exact mem_union_left _ (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem mix_row_sum (N : ℕ) (hh : 1 ≤ H N) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ u ∈ rows N, f ((N-u)/H N)) ≤
      (∑ t ∈ range (N / H N + 1), f t) * (H N : ℝ) := by
  let block (u : ℕ) := (N - u) / H N
  let code (u : ℕ) := (N - u) % H N
  have hmap : (rows N : Set ℕ).MapsTo block (range (N / H N + 1)) := by
    intro u _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le N u)))
  rw [← sum_fiberwise_of_maps_to hmap, sum_mul]
  refine sum_le_sum fun t _ => ?_
  let U := (rows N).filter (fun u => block u = t)
  have decode (u : ℕ) (hu : u ∈ U) : H N * t + code u = N - u := by
    have hb : (N - u) / H N = t := (mem_filter.mp hu).2
    rw [← hb]
    exact Nat.div_add_mod _ _
  have hc : U.card ≤ H N := by
    have hi : Set.InjOn code (U : Set ℕ) := by
      intro u hu v hv huv
      have h₁ := (mem_Icc.mp (mem_filter.mp hu).1).2
      have h₂ := (mem_Icc.mp (mem_filter.mp hv).1).2
      have h := decode u hu
      rw [huv, decode v hv] at h
      omega
    have h : U.card ≤ (range (H N)).card :=
      card_le_card_of_injOn code (fun u _ => mem_range.mpr (Nat.mod_lt _ hh)) hi
    simpa using h
  calc
    _ = ∑ _u ∈ U, f t := sum_congr rfl fun _ h => congrArg f (mem_filter.mp h).2
    _ = f t * (U.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (hf t)

theorem mix_row_packet {C : ℝ} (hc : 0 < C) (hms : WindowMS C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ 50 * H N →
      ∀ a : ℕ → ℝ, (∀ u ≤ N, 0 ≤ a u ∧ a u ≤ Real.log N) →
      let R := expCut N
      let k := mixDepth N
      (∑ u ∈ rows N, a u * ((scaleM R)^2 * ((R : ℝ)^k)^2 *
        apCost N L (6*R^k) (arcWidth N) ((N-u)/H N))) ≤ ε * N * (H N : ℝ) := by
  filter_upwards [mix_packet hc hms he, cap_expCut, eventually_height, expCut_three]
    with N hpacket hcap hn hR
  intro L hL a ha
  let R := expCut N
  let k := mixDepth N
  let F := apCost N L (6*R^k) (arcWidth N)
  have hF (t : ℕ) : 0 ≤ F t := apCost_nonneg _ _ _ _ _
  have hX := Real.log_natCast_nonneg N
  have hs : 0 ≤ scaleM R := zero_le_one.trans (scaleM_bound R hR).1
  have hscale : scaleM R ≤ Real.log N := (le_max_right _ _).trans_eq hcap
  calc
    _ ≤ ∑ u ∈ rows N, (Real.log N)^3 * ((R : ℝ)^k)^2 * F ((N-u)/H N) := by
      refine sum_le_sum fun u hu => ?_
      have h₁ := (mem_Icc.mp hu).2
      have h₂ := (ha u (by omega)).2
      have h₃ := hF ((N-u)/H N)
      calc
        _ ≤ Real.log N * ((Real.log N)^2 * ((R : ℝ)^k)^2 * F ((N-u)/H N)) := by
          exact mul_le_mul h₂ (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hscale 2) (sq_nonneg _)) h₃)
            (mul_nonneg (by positivity) h₃) hX
        _ = _ := by ring
    _ ≤ (Real.log N)^3 * ((R : ℝ)^k)^2 *
        ((∑ t ∈ range (N / H N + 1), F t) * (H N : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mix_row_sum N hn.2.2 F hF) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpacket L hL) (Nat.cast_nonneg _)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

/-- The right endpoint remains a prime. The other two factors are sifted. -/
theorem mixed_lower {C : ℝ} (hc : 0 < C) (hms : WindowMS C) {c : ℝ} (hpos : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, 25 * H N < L → L ≤ 50 * H N →
      ∀ a : ℕ → ℝ, (∀ u ≤ N, 0 ≤ a u ∧ a u ≤ Real.log N) →
      (∀ u ∈ rows N, a u ≠ 0 →
        ((N-u:ℕ) : ZMod 2) ≠ 0 ∧ ((N-u:ℕ) : ZMod 3) ≠ 0) →
      c / 4 * (N : ℝ) ≤ ∑ u ∈ rows N, a u →
      let g := roughWeight (expCut N)
      c / 64 * (N:ℝ) * H N ≤ boxSum N g a g w := by
  filter_upwards [mix_row_packet hc hms (show 0 < c/64 by positivity),
    mix_sizes, eventually_height, scale_bounds] with N herr hm hh hs
  intro L hl hu a ha hgood hmass
  let R := expCut N
  let k := mixDepth N
  let g := roughWeight R
  let E := fun u => apCost N L (6*R^k) (arcWidth N) ((N-u)/H N)
  let e := fun u => a u * ((scaleM R)^2 * ((R:ℝ)^k)^2 * E u)
  obtain ⟨hR, hsize, _, _, hRH⟩ := hm
  obtain ⟨hn, hn2, hH⟩ := hh
  have he : ∑ u ∈ rows N, e u ≤ c / 64 * N * (H N:ℝ) := herr L hu a ha
  have hrow : (∑ u ∈ rows N, a u) * ((H N : ℝ)/8) - ∑ u ∈ rows N, e u ≤
      boxSum N g a g w := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun u hmem => ?_
    by_cases hzero : a u = 0
    · simp [e,hzero]
    obtain ⟨h2,h3⟩ := hgood u hmem hzero
    have hwin := mix_row_window hH hn hl hmem
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem
    have hx : 12 * H N ≤ N-u := by omega
    have hr := mixed_count (N-u) (H N) R k hR hRH (mix_odd N) hsize hx h2 h3 (E u)
      (apCost_nonneg ..) (mix_residues N L (arcWidth N) (6*R^k) ((N-u)/H N) (N-u) R k
        hn2 hs.2.1 le_rfl hwin hR h2 h3)
    unfold e
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left hr (ha u (by omega)).1).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by unfold g; ring
  have h := mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ (H N : ℝ)/8)
  change c / 64 * (N:ℝ) * H N ≤ boxSum N g a g w
  linarith only [h,he,hrow]

end BilateralAnchor
