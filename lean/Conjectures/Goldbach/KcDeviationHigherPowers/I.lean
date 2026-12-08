import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.H


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ sing_shift

theorem sing_shift_swap {M : Type*} [AddCommMonoid M] (B : Finset ℕ)
    (Φ : Finset ℕ → Finset ℕ → M) :
    ∑ b ∈ B.powerset, ∑ c ∈ b.powerset, Φ c (b \ c) =
      ∑ c ∈ B.powerset, ∑ u ∈ (B \ c).powerset, Φ c u := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 \ x.2⟩) (fun y => ⟨y.1 ∪ y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.coe_sigma,
      Set.mem_sigma_iff, Finset.mem_coe] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 le_rfl⟩
  · rintro ⟨c, u⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.coe_sigma,
      Set.mem_sigma_iff, Finset.mem_coe] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨b, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.coe_sigma,
      Set.mem_sigma_iff, Finset.mem_coe] at h
    simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨c, u⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.coe_sigma,
      Set.mem_sigma_iff, Finset.mem_coe] at h
    have hd : Disjoint c u := Finset.disjoint_of_subset_right h.2 Finset.disjoint_sdiff
    simp [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨b, c⟩ _
    rfl

theorem sing_shift_split {M : Type*} [AddCommMonoid M] (X Y : Finset ℕ) (hXY : Disjoint X Y)
    (f : Finset ℕ → M) :
    ∑ s ∈ (X ∪ Y).powerset, f s = ∑ a ∈ X.powerset, ∑ b ∈ Y.powerset, f (a ∪ b) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun s => (s ∩ X, s ∩ Y)) (fun y => y.1 ∪ y.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_coe] at hs ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_coe] at h ⊢
    exact Finset.union_subset_union h.1 h.2
  · intro s hs
    simp only [Finset.mem_powerset, Finset.mem_coe] at hs
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hs
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_coe] at h
    have h1 : ∀ x ∈ X, x ∉ Y := fun x hx => Finset.disjoint_left.mp hXY hx
    refine Prod.ext ?_ ?_
    · ext y
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hy | hy, hyX⟩
        · exact hy
        · exact absurd (h.2 hy) (h1 y hyX)
      · intro hy
        exact ⟨Or.inl hy, h.1 hy⟩
    · ext y
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hy | hy, hyY⟩
        · exact absurd hyY (h1 y (h.1 hy))
        · exact hy
      · intro hy
        exact ⟨Or.inr hy, h.2 hy⟩
  · intro s hs
    simp only [Finset.mem_powerset, Finset.mem_coe] at hs
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs]

theorem sing_shift_inv2 (S : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (hS : ∀ m ∈ S, k ≤ m) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (k : ℝ) := by
  have key : ∀ j : ℕ, ∑ m ∈ Finset.Ico k (k + j), (1 : ℝ) / (m : ℝ) ^ 2 ≤
      2 / (k : ℝ) - 2 / ((k + j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      have hx : (1 : ℝ) ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + j)
      set x : ℝ := ((k + j : ℕ) : ℝ) with hxdef
      have e1 : (((k + j + 1 : ℕ)) : ℝ) = x + 1 := by rw [hxdef]; push_cast; ring
      rw [e1]
      have h2 : 1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have hsub : S ⊆ Finset.Ico k (k + (S.sup id + 1)) := by
    intro m hm
    rw [Finset.mem_Ico]
    have : m ≤ S.sup id := Finset.le_sup (f := id) hm
    exact ⟨hS m hm, by omega⟩
  calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Ico k (k + (S.sup id + 1)), (1 : ℝ) / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / (k : ℝ) - 2 / ((k + (S.sup id + 1) : ℕ) : ℝ) := key _
    _ ≤ 2 / (k : ℝ) := by
        have : (0 : ℝ) ≤ 2 / ((k + (S.sup id + 1) : ℕ) : ℝ) := by positivity
        linarith

theorem sing_shift_prod_inj (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    Set.InjOn (fun b : Finset ℕ => ∏ p ∈ b, p) (B.powerset : Set (Finset ℕ)) := by
  intro b1 hb1 b2 hb2 h
  have h1 : ∀ p ∈ b1, p.Prime := fun p hp =>
    hB p ((Finset.mem_powerset.mp (Finset.mem_coe.mp hb1)) hp)
  have h2 : ∀ p ∈ b2, p.Prime := fun p hp =>
    hB p ((Finset.mem_powerset.mp (Finset.mem_coe.mp hb2)) hp)
  rw [← Nat.primeFactors_prod h1, ← Nat.primeFactors_prod h2]
  exact congrArg Nat.primeFactors h

theorem sing_shift_prod_bound (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ 2 < p) :
    ∏ p ∈ B, (1 + 2 / ((p:ℝ) - 1) ^ 2) ≤ 8 := by
  have h1 : ∏ p ∈ B, (1 + 2 / ((p:ℝ) - 1) ^ 2) ≤ ∏ p ∈ B, Real.exp (2 / ((p:ℝ) - 1) ^ 2) :=
    Finset.prod_le_prod₀ (fun p _ => by positivity)
      (fun p _ => by linarith [Real.add_one_le_exp (2 / ((p:ℝ) - 1) ^ 2)])
  rw [← Real.exp_sum] at h1
  have h2 : ∑ p ∈ B, 2 / ((p:ℝ) - 1) ^ 2 ≤ 2 := by
    have e : ∑ p ∈ B, 2 / ((p:ℝ) - 1) ^ 2 =
        2 * ∑ m ∈ B.image (fun p : ℕ => (p - 1 : ℕ)), (1:ℝ) / (m:ℝ) ^ 2 := by
      rw [Finset.sum_image (fun x hx y hy hxy => by
        have := (hB x hx).2
        have := (hB y hy).2
        have hxy' : x - 1 = y - 1 := hxy
        omega), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have : 1 ≤ p := by have := (hB p hp).2; omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [e]
    have := sing_shift_inv2 (B.image (fun p : ℕ => (p - 1 : ℕ))) 2 (by norm_num) (by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have := (hB p hp).2
      omega)
    have h22 : (2:ℝ) / ((2:ℕ):ℝ) = 1 := by norm_num
    linarith
  have h3 : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith [Real.exp_pos 1]
  calc _ ≤ _ := h1
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr h2
    _ ≤ 8 := h3

theorem sing_shift_inner (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Y : ℝ) (hY : 0 < Y) :
    ∑ u ∈ S.powerset.filter (fun u => Y < ((∏ p ∈ u, p : ℕ) : ℝ)),
        (1 : ℝ) / ((∏ p ∈ u, p : ℕ) : ℝ) ^ 2 ≤ min 2 (2 / Y) := by
  have hinj := sing_shift_prod_inj S hS
  rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2)
    (fun x hx y hy hxy => hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy)]
  have hk : ∀ m ∈ (S.powerset.filter (fun u => Y < ((∏ p ∈ u, p : ℕ) : ℝ))).image
      (fun u => ∏ p ∈ u, p), ⌊Y⌋₊ + 1 ≤ m := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    have h := (Finset.mem_filter.mp hu).2
    have : ⌊Y⌋₊ < ∏ p ∈ u, p := (Nat.floor_lt hY.le).mpr h
    omega
  have h1 := sing_shift_inv2 _ (⌊Y⌋₊ + 1) (by omega) hk
  have hk1 : (1:ℝ) ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊Y⌋₊ + 1)
  have hk2 : Y < ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one Y
  refine le_min (h1.trans ?_) (h1.trans ?_)
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · exact div_le_div_of_nonneg_left (by norm_num) hY hk2.le

theorem sing_shift_tail (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ 2 < p) (X : ℝ) (hX : 0 < X) :
    ∑ b ∈ B.powerset.filter (fun b => X < ((∏ p ∈ b, p : ℕ) : ℝ)),
        ∏ p ∈ b, (1 : ℝ) / ((p:ℝ) - 1) ^ 2 ≤ min 16 (16 / X) := by
  set hh : ℕ → ℝ := fun p => (2 * (p:ℝ) - 1) / (((p:ℝ) - 1) ^ 2 * (p:ℝ) ^ 2) with hhdef
  set g : ℕ → ℝ := fun p => 1 / (p:ℝ) ^ 2 with hgdef
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
  have hpt : ∀ p ∈ B, (1 : ℝ) / ((p:ℝ) - 1) ^ 2 = hh p + g p := by
    intro p hp
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (hB p hp).2
    have hne1 : (p:ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (p:ℝ) ≠ 0 := by linarith
    simp only [hhdef, hgdef]
    field_simp
    ring
  have hhnn : ∀ p ∈ B, 0 ≤ hh p := by
    intro p hp
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (hB p hp).2
    simp only [hhdef]
    apply div_nonneg <;> nlinarith
  have hg : ∀ u : Finset ℕ, ∏ p ∈ u, g p = (1 : ℝ) / ((∏ p ∈ u, p : ℕ) : ℝ) ^ 2 := by
    intro u
    simp only [hgdef]
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
    push_cast
    rfl
  set rr : Finset ℕ → ℝ := fun b => ((∏ p ∈ b, p : ℕ) : ℝ) with hrr
  have hrrpos : ∀ b ⊆ B, 0 < rr b := by
    intro b hb
    simp only [hrr]
    exact_mod_cast Finset.prod_pos (fun p hp => (hBp p (hb hp)).pos)
  have hsplit : ∀ b c : Finset ℕ, c ⊆ b → rr b = rr c * rr (b \ c) := by
    intro b c hcb
    simp only [hrr]
    rw [← Finset.prod_sdiff hcb]
    push_cast
    ring
  have step1 : ∑ b ∈ B.powerset.filter (fun b => X < rr b), ∏ p ∈ b, (1 : ℝ) / ((p:ℝ) - 1) ^ 2 =
      ∑ c ∈ B.powerset, (∏ p ∈ c, hh p) *
        ∑ u ∈ (B \ c).powerset.filter (fun u => X / rr c < rr u), (1 : ℝ) / (rr u) ^ 2 := by
    rw [Finset.sum_filter]
    have e1 : ∀ b ∈ B.powerset, (if X < rr b then ∏ p ∈ b, (1 : ℝ) / ((p:ℝ) - 1) ^ 2 else 0) =
        ∑ c ∈ b.powerset, (if X < rr c * rr (b \ c) then
          (∏ p ∈ c, hh p) * (∏ p ∈ b \ c, g p) else 0) := by
      intro b hb
      have hbB := Finset.mem_powerset.mp hb
      rw [Finset.prod_congr rfl (fun p hp => hpt p (hbB hp)), Finset.prod_add]
      split_ifs with h
      · refine Finset.sum_congr rfl (fun c hc => ?_)
        rw [if_pos (by rw [← hsplit b c (Finset.mem_powerset.mp hc)]; exact h)]
      · symm
        refine Finset.sum_eq_zero (fun c hc => ?_)
        rw [if_neg (by rw [← hsplit b c (Finset.mem_powerset.mp hc)]; exact h)]
    have hsw := sing_shift_swap B (fun c u => if X < rr c * rr u then
          (∏ p ∈ c, hh p) * (∏ p ∈ u, g p) else 0)
    rw [Finset.sum_congr rfl e1, hsw]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have hcB := Finset.mem_powerset.mp hc
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hc0 := hrrpos c hcB
    by_cases h : X < rr c * rr u
    · rw [if_pos h, if_pos (by rw [div_lt_iff₀ hc0]; linarith), hg u]
    · rw [if_neg h, if_neg (by rw [div_lt_iff₀ hc0]; linarith)]
  have inner : ∀ c ∈ B.powerset,
      ∑ u ∈ (B \ c).powerset.filter (fun u => X / rr c < rr u), (1 : ℝ) / (rr u) ^ 2 ≤
        min 2 (2 / (X / rr c)) := by
    intro c hc
    exact sing_shift_inner (B \ c) (fun p hp => hBp p (Finset.sdiff_subset hp)) (X / rr c)
      (div_pos hX (hrrpos c (Finset.mem_powerset.mp hc)))
  have hhle : ∀ p ∈ B, hh p ≤ 2 / ((p:ℝ) - 1) ^ 2 ∧ hh p * p ≤ 2 / ((p:ℝ) - 1) ^ 2 := by
    intro p hp
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (hB p hp).2
    have hq : (0:ℝ) < ((p:ℝ) - 1) ^ 2 := by nlinarith
    simp only [hhdef]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hq]
      nlinarith
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hq]
      nlinarith
  have hP8 := sing_shift_prod_bound B hB
  have step1' : ∑ b ∈ B.powerset.filter (fun b => X < ((∏ p ∈ b, p : ℕ) : ℝ)),
      ∏ p ∈ b, (1 : ℝ) / ((p:ℝ) - 1) ^ 2 = _ := step1
  rw [step1']
  refine le_min ?_ ?_
  · calc _ ≤ ∑ c ∈ B.powerset, (∏ p ∈ c, hh p) * 2 := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          exact mul_le_mul_of_nonneg_left ((inner c hc).trans (min_le_left _ _))
            (Finset.prod_nonneg (fun p hp => hhnn p (Finset.mem_powerset.mp hc hp)))
      _ = 2 * ∏ p ∈ B, (1 + hh p) := by rw [Finset.prod_one_add, Finset.mul_sum]; ring_nf
      _ ≤ 2 * ∏ p ∈ B, (1 + 2 / ((p:ℝ) - 1) ^ 2) := by
          gcongr with p hp
          · exact fun p hp => by linarith [hhnn p hp]
          · exact (hhle p hp).1
      _ ≤ 16 := by linarith
  · calc _ ≤ ∑ c ∈ B.powerset, (∏ p ∈ c, hh p) * (2 / (X / rr c)) := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          exact mul_le_mul_of_nonneg_left ((inner c hc).trans (min_le_right _ _))
            (Finset.prod_nonneg (fun p hp => hhnn p (Finset.mem_powerset.mp hc hp)))
      _ = 2 / X * ∏ p ∈ B, (1 + hh p * p) := by
          rw [Finset.prod_one_add, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c hc => ?_)
          rw [Finset.prod_mul_distrib]
          simp only [hrr]
          push_cast
          field_simp
      _ ≤ 2 / X * ∏ p ∈ B, (1 + 2 / ((p:ℝ) - 1) ^ 2) := by
          gcongr with p hp
          · exact fun p hp => by have := hhnn p hp; positivity
          · exact (hhle p hp).2
      _ ≤ 2 / X * 8 := by gcongr
      _ = 16 / X := by ring

theorem sing_shift_fmul (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    (ArithmeticFunction.moebius (a * b / Nat.gcd (a * b) n) : ℝ) *
        (Nat.totient (Nat.gcd (a * b) n) : ℝ) / (Nat.totient (a * b) : ℝ) ^ 2 =
      ((ArithmeticFunction.moebius (a / Nat.gcd a n) : ℝ) * (Nat.totient (Nat.gcd a n) : ℝ) /
        (Nat.totient a : ℝ) ^ 2) *
      ((ArithmeticFunction.moebius (b / Nat.gcd b n) : ℝ) * (Nat.totient (Nat.gcd b n) : ℝ) /
        (Nat.totient b : ℝ) ^ 2) := by
  have hg : Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hab, Nat.gcd_comm n a, Nat.gcd_comm n b]
  have hga : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hgb : Nat.gcd b n ∣ b := Nat.gcd_dvd_left b n
  have hdiv : a * b / (Nat.gcd a n * Nat.gcd b n) = (a / Nat.gcd a n) * (b / Nat.gcd b n) :=
    Nat.mul_div_mul_comm hga hgb
  have hc1 : Nat.Coprime (a / Nat.gcd a n) (b / Nat.gcd b n) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hga)
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgb) hab)
  have hc2 : Nat.Coprime (Nat.gcd a n) (Nat.gcd b n) :=
    Nat.Coprime.coprime_dvd_left hga (Nat.Coprime.coprime_dvd_right hgb hab)
  rw [hg, hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc1,
    Nat.totient_mul hc2, Nat.totient_mul hab]
  push_cast
  have h1 : (0:ℝ) < Nat.totient a := by exact_mod_cast Nat.totient_pos.mpr ha
  have h2 : (0:ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr hb
  field_simp

theorem sing_shift_fprime (n p : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.moebius (p / Nat.gcd p n) : ℝ) * (Nat.totient (Nat.gcd p n) : ℝ) /
        (Nat.totient p : ℝ) ^ 2 = GoldbachDensity.localTerm n p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  have ht : ((Nat.totient p : ℕ) : ℝ) = (p:ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
    push_cast
    ring
  unfold GoldbachDensity.localTerm
  by_cases h : p ∣ n
  · rw [if_pos h, Nat.gcd_eq_left h, Nat.div_self hp.pos, ht]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
    field_simp
  · have hcop : Nat.gcd p n = 1 := (Nat.Prime.coprime_iff_not_dvd hp).2 h
    rw [if_neg h, hcop, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp, ht]
    simp

theorem sing_shift_fprod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (ArithmeticFunction.moebius ((∏ p ∈ s, p) / Nat.gcd (∏ p ∈ s, p) n) : ℝ) *
        (Nat.totient (Nat.gcd (∏ p ∈ s, p) n) : ℝ) / (Nat.totient (∏ p ∈ s, p) : ℝ) ^ 2 =
      ∏ p ∈ s, GoldbachDensity.localTerm n p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := hs q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hqp (hs' p hp)).2
        (fun h => hq (h ▸ hp)))
    rw [Finset.prod_insert hq, Finset.prod_insert hq, sing_shift_fmul n q _ hqp.pos
      (Finset.prod_pos (fun p hp => (hs' p hp).pos)) hcop, ih hs', sing_shift_fprime n q hqp]

theorem sing_shift_sqf (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := hs q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hqp (hs' p hp)).2
        (fun h => hq (h ▸ hp)))
    rw [Finset.prod_insert hq, Nat.squarefree_mul_iff]
    exact ⟨hcop, hqp.prime.squarefree, ih hs'⟩

theorem sing_shift_lss2 (n : ℕ) (hn : Even n) : localSingSeries 2 n = 2 := by
  unfold localSingSeries
  have h2 : Nat.gcd 2 n = 2 := Nat.gcd_eq_left (even_iff_two_dvd.mp hn)
  rw [Nat.prime_two.divisors, Finset.sum_pair (by norm_num),
    ramanujanSum_squarefree squarefree_one, ramanujanSum_squarefree Nat.prime_two.prime.squarefree,
    h2]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
  norm_num

def sing_shift_Pr (P : ℕ) : Finset ℕ := (Finset.range (P + 1)).filter (fun p => p.Prime ∧ 2 < p)

theorem sing_shift_mem_Pr {P p : ℕ} : p ∈ sing_shift_Pr P ↔ p ≤ P ∧ p.Prime ∧ 2 < p := by
  simp only [sing_shift_Pr, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem sing_shift_strunc (n Q P : ℕ) (hn : Even n) (hQP : Q ≤ P) :
    Strunc 2 Q n = 2 * ∑ s ∈ (sing_shift_Pr P).powerset.filter (fun s => ∏ p ∈ s, p ≤ Q),
      ∏ p ∈ s, GoldbachDensity.localTerm n p := by
  unfold Strunc
  rw [sing_shift_lss2 n hn]
  congr 1
  rw [← Finset.sum_subset (s₁ := ((Finset.Icc 1 Q).filter (fun r => Nat.Coprime r 2)).filter
    Squarefree) (Finset.filter_subset _ _) ?zero]
  · refine Finset.sum_nbij' (fun r => r.primeFactors) (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, by rw [Nat.prod_primeFactors_of_squarefree h4]; exact h2⟩
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rw [sing_shift_mem_Pr]
      refine ⟨by have := Nat.le_of_dvd (by omega) hpd; omega, hpp, ?_⟩
      by_contra hcon
      have hp2 : p = 2 := by have := hpp.two_le; omega
      subst hp2
      have := Nat.Coprime.coprime_dvd_left hpd h3
      norm_num at this
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
      obtain ⟨h1, h2⟩ := hs
      have hsp : ∀ p ∈ s, p.Prime := fun p hp => (sing_shift_mem_Pr.mp (h1 hp)).2.1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Finset.prod_pos (fun p hp => (hsp p hp).pos), h2⟩, ?_⟩, sing_shift_sqf s hsp⟩
      exact Nat.Coprime.prod_left (fun p hp => (Nat.coprime_primes (hsp p hp) Nat.prime_two).2
        (by have := (sing_shift_mem_Pr.mp (h1 hp)).2.2; omega))
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter] at hr
      exact Nat.prod_primeFactors_of_squarefree hr.2
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
      exact Nat.primeFactors_prod (fun p hp => (sing_shift_mem_Pr.mp (hs.1 hp)).2.1)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter] at hr
      have h4 := hr.2
      rw [← sing_shift_fprod n r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp),
        Nat.prod_primeFactors_of_squarefree h4, ramanujanSum_squarefree h4]
      have hm : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h4
      rw [hm]
      simp
  · intro r _ hr
    have hsq : ¬ Squarefree r := fun h => hr (Finset.mem_filter.mpr ⟨by assumption, h⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

def sing_shift_A (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 2 < p)

def sing_shift_w (a : Finset ℕ) : ℝ := ∏ p ∈ a, (1:ℝ) / ((p:ℝ) - 1)

def sing_shift_E (n Q : ℕ) : ℝ :=
  ∑ a ∈ (sing_shift_A n).powerset,
    sing_shift_w a * min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ))

theorem sing_shift_mem_A {n p : ℕ} (hn : 0 < n) : p ∈ sing_shift_A n ↔ p.Prime ∧ p ∣ n ∧ 2 < p := by
  simp only [sing_shift_A, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, hn.ne'⟩, h3⟩

theorem sing_shift_w_nonneg (a : Finset ℕ) (ha : ∀ p ∈ a, 2 ≤ p) : 0 ≤ sing_shift_w a := by
  unfold sing_shift_w
  refine Finset.prod_nonneg (fun p hp => ?_)
  have : (2:ℝ) ≤ p := by exact_mod_cast ha p hp
  apply div_nonneg <;> linarith

theorem sing_shift_kS_approx (n P : ℕ) (hn : 0 < n) (he : Even n) (hP2 : 2 ≤ P) (hPn : n ≤ P) :
    |KcSq.kS n - 2 * ∑ s ∈ (sing_shift_Pr P).powerset, ∏ p ∈ s, GoldbachDensity.localTerm n p| ≤
      4 / (P:ℝ) * ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
  have hfin := KcSq.finite_singular_identity n P hn he hP2
  have hfilt : (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P) =
      n.primeFactors.filter (fun p => 2 < p) := by
    refine Finset.filter_true_of_mem (fun p hp => ?_)
    have := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    omega
  have hthr : GoldbachDensity.primesThrough P = insert 2 (sing_shift_Pr P) := by
    ext p
    simp only [GoldbachDensity.primesThrough, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, sing_shift_mem_Pr]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h2, by have := h2.two_le; omega⟩
    · rintro (h | ⟨h1, h2, _⟩)
      · subst h
        exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, h2⟩
  have h2n : GoldbachDensity.localTerm n 2 = 1 := by
    unfold GoldbachDensity.localTerm
    rw [if_pos (even_iff_two_dvd.mp he)]
    norm_num
  have h2nm : (2 : ℕ) ∉ sing_shift_Pr P := fun h => by
    have := (sing_shift_mem_Pr.mp h).2.2
    omega
  rw [hthr, Finset.prod_insert h2nm, h2n, Finset.prod_one_add, hfilt] at hfin
  have hS : KcSq.kS n = 2 * KcSq.kC2 * ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2) := rfl
  have hpi : 0 ≤ ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have : (3:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  have e2 : 2 * ∑ s ∈ (sing_shift_Pr P).powerset, ∏ p ∈ s, GoldbachDensity.localTerm n p =
      2 * KcSq.kC2P P * ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
    simp only [sing_shift_A]
    linarith [hfin]
  rw [hS, e2]
  have hc1 := KcSq.kC2_le_kC2P P
  have hc2 := KcSq.kC2P_mul_le_kC2 P hP2
  have hc3 : KcSq.kC2P P ≤ 1 := by
    unfold KcSq.kC2P
    exact Finset.prod_le_one₀ (fun p _ => (KcSq.kTwin_pos_le p).1.le)
      (fun p _ => (KcSq.kTwin_pos_le p).2)
  have hc4 : 0 < KcSq.kC2P P := KcSq.kC2P_pos P
  have hPr : (2:ℝ) ≤ P := by exact_mod_cast hP2
  set πA := ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2)
  have e3 : 2 * KcSq.kC2 * πA - 2 * KcSq.kC2P P * πA = (2 * πA) * (KcSq.kC2 - KcSq.kC2P P) := by
    ring
  rw [e3, abs_mul, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h4 : KcSq.kC2P P - KcSq.kC2 ≤ 2 / (P:ℝ) := by
    have : KcSq.kC2P P * (2 / (P:ℝ)) ≤ 2 / (P:ℝ) := by
      have : 0 ≤ 2 / (P:ℝ) := by positivity
      nlinarith
    nlinarith
  have : 2 * πA * (-(KcSq.kC2 - KcSq.kC2P P)) ≤ 2 * πA * (2 / (P:ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc _ ≤ 2 * πA * (2 / (P:ℝ)) := this
    _ = 4 / (P:ℝ) * πA := by ring

theorem sing_shift_key_tail (n Q P : ℕ) (hn : 0 < n) (hQ : 1 ≤ Q) (hPn : n ≤ P) :
    |∑ s ∈ (sing_shift_Pr P).powerset.filter (fun s => ¬ ∏ p ∈ s, p ≤ Q),
        ∏ p ∈ s, GoldbachDensity.localTerm n p| ≤ 16 * sing_shift_E n Q := by
  have hAP : sing_shift_A n ⊆ sing_shift_Pr P := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (sing_shift_mem_A hn).mp hp
    exact sing_shift_mem_Pr.mpr ⟨(Nat.le_of_dvd hn h2).trans hPn, h1, h3⟩
  have hltA : ∀ p ∈ sing_shift_A n, |GoldbachDensity.localTerm n p| = 1 / ((p:ℝ) - 1) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (sing_shift_mem_A hn).mp hp
    have : (3:ℝ) ≤ p := by exact_mod_cast h3
    unfold GoldbachDensity.localTerm
    rw [if_pos h2, abs_of_nonneg (by apply div_nonneg <;> linarith)]
  have hltB : ∀ p ∈ sing_shift_Pr P \ sing_shift_A n,
      |GoldbachDensity.localTerm n p| = 1 / ((p:ℝ) - 1) ^ 2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨_, h1, h3⟩ := sing_shift_mem_Pr.mp hp1
    have hnd : ¬ p ∣ n := fun h => hp2 ((sing_shift_mem_A hn).mpr ⟨h1, h, h3⟩)
    unfold GoldbachDensity.localTerm
    rw [if_neg hnd, abs_div, abs_neg, abs_one, abs_of_nonneg (by positivity)]
  have hB : ∀ p ∈ sing_shift_Pr P \ sing_shift_A n, p.Prime ∧ 2 < p := fun p hp =>
    (sing_shift_mem_Pr.mp (Finset.mem_sdiff.mp hp).1).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_filter, ← Finset.union_sdiff_of_subset hAP,
    sing_shift_split _ _ Finset.disjoint_sdiff, sing_shift_E, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a ha => ?_)
  have haA := Finset.mem_powerset.mp ha
  have hra : (0:ℝ) < ((∏ p ∈ a, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => ((sing_shift_mem_A hn).mp (haA hp)).1.pos)
  have hwa : 0 ≤ sing_shift_w a := sing_shift_w_nonneg a
    (fun p hp => ((sing_shift_mem_A hn).mp (haA hp)).1.two_le)
  have hQr : (0:ℝ) < (Q:ℝ) / ((∏ p ∈ a, p : ℕ) : ℝ) := by
    have : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    positivity
  have step : ∀ b ∈ (sing_shift_Pr P \ sing_shift_A n).powerset,
      (if ¬ ∏ p ∈ a ∪ b, p ≤ Q then |∏ p ∈ a ∪ b, GoldbachDensity.localTerm n p| else 0) =
        sing_shift_w a * (if (Q:ℝ) / ((∏ p ∈ a, p : ℕ) : ℝ) < ((∏ p ∈ b, p : ℕ) : ℝ) then
          ∏ p ∈ b, (1:ℝ) / ((p:ℝ) - 1) ^ 2 else 0) := by
    intro b hb
    have hbB := Finset.mem_powerset.mp hb
    have hdis : Disjoint a b := Finset.disjoint_of_subset_left haA
      (Finset.disjoint_of_subset_right hbB Finset.disjoint_sdiff)
    rw [Finset.prod_union hdis, Finset.prod_union hdis, abs_mul, Finset.abs_prod, Finset.abs_prod,
      Finset.prod_congr rfl (fun p hp => hltA p (haA hp)),
      Finset.prod_congr rfl (fun p hp => hltB p (hbB hp))]
    have hiff : (¬ (∏ p ∈ a, p) * (∏ p ∈ b, p) ≤ Q) ↔
        (Q:ℝ) / ((∏ p ∈ a, p : ℕ) : ℝ) < ((∏ p ∈ b, p : ℕ) : ℝ) := by
      rw [not_le, div_lt_iff₀ hra, mul_comm]
      constructor
      · intro h
        exact_mod_cast h
      · intro h
        exact_mod_cast h
    by_cases h : ¬ (∏ p ∈ a, p) * (∏ p ∈ b, p) ≤ Q
    · rw [if_pos h, if_pos (hiff.mp h)]
      rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, ← Finset.sum_filter]
  have ht := sing_shift_tail _ hB _ hQr
  have hmin : min 16 (16 / ((Q:ℝ) / ((∏ p ∈ a, p : ℕ) : ℝ))) =
      16 * min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ)) := by
    rw [div_div_eq_mul_div, mul_div_assoc, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16),
      mul_one]
  rw [hmin] at ht
  calc sing_shift_w a * ∑ x ∈ (sing_shift_Pr P \ sing_shift_A n).powerset.filter
        (fun x => (Q:ℝ) / ((∏ p ∈ a, p : ℕ) : ℝ) < ((∏ p ∈ x, p : ℕ) : ℝ)),
        ∏ p ∈ x, (1:ℝ) / ((p:ℝ) - 1) ^ 2
      ≤ sing_shift_w a * (16 * min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ))) :=
        mul_le_mul_of_nonneg_left ht hwa
    _ = 16 * (sing_shift_w a * min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ))) := by ring

theorem sing_shift_dev_P (n Q P : ℕ) (hn : 0 < n) (he : Even n) (hQ : 1 ≤ Q) (hP2 : 2 ≤ P)
    (hPn : n ≤ P) (hPQ : Q ≤ P) :
    |KcSq.kS n - Strunc 2 Q n| ≤ 4 / (P:ℝ) * ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2) +
      32 * sing_shift_E n Q := by
  have h1 := sing_shift_kS_approx n P hn he hP2 hPn
  have h2 := sing_shift_key_tail n Q P hn hQ hPn
  rw [sing_shift_strunc n Q P he hPQ]
  have hsplit := Finset.sum_filter_add_sum_filter_not (sing_shift_Pr P).powerset
    (fun s => ∏ p ∈ s, p ≤ Q) (fun s => ∏ p ∈ s, GoldbachDensity.localTerm n p)
  rw [← hsplit] at h1
  set X := ∑ s ∈ (sing_shift_Pr P).powerset.filter (fun s => ∏ p ∈ s, p ≤ Q),
    ∏ p ∈ s, GoldbachDensity.localTerm n p
  set Y := ∑ s ∈ (sing_shift_Pr P).powerset.filter (fun s => ¬ ∏ p ∈ s, p ≤ Q),
    ∏ p ∈ s, GoldbachDensity.localTerm n p
  have e : KcSq.kS n - 2 * X = (KcSq.kS n - 2 * (X + Y)) + 2 * Y := by ring
  rw [e]
  calc _ ≤ |KcSq.kS n - 2 * (X + Y)| + |2 * Y| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith

theorem sing_shift_dev (n Q : ℕ) (hn : 0 < n) (he : Even n) (hQ : 1 ≤ Q) :
    |KcSq.kS n - Strunc 2 Q n| ≤ 32 * sing_shift_E n Q := by
  set πA := ∏ p ∈ sing_shift_A n, ((p:ℝ) - 1) / ((p:ℝ) - 2)
  have hpi : 0 ≤ πA := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have : (3:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply div_nonneg <;> linarith
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * πA / ε)
  set P := max (max n Q) (max 2 N) with hP
  have hP2 : 2 ≤ P := le_trans (le_max_left 2 N) (le_max_right _ _)
  have hPn : n ≤ P := le_trans (le_max_left n Q) (le_max_left _ _)
  have hPQ : Q ≤ P := le_trans (le_max_right n Q) (le_max_left _ _)
  have hPN : N ≤ P := le_trans (le_max_right 2 N) (le_max_right _ _)
  have h := sing_shift_dev_P n Q P hn he hQ hP2 hPn hPQ
  have hPpos : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hsmall : 4 / (P:ℝ) * πA < ε := by
    have hNP : (N:ℝ) ≤ P := by exact_mod_cast hPN
    have : 4 * πA / ε < P := lt_of_lt_of_le hN hNP
    rw [div_lt_iff₀ hε] at this
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    linarith
  linarith

theorem sing_shift_LL (A : Finset ℕ) (hA : ∀ p ∈ A, 3 ≤ p) :
    ∑ a ∈ A.powerset, sing_shift_w a ≤ ((A.card : ℝ) + 2) / 2 := by
  unfold sing_shift_w
  rw [← Finset.prod_one_add]
  revert hA
  refine Finset.induction_on_max A ?_ ?_
  · intro _
    simp
  · intro m s hlt ih hA
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    rw [Finset.prod_insert hms, Finset.card_insert_of_notMem hms]
    have ih' := ih (fun p hp => hA p (Finset.mem_insert_of_mem hp))
    have hcard : s.card + 3 ≤ m := by
      have hsub : s ⊆ Finset.Ico 3 m := fun p hp =>
        Finset.mem_Ico.mpr ⟨hA p (Finset.mem_insert_of_mem hp), hlt p hp⟩
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      have := hA m (Finset.mem_insert_self m s)
      omega
    have hmr : ((s.card : ℝ) + 3) ≤ m := by exact_mod_cast hcard
    have hm1 : (0:ℝ) < (m:ℝ) - 1 := by linarith [(Nat.cast_nonneg (s.card) : (0:ℝ) ≤ s.card)]
    have hx : 0 ≤ 1 / ((m:ℝ) - 1) := by positivity
    have key : 1 / ((m:ℝ) - 1) * ((s.card : ℝ) + 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hm1]
      linarith
    calc (1 + 1 / ((m:ℝ) - 1)) * ∏ p ∈ s, (1 + 1 / ((p:ℝ) - 1))
        ≤ (1 + 1 / ((m:ℝ) - 1)) * (((s.card : ℝ) + 2) / 2) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ = (((s.card : ℝ) + 2) + 1 / ((m:ℝ) - 1) * ((s.card : ℝ) + 2)) / 2 := by ring
      _ ≤ ((((s.card + 1 : ℕ) : ℝ)) + 2) / 2 := by
          push_cast
          linarith

theorem sing_shift_greedy (z : ℕ) (hz : 1 ≤ z) (T : ℝ) (hT : 1 ≤ T) :
    ∀ a : Finset ℕ, (∀ p ∈ a, p.Prime) → T < ((∏ p ∈ a, p : ℕ) : ℝ) →
      (∃ p ∈ a, z < p) ∨
        ∃ c ⊆ a, T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧ ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T := by
  intro a
  induction a using Finset.strongInduction with
  | H a ih =>
    intro ha hTa
    by_cases hz' : ∃ p ∈ a, z < p
    · exact Or.inl hz'
    push_neg at hz'
    have hne : a.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp at hTa
      linarith
    obtain ⟨p, hp⟩ := hne
    have hprod : (∏ q ∈ a, q) = p * ∏ q ∈ a.erase p, q :=
      (Finset.mul_prod_erase a (fun q => q) hp).symm
    have hpz : (p:ℝ) ≤ z := by exact_mod_cast hz' p hp
    have hz0 : (0:ℝ) < z := by exact_mod_cast hz
    have hb0 : (0:ℝ) ≤ ((∏ q ∈ a.erase p, q : ℕ) : ℝ) := by positivity
    have hb : T / z < ((∏ q ∈ a.erase p, q : ℕ) : ℝ) := by
      rw [hprod] at hTa
      push_cast at hTa
      rw [div_lt_iff₀ hz0]
      have := mul_le_mul_of_nonneg_right hpz hb0
      push_cast at this ⊢
      linarith
    by_cases hbT : ((∏ q ∈ a.erase p, q : ℕ) : ℝ) ≤ T
    · exact Or.inr ⟨a.erase p, Finset.erase_subset p a, hb, hbT⟩
    · push_neg at hbT
      rcases ih (a.erase p) (Finset.erase_ssubset hp)
          (fun q hq => ha q (Finset.mem_of_mem_erase hq)) hbT with h | ⟨c, hc, h⟩
      · obtain ⟨q, hq, hq'⟩ := h
        exact Or.inl ⟨q, Finset.mem_of_mem_erase hq, hq'⟩
      · exact Or.inr ⟨c, hc.trans (Finset.erase_subset p a), h⟩

theorem sing_shift_EB (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ 2 < p) (Q : ℕ) (hQ : 1 ≤ Q)
    (T : ℝ) (hT : 1 ≤ T) (z : ℕ) (hz : 1 ≤ z) :
    ∑ a ∈ A.powerset, sing_shift_w a * min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ)) ≤
      (∑ a ∈ A.powerset, sing_shift_w a) * (T / Q + A.card / z +
        ∑ c ∈ A.powerset.filter (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧
          ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c) := by
  set K1 : Finset ℕ → Prop := fun c => ∃ p, c = {p} ∧ z < p with hK1
  set K2 : Finset ℕ → Prop := fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧
    ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T with hK2
  classical
  set ind : Finset ℕ → ℝ := fun c => if K1 c ∨ K2 c then 1 else 0 with hind
  have hwnn : ∀ a ⊆ A, 0 ≤ sing_shift_w a := fun a ha =>
    sing_shift_w_nonneg a (fun p hp => (hA p (ha hp)).1.two_le)
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hpt : ∀ a ⊆ A, min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ)) ≤
      T / Q + ∑ c ∈ a.powerset, ind c := by
    intro a ha
    have hsum0 : 0 ≤ ∑ c ∈ a.powerset, ind c :=
      Finset.sum_nonneg (fun c _ => by simp only [hind]; split_ifs <;> norm_num)
    by_cases h : ((∏ p ∈ a, p : ℕ) : ℝ) ≤ T
    · have : ((∏ p ∈ a, p : ℕ) : ℝ) / Q ≤ T / Q := div_le_div_of_nonneg_right h hQr.le
      linarith [min_le_right (1:ℝ) (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ))]
    · push_neg at h
      have hc : ∃ c ∈ a.powerset, K1 c ∨ K2 c := by
        rcases sing_shift_greedy z hz T hT a (fun p hp => (hA p (ha hp)).1) h with
          ⟨p, hp, hpz⟩ | ⟨c, hc, h2⟩
        · exact ⟨{p}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp),
            Or.inl ⟨p, rfl, hpz⟩⟩
        · exact ⟨c, Finset.mem_powerset.mpr hc, Or.inr h2⟩
      obtain ⟨c, hc, hK⟩ := hc
      have h1 : ind c ≤ ∑ c ∈ a.powerset, ind c :=
        Finset.single_le_sum (f := ind) (fun c _ => by simp only [hind]; split_ifs <;> norm_num) hc
      have h2 : ind c = 1 := by simp only [hind]; rw [if_pos hK]
      have : 0 ≤ T / Q := by positivity
      linarith [min_le_left (1:ℝ) (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ))]
  set LL := ∑ a ∈ A.powerset, sing_shift_w a
  have step1 : ∑ a ∈ A.powerset, sing_shift_w a * min 1 (((∏ p ∈ a, p : ℕ) : ℝ) / (Q:ℝ)) ≤
      LL * (T / Q) + ∑ a ∈ A.powerset, ∑ c ∈ a.powerset, ind c * sing_shift_w c *
        sing_shift_w (a \ c) := by
    rw [Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun a ha => ?_)
    have haA := Finset.mem_powerset.mp ha
    have e : ∑ c ∈ a.powerset, ind c * sing_shift_w c * sing_shift_w (a \ c) =
        sing_shift_w a * ∑ c ∈ a.powerset, ind c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hca := Finset.mem_powerset.mp hc
      have : sing_shift_w a = sing_shift_w c * sing_shift_w (a \ c) := by
        unfold sing_shift_w
        rw [← Finset.prod_sdiff hca, mul_comm]
      rw [this]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hpt a haA) (hwnn a haA)
    linarith
  have hsw := sing_shift_swap A (fun c u => ind c * sing_shift_w c * sing_shift_w u)
  rw [hsw] at step1
  have step2 : ∑ c ∈ A.powerset, ∑ u ∈ (A \ c).powerset, ind c * sing_shift_w c * sing_shift_w u ≤
      ∑ c ∈ A.powerset, ind c * sing_shift_w c * LL := by
    refine Finset.sum_le_sum (fun c hc => ?_)
    rw [← Finset.mul_sum]
    have hi : 0 ≤ ind c * sing_shift_w c := mul_nonneg (by simp only [hind]; split_ifs <;> norm_num)
      (hwnn c (Finset.mem_powerset.mp hc))
    refine mul_le_mul_of_nonneg_left ?_ hi
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr Finset.sdiff_subset)
      (fun u hu _ => hwnn u (Finset.mem_powerset.mp hu))
  have step3 : ∑ c ∈ A.powerset, ind c * sing_shift_w c ≤
      ∑ c ∈ A.powerset.filter K1, sing_shift_w c + ∑ c ∈ A.powerset.filter K2, sing_shift_w c := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun c hc => ?_)
    have hw := hwnn c (Finset.mem_powerset.mp hc)
    have hK2nn : 0 ≤ (if K2 c then sing_shift_w c else 0) := by split_ifs <;> linarith
    by_cases h1 : K1 c
    · rw [if_pos h1, show ind c = 1 from if_pos (Or.inl h1)]
      linarith
    · by_cases h2 : K2 c
      · rw [if_neg h1, if_pos h2, show ind c = 1 from if_pos (Or.inr h2)]
        linarith
      · rw [if_neg h1, if_neg h2, show ind c = 0 from if_neg (fun h => h.elim h1 h2)]
        simp
  have step4 : ∑ c ∈ A.powerset.filter K1, sing_shift_w c ≤ A.card / z := by
    have hset : A.powerset.filter K1 = (A.filter (fun p => z < p)).image (fun p => {p}) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, hK1]
      constructor
      · rintro ⟨hc, p, rfl, hp⟩
        exact ⟨p, ⟨Finset.singleton_subset_iff.mp hc, hp⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpz⟩, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr hp, p, rfl, hpz⟩
    rw [hset, Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    have hz0 : (0:ℝ) < z := by exact_mod_cast hz
    calc ∑ p ∈ A.filter (fun p => z < p), sing_shift_w {p}
        ≤ ∑ p ∈ A.filter (fun p => z < p), (1:ℝ) / z := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpz := (Finset.mem_filter.mp hp).2
          have : (z:ℝ) + 1 ≤ p := by exact_mod_cast hpz
          unfold sing_shift_w
          rw [Finset.prod_singleton]
          exact one_div_le_one_div_of_le hz0 (by linarith)
      _ = ((A.filter (fun p => z < p)).card : ℝ) / z := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ A.card / z := by
          gcongr
          exact Finset.filter_subset _ _
  have hLL : 0 ≤ LL := Finset.sum_nonneg (fun a ha => hwnn a (Finset.mem_powerset.mp ha))
  have step2' : ∑ c ∈ A.powerset, ind c * sing_shift_w c * LL =
      (∑ c ∈ A.powerset, ind c * sing_shift_w c) * LL := by rw [Finset.sum_mul]
  have h6 : ∑ c ∈ A.powerset, ind c * sing_shift_w c ≤
      A.card / z + ∑ c ∈ A.powerset.filter K2, sing_shift_w c := by linarith
  have h5 := mul_le_mul_of_nonneg_right h6 hLL
  calc _ ≤ _ := step1
    _ ≤ LL * (T / Q) + (∑ c ∈ A.powerset, ind c * sing_shift_w c) * LL := by linarith
    _ ≤ LL * (T / Q) + (A.card / z + ∑ c ∈ A.powerset.filter K2, sing_shift_w c) * LL := by
        linarith
    _ = _ := by ring

def sing_shift_Om (M : ℕ) (σ : ℤ) (d m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun x : ℕ => (m:ℤ) ∣ (M:ℤ) + σ * 2 * (x:ℤ) ^ d)

theorem sing_shift_modtrans (M : ℕ) (σ : ℤ) (d m x k : ℕ) (hk : k ∣ m)
    (h : (m:ℤ) ∣ (M:ℤ) + σ * 2 * (x:ℤ) ^ d) :
    (k:ℤ) ∣ (M:ℤ) + σ * 2 * ((x % k : ℕ) : ℤ) ^ d := by
  have h1 : (k:ℤ) ∣ (M:ℤ) + σ * 2 * (x:ℤ) ^ d := dvd_trans (by exact_mod_cast hk) h
  have h2 : ((x % k : ℕ) : ℤ) ≡ (x:ℤ) [ZMOD (k:ℤ)] := by
    rw [Int.natCast_mod]
    exact Int.mod_modEq _ _
  have h3 : (M:ℤ) + σ * 2 * ((x % k : ℕ) : ℤ) ^ d ≡ (M:ℤ) + σ * 2 * (x:ℤ) ^ d [ZMOD (k:ℤ)] :=
    ((h2.pow d).mul_left _).add_left _
  exact h3.dvd_iff.mpr h1

theorem sing_shift_roots_p (M : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (d : ℕ) (hd : 1 ≤ d)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (sing_shift_Om M σ d p).card ≤ d := by
  haveI := Fact.mk hp
  set F : Polynomial (ZMod p) := Polynomial.C ((σ * 2 : ℤ) : ZMod p) * Polynomial.X ^ d +
    Polynomial.C ((M:ℤ) : ZMod p) with hFdef
  have hc : ((σ * 2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h2 : (p:ℤ) ∣ 2 := by
      rcases hσ with rfl | rfl
      · simpa using h
      · have : (p:ℤ) ∣ -(2:ℤ) := by simpa using h
        exact (dvd_neg).mp this
    have : p ∣ 2 := by exact_mod_cast h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hdeg : F.natDegree ≤ d := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · rw [Polynomial.natDegree_C]
      omega
  have hF0 : F ≠ 0 := by
    intro h
    have : F.coeff d = 0 := by rw [h]; simp
    rw [hFdef, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
      Polynomial.coeff_C, if_neg (by omega), add_zero] at this
    exact hc this
  have hsub : ((sing_shift_Om M σ d p).image (fun x : ℕ => (x : ZMod p))).val ⊆ F.roots := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hy)
    have hdx := (Finset.mem_filter.mp hx).2
    rw [Polynomial.mem_roots hF0, Polynomial.IsRoot.def]
    have h0 : (((M:ℤ) + σ * 2 * (x:ℤ) ^ d : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdx
    rw [hFdef]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    push_cast at h0 ⊢
    linear_combination h0
  have h1 := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injOn] at h1
  · omega
  · intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this

theorem sing_shift_Om_card (M : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (d : ℕ) (hd : 1 ≤ d)
    (c : Finset ℕ) (hc : ∀ p ∈ c, p.Prime ∧ 2 < p) :
    (sing_shift_Om M σ d (∏ p ∈ c, p)).card ≤ d ^ c.card := by
  induction c using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, sing_shift_Om]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | insert q s hq ih =>
    have hs' : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp => hc p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := (hc q (Finset.mem_insert_self q s)).1
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hqp (hs' p hp).1).2
        (fun h => hq (h ▸ hp)))
    have hm0 : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hs' p hp).1.pos)
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ]
    calc (sing_shift_Om M σ d (q * ∏ p ∈ s, p)).card
        ≤ (sing_shift_Om M σ d q ×ˢ sing_shift_Om M σ d (∏ p ∈ s, p)).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x % q, x % ∏ p ∈ s, p)) ?_ ?_
          · intro x hx
            have hx1 := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
            simp only [Finset.mem_coe, Finset.mem_product, sing_shift_Om, Finset.mem_filter,
              Finset.mem_range]
            refine ⟨⟨Nat.mod_lt _ hqp.pos, ?_⟩, ⟨Nat.mod_lt _ hm0, ?_⟩⟩
            · exact sing_shift_modtrans M σ d _ x q (Dvd.intro _ rfl) (by exact_mod_cast hx1.2)
            · exact sing_shift_modtrans M σ d _ x _ (Dvd.intro_left _ rfl)
                (by exact_mod_cast hx1.2)
          · intro x hx y hy hxy
            have hx1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
            have hy1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
            simp only [Prod.mk.injEq] at hxy
            have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hxy.1, hxy.2⟩
            unfold Nat.ModEq at this
            rwa [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at this
      _ = (sing_shift_Om M σ d q).card * (sing_shift_Om M σ d (∏ p ∈ s, p)).card :=
          Finset.card_product _ _
      _ ≤ d * d ^ s.card :=
          Nat.mul_le_mul (sing_shift_roots_p M σ hσ d hd q hqp (hc q (Finset.mem_insert_self q s)).2)
            (ih hs')
      _ = d ^ s.card * d := mul_comm _ _

theorem sing_shift_count (M : ℕ) (σ : ℤ) (d m R : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 R).filter (fun r : ℕ => (m:ℤ) ∣ (M:ℤ) + σ * 2 * (r:ℤ) ^ d)).card ≤
      (R / m + 1) * (sing_shift_Om M σ d m).card := by
  rw [← Finset.card_range (R / m + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun r => (r / m, r % m)) ?_ ?_
  · intro r hr
    have hr1 := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    have hrR := (Finset.mem_Icc.mp hr1.1).2
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, sing_shift_Om,
      Finset.mem_filter]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hrR), Nat.mod_lt _ hm, ?_⟩
    exact sing_shift_modtrans M σ d m r m dvd_rfl hr1.2
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, hxy.1, hxy.2]

theorem sing_shift_Hd (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ 2 < p) (T : ℝ) (k : ℕ) :
    ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
        (k:ℝ) ^ c.card * sing_shift_w c ≤
      (∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c) ^ k := by
  have hwnn : ∀ a ⊆ B, 0 ≤ sing_shift_w a := fun a ha =>
    sing_shift_w_nonneg a (fun p hp => (hB p (ha hp)).1.two_le)
  have hr1 : ∀ a ⊆ B, (1:ℝ) ≤ ((∏ p ∈ a, p : ℕ) : ℝ) := by
    intro a ha
    exact_mod_cast Finset.prod_pos (fun p hp => (hB p (ha hp)).1.pos)
  induction k with
  | zero =>
    rw [pow_zero]
    calc _ ≤ ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
          (if c = ∅ then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          by_cases h : c = ∅
          · subst h
            simp [sing_shift_w]
          · rw [if_neg h, Nat.cast_zero, zero_pow (Finset.card_ne_zero.mpr
              (Finset.nonempty_iff_ne_empty.mpr h)), zero_mul]
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  | succ k ih =>
    set S1 := ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c
    have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun c hc =>
      hwnn c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1))
    have hterm : ∀ c ⊆ B, ((k + 1 : ℕ) : ℝ) ^ c.card * sing_shift_w c =
        ∑ t ∈ c.powerset, sing_shift_w t * ((k:ℝ) ^ (c \ t).card * sing_shift_w (c \ t)) := by
      intro c hc
      have h1 := Finset.sum_pow_mul_eq_add_pow (1:ℝ) (k:ℝ) c
      simp only [one_pow, one_mul] at h1
      rw [show ((k + 1 : ℕ) : ℝ) = 1 + k by push_cast; ring, ← h1, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htc := Finset.mem_powerset.mp ht
      have hcard : (c \ t).card = c.card - t.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr htc]
      have hw : sing_shift_w c = sing_shift_w t * sing_shift_w (c \ t) := by
        unfold sing_shift_w
        rw [← Finset.prod_sdiff htc, mul_comm]
      rw [hcard, hw]
      ring
    have hsplit : ∀ b t : Finset ℕ, t ⊆ b →
        ((∏ p ∈ b, p : ℕ) : ℝ) = ((∏ p ∈ t, p : ℕ) : ℝ) * ((∏ p ∈ b \ t, p : ℕ) : ℝ) := by
      intro b t htb
      rw [← Finset.prod_sdiff htb]
      push_cast
      ring
    set Φ : Finset ℕ → Finset ℕ → ℝ := fun t u =>
      if ((∏ p ∈ t, p : ℕ) : ℝ) * ((∏ p ∈ u, p : ℕ) : ℝ) ≤ T then
        sing_shift_w t * ((k:ℝ) ^ u.card * sing_shift_w u) else 0 with hΦ
    have e1 : ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
        ((k + 1 : ℕ) : ℝ) ^ c.card * sing_shift_w c =
        ∑ c ∈ B.powerset, ∑ t ∈ c.powerset, Φ t (c \ t) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcB := Finset.mem_powerset.mp hc
      split_ifs with h
      · rw [hterm c hcB]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        simp only [hΦ]
        rw [if_pos (by rw [← hsplit c t (Finset.mem_powerset.mp ht)]; exact h)]
      · symm
        refine Finset.sum_eq_zero (fun t ht => ?_)
        simp only [hΦ]
        rw [if_neg (by rw [← hsplit c t (Finset.mem_powerset.mp ht)]; exact h)]
    have hk1 : (((k + 1 : ℕ)) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
    rw [e1, sing_shift_swap B Φ, pow_succ]
    set Hk := ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
      (k:ℝ) ^ c.card * sing_shift_w c
    have hHk : 0 ≤ Hk := Finset.sum_nonneg (fun c hc => mul_nonneg (by positivity)
      (hwnn c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1)))
    have step : ∀ t ∈ B.powerset, ∑ u ∈ (B \ t).powerset, Φ t u ≤
        (if ((∏ p ∈ t, p : ℕ) : ℝ) ≤ T then sing_shift_w t else 0) * Hk := by
      intro t ht
      have htB := Finset.mem_powerset.mp ht
      have hwt := hwnn t htB
      have hrt := hr1 t htB
      by_cases h : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ T
      · have eHk : Hk = ∑ u ∈ B.powerset,
            (if ((∏ p ∈ u, p : ℕ) : ℝ) ≤ T then (k:ℝ) ^ u.card * sing_shift_w u else 0) :=
          Finset.sum_filter _ _
        rw [if_pos h, eHk, Finset.mul_sum]
        calc ∑ u ∈ (B \ t).powerset, Φ t u
            ≤ ∑ u ∈ (B \ t).powerset, sing_shift_w t *
                (if ((∏ p ∈ u, p : ℕ) : ℝ) ≤ T then (k:ℝ) ^ u.card * sing_shift_w u else 0) := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              have huB : u ⊆ B := (Finset.mem_powerset.mp hu).trans Finset.sdiff_subset
              have hwu := hwnn u huB
              have hru := hr1 u huB
              simp only [hΦ]
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso
                exact h2 (by nlinarith)
              · exact mul_nonneg hwt (by positivity)
              · simp
          _ ≤ ∑ u ∈ B.powerset, sing_shift_w t *
                (if ((∏ p ∈ u, p : ℕ) : ℝ) ≤ T then (k:ℝ) ^ u.card * sing_shift_w u else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.powerset_mono.mpr Finset.sdiff_subset) (fun u hu _ => ?_)
              refine mul_nonneg hwt ?_
              split_ifs
              · exact mul_nonneg (by positivity) (hwnn u (Finset.mem_powerset.mp hu))
              · exact le_rfl
      · rw [if_neg h, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero (fun u hu => ?_))
        have huB : u ⊆ B := (Finset.mem_powerset.mp hu).trans Finset.sdiff_subset
        have hru := hr1 u huB
        simp only [hΦ]
        rw [if_neg (by intro h'; exact h (by nlinarith))]
    calc ∑ t ∈ B.powerset, ∑ u ∈ (B \ t).powerset, Φ t u
        ≤ ∑ t ∈ B.powerset, (if ((∏ p ∈ t, p : ℕ) : ℝ) ≤ T then sing_shift_w t else 0) * Hk :=
          Finset.sum_le_sum step
      _ = S1 * Hk := by rw [← Finset.sum_mul, ← Finset.sum_filter]
      _ ≤ S1 * S1 ^ k := mul_le_mul_of_nonneg_left ih hS1
      _ = S1 ^ k * S1 := mul_comm _ _

theorem sing_shift_totient_prod (c : Finset ℕ) (hc : ∀ p ∈ c, p.Prime) :
    ((Nat.totient (∏ p ∈ c, p) : ℕ) : ℝ) = ∏ p ∈ c, ((p:ℝ) - 1) := by
  induction c using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hc p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := hc q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hqp (hs' p hp)).2
        (fun h => hq (h ▸ hp)))
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.totient_mul hcop, Nat.totient_prime hqp,
      Nat.cast_mul, Nat.cast_sub hqp.one_lt.le, ih hs', Nat.cast_one]

theorem sing_shift_S1 (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (T : ℝ) (hT : 2 ≤ T) :
    ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c ≤
      12 * Real.log T := by
  have hinj := sing_shift_prod_inj B hB
  have hw : ∀ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
      sing_shift_w c = (fun m : ℕ => (ArithmeticFunction.moebius m : ℝ) ^ 2 /
        (Nat.totient m : ℝ)) (∏ p ∈ c, p) := by
    intro c hc
    have hcB := Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1
    have hcp : ∀ p ∈ c, p.Prime := fun p hp => hB p (hcB hp)
    simp only
    rw [sing_shift_totient_prod c hcp]
    have hm : (ArithmeticFunction.moebius (∏ p ∈ c, p) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (sing_shift_sqf c hcp)
    rw [hm, sing_shift_w, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl hw, ← Finset.sum_image (f := fun m : ℕ =>
    (ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ))
    (fun x hx y hy hxy => hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy)]
  have hfl : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hsub : (B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T)).image
      (fun c => ∏ p ∈ c, p) ⊆ Finset.Icc 1 ⌊T⌋₊ := by
    intro m hm
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
    have hc' := Finset.mem_filter.mp hc
    have hcB := Finset.mem_powerset.mp hc'.1
    rw [Finset.mem_Icc]
    exact ⟨Finset.prod_pos (fun p hp => (hB p (hcB hp)).pos), Nat.le_floor hc'.2⟩
  calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊T⌋₊, (ArithmeticFunction.moebius m : ℝ) ^ 2 /
        (Nat.totient m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ ≤ 12 * Real.log (⌊T⌋₊ : ℝ) := SingleN2sMain.sum_mu_sq_div_totient_le hfl
    _ ≤ 12 * Real.log T := by
        have h0 : (0:ℝ) < (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊T⌋₊)
        have := Real.log_le_log h0 (Nat.floor_le (by linarith))
        linarith

theorem sing_shift_MK (M : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (d : ℕ) (hd : 1 ≤ d) (R : ℕ)
    (T : ℝ) (hT : 2 ≤ T) (z : ℕ) (hz : 1 ≤ z) :
    ∑ r ∈ Finset.Icc 1 R, ∑ c ∈ (sing_shift_Pr ⌊T⌋₊).powerset.filter
        (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧ ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
        (if ((∏ p ∈ c, p : ℕ) : ℤ) ∣ (M:ℤ) + σ * 2 * (r:ℤ) ^ d then sing_shift_w c else 0) ≤
      ((R:ℝ) * z / T + 1) * (12 * Real.log T) ^ d := by
  set B := sing_shift_Pr ⌊T⌋₊
  have hB : ∀ p ∈ B, p.Prime ∧ 2 < p := fun p hp => (sing_shift_mem_Pr.mp hp).2
  have hwnn : ∀ a ⊆ B, 0 ≤ sing_shift_w a := fun a ha =>
    sing_shift_w_nonneg a (fun p hp => (hB p (ha hp)).1.two_le)
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz
  have hT0 : (0:ℝ) < T := by linarith
  rw [Finset.sum_comm]
  have step : ∀ c ∈ B.powerset.filter
      (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧ ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
      ∑ r ∈ Finset.Icc 1 R,
        (if ((∏ p ∈ c, p : ℕ) : ℤ) ∣ (M:ℤ) + σ * 2 * (r:ℤ) ^ d then sing_shift_w c else 0) ≤
      ((R:ℝ) * z / T + 1) * ((d:ℝ) ^ c.card * sing_shift_w c) := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hcB := Finset.mem_powerset.mp hc'.1
    have hcp : ∀ p ∈ c, p.Prime ∧ 2 < p := fun p hp => hB p (hcB hp)
    have hm0 : 0 < ∏ p ∈ c, p := Finset.prod_pos (fun p hp => (hcp p hp).1.pos)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcnt := sing_shift_count M σ d (∏ p ∈ c, p) R hm0
    have hom := sing_shift_Om_card M σ hσ d hd c hcp
    have hcnt' : (((Finset.Icc 1 R).filter (fun r : ℕ =>
        ((∏ p ∈ c, p : ℕ) : ℤ) ∣ (M:ℤ) + σ * 2 * (r:ℤ) ^ d)).card : ℝ) ≤
        (((R / (∏ p ∈ c, p) : ℕ) : ℝ) + 1) * ((d:ℝ) ^ c.card) := by
      exact_mod_cast hcnt.trans (Nat.mul_le_mul_left _ hom)
    have hdiv : ((R / (∏ p ∈ c, p) : ℕ) : ℝ) ≤ (R:ℝ) * z / T := by
      refine (Nat.cast_div_le).trans ?_
      have hr : T / z < ((∏ p ∈ c, p : ℕ) : ℝ) := hc'.2.1
      rw [div_le_div_iff₀ (by exact_mod_cast hm0) hT0]
      rw [div_lt_iff₀ hz0] at hr
      have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
      nlinarith
    have hw := hwnn c hcB
    calc _ ≤ (((R / (∏ p ∈ c, p) : ℕ) : ℝ) + 1) * ((d:ℝ) ^ c.card) * sing_shift_w c :=
          mul_le_mul_of_nonneg_right hcnt' hw
      _ ≤ ((R:ℝ) * z / T + 1) * ((d:ℝ) ^ c.card) * sing_shift_w c := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum]
  have hpos : 0 ≤ (R:ℝ) * z / T + 1 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpos
  calc _ ≤ ∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
        (d:ℝ) ^ c.card * sing_shift_w c := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun c hc _ => ?_)
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hc'.1, hc'.2.2⟩
        · exact mul_nonneg (by positivity)
            (hwnn c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1))
    _ ≤ (∑ c ∈ B.powerset.filter (fun c => ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c) ^ d :=
        sing_shift_Hd B hB T d
    _ ≤ (12 * Real.log T) ^ d := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg (fun c hc =>
          hwnn c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1))) ?_ d
        exact sing_shift_S1 B (fun p hp => (hB p hp).1) T hT

theorem sing_shift_PN (m Q : ℕ) (hm : 0 < m) (he : Even m) (hQ : 1 ≤ Q) (L : ℝ) (hL : 1 ≤ L)
    (hmL : Real.log m ≤ L) (T : ℝ) (hT : 1 ≤ T) (z : ℕ) (hz : 1 ≤ z) :
    |KcSq.kS m - Strunc 2 Q m| ≤ 48 * L * (T / Q + L / z +
      ∑ c ∈ (sing_shift_A m).powerset.filter (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧
          ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c) := by
  have hA : ∀ p ∈ sing_shift_A m, p.Prime ∧ 2 < p := fun p hp => by
    obtain ⟨h1, _, h3⟩ := (sing_shift_mem_A hm).mp hp
    exact ⟨h1, h3⟩
  have h1 := sing_shift_dev m Q hm he hQ
  have h2 := sing_shift_EB (sing_shift_A m) hA Q hQ T hT z hz
  have h3 := sing_shift_LL (sing_shift_A m) (fun p hp => (hA p hp).2)
  have hcard : ((sing_shift_A m).card : ℝ) ≤ L := by
    have hpow : 3 ^ (sing_shift_A m).card ≤ m := by
      calc 3 ^ (sing_shift_A m).card ≤ ∏ p ∈ sing_shift_A m, p :=
            Finset.pow_card_le_prod _ _ _ (fun p hp => (hA p hp).2)
        _ ≤ m := Nat.le_of_dvd hm ((Finset.prod_dvd_prod_of_subset _ _ _
            (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m))
    have hlog : ((sing_shift_A m).card : ℝ) * Real.log 3 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    have hl3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have := Nat.cast_nonneg (α := ℝ) (sing_shift_A m).card
    nlinarith
  set G := ∑ c ∈ (sing_shift_A m).powerset.filter (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧
          ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c
  have hwnn : ∀ a ⊆ sing_shift_A m, 0 ≤ sing_shift_w a := fun a ha =>
    sing_shift_w_nonneg a (fun p hp => (hA p (ha hp)).1.two_le)
  have hG : 0 ≤ G := Finset.sum_nonneg (fun c hc =>
    hwnn c (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1))
  set LL := ∑ a ∈ (sing_shift_A m).powerset, sing_shift_w a
  have hLL : 0 ≤ LL := Finset.sum_nonneg (fun a ha => hwnn a (Finset.mem_powerset.mp ha))
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hY0 : 0 ≤ T / Q + ((sing_shift_A m).card : ℝ) / z + G := by positivity
  have hY : T / Q + ((sing_shift_A m).card : ℝ) / z + G ≤ T / Q + L / z + G := by
    have := div_le_div_of_nonneg_right hcard hz0.le
    linarith
  unfold sing_shift_E at h1
  calc _ ≤ 32 * (LL * (T / Q + ((sing_shift_A m).card : ℝ) / z + G)) := by linarith
    _ ≤ 32 * ((((sing_shift_A m).card : ℝ) + 2) / 2 * (T / Q + L / z + G)) := by
        have := mul_le_mul h3 hY hY0 (by positivity)
        linarith
    _ ≤ 48 * L * (T / Q + L / z + G) := by
        have hY1 : 0 ≤ T / Q + L / z + G := by linarith
        have : (((sing_shift_A m).card : ℝ) + 2) / 2 * 32 ≤ 48 * L := by linarith
        nlinarith

theorem sing_shift_num1 (η L Q z G : ℝ) (hη : 0 < η) (hL : 0 < L) (hQ : 0 < Q) (hz : 0 < z)
    (hzge : 144 * L ^ 2 / η ≤ z) (h : η < 48 * L * (η * Q / (144 * L) / Q + L / z + G)) :
    η / (144 * L) ≤ G := by
  have e1 : 48 * L * (η * Q / (144 * L) / Q) = η / 3 := by
    field_simp
    ring
  have hpos : 0 < 144 * L ^ 2 / η := by positivity
  have e2 : L / z ≤ η / (144 * L) := by
    calc L / z ≤ L / (144 * L ^ 2 / η) := div_le_div_of_nonneg_left hL.le hpos hzge
      _ = η / (144 * L) := by field_simp
  have e3 : 48 * L * (L / z) ≤ η / 3 := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ 48 * L)
    have e4 : 48 * L * (η / (144 * L)) = η / 3 := by field_simp; ring
    linarith
  rw [mul_add, mul_add] at h
  have h5 : η / 3 < 48 * L * G := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem sing_shift_bad (d M Rmax Q : ℕ) (σ : ℤ) (η : ℝ) (hσ : σ = 1 ∨ σ = -1) (hM : Even M)
    (hQ : 2 ≤ Q) (hη0 : 0 < η) (L : ℝ) (hLdef : L = Real.log ((M : ℝ) + 2 * (Rmax : ℝ) ^ d + 3))
    (hL1 : 1 ≤ L) (T : ℝ) (hTdef : T = η * Q / (144 * L)) (hT : 2 ≤ T) (z : ℕ) (hz1 : 1 ≤ z)
    (hzge : 144 * L ^ 2 / η ≤ z) (r : ℕ) (hrR : r ≤ Rmax) (hn : 0 < (M : ℤ) + σ * 2 * (r : ℤ) ^ d)
    (hdev : η < |KcSq.kS ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat|) :
    η / (144 * L) ≤ ∑ c ∈ (sing_shift_Pr ⌊T⌋₊).powerset.filter
        (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧ ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
        (if ((∏ p ∈ c, p : ℕ) : ℤ) ∣ (M:ℤ) + σ * 2 * (r:ℤ) ^ d then sing_shift_w c else 0) := by
  set n : ℤ := (M : ℤ) + σ * 2 * (r : ℤ) ^ d with hndef
  set m := n.toNat with hmdef
  have hmc : (m:ℤ) = n := Int.toNat_of_nonneg hn.le
  have hm0 : 0 < m := by
    have : (0:ℤ) < m := by rw [hmc]; exact hn
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hM
  have hme : Even m := by
    have : Even (m:ℤ) := ⟨(k:ℤ) + σ * (r:ℤ) ^ d, by rw [hmc, hndef, hk]; push_cast; ring⟩
    exact (Int.even_coe_nat m).mp this
  have hmZ : (m:ℤ) ≤ (M:ℤ) + 2 * (Rmax:ℤ) ^ d := by
    rw [hmc, hndef]
    have h1 : (r:ℤ) ^ d ≤ (Rmax:ℤ) ^ d :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrR) d
    have h2 : (0:ℤ) ≤ (r:ℤ) ^ d := by positivity
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  have hmR : (m:ℝ) ≤ (M:ℝ) + 2 * (Rmax:ℝ) ^ d := by exact_mod_cast hmZ
  have hlogm : Real.log m ≤ L := by
    rw [hLdef]
    exact Real.log_le_log (by exact_mod_cast hm0) (by linarith)
  have hPN := sing_shift_PN m Q hm0 hme (by omega) L hL1 hlogm T (by linarith) z hz1
  have hGG : ∑ c ∈ (sing_shift_A m).powerset.filter (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧
      ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T), sing_shift_w c ≤
      ∑ c ∈ (sing_shift_Pr ⌊T⌋₊).powerset.filter
        (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧ ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T),
        (if ((∏ p ∈ c, p : ℕ) : ℤ) ∣ n then sing_shift_w c else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun c hc _ => ?_)
    · intro c hc
      obtain ⟨hcA, hK⟩ := Finset.mem_filter.mp hc
      have hcA' := Finset.mem_powerset.mp hcA
      have hcp : ∀ p ∈ c, p.Prime ∧ p ∣ m ∧ 2 < p := fun p hp =>
        (sing_shift_mem_A hm0).mp (hcA' hp)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hK⟩, ?_⟩
      · intro p hp
        refine sing_shift_mem_Pr.mpr ⟨?_, (hcp p hp).1, (hcp p hp).2.2⟩
        have h1 : p ≤ ∏ q ∈ c, q := Nat.le_of_dvd
          (Finset.prod_pos (fun q hq => (hcp q hq).1.pos)) (Finset.dvd_prod_of_mem _ hp)
        have h2 : (p:ℝ) ≤ T := le_trans (by exact_mod_cast h1) hK.2
        exact Nat.le_floor h2
      · have h1 : (∏ p ∈ c, p) ∣ m :=
          ((Finset.prod_dvd_prod_of_subset c (sing_shift_A m) (fun p => p) hcA').trans
            ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd m)))
        have h2 : ((∏ p ∈ c, p : ℕ) : ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr h1
        rw [hmc] at h2
        exact h2
    · have hcB := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      exact sing_shift_w_nonneg c (fun p hp => (sing_shift_mem_Pr.mp (hcB hp)).2.1.two_le)
  have hdev' := lt_of_lt_of_le hdev hPN
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz1
  rw [hTdef] at hdev'
  have h3 := sing_shift_num1 η L Q z _ hη0 (by linarith) hQ0 hz0 hzge hdev'
  rw [← hTdef] at h3
  exact h3.trans hGG

/-- Few shifts M + 2 s r^d have a singular series far from its modulus-2 truncation. -/
theorem sing_shift_exc (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (M Rmax Q : ℕ) (σ : ℤ) (η : ℝ), (σ = 1 ∨ σ = -1) → Even M → 2 ≤ Q → 0 < η → η ≤ 1 →
    (((Finset.Icc 1 Rmax).filter (fun r : ℕ => 0 < (M : ℤ) + σ * 2 * (r : ℤ) ^ d ∧
        η < |KcSq.kS ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat|)).card : ℝ) ≤
      C * (Real.log ((M : ℝ) + 2 * (Rmax : ℝ) ^ d + 3) / η) *
        (1 + (Real.log ((M : ℝ) + 2 * (Rmax : ℝ) ^ d + 3)) ^ 3 * (Rmax : ℝ) / (η ^ 2 * (Q : ℝ))) *
        (Real.log ((Q : ℝ) + 2)) ^ d := by
  refine ⟨144 * 20880 * 12 ^ d, by positivity, ?_⟩
  intro M Rmax Q σ η hσ hM hQ hη0 hη1
  set L := Real.log ((M : ℝ) + 2 * (Rmax : ℝ) ^ d + 3) with hLdef
  set S := (Finset.Icc 1 Rmax).filter (fun r : ℕ => 0 < (M : ℤ) + σ * 2 * (r : ℤ) ^ d ∧
        η < |KcSq.kS ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat -
          Strunc 2 Q ((M : ℤ) + σ * 2 * (r : ℤ) ^ d).toNat|) with hSdef
  set lg := Real.log ((Q : ℝ) + 2) with hlgdef
  set X := L ^ 3 * (Rmax : ℝ) / (η ^ 2 * (Q : ℝ)) with hXdef
  have hQr : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hR0 : (0:ℝ) ≤ Rmax := Nat.cast_nonneg Rmax
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M
    have : (0:ℝ) ≤ 2 * (Rmax : ℝ) ^ d := by positivity
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < L := by linarith
  have hlg1 : 1 ≤ lg := by
    rw [hlgdef, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hlg : 1 ≤ lg ^ d := one_le_pow₀ hlg1
  have hX0 : 0 ≤ X := by positivity
  have hS_le : (S.card : ℝ) ≤ Rmax := by
    have h1 : S.card ≤ (Finset.Icc 1 Rmax).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    exact_mod_cast (by omega : S.card ≤ Rmax)
  have hC : (288:ℝ) ≤ 144 * 20880 * 12 ^ d := by
    have : (1:ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hLX : 0 ≤ L / η * X := by positivity
  by_cases hT : 2 ≤ η * Q / (144 * L)
  · set T := η * Q / (144 * L) with hTdef
    have hT0 : 0 < T := by linarith
    set z := ⌈144 * L ^ 2 / η⌉₊ with hzdef
    have hzge : 144 * L ^ 2 / η ≤ z := Nat.le_ceil _
    have hL2 : 1 ≤ L ^ 2 / η := by
      rw [le_div_iff₀ hη0]
      nlinarith
    have hz1 : 1 ≤ z := by
      have e : 144 * L ^ 2 / η = 144 * (L ^ 2 / η) := by ring
      have : (1:ℝ) ≤ z := le_trans (by rw [e]; linarith) hzge
      exact_mod_cast this
    have hz0 : (0:ℝ) < z := by exact_mod_cast hz1
    have hzle : (z:ℝ) ≤ 145 * L ^ 2 / η := by
      have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 144 * L ^ 2 / η)
      have e : 145 * L ^ 2 / η = 144 * L ^ 2 / η + L ^ 2 / η := by ring
      linarith
    have hTQ : T ≤ Q := by
      rw [hTdef, div_le_iff₀ (by positivity)]
      have : (0:ℝ) ≤ Q := by linarith
      nlinarith
    set 𝒢 := (sing_shift_Pr ⌊T⌋₊).powerset.filter
        (fun c => T / z < ((∏ p ∈ c, p : ℕ) : ℝ) ∧ ((∏ p ∈ c, p : ℕ) : ℝ) ≤ T) with h𝒢
    have h𝒢w : ∀ c ∈ 𝒢, 0 ≤ sing_shift_w c := by
      intro c hc
      refine sing_shift_w_nonneg c (fun p hp => ?_)
      have := sing_shift_mem_Pr.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1) hp)
      exact this.2.1.two_le
    set G' : ℕ → ℝ := fun r => ∑ c ∈ 𝒢,
        (if ((∏ p ∈ c, p : ℕ) : ℤ) ∣ (M:ℤ) + σ * 2 * (r:ℤ) ^ d then sing_shift_w c else 0)
      with hG'
    have hG'nn : ∀ r, 0 ≤ G' r := by
      intro r
      refine Finset.sum_nonneg (fun c hc => ?_)
      split_ifs
      · exact h𝒢w c hc
      · exact le_rfl
    have hbad : ∀ r ∈ S, η / (144 * L) ≤ G' r := by
      intro r hr
      obtain ⟨hrI, hn, hdev⟩ := Finset.mem_filter.mp hr
      exact sing_shift_bad d M Rmax Q σ η hσ hM hQ hη0 L hLdef hL1 T hTdef hT z hz1 hzge r
        (Finset.mem_Icc.mp hrI).2 hn hdev
    have hsum : (S.card : ℝ) * (η / (144 * L)) ≤ ∑ r ∈ Finset.Icc 1 Rmax, G' r := by
      have h1 := Finset.card_nsmul_le_sum S G' (η / (144 * L)) hbad
      rw [nsmul_eq_mul] at h1
      refine h1.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun r _ _ => hG'nn r)
    have hMK := sing_shift_MK M σ hσ d hd Rmax T hT z hz1
    have hcardS : (S.card : ℝ) ≤ 144 * L / η * (((Rmax:ℝ) * z / T + 1) * (12 * Real.log T) ^ d) := by
      have h2 : (S.card : ℝ) * (η / (144 * L)) ≤ ((Rmax:ℝ) * z / T + 1) * (12 * Real.log T) ^ d :=
        hsum.trans hMK
      have e : (S.card : ℝ) = (S.card : ℝ) * (η / (144 * L)) * (144 * L / η) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h2 (by positivity) |>.trans (le_of_eq (by ring))
    have hRz : (Rmax:ℝ) * z / T ≤ 20880 * X := by
      have e1 : (Rmax:ℝ) * z / T = (Rmax:ℝ) * z * (144 * L) / (η * Q) := by
        rw [hTdef]
        field_simp
      have e2 : 20880 * X = (Rmax:ℝ) * (145 * L ^ 2 / η) * (144 * L) / (η * Q) := by
        rw [hXdef]
        field_simp
        ring
      rw [e1, e2]
      gcongr
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hlogTQ : Real.log T ≤ lg := by
      rw [hlgdef]
      exact Real.log_le_log hT0 (by linarith)
    have hpow : (12 * Real.log T) ^ d ≤ 12 ^ d * lg ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    calc (S.card : ℝ) ≤ 144 * L / η * (((Rmax:ℝ) * z / T + 1) * (12 * Real.log T) ^ d) := hcardS
      _ ≤ 144 * L / η * ((20880 * X + 20880) * (12 ^ d * lg ^ d)) := by
          gcongr
          linarith
      _ = 144 * 20880 * 12 ^ d * (L / η) * (1 + X) * lg ^ d := by ring
  · push_neg at hT
    have h1 : η * Q < 288 * L := by
      rw [div_lt_iff₀ (by positivity)] at hT
      linarith
    have key : (Rmax:ℝ) ≤ 288 * (L / η * X) := by
      have e : L / η * X = L ^ 4 * Rmax / (η ^ 3 * Q) := by
        rw [hXdef]
        field_simp
      rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hη3 : η ^ 3 * Q ≤ η * Q := by
        have : η ^ 3 ≤ η := by
          have : η ^ 2 ≤ 1 := by nlinarith
          nlinarith
        nlinarith
      have hL4 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
      calc (Rmax:ℝ) * (η ^ 3 * Q) ≤ (Rmax:ℝ) * (288 * L ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) hR0
        _ = 288 * (L ^ 4 * Rmax) := by ring
    calc (S.card : ℝ) ≤ Rmax := hS_le
      _ ≤ 288 * (L / η * X) := key
      _ ≤ 144 * 20880 * 12 ^ d * (L / η * X) := mul_le_mul_of_nonneg_right hC hLX
      _ ≤ 144 * 20880 * 12 ^ d * (L / η * (1 + X)) := by
          gcongr
          linarith
      _ ≤ 144 * 20880 * 12 ^ d * (L / η * (1 + X)) * lg ^ d := le_mul_of_one_le_right
          (by positivity) hlg
      _ = 144 * 20880 * 12 ^ d * (L / η) * (1 + X) * lg ^ d := by ring

-- @@ energy

theorem energy_combEnergy_eq (D : Finset ℤ) (j : ℕ) :
    combEnergy D (2 * j) = KcDevMoment.energy j D := by
  rw [← KcDevMoment.integral_norm_pow_eq_energy]
  unfold combEnergy
  refine intervalIntegral.integral_congr fun α _ => ?_
  have h : ∀ k : ℤ, (2 * Real.pi * (k : ℝ) * α : ℝ) = 2 * Real.pi * ((k : ℝ) * α) := fun k => by ring
  simp only [e, h]

theorem energy_image_eq (B : Finset ℕ) (d : ℕ) (σ K₀ : ℤ) (_hσ : σ ≠ 0) :
    B.image (fun r : ℕ => σ * (r : ℤ) ^ d - K₀) =
      (PrimePowerShift.shifts B d).image (fun t => -K₀ + (-σ) * t) := by
  unfold PrimePowerShift.shifts
  rw [Finset.image_image]
  refine Finset.image_congr fun r _ => ?_
  simp only [Function.comp, Nat.cast_pow]
  ring

/-- Even moments are monotone in the frequency set. -/
theorem combEnergy_mono {D D' : Finset ℤ} (h : D ⊆ D') (s : ℕ) :
    combEnergy D (2 * s) ≤ combEnergy D' (2 * s) := by
  rw [energy_combEnergy_eq, energy_combEnergy_eq]
  exact KcDevMoment.energy_mono s h

/-- Critical moment bound for signed translated d-th powers (Hua / Vinogradov from the library). -/
theorem energy_bound (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ,
    ∀ m : ℕ, m₀ ≤ m → ∀ (B : Finset ℕ) (σ K₀ : ℤ), B ⊆ Finset.Icc 1 m → (σ = 1 ∨ σ = -1) →
      combEnergy (B.image (fun r : ℕ => σ * (r : ℤ) ^ d - K₀)) (2 * PrimePowerShift.half d) ≤
        C * (m : ℝ) ^ (((2 * PrimePowerShift.half d : ℕ) : ℝ) - (d : ℝ) + u) := by
  obtain ⟨C, hC, hev⟩ := (PrimePowerVM.all_moment_bounds PrimePowerVM.critical_all) d hd u hu
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨C, hC, m₀, fun m hm B σ K₀ hB hσ => ?_⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hq : -σ ≠ 0 := neg_ne_zero.mpr hσ0
  rw [energy_combEnergy_eq, energy_image_eq B d σ K₀ hσ0,
    KcDevMoment.energy_image_affine _ _ _ _ hq, ← energy_combEnergy_eq]
  exact hm₀ m hm B hB

-- @@ arith

theorem arith_dom (C a b : ℝ) (P : ℕ) (hC : 0 < C) (hab : a < b) :
    ∃ ℓ₀ : ℝ, ∀ ℓ : ℝ, ℓ₀ ≤ ℓ → C * ℓ ^ a * (Real.log ℓ) ^ P ≤ ℓ ^ b := by
  have h := isLittleO_log_rpow_rpow_atTop (P : ℝ) (sub_pos.mpr hab)
  have h2 := h.bound (show (0 : ℝ) < 1 / C by positivity)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max L 1, fun ℓ hℓ => ?_⟩
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hb := hL ℓ (le_trans (le_max_left _ _) hℓ)
  have hlog : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hℓ0.le _), Real.rpow_natCast] at hb
  have hsplit : ℓ ^ b = ℓ ^ a * ℓ ^ (b - a) := by
    rw [← Real.rpow_add hℓ0]; ring_nf
  rw [hsplit]
  have hpa : 0 < ℓ ^ a := Real.rpow_pos_of_pos hℓ0 a
  calc C * ℓ ^ a * Real.log ℓ ^ P = ℓ ^ a * (C * Real.log ℓ ^ P) := by ring
    _ ≤ ℓ ^ a * (C * (1 / C * ℓ ^ (b - a))) := by gcongr
    _ = ℓ ^ a * ℓ ^ (b - a) := by field_simp

/-- The statement's jd is the library's half d. -/
theorem jd_eq (d : ℕ) (hd : 3 ≤ d) :
    min (2 ^ (d - 1)) (d * (d + 1) / 2) = PrimePowerShift.half d := by
  unfold PrimePowerShift.half
  by_cases h3 : d = 3
  · subst h3; decide
  by_cases h4 : d = 4
  · subst h4; decide
  simp only [h3, h4, ↓reduceIte]
  apply min_eq_right
  have h5 : 5 ≤ d := by omega
  have key : ∀ m : ℕ, 5 ≤ m → m * (m + 1) ≤ 2 * 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have e : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [e, pow_succ]
      nlinarith [ih]
  have := key d h5
  omega

/-- Exponent bookkeeping: the energy bound beats the trivial count by a power saving. -/
theorem budget (d j : ℕ) (τ A : ℝ) (hd : 3 ≤ d) (hdj : d ≤ j) (hτ : 0 ≤ τ)
    (hA : (4 * (j : ℝ) * (1 + τ) + 2) / (d : ℝ) < A) :
    ∃ κ u : ℝ, 0 < κ ∧ 0 < u ∧
      (∀ (C : ℝ) (P : ℕ), 0 < C → ∃ ℓ₀ : ℝ, ∀ ℓ : ℝ, ℓ₀ ≤ ℓ →
        C * ℓ ^ ((2 * j : ℝ) * τ + 2 * j + 1) * (Real.log ℓ) ^ P * (ℓ ^ A) ^ ((d : ℝ) / 2) *
            (ℓ ^ A) ^ ((2 * j : ℝ) - d + u) ≤ ((ℓ ^ A) ^ (1 - κ)) ^ (2 * j)) ∧
      (∀ (C : ℝ) (P : ℕ), 0 < C → ∃ ℓ₀ : ℝ, ∀ ℓ : ℝ, ℓ₀ ≤ ℓ →
        C * ℓ ^ (2 + 2 * τ) * (Real.log ℓ) ^ P ≤ (ℓ ^ A) ^ (1 - κ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hdj' : (d : ℝ) ≤ j := by exact_mod_cast hdj
  have hnum : 0 < 4 * (j : ℝ) * (1 + τ) + 2 := by positivity
  have hA0 : 0 < A := lt_trans (div_pos hnum hd0) hA
  rw [div_lt_iff₀ hd0] at hA
  set γ : ℝ := A * d / 2 - (2 * j * (1 + τ) + 1) with hγ
  have hγ0 : 0 < γ := by rw [hγ]; nlinarith
  have hγle : γ ≤ A * d / 2 := by rw [hγ]; nlinarith
  refine ⟨γ / (8 * j * A), γ / (4 * A), by positivity, by positivity, ?_, ?_⟩
  · intro C P hC
    have hk : 2 * (j : ℝ) * (γ / (8 * j * A)) * A = γ / 4 := by field_simp; ring
    have hu : γ / (4 * A) * A = γ / 4 := by field_simp
    obtain ⟨L, hL⟩ := arith_dom C
      ((2 * j : ℝ) * τ + 2 * j + 1 + A * ((d : ℝ) / 2) + A * ((2 * j : ℝ) - d + γ / (4 * A)))
      (A * (1 - γ / (8 * j * A)) * ((2 * j : ℕ) : ℝ)) P hC (by
        push_cast; nlinarith [hk, hu])
    refine ⟨max L 1, fun ℓ hℓ => ?_⟩
    have hℓ0 : 0 < ℓ := by linarith [le_max_right L 1]
    have := hL ℓ (le_trans (le_max_left _ _) hℓ)
    rw [← Real.rpow_mul hℓ0.le, ← Real.rpow_mul hℓ0.le, ← Real.rpow_mul hℓ0.le,
      ← Real.rpow_natCast (ℓ ^ _) (2 * j), ← Real.rpow_mul hℓ0.le]
    calc C * ℓ ^ ((2 * j : ℝ) * τ + 2 * j + 1) * Real.log ℓ ^ P * ℓ ^ (A * ((d : ℝ) / 2)) *
          ℓ ^ (A * ((2 * j : ℝ) - d + γ / (4 * A)))
        = C * ℓ ^ ((2 * j : ℝ) * τ + 2 * j + 1 + A * ((d : ℝ) / 2) +
            A * ((2 * j : ℝ) - d + γ / (4 * A))) * Real.log ℓ ^ P := by
          rw [Real.rpow_add hℓ0 ((2 * j : ℝ) * τ + 2 * j + 1 + A * ((d : ℝ) / 2)),
            Real.rpow_add hℓ0 ((2 * j : ℝ) * τ + 2 * j + 1)]; ring
      _ ≤ _ := this
  · intro C P hC
    have hk : γ / (8 * j * A) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hA4 : 4 * (1 + τ) < A := by
      have : 4 * (j : ℝ) * (1 + τ) + 2 ≤ A * d := hA.le
      nlinarith
    obtain ⟨L, hL⟩ := arith_dom C (2 + 2 * τ) (A * (1 - γ / (8 * j * A))) P hC (by nlinarith)
    refine ⟨max L 1, fun ℓ hℓ => ?_⟩
    have hℓ0 : 0 < ℓ := by linarith [le_max_right L 1]
    rw [← Real.rpow_mul hℓ0.le]
    exact hL ℓ (le_trans (le_max_left _ _) hℓ)

end KcHP
end
