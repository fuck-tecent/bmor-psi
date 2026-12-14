import Mathlib

-- Adapted from Conjectures.Goldbach.DeBruijn1951DickmanSmoothAsymptotic.PrimeAverages.
-- Apache-2.0. Local module and namespace names keep the Dickman proof separate
-- from the declarations used in the short-interval variance estimate.

-- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0.
-- Ported to the 4.36 toolchain.

-- Basic
section
namespace OAI

namespace SlimDickman

noncomputable def normalizedPrimeFactor (base n : ℕ) : ℝ :=
  Real.log (n.maxPrimeFac : ℝ) / Real.log (base : ℝ)

def fixedScaleEvent (a b : ℝ) (N n : ℕ) : Prop :=
  (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ a ∧
    ((n + 1).maxPrimeFac : ℝ) ≤ (N : ℝ) ^ b

def movingEvent (a b : ℝ) (n : ℕ) : Prop :=
  (n.maxPrimeFac : ℝ) ≤ (n : ℝ) ^ a ∧
    ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ) ^ b

noncomputable def empiricalCount (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 N).filter P).card

noncomputable def empiricalDensity (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (empiricalCount P N : ℝ) / N

theorem maxPrimeFac_ne_succ {n : ℕ} (hn : 2 ≤ n) :
    n.maxPrimeFac ≠ (n + 1).maxPrimeFac := by
  intro heq
  have hcop : n.Coprime (n + 1) := by simp
  have hcommon : n.maxPrimeFac ∣ n + 1 := heq ▸ Nat.maxPrimeFac_dvd
  have hone : n.maxPrimeFac = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop Nat.maxPrimeFac_dvd hcommon
  have hp := Nat.prime_maxPrimeFac_of_one_lt (show 1 < n by omega)
  exact hp.ne_one hone

theorem maxPrimeFac_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n.maxPrimeFac : ℝ) := by
  have h := Nat.one_le_maxPrimeFac_iff.mpr hn
  exact_mod_cast (show 0 < n.maxPrimeFac by omega)

theorem normalizedPrimeFactor_nonneg {base n : ℕ} (hn : 1 ≤ n) :
    0 ≤ normalizedPrimeFactor base n := by
  apply div_nonneg
  · apply Real.log_nonneg
    exact_mod_cast Nat.one_le_maxPrimeFac_iff.mpr hn
  · exact Real.log_natCast_nonneg base

theorem normalizedPrimeFactor_le_one {n : ℕ} (hn : 2 ≤ n) :
    normalizedPrimeFactor n n ≤ 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [normalizedPrimeFactor, div_le_one (Real.log_pos hn')]
  apply Real.log_le_log (maxPrimeFac_pos (by omega))
  exact_mod_cast Nat.maxPrimeFac_le (n := n)

theorem normalizedPrimeFactor_succ_le {n : ℕ} (hn : 2 ≤ n) :
    normalizedPrimeFactor n (n + 1) ≤
      1 + 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < n := lt_trans zero_lt_one hn'
  have hn1pos : (0 : ℝ) < n + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
  rw [Real.log_div (ne_of_gt hn1pos) (ne_of_gt hnpos)] at hlog
  have hquot : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  rw [hquot] at hlog
  have hmax : Real.log ((n + 1).maxPrimeFac : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    apply Real.log_le_log (maxPrimeFac_pos (by omega))
    exact_mod_cast Nat.maxPrimeFac_le (n := n + 1)
  rw [normalizedPrimeFactor, div_le_iff₀ (Real.log_pos hn')]
  have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hn')
  have hid : (1 + 1 / ((n : ℝ) * Real.log n)) * Real.log n =
      Real.log n + 1 / n := by field_simp
  rw [hid]
  linarith

theorem normalizedPrimeFactor_le_iff {base n : ℕ} (hbase : 2 ≤ base)
    (hn : 1 ≤ n) (a : ℝ) :
    normalizedPrimeFactor base n ≤ a ↔ (n.maxPrimeFac : ℝ) ≤ (base : ℝ) ^ a := by
  have hbase' : (1 : ℝ) < base := by exact_mod_cast (show 1 < base by omega)
  rw [normalizedPrimeFactor, div_le_iff₀ (Real.log_pos hbase')]
  exact (Real.le_rpow_iff_log_le (maxPrimeFac_pos hn) (by linarith)).symm

theorem normalizedPrimeFactor_lt_iff {base n : ℕ} (hbase : 2 ≤ base)
    (hn : 1 ≤ n) (a : ℝ) :
    normalizedPrimeFactor base n < a ↔ (n.maxPrimeFac : ℝ) < (base : ℝ) ^ a := by
  have hbase' : (1 : ℝ) < base := by exact_mod_cast (show 1 < base by omega)
  rw [normalizedPrimeFactor, div_lt_iff₀ (Real.log_pos hbase')]
  exact (Real.lt_rpow_iff_log_lt (maxPrimeFac_pos hn) (by linarith)).symm

theorem normalizedPrimeFactor_order_iff {base m n : ℕ}
    (hbase : 2 ≤ base) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    normalizedPrimeFactor base m < normalizedPrimeFactor base n ↔
      m.maxPrimeFac < n.maxPrimeFac := by
  have hbase' : (1 : ℝ) < base := by exact_mod_cast (show 1 < base by omega)
  rw [normalizedPrimeFactor, normalizedPrimeFactor,
    div_lt_div_iff_of_pos_right (Real.log_pos hbase'),
    Real.log_lt_log_iff (maxPrimeFac_pos hm) (maxPrimeFac_pos hn)]
  exact Nat.cast_lt

theorem movingEvent_iff_normalized {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    movingEvent a b n ↔
      normalizedPrimeFactor n n ≤ a ∧ normalizedPrimeFactor n (n + 1) ≤ b := by
  rw [movingEvent, normalizedPrimeFactor_le_iff hn (by omega),
    normalizedPrimeFactor_le_iff hn (by omega)]

theorem fixedScaleEvent_iff_normalized {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (a b : ℝ) :
    fixedScaleEvent a b N n ↔
      normalizedPrimeFactor N n ≤ a ∧ normalizedPrimeFactor N (n + 1) ≤ b := by
  rw [fixedScaleEvent, normalizedPrimeFactor_le_iff hN hn,
    normalizedPrimeFactor_le_iff hN (by omega)]

theorem empiricalDensity_nonneg (P : ℕ → Prop) (N : ℕ) :
    0 ≤ empiricalDensity P N := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem empiricalCount_mono {P Q : ℕ → Prop} {N : ℕ}
    (h : ∀ n ∈ Finset.Icc 2 N, P n → Q n) :
    empiricalCount P N ≤ empiricalCount Q N := by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, h n hn.1 hn.2⟩

theorem empiricalDensity_mono {P Q : ℕ → Prop} {N : ℕ}
    (h : ∀ n ∈ Finset.Icc 2 N, P n → Q n) :
    empiricalDensity P N ≤ empiricalDensity Q N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast empiricalCount_mono h

theorem orderingCounts_add (N : ℕ) :
    empiricalCount (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac) N +
      empiricalCount (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac) N = N - 1 := by
  classical
  have hfilter : (Finset.Icc 2 N).filter (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac) =
      (Finset.Icc 2 N).filter (fun n => ¬n.maxPrimeFac < (n + 1).maxPrimeFac) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1, not_lt.mpr h.2.le⟩
    · rintro ⟨hmem, h⟩
      exact ⟨hmem, lt_of_le_of_ne (not_lt.mp h)
        (maxPrimeFac_ne_succ (Finset.mem_Icc.mp hmem).1).symm⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 2 N) (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac)
  rw [← hfilter] at hsum
  simp only [Nat.card_Icc] at hsum
  convert hsum using 1
  all_goals
    first
    | omega
    | simp only [empiricalCount]
      congr 2 <;> ext n <;> simp

end SlimDickman

end OAI
end

-- PrimeSetWeights
section
namespace OAI

namespace SlimDickman

open scoped BigOperators

noncomputable def bernoulliSubsetMass {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (∏ p ∈ S, q p) * ∏ p ∈ P \ S, (1 - q p)

theorem bernoulliSubsetMass_nonneg {α : Type*} [DecidableEq α]
    {P S : Finset α} {q : α → ℝ} (hS : S ⊆ P)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ bernoulliSubsetMass P q S := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)

theorem bernoulliSubsetMass_sum {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    ∑ S ∈ P.powerset, bernoulliSubsetMass P q S = 1 := by
  simp only [bernoulliSubsetMass]
  rw [← Finset.prod_add]
  simp

theorem bernoulliSubsetMass_tilt {α : Type*} [DecidableEq α]
    (P : Finset α) (q v : α → ℝ) :
    ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * (∏ p ∈ S, v p) =
      ∏ p ∈ P, (1 - q p + q p * v p) := by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S, q p * v p) * ∏ p ∈ P \ S, (1 - q p) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold bernoulliSubsetMass
      ring
    _ = _ := by rw [← Finset.prod_add]; congr 1; ext p; ring

theorem bernoulliSubsetMass_complement_formula {α : Type*} [DecidableEq α]
    {P S : Finset α} (q : α → ℝ) (hS : S ⊆ P)
    (hq : ∀ p ∈ P, 1 - q p ≠ 0) :
    bernoulliSubsetMass P q S =
      (∏ p ∈ P, (1 - q p)) * ∏ p ∈ S, (q p / (1 - q p)) := by
  have hne : (∏ p ∈ S, (1 - q p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => hq p (hS hp))
  rw [Finset.prod_div_distrib]
  have hsplit := Finset.prod_sdiff hS (f := fun p => 1 - q p)
  rw [← hsplit]
  unfold bernoulliSubsetMass
  field_simp

theorem primeProduct_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S T : Finset ℕ} (hS : S ⊆ P) (hT : T ⊆ P)
    (heq : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  have hSF := Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF := Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF, ← hTF, heq]

noncomputable def primeProductMass (P : Finset ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, if (∏ p ∈ S, p) = n then
    bernoulliSubsetMass P (fun p => z / p) S else 0

theorem primeProductMass_at_product {P S : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) :
    primeProductMass P z (∏ p ∈ S, p) =
      bernoulliSubsetMass P (fun p => z / p) S := by
  classical
  unfold primeProductMass
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne : (∏ p ∈ T, p) ≠ ∏ p ∈ S, p :=
      fun heq => hTS (primeProduct_injective hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))

theorem primeProductMass_exact {P S : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P)
    (hz : ∀ p ∈ P, 1 - z / (p : ℝ) ≠ 0) :
    primeProductMass P z (∏ p ∈ S, p) =
      (∏ p ∈ P, (1 - z / (p : ℝ))) *
        ∏ p ∈ S, ((z / (p : ℝ)) / (1 - z / (p : ℝ))) := by
  rw [primeProductMass_at_product z hP hS]
  exact bernoulliSubsetMass_complement_formula _ hS hz

theorem primeProductMass_eq_zero {P : Finset ℕ} (z : ℝ) (n : ℕ)
    (hn : n ∉ P.powerset.image (fun S => ∏ p ∈ S, p)) :
    primeProductMass P z n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne : (∏ p ∈ S, p) ≠ n := fun heq =>
    hn (Finset.mem_image.mpr ⟨S, hS, heq⟩)
  simp [hne]

theorem primeProductMass_sum {P : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ P.powerset.image (fun S => ∏ p ∈ S, p), primeProductMass P z n = 1 := by
  classical
  rw [Finset.sum_image]
  · calc
      _ = ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => z / (p : ℝ)) S := by
        apply Finset.sum_congr rfl
        intro S hS
        exact primeProductMass_at_product z hP (Finset.mem_powerset.mp hS)
      _ = 1 := bernoulliSubsetMass_sum P _
  · intro S hS T hT heq
    exact primeProduct_injective hP (Finset.mem_powerset.mp hS)
      (Finset.mem_powerset.mp hT) heq

theorem bernoulliSubsetMass_half {α : Type*} [DecidableEq α]
    {S T : Finset α} (hT : T ⊆ S) :
    bernoulliSubsetMass S (fun _ => (1 / 2 : ℝ)) T = (1 / 2 : ℝ) ^ S.card := by
  unfold bernoulliSubsetMass
  simp only [Finset.prod_const]
  norm_num only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
  rw [← pow_add, add_comm T.card, Finset.card_sdiff_add_card_eq_card hT]

theorem fairSplit_weight_identity {α : Type*} [DecidableEq α]
    {S T : Finset α} (hT : T ⊆ S) (L R : ℝ) (hR : 0 ≤ R) :
    (L * Real.sqrt R * (1 / 2 : ℝ) ^ T.card) *
        (Real.sqrt R * (1 / 2 : ℝ) ^ (S \ T).card) =
      L * R * (1 / 2 : ℝ) ^ S.card := by
  calc
    _ = L * (Real.sqrt R * Real.sqrt R) *
        ((1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ (S \ T).card) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt hR, ← pow_add, add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]

theorem bernoulliSubsetMass_tilt_tail {α : Type*} [DecidableEq α]
    (P : Finset α) (q v : α → ℝ) (r : ℝ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1)
    (hv : ∀ p ∈ P, 0 ≤ v p) :
    r * (∑ S ∈ P.powerset, if r ≤ ∏ p ∈ S, v p then
      bernoulliSubsetMass P q S else 0) ≤
      ∏ p ∈ P, (1 - q p + q p * v p) := by
  classical
  rw [← bernoulliSubsetMass_tilt, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hSP := Finset.mem_powerset.mp hS
  have hmass := bernoulliSubsetMass_nonneg hSP hq
  split_ifs with h
  · nlinarith
  · simpa using mul_nonneg hmass (Finset.prod_nonneg (fun p hp => hv p (hSP hp)))

theorem bernoulliSubsetMass_count_exp {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (t : ℝ) :
    ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * Real.exp (t * S.card) =
      ∏ p ∈ P, (1 - q p + q p * Real.exp t) := by
  have hprod (S : Finset α) : (∏ _p ∈ S, Real.exp t) = Real.exp (t * S.card) := by
    rw [Finset.prod_const, ← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [hprod] using bernoulliSubsetMass_tilt P q (fun _ => Real.exp t)

theorem bernoulliSubsetMass_count_tail {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset, if k ≤ S.card then bernoulliSubsetMass P q S else 0) ≤
      Real.exp (-t * k) * ∏ p ∈ P, (1 - q p + q p * Real.exp t) := by
  classical
  have hbound : Real.exp (t * k) *
      (∑ S ∈ P.powerset, if k ≤ S.card then bernoulliSubsetMass P q S else 0) ≤
      ∏ p ∈ P, (1 - q p + q p * Real.exp t) := by
    rw [← bernoulliSubsetMass_count_exp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    have hmass := bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp hS) hq
    split_ifs with h
    · have hcast : (k : ℝ) ≤ S.card := by exact_mod_cast h
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcast ht)
      nlinarith
    · simpa using mul_nonneg hmass (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-t * k)).le
  have he : Real.exp (-t * k) * Real.exp (t * k) = 1 := by
    rw [← Real.exp_add]
    rw [show -t * (k : ℝ) + t * k = 0 by ring, Real.exp_zero]
  simpa only [← mul_assoc, he, one_mul] using hmul

end SlimDickman

end OAI
end

-- DivisorProductMean
section
namespace OAI

namespace SlimDickman

open Finset

theorem primeProduct_dvd_iff (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (n : ℕ) :
    (∏ p ∈ D, p) ∣ n ↔ ∀ p ∈ D, p ∣ n := by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h, ?_⟩
  intro h
  by_cases hn : n = 0
  · simp [hn]
  have hsub : D ⊆ n.primeFactors := fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)

open Classical in
theorem divisor_product_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : ℕ → ℝ) (n : ℕ) :
    (∏ p ∈ P, if p ∣ n then 1 + b p else 1) =
      ∑ D ∈ P.powerset, if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, b p else 0 := by
  have heq (p : ℕ) : (if p ∣ n then 1 + b p else 1) =
      1 + (if p ∣ n then b p else 0) := by split_ifs <;> simp
  simp_rw [heq]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]

open Classical in
theorem divisor_product_mean (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : ℕ → ℝ) (hb : ∀ p ∈ P, 0 ≤ b p) (U : ℕ) :
    (∑ n ∈ Ioc 0 U, ∏ p ∈ P, if p ∣ n then 1 + b p else 1) ≤
      (U : ℝ) * ∏ p ∈ P, (1 + b p / p) := by
  simp_rw [divisor_product_expansion P hP b]
  rw [sum_comm]
  calc
    _ = ∑ D ∈ P.powerset,
        ((U / (∏ p ∈ D, p) : ℕ) : ℝ) * ∏ p ∈ D, b p := by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D ∈ P.powerset, ((U : ℝ) / (∏ p ∈ D, p)) * ∏ p ∈ D, b p := by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp hD hp))
    _ = (U : ℝ) * ∑ D ∈ P.powerset, ∏ p ∈ D, (b p / p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib, Nat.cast_prod]
      ring
    _ = _ := by rw [← prod_one_add]

end SlimDickman

end OAI
end

-- FloorErrors
section
namespace OAI

namespace SlimDickman

open Filter
open scoped Topology

theorem normalized_division_error {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) / N - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmod : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by
    exact_mod_cast Nat.mod_add_div N d
  have hsmall : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have heq : ((N / d : ℕ) : ℝ) / N - 1 / (d : ℝ) =
      -((N % d : ℕ) : ℝ) / ((N : ℝ) * d) := by
    field_simp
    nlinarith
  rw [heq, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (mul_pos hN' hd')]
  apply (div_le_div_iff₀ (mul_pos hN' hd') hN').mpr
  nlinarith

theorem finite_divisibility_error {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    {N : ℕ} (hN : 0 < N) (hd : ∀ i ∈ s, 0 < d i) :
    |(∑ i ∈ s, ((N / d i : ℕ) : ℝ)) / N - ∑ i ∈ s, 1 / (d i : ℝ)| ≤
      (s.card : ℝ) / N := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |((N / d i : ℕ) : ℝ) / N - 1 / (d i : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, 1 / (N : ℝ) :=
      Finset.sum_le_sum fun i hi => normalized_division_error hN (hd i hi)
    _ = _ := by simp [div_eq_mul_inv]

theorem divisibility_error_tendsto_zero {ι : Type*}
    (s : ℕ → Finset ι) (d : ℕ → ι → ℕ)
    (hd : ∀ N i, i ∈ s N → 0 < d N i)
    (hsmall : Tendsto (fun N => ((s N).card : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ i ∈ s N, ((N / d N i : ℕ) : ℝ)) / N -
        ∑ i ∈ s N, 1 / (d N i : ℝ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN =>
      finite_divisibility_error (s N) (d N) (by omega) (hd N)⟩)
  exact hsmall

end SlimDickman

end OAI
end

-- PrimeGeneratingMean
section
namespace OAI

namespace SlimDickman
open Finset

noncomputable def primeGeneratingAverage (P : Finset ℕ) (z : ℕ → ℝ) (N : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ Ioc 0 N, ∏ p ∈ P, if p ∣ n then z p else 1)/(N : ℝ)

noncomputable def boundedPrimeSubsets (P : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ N)

noncomputable def primeGeneratingModel (P : Finset ℕ) (z : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ D ∈ boundedPrimeSubsets P N, (∏ p ∈ D, (z p-1))/(∏ p ∈ D, p : ℕ)

theorem primeGeneratingAverage_floor (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℝ) (N : ℕ) :
    primeGeneratingAverage P z N = ∑ D ∈ P.powerset,
      (∏ p ∈ D, (z p-1))*((N/(∏ p ∈ D, p) : ℕ) : ℝ)/(N : ℝ) := by
  classical
  have heq (n : ℕ) : (∏ p ∈ P, if p ∣ n then z p else 1) =
      ∑ D ∈ P.powerset, if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, (z p-1) else 0 := by
    convert divisor_product_expansion P hP (fun p => z p-1) n using 1
    simp
  simp only [primeGeneratingAverage,heq]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro D _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  ring

theorem primeGeneratingAverage_truncated (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℝ) (N : ℕ) :
    primeGeneratingAverage P z N = ∑ D ∈ boundedPrimeSubsets P N,
      (∏ p ∈ D, (z p-1))*((N/(∏ p ∈ D, p) : ℕ) : ℝ)/(N : ℝ) := by
  classical
  rw [primeGeneratingAverage_floor P hP]
  symm
  apply sum_subset (filter_subset _ _)
  intro D hD hnot
  have hbig : N < ∏ p ∈ D, p := by simpa only [boundedPrimeSubsets,mem_filter,hD,true_and,not_le] using hnot
  simp only [Nat.div_eq_of_lt hbig,Nat.cast_zero,mul_zero,zero_div]

theorem primeGeneratingModel_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {C : ℝ} (hC : 0 ≤ C)
    (hcoef : ∀ D ∈ boundedPrimeSubsets P N, |∏ p ∈ D, (z p-1)| ≤ C) :
    |primeGeneratingAverage P z N - primeGeneratingModel P z N| ≤
      C * ((boundedPrimeSubsets P N).card : ℝ)/(N : ℝ) := by
  classical
  rw [primeGeneratingAverage_truncated P hP,primeGeneratingModel,← sum_sub_distrib]
  calc
    _ ≤ ∑ D ∈ boundedPrimeSubsets P N,
        |(∏ p ∈ D, (z p-1))*((N/(∏ p ∈ D, p) : ℕ) : ℝ)/(N : ℝ) -
          (∏ p ∈ D, (z p-1))/(∏ p ∈ D, p : ℕ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _D ∈ boundedPrimeSubsets P N, C/(N : ℝ) := by
      apply sum_le_sum
      intro D hD
      have hDP : D ⊆ P := mem_powerset.mp (mem_filter.mp hD).1
      have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp => (hP p (hDP hp)).pos)
      have he := normalized_division_error hN hd
      calc
        _ = |∏ p ∈ D, (z p-1)| *
            |((N/(∏ p ∈ D, p) : ℕ) : ℝ)/(N : ℝ) - 1/(∏ p ∈ D, p : ℕ)| := by
          rw [← abs_mul]
          congr 1
          ring
        _ ≤ C*(1/(N : ℝ)) := mul_le_mul (hcoef D hD) he (abs_nonneg _) hC
        _ = C/(N : ℝ) := by ring
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end SlimDickman

end OAI
end

-- ParameterEstimates
section
namespace OAI

namespace SlimDickman

open Filter Asymptotics
open scoped Topology

noncomputable def weightBaseExponent : ℝ := (1 - Real.log 2) / 2

noncomputable def weightExponent (τ : ℝ) : ℝ := weightBaseExponent + τ * Real.log 2

noncomputable def samplingTau : ℝ := 1 / 1000

noncomputable def amplificationExponent : ℝ := (8 / 5) * Real.log 2

theorem samplingTau_pos : 0 < samplingTau := by norm_num [samplingTau]

theorem weightBaseExponent_pos : 0 < weightBaseExponent := by
  have h := Real.log_two_lt_d9
  unfold weightBaseExponent
  linarith

theorem amplificationExponent_gt_one : 1 < amplificationExponent := by
  have h := Real.log_two_gt_d9
  unfold amplificationExponent
  linarith

theorem weightExponent_mono : Monotone weightExponent := by
  intro a b hab
  unfold weightExponent
  have hmul := mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  linarith

theorem samplingTau_weight_margins :
    2 * weightExponent samplingTau < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * weightExponent samplingTau ∧
      (229 / 1000 : ℝ) < 1 - 5 * weightExponent samplingTau := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  unfold weightExponent weightBaseExponent samplingTau
  constructor
  · linarith
  constructor <;> linarith

theorem weight_margins_of_le_samplingTau {τ : ℝ} (hτ : τ ≤ samplingTau) :
    2 * weightExponent τ < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * weightExponent τ ∧
      (229 / 1000 : ℝ) < 1 - 5 * weightExponent τ := by
  have hm := weightExponent_mono hτ
  obtain ⟨h₂, h₆, h₅⟩ := samplingTau_weight_margins
  constructor
  · linarith
  constructor <;> linarith

theorem power_mul_log_isLittleO {a b : ℝ} (hab : a < b) :
    (fun B : ℝ => B ^ a * Real.log B) =o[atTop] (fun B => B ^ b) := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).mul_isBigO
    (isBigO_refl (fun B : ℝ => B ^ a) atTop)
  apply h.congr'
  · exact Eventually.of_forall (fun B => mul_comm _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [← Real.rpow_add hB]
    congr 1
    ring

theorem power_mul_log_div_power_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => (B ^ a * Real.log B) / B ^ b)
      atTop (𝓝 0) :=
  (power_mul_log_isLittleO hab).tendsto_div_nhds_zero

theorem sampling_entropy_isLittleO :
    (fun B : ℝ => B ^ (14 / 100 : ℝ) * Real.log B) =o[atTop]
      (fun B => B ^ (18 / 100 : ℝ)) :=
  power_mul_log_isLittleO (by norm_num)

theorem exp_power_log_sub_power_tendsto_zero {a b c : ℝ}
    (hab : a < b) (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun B : ℝ => Real.exp (C * (B ^ a * Real.log B) - c * B ^ b))
      atTop (𝓝 0) := by
  have hquot : Tendsto (fun B : ℝ => C * ((B ^ a * Real.log B) / B ^ b) - c)
      atTop (𝓝 (-c)) := by
    simpa using ((power_mul_log_div_power_tendsto_zero hab).const_mul C).sub_const c
  have hexponent := hquot.neg_mul_atTop (by linarith) (tendsto_rpow_atTop hb)
  have heq : (fun B : ℝ => (C * ((B ^ a * Real.log B) / B ^ b) - c) * B ^ b)
      =ᶠ[atTop] (fun B => C * (B ^ a * Real.log B) - c * B ^ b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    have hpow := (Real.rpow_pos_of_pos hB b).ne'
    field_simp
  exact Real.tendsto_exp_atBot.comp (hexponent.congr' heq)

theorem sampling_union_bound_tendsto_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun B : ℝ => Real.exp
      (C * (B ^ (14 / 100 : ℝ) * Real.log B) - c * B ^ (18 / 100 : ℝ)))
      atTop (𝓝 0) :=
  exp_power_log_sub_power_tendsto_zero (by norm_num) (by norm_num) hc C

theorem power_div_power_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => B ^ a / B ^ b) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring

theorem polynomial_div_primeCutoff_tendsto_zero {k : ℕ} (hk : k < 1000) :
    Tendsto (fun B : ℝ => B ^ k / B ^ (1000 : ℕ)) atTop (𝓝 0) := by
  have h : (k : ℝ) < (1000 : ℝ) := by exact_mod_cast hk
  have hlim := power_div_power_tendsto_zero h
  change Tendsto (fun B : ℝ => B ^ (k : ℝ) / B ^ ((1000 : ℕ) : ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim

theorem log_power_div_power_tendsto_zero (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun B : ℝ => (Real.log B) ^ r / B ^ s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero

theorem amplification_log_loss_tendsto_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun B : ℝ => B * (1000 * Real.log B) ^ α / B ^ α)
      atTop (𝓝 0) := by
  have h := (log_power_div_power_tendsto_zero α (sub_pos.mpr hα)).const_mul
    ((1000 : ℝ) ^ α)
  have heq : (fun B : ℝ => (1000 : ℝ) ^ α * ((Real.log B) ^ α / B ^ (α - 1)))
      =ᶠ[atTop] (fun B => B * (1000 * Real.log B) ^ α / B ^ α) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hB0 : 0 < B := lt_trans zero_lt_one hB
    have hpow : B ^ α ≠ 0 := (Real.rpow_pos_of_pos hB0 α).ne'
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) (Real.log_nonneg hB.le),
      Real.rpow_sub hB0, Real.rpow_one]
    field_simp
  simpa only [mul_zero] using h.congr' heq

theorem amplification_log_loss :
    Tendsto (fun B : ℝ => B * (1000 * Real.log B) ^ amplificationExponent /
      B ^ amplificationExponent) atTop (𝓝 0) :=
  amplification_log_loss_tendsto_zero amplificationExponent_gt_one

end SlimDickman

end OAI
end

-- PrimeTupleBounds
section
namespace OAI

namespace SlimDickman

open Filter
open scoped Topology BigOperators

def PrimeCountingUpperBound (C y : ℝ) : Prop :=
  ∀ t : ℝ, y ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t

noncomputable def largePrimeSet (N y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))

noncomputable def primeTupleCount (P : Finset ℕ) (h : ℕ) (N : ℝ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin h => P).filter
    (fun f => (∏ i, (f i : ℝ)) ≤ N)).card

private theorem card_filter_product_real {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (Q : α → β → Prop) [∀ a, DecidablePred (Q a)] :
    (((A.product B).filter (fun ab => Q ab.1 ab.2)).card : ℝ) =
      ∑ a ∈ A, ((B.filter (Q a)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_product' A B (fun a b => ((if Q a b then 1 else 0 : ℕ) : ℝ))

theorem prime_product_fiber_bound {P : Finset ℕ} {C y N r : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < (p : ℝ)) (hC : 0 ≤ C)
    (hy : 1 < y) (hN : 0 ≤ N) (hr : 0 < r)
    (hcount : PrimeCountingUpperBound C y) :
    ((P.filter (fun p : ℕ => r * (p : ℝ) ≤ N)).card : ℝ) ≤
      (C * N / Real.log y) * (1 / r) := by
  classical
  have hlogy : 0 < Real.log y := Real.log_pos hy
  by_cases ht : y ≤ N / r
  · have hsub : P.filter (fun p : ℕ => r * (p : ℝ) ≤ N) ⊆ Nat.primesLE ⌊N / r⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpN⟩ := Finset.mem_filter.mp hp
      apply Nat.mem_primesLE.mpr
      refine ⟨?_, (hP p hpP).1⟩
      apply Nat.le_floor
      exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hpN)
    have hcard : ((P.filter (fun p : ℕ => r * (p : ℝ) ≤ N)).card : ℝ) ≤
        Nat.primeCounting ⌊N / r⌋₊ := by
      have hc := Finset.card_le_card hsub
      rw [Nat.primesLE_card_eq_primeCounting] at hc
      exact_mod_cast hc
    have hlog : Real.log y ≤ Real.log (N / r) :=
      Real.log_le_log (lt_trans zero_lt_one hy) ht
    calc
      _ ≤ (Nat.primeCounting ⌊N / r⌋₊ : ℝ) := hcard
      _ ≤ C * (N / r) / Real.log (N / r) := hcount _ ht
      _ ≤ C * (N / r) / Real.log y :=
        div_le_div_of_nonneg_left (mul_nonneg hC (div_nonneg hN hr.le)) hlogy hlog
      _ = _ := by ring
  · have hemp : P.filter (fun p : ℕ => r * (p : ℝ) ≤ N) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpP, hpN⟩ := Finset.mem_filter.mp hp
      have hpupper : (p : ℝ) ≤ N / r :=
        (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hpN)
      exact ht ((hP p hpP).2.le.trans hpupper)
    rw [hemp]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private theorem primeTupleCount_le_fibers (P : Finset ℕ) (h : ℕ) (N : ℝ) :
    (primeTupleCount P (h + 1) N : ℝ) ≤
      ∑ f ∈ Fintype.piFinset (fun _ : Fin h => P),
        ((P.filter (fun p : ℕ => (∏ i, (f i : ℝ)) * (p : ℝ) ≤ N)).card : ℝ) := by
  classical
  let A : Finset (Fin (h + 1) → ℕ) := (Fintype.piFinset fun _ : Fin (h + 1) => P).filter
    (fun f : Fin (h + 1) → ℕ => (∏ i, (f i : ℝ)) ≤ N)
  let B : Finset ((Fin h → ℕ) × ℕ) :=
    ((Fintype.piFinset fun _ : Fin h => P).product P).filter
      (fun fp : (Fin h → ℕ) × ℕ => (∏ i, (fp.1 i : ℝ)) * (fp.2 : ℝ) ≤ N)
  have hmap : Set.MapsTo (fun f : Fin (h + 1) → ℕ => (Fin.tail f, f 0)) A B := by
    intro f hf
    obtain ⟨hfP, hfN⟩ := Finset.mem_filter.mp hf
    have hall := Fintype.mem_piFinset.mp hfP
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hall i.succ), hall 0⟩, ?_⟩
    change (∏ i : Fin h, (f i.succ : ℝ)) * (f 0 : ℝ) ≤ N
    have hprod := Fin.prod_univ_succ (fun i : Fin (h + 1) => (f i : ℝ))
    rw [hprod] at hfN
    simpa only [mul_comm] using hfN
  have hinj : (↑A : Set (Fin (h + 1) → ℕ)).InjOn
      (fun f => (Fin.tail f, f 0)) := by
    intro f hf g hg heq
    have htail := congrArg Prod.fst heq
    have hzero := congrArg Prod.snd heq
    ext i
    exact Fin.cases hzero (fun j => congrFun htail j) i
  have hc : (A.card : ℝ) ≤ B.card := by
    exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ hmap hinj)
  calc
    _ = (A.card : ℝ) := rfl
    _ ≤ (B.card : ℝ) := hc
    _ = _ := card_filter_product_real (Fintype.piFinset fun _ : Fin h => P) P
      (fun (f : Fin h → ℕ) (p : ℕ) => (∏ i, (f i : ℝ)) * (p : ℝ) ≤ N)

theorem primeTupleCount_bound {P : Finset ℕ} {C y N : ℝ} (h : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ y < (p : ℝ)) (hC : 0 ≤ C)
    (hy : 1 < y) (hN : 0 ≤ N) (hcount : PrimeCountingUpperBound C y) :
    (primeTupleCount P (h + 1) N : ℝ) ≤
      (C * N / Real.log y) * (∑ p ∈ P, 1 / (p : ℝ)) ^ h := by
  classical
  calc
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin h => P),
        ((P.filter (fun p : ℕ => (∏ i, (f i : ℝ)) * (p : ℝ) ≤ N)).card : ℝ) :=
      primeTupleCount_le_fibers P h N
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin h => P),
        (C * N / Real.log y) * (1 / ∏ i, (f i : ℝ)) := by
      apply Finset.sum_le_sum
      intro f hf
      apply prime_product_fiber_bound hP hC hy hN _ hcount
      apply Finset.prod_pos
      intro i _
      exact lt_trans (lt_trans zero_lt_one hy)
        (hP (f i) (Fintype.mem_piFinset.mp hf i)).2
    _ = (C * N / Real.log y) * (∑ p ∈ P, 1 / (p : ℝ)) ^ h := by
      rw [← Finset.mul_sum, Finset.sum_pow']
      congr 1
      apply Finset.sum_congr rfl
      intro f _
      simp only [one_div, Finset.prod_inv_distrib]

theorem largePrimeTupleCount_bound {C y N : ℝ} (h : ℕ) (hC : 0 ≤ C)
    (hy : 1 < y) (hN : 0 ≤ N) (hcount : PrimeCountingUpperBound C y) :
    (primeTupleCount (largePrimeSet N y) (h + 1) N : ℝ) ≤
      (C * N / Real.log y) * (∑ p ∈ largePrimeSet N y, 1 / (p : ℝ)) ^ h := by
  apply primeTupleCount_bound h _ hC hy hN hcount
  intro p hp
  obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp hpP).2, hpy⟩

theorem largePrimeTupleCount_density_tendsto_zero (h : ℕ) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hcount : ∀ᶠ N : ℝ in atTop, PrimeCountingUpperBound C (N ^ c))
    (hrecip : ∀ᶠ N : ℝ in atTop,
      (∑ p ∈ largePrimeSet N (N ^ c), 1 / (p : ℝ)) ≤ K) :
    Tendsto (fun N : ℝ =>
      (primeTupleCount (largePrimeSet N (N ^ c)) (h + 1) N : ℝ) / N)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℝ => Real.log (N ^ c)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hc)
  have hlim : Tendsto (fun N : ℝ => C * K ^ h / Real.log (N ^ c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [hcount, hrecip, eventually_gt_atTop (1 : ℝ)] with N hCN hKN hN
    have hN0 : 0 < N := lt_trans zero_lt_one hN
    have hy : 1 < N ^ c := Real.one_lt_rpow hN hc
    have hlogpos : 0 < Real.log (N ^ c) := Real.log_pos hy
    have hsum0 : 0 ≤ ∑ p ∈ largePrimeSet N (N ^ c), 1 / (p : ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      positivity
    have hpowers := pow_le_pow_left₀ hsum0 hKN h
    have hbound := (largePrimeTupleCount_bound h hC hy hN0.le hCN).trans
      (mul_le_mul_of_nonneg_left hpowers (by positivity))
    calc
      _ ≤ ((C * N / Real.log (N ^ c)) * K ^ h) / N :=
        div_le_div_of_nonneg_right hbound hN0.le
      _ = C * K ^ h / Real.log (N ^ c) := by field_simp

end SlimDickman

end OAI
end

-- PrimeSubsetCount
section
namespace OAI

namespace SlimDickman
open Finset

theorem boundedPrimeSubsets_fixed_card_le (P : Finset ℕ) (N h : ℕ) :
    ((boundedPrimeSubsets P N).filter (fun D => D.card = h)).card ≤
      primeTupleCount P h (N : ℝ) := by
  classical
  let S := (boundedPrimeSubsets P N).filter (fun D => D.card = h)
  let T := (Fintype.piFinset (fun _ : Fin h => P)).filter
    (fun f => (∏ i, (f i : ℝ)) ≤ N)
  let f : Finset ℕ → (Fin h → ℕ) := fun D =>
    if hD : D.card = h then D.orderEmbOfFin hD else fun _ => 0
  have hs (D : Finset ℕ) (hD : D ∈ S) : D ⊆ P ∧ (∏ p ∈ D, p) ≤ N ∧ D.card = h := by
    obtain ⟨hDP,hcard⟩ := mem_filter.mp hD
    obtain ⟨hDP,hprod⟩ := mem_filter.mp hDP
    exact ⟨mem_powerset.mp hDP,hprod,hcard⟩
  have hmap : Set.MapsTo f S T := by
    intro D hD
    obtain ⟨hDP,hprod,hcard⟩ := hs D hD
    simp only [f,dite_eq_left hcard]
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => hDP (D.orderEmbOfFin_mem hcard i)),?_⟩
    have he : (∏ i : Fin h, D.orderEmbOfFin hcard i) = ∏ p ∈ D, p := by
      simpa only [prod_map,RelEmbedding.coe_toEmbedding] using congrArg (fun E : Finset ℕ => ∏ p ∈ E, p)
        (D.map_orderEmbOfFin_univ hcard)
    have her : (∏ i : Fin h, (D.orderEmbOfFin hcard i : ℝ)) = ((∏ p ∈ D, p : ℕ) : ℝ) := by
      exact_mod_cast he
    rw [her]
    exact_mod_cast hprod
  have hinj : (S : Set (Finset ℕ)).InjOn f := by
    intro D hD E hE hDE
    have hd := (hs D hD).2.2
    have he := (hs E hE).2.2
    have hiD : univ.image (f D) = D := by
      simpa only [f,dite_eq_left hd] using D.image_orderEmbOfFin_univ hd
    have hiE : univ.image (f E) = E := by
      simpa only [f,dite_eq_left he] using E.image_orderEmbOfFin_univ he
    rw [← hiD,← hiE,hDE]
  exact card_le_card_of_injOn f hmap hinj

theorem boundedPrimeSubsets_card_le (P : Finset ℕ) (N J : ℕ)
    (hcard : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J) :
    (boundedPrimeSubsets P N).card ≤ ∑ h ∈ range (J+1), primeTupleCount P h (N : ℝ) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Finset.card)
    (t := range (J+1)) (fun D hD => mem_range.mpr (by have := hcard D hD; omega))]
  exact sum_le_sum (fun h _ => boundedPrimeSubsets_fixed_card_le P N h)

end SlimDickman

end OAI
end

-- OrderedPrimeSubsets
section
namespace OAI

namespace SlimDickman
open Finset

noncomputable def orderedPrimeTuples (P : Finset ℕ) (h : ℕ) : Finset (Fin h → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin h => P)).filter StrictMono

theorem orderedPrimeTuples_mem {P : Finset ℕ} {h : ℕ} {v : Fin h → ℕ} :
    v ∈ orderedPrimeTuples P h ↔ (∀ i, v i ∈ P) ∧ StrictMono v := by
  classical
  simp only [orderedPrimeTuples, mem_filter, Fintype.mem_piFinset]

theorem sum_powersetCard_eq_ordered_tuples (P : Finset ℕ) (h : ℕ)
    (f : Finset ℕ → ℝ) :
    (∑ D ∈ P.powersetCard h, f D) =
      ∑ v ∈ orderedPrimeTuples P h, f (univ.image v) := by
  classical
  symm
  apply sum_bij (fun v _ => univ.image v)
  · intro v hv
    obtain ⟨hvP,hvmono⟩ := orderedPrimeTuples_mem.mp hv
    apply mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact hvP i
    · rw [card_image_of_injective _ hvmono.injective, card_univ, Fintype.card_fin]
  · intro v hv w hw he
    have hvmono := (orderedPrimeTuples_mem.mp hv).2
    have hwmono := (orderedPrimeTuples_mem.mp hw).2
    have hcard : (univ.image v).card = h := by
      rw [card_image_of_injective _ hvmono.injective, card_univ, Fintype.card_fin]
    have hvord := orderEmbOfFin_unique hcard (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) hvmono
    have hword := orderEmbOfFin_unique hcard
      (fun i => by rw [he]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩) hwmono
    exact hvord.trans hword.symm
  · intro D hD
    obtain ⟨hDP,hcard⟩ := mem_powersetCard.mp hD
    refine ⟨D.orderEmbOfFin hcard, ?_, ?_⟩
    · exact orderedPrimeTuples_mem.mpr
        ⟨fun i => hDP (D.orderEmbOfFin_mem hcard i), (D.orderEmbOfFin hcard).strictMono⟩
    · exact D.image_orderEmbOfFin_univ hcard
  · intros; rfl

theorem ordered_tuple_prod {h : ℕ} {v : Fin h → ℕ} (hv : StrictMono v)
    (f : ℕ → ℝ) : (∏ p ∈ univ.image v, f p) = ∏ i, f (v i) :=
  prod_image hv.injective.injOn

end SlimDickman

end OAI
end

-- GeneratingDegreeExpansion
section
namespace OAI

namespace SlimDickman
open Finset

noncomputable def primeGeneratingDegree (P : Finset ℕ) (z : ℕ → ℝ) (N h : ℕ) : ℝ := by
  classical
  exact ∑ D ∈ P.powersetCard h,
    if (∏ p ∈ D, p) ≤ N then (∏ p ∈ D, (z p-1))/(∏ p ∈ D, p : ℕ) else 0

theorem primeGeneratingModel_sum_degree (P : Finset ℕ) (z : ℕ → ℝ) (N J : ℕ)
    (hcard : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J) :
    primeGeneratingModel P z N = ∑ h ∈ range (J+1), primeGeneratingDegree P z N h := by
  classical
  have hf := sum_fiberwise_of_maps_to (g := Finset.card) (s := boundedPrimeSubsets P N)
    (t := range (J+1)) (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (hcard D hD)))
    (fun D => (∏ p ∈ D, (z p-1))/(∏ p ∈ D, p : ℕ))
  rw [primeGeneratingModel, ← hf]
  apply sum_congr rfl
  intro h hh
  have he : (boundedPrimeSubsets P N).filter (fun D => D.card = h) =
      (P.powersetCard h).filter (fun D => (∏ p ∈ D, p) ≤ N) := by
    ext D
    simp only [boundedPrimeSubsets, mem_filter, mem_powersetCard, mem_powerset]
    tauto
  rw [he, sum_filter]
  rfl

open Classical in
theorem primeGeneratingDegree_ordered (P : Finset ℕ) (z : ℕ → ℝ) (N h : ℕ) :
    primeGeneratingDegree P z N h = ∑ v ∈ orderedPrimeTuples P h,
      if (∏ i, v i) ≤ N then (∏ i, (z (v i)-1))/(∏ i, v i : ℕ) else 0 := by
  classical
  rw [primeGeneratingDegree, sum_powersetCard_eq_ordered_tuples]
  apply sum_congr rfl
  intro v hv
  have hm := (orderedPrimeTuples_mem.mp hv).2
  have hp : (∏ p ∈ univ.image v, p : ℕ) = ∏ i, v i := prod_image hm.injective.injOn
  rw [hp, ordered_tuple_prod hm]

@[simp] theorem primeGeneratingDegree_zero (P : Finset ℕ) (z : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    primeGeneratingDegree P z N 0 = 1 := by
  classical
  simp [primeGeneratingDegree, hN.ne']

end SlimDickman

end OAI
end
