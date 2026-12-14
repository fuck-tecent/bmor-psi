import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Chart/DVRCore.lean
-/

open Polynomial

namespace RationalFibre.Chart

universe u v

 

section Order

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

 
theorem exists_max_lt_one (hfin : ∀ g : Γ, 0 < g → g < 1 → {d : Γ | g ≤ d ∧ d < 1}.Finite)
    {g : Γ} (hg0 : 0 < g) (hg1 : g < 1) :
    ∃ g₀ : Γ, 0 < g₀ ∧ g₀ < 1 ∧ ∀ d : Γ, d < 1 → d ≤ g₀ := by
  obtain ⟨a, ⟨hga, ha1⟩, hmax⟩ :=
    Set.exists_max_image {d : Γ | g ≤ d ∧ d < 1} id (hfin g hg0 hg1) ⟨g, le_rfl, hg1⟩
  refine ⟨a, lt_of_lt_of_le hg0 hga, ha1, fun d hd => ?_⟩
  by_cases hgd : g ≤ d
  · exact hmax d ⟨hgd, hd⟩
  · exact le_trans (le_of_lt (not_le.mp hgd)) hga

 
theorem eq_pow_of_lt_one (hfin : ∀ g : Γ, 0 < g → g < 1 → {d : Γ | g ≤ d ∧ d < 1}.Finite)
    {g₀ : Γ} (h0 : 0 < g₀) (h1 : g₀ < 1) (hmax : ∀ d : Γ, d < 1 → d ≤ g₀)
    {d : Γ} (hd0 : 0 < d) (hd1 : d < 1) : ∃ n : ℕ, d = g₀ ^ n := by
  classical
  
  have hex : ∃ n : ℕ, g₀ ^ n < d := by
    by_contra hcon
    have hall : ∀ n : ℕ, d ≤ g₀ ^ n := fun n => not_lt.mp fun h => hcon ⟨n, h⟩
    have hinf : {e : Γ | d ≤ e ∧ e < 1}.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => g₀ ^ (n + 1)) ?_ ?_
      · intro m n hmn
        have := (pow_right_strictAnti₀ h0 h1).injective hmn
        simpa using this
      · intro n
        exact ⟨hall (n + 1), pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero n)⟩
    exact hinf (hfin d hd0 hd1)
  have hn : g₀ ^ Nat.find hex < d := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, d ≤ g₀ ^ m := fun m hm => not_lt.mp (Nat.find_min hex hm)
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := by
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
    · rw [h, pow_zero] at hn
      exact absurd (lt_trans hn hd1) (lt_irrefl _)
    · exact ⟨_, h⟩
  refine ⟨p, le_antisymm (hmin p (by omega)) ?_⟩
  
  by_contra hlt
  have hlt' : d < g₀ ^ p := not_le.mp hlt
  have hp0 : g₀ ^ p ≠ 0 := pow_ne_zero _ h0.ne'
  have hde : d * (g₀ ^ p)⁻¹ * g₀ ^ p = d := inv_mul_cancel_right₀ hp0 d
  have he1 : d * (g₀ ^ p)⁻¹ < 1 := by
    by_contra h
    have h' : 1 * g₀ ^ p ≤ d * (g₀ ^ p)⁻¹ * g₀ ^ p := mul_le_mul_left (not_lt.mp h) _
    rw [one_mul, hde] at h'
    exact absurd hlt' (not_lt.mpr h')
  have h' : d * (g₀ ^ p)⁻¹ * g₀ ^ p ≤ g₀ * g₀ ^ p := mul_le_mul_left (hmax _ he1) _
  rw [hde, ← pow_succ'] at h'
  rw [hp] at hn
  exact absurd hn (not_lt.mpr h')

 
theorem exists_generator (hfin : ∀ g : Γ, 0 < g → g < 1 → {d : Γ | g ≤ d ∧ d < 1}.Finite)
    (hne : ∃ g : Γ, 0 < g ∧ g < 1) :
    ∃ g₀ : Γ, 0 < g₀ ∧ g₀ < 1 ∧ ∀ d : Γ, d ≠ 0 → ∃ n : ℤ, d = g₀ ^ n := by
  obtain ⟨g, hg0, hg1⟩ := hne
  obtain ⟨g₀, h0, h1, hmax⟩ := exists_max_lt_one hfin hg0 hg1
  have key : ∀ d : Γ, d ≠ 0 → d ≤ 1 → ∃ n : ℕ, d = g₀ ^ n := by
    intro d hd hd1
    rcases lt_or_eq_of_le hd1 with h | h
    · exact eq_pow_of_lt_one hfin h0 h1 hmax (lt_of_le_of_ne zero_le (Ne.symm hd)) h
    · exact ⟨0, by rw [h, pow_zero]⟩
  refine ⟨g₀, h0, h1, fun d hd => ?_⟩
  rcases le_or_gt d 1 with h | h
  · obtain ⟨n, hn⟩ := key d hd h
    exact ⟨n, by rw [hn, zpow_natCast]⟩
  · have hinv : d⁻¹ ≤ 1 := by
      by_contra hc
      have h' : d * 1 ≤ d * d⁻¹ := mul_le_mul_right (not_le.mp hc).le d
      rw [mul_one, mul_inv_cancel₀ hd] at h'
      exact absurd h (not_lt.mpr h')
    obtain ⟨n, hn⟩ := key d⁻¹ (inv_ne_zero hd) hinv
    refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← hn, inv_inv]

 
theorem eq_of_zpow_mul_eq {c A B : Γ} (hc0 : 0 < c) (hc1 : c < 1) (hA : c ≤ A) (hA1 : A < 1)
    (hB : c ≤ B) (hB1 : B < 1) {m n : ℤ} (h : c ^ m * A = c ^ n * B) : A = B := by
  have aux : ∀ {A B : Γ} {m n : ℤ}, c ≤ A → B < 1 → m < n → c ^ m * A = c ^ n * B → False := by
    intro A B m n hA hB1 hmn h
    have hcm : c ^ m ≠ 0 := zpow_ne_zero m hc0.ne'
    have hk : c ^ n = c ^ m * c ^ (n - m) := by
      rw [← zpow_add₀ hc0.ne']
      congr 1
      ring
    rw [hk, mul_assoc] at h
    have hA' : A = c ^ (n - m) * B := mul_left_cancel₀ hcm h
    have h1 : c ^ (n - m) ≤ c := by
      have := zpow_le_zpow_right_of_le_one₀ hc0 hc1.le (show (1 : ℤ) ≤ n - m by omega)
      rwa [zpow_one] at this
    have h2 : c ^ (n - m) * B ≤ c * B := mul_le_mul_left h1 B
    rw [← hA'] at h2
    have h3 : c * B < c := mul_lt_of_lt_one_right hc0 hB1
    exact absurd (lt_of_le_of_lt h2 h3) (not_lt.mpr hA)
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact (aux hA hB1 hmn h).elim
  · subst hmn
    exact mul_left_cancel₀ (zpow_ne_zero m hc0.ne') h
  · exact (aux hB hA1 hmn h.symm).elim

end Order

 


 
theorem sum_eq_zero_of_distinct {R Γ₀ : Type*} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → v (f i) = v (f j) → i = j)
    (hsum : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨i₀, hi₀, hf₀⟩ := hcon
  obtain ⟨i₁, hi₁, hmax⟩ := s.exists_max_image (fun i => v (f i)) ⟨i₀, hi₀⟩
  have hv0 : v (f i₀) ≠ 0 := (Valuation.ne_zero_iff v).mpr hf₀
  have hv1 : v (f i₁) ≠ 0 := by
    intro h
    have h' := hmax i₀ hi₀
    rw [h] at h'
    exact hv0 (le_antisymm h' zero_le)
  have hf₁ : f i₁ ≠ 0 := fun h => hv1 (by rw [h, map_zero])
  have hlt : v (∑ j ∈ s.erase i₁, f j) < v (f i₁) := by
    apply Valuation.map_sum_lt v hv1
    intro j hj
    have hji : j ≠ i₁ := Finset.ne_of_mem_erase hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    rcases lt_or_eq_of_le (hmax j hjs) with h | h
    · exact h
    · exact absurd (hd i₁ hi₁ j hjs hf₁ h.symm).symm hji
  have hadd : v (f i₁ + ∑ j ∈ s.erase i₁, f j) = v (f i₁) := Valuation.map_add_eq_of_lt_left v hlt
  rw [Finset.add_sum_erase s f hi₁, hsum, map_zero] at hadd
  exact hv1 hadd.symm

 

section Values

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (V : ValuationSubring L)

 
theorem val_eq_one_of_mem_of_inv_mem {x : L} (hx0 : x ≠ 0) (hx : x ∈ V) (hxi : x⁻¹ ∈ V) :
    V.valuation x = 1 := by
  have h1 := (V.valuation_le_one_iff x).2 hx
  rcases lt_or_eq_of_le h1 with h | h
  · exfalso
    have h' : x ∈ V.nonunits := (V.mem_nonunits_iff).2 h
    rcases (V.mem_nonunits_iff_or).1 h' with h0 | h0
    · exact hx0 h0
    · exact h0 hxi
  · exact h

 
theorem algebraMap_mem_of_transc {z : L} (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1)
    (c : K) : algebraMap K L c ∈ V := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact V.zero_mem
  · have := hz (C c) (C_ne_zero.mpr hc)
    rw [aeval_C] at this
    exact (V.valuation_le_one_iff _).1 this.le

 
theorem val_aeval_eq_one_of_adjoin {z : L} (hzt : Transcendental K z)
    (hV : ∀ w ∈ IntermediateField.adjoin K {z}, w ∈ V) (h : K[X]) (hh : h ≠ 0) :
    V.valuation (aeval z h) = 1 := by
  have hmem : aeval z h ∈ IntermediateField.adjoin K {z} := by
    apply IntermediateField.algebra_adjoin_le_adjoin K {z}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨h, rfl⟩
  have h0 : aeval z h ≠ 0 := fun h0 => hzt ⟨h, hh, h0⟩
  exact val_eq_one_of_mem_of_inv_mem V h0 (hV _ hmem) (hV _ (inv_mem hmem))


 
theorem val_aeval_eq_pow (A : Subalgebra K L)
    (hA : ∀ a : A, (a : L) ≠ 0 → V.valuation (a : L) = 1)
    {t : L} (ht : V.valuation t < 1) {p : A[X]} (hp : p ≠ 0) :
    ∃ n : ℕ, V.valuation (aeval t p) = V.valuation t ^ n := by
  have hAV : ∀ a : A, (a : L) ∈ V := fun a => by
    by_cases ha : (a : L) = 0
    · rw [ha]; exact V.zero_mem
    · exact (V.valuation_le_one_iff _).mp (hA a ha).le
  have htV : t ∈ V := (V.valuation_le_one_iff t).mp ht.le
  have hmemV : ∀ q : A[X], aeval t q ∈ V := by
    intro q
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hAV _) (pow_mem htV i)
  obtain ⟨n, q, hpq, hndvd⟩ : ∃ n : ℕ, ∃ q : A[X], p = (X - C 0) ^ n * q ∧ ¬ (X - C 0) ∣ q :=
    ⟨_, exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0⟩
  simp only [map_zero, sub_zero] at hndvd
  rw [X_dvd_iff] at hndvd
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q)
  have hq : aeval t q = ((q.coeff 0 : A) : L) + t * aeval t r := by
    have hqe : q = C (q.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [hqe]
    rw [map_add, map_mul, aeval_C, aeval_X]
    rfl
  have hc0 : ((q.coeff 0 : A) : L) ≠ 0 := fun h => hndvd (by exact_mod_cast h)
  have hc1 : V.valuation ((q.coeff 0 : A) : L) = 1 := hA _ hc0
  have hvq : V.valuation (aeval t q) = 1 := by
    rw [hq, Valuation.map_add_eq_of_lt_left, hc1]
    rw [hc1, map_mul]
    calc V.valuation t * V.valuation (aeval t r) ≤ V.valuation t * 1 :=
          mul_le_mul_right ((V.valuation_le_one_iff _).mpr (hmemV r)) _
      _ < 1 := by rw [mul_one]; exact ht
  refine ⟨n, ?_⟩
  rw [hpq]
  simp [map_mul, map_pow, hvq]

 
theorem transcendental_of_val (A : Subalgebra K L)
    (hA : ∀ a : A, (a : L) ≠ 0 → V.valuation (a : L) = 1)
    {t : L} (ht0 : t ≠ 0) (ht : V.valuation t < 1) : Transcendental A t := by
  rintro ⟨p, hp, h0⟩
  obtain ⟨n, hn⟩ := val_aeval_eq_pow V A hA ht hp
  rw [h0, map_zero] at hn
  exact pow_ne_zero n ((Valuation.ne_zero_iff _).mpr ht0) hn.symm

 
def pairFam (z t : L) : Option Unit → L := fun o => o.elim t (fun _ => z)

 
theorem adjoin_val_eq_one {z : L} (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) :
    ∀ a : Algebra.adjoin K (Set.range fun _ : Unit => z), (a : L) ≠ 0 → V.valuation (a : L) = 1 := by
  intro a ha
  have h : (a : L) ∈ Algebra.adjoin K ({z} : Set L) := by simpa only [Set.range_const] using a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p, hp⟩ := h
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply ha
    rw [← hp, map_zero]
  rw [← hp]
  exact hz p hp0

 
theorem algebraicIndependent_pairFam {z t : L}
    (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) (ht0 : t ≠ 0) (ht : V.valuation t < 1) :
    AlgebraicIndependent K (pairFam z t) := by
  have hzt : Transcendental K z := by
    rintro ⟨h, hh, h0⟩
    have := hz h hh
    rw [h0, map_zero] at this
    exact zero_ne_one this
  exact AlgebraicIndependent.option_iff.mpr
    ⟨algebraicIndependent_unique_type_iff.mpr hzt,
      transcendental_of_val V _ (adjoin_val_eq_one V hz) ht0 ht⟩

 
theorem val_adjoin_pairFam {z t : L}
    (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) (ht0 : t ≠ 0) (ht : V.valuation t < 1) :
    ∀ w ∈ IntermediateField.adjoin K (Set.range (pairFam z t)), w ≠ 0 →
      ∃ n : ℤ, V.valuation w = V.valuation t ^ n := by
  set A := Algebra.adjoin K (Set.range fun _ : Unit => z)
  have hA := adjoin_val_eq_one V hz
  set R : Subalgebra K L := ((aeval t : A[X] →ₐ[A] L).range).restrictScalars K
  have hzA : z ∈ A := Algebra.subset_adjoin ⟨(), rfl⟩
  have hle : Algebra.adjoin K (Set.range (pairFam z t)) ≤ R := by
    apply Algebra.adjoin_le
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    cases o with
    | none => exact ⟨X, aeval_X t⟩
    | some _ => exact ⟨C ⟨z, hzA⟩, by change aeval t (C _) = z; rw [aeval_C]; rfl⟩
  have hpoly : ∀ r ∈ Algebra.adjoin K (Set.range (pairFam z t)), r ≠ 0 →
      ∃ n : ℕ, V.valuation r = V.valuation t ^ n := by
    intro r hr hr0
    have hrR := hle hr
    rw [Subalgebra.mem_restrictScalars] at hrR
    obtain ⟨p, hp⟩ := hrR
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hr0
      rw [← hp, map_zero]
    rw [← hp]
    exact val_aeval_eq_pow V A hA ht hp0
  intro w hw hw0
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hw
  have hr0 : r ≠ 0 := fun h => hw0 (by rw [h, zero_div])
  have hs0 : s ≠ 0 := fun h => hw0 (by rw [h, div_zero])
  obtain ⟨a, ha⟩ := hpoly r hr hr0
  obtain ⟨b, hb⟩ := hpoly s hs hs0
  refine ⟨(a : ℤ) - b, ?_⟩
  have hvt : V.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  rw [map_div₀, ha, hb, zpow_sub₀ hvt, zpow_natCast, zpow_natCast]

 
theorem finiteDimensional_of_trdeg (htr : Algebra.trdeg K L ≤ 2)
    (hfg : (⊤ : IntermediateField K L).FG) {x : Option Unit → L} (hx : AlgebraicIndependent K x) :
    FiniteDimensional (IntermediateField.adjoin K (Set.range x)) L := by
  have hb : IsTranscendenceBasis K x := by
    refine hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    simpa using htr
  have := hb.isAlgebraic_field
  obtain ⟨S, hS⟩ := hfg
  set F₀ := IntermediateField.adjoin K (Set.range x)
  have hint : ∀ y ∈ (S : Set L), IsIntegral F₀ y :=
    fun y _ => (Algebra.IsAlgebraic.isAlgebraic (R := F₀) y).isIntegral
  have : FiniteDimensional F₀ (IntermediateField.adjoin F₀ (S : Set L)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin F₀ (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ IntermediateField.adjoin K (S : Set L) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin K (S : Set L) ≤
        (IntermediateField.adjoin F₀ (S : Set L)).restrictScalars K :=
      IntermediateField.adjoin_le_iff.mpr (fun y hy => IntermediateField.subset_adjoin F₀ _ hy)
    exact hle hw
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional


 
theorem finite_Ico_val (htr : Algebra.trdeg K L ≤ 2) (hfg : (⊤ : IntermediateField K L).FG) {z : L}
    (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) (g : V.ValueGroup) (hg0 : 0 < g)
    (hg1 : g < 1) : {d : V.ValueGroup | g ≤ d ∧ d < 1}.Finite := by
  obtain ⟨t, rfl⟩ := V.valuation_surjective g
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg0
    exact lt_irrefl _ hg0
  have hind := algebraicIndependent_pairFam V hz ht0 hg1
  have := finiteDimensional_of_trdeg htr hfg hind
  set F₀ := IntermediateField.adjoin K (Set.range (pairFam z t))
  have hval := val_adjoin_pairFam V hz ht0 hg1
  by_contra hinf
  obtain ⟨s, hsS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F₀ L + 1)
  choose u hu using fun d : s => V.valuation_surjective (d : V.ValueGroup)
  have hmem : ∀ d : s, V.valuation t ≤ (d : V.ValueGroup) ∧ (d : V.ValueGroup) < 1 :=
    fun d => hsS d.2
  have hu0 : ∀ d : s, u d ≠ 0 := by
    intro d h
    have h1 := hu d
    rw [h, map_zero] at h1
    have h2 := (hmem d).1
    rw [← h1] at h2
    exact hg0.ne' (le_antisymm h2 zero_le)
  have hli : LinearIndependent F₀ u := by
    rw [linearIndependent_iff']
    intro s' g hsum i hi
    have hsum' : ∑ j ∈ s', (g j : L) * u j = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [IntermediateField.smul_def, smul_eq_mul]
    have hdist : ∀ i ∈ s', ∀ j ∈ s', (g i : L) * u i ≠ 0 →
        V.valuation ((g i : L) * u i) = V.valuation ((g j : L) * u j) → i = j := by
      intro i _ j _ hne heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hne
      have hne' : (g j : L) * u j ≠ 0 := by
        intro h0
        rw [h0, map_zero] at heq
        exact hne ((Valuation.zero_iff _).mp heq)
      have hgj : (g j : L) ≠ 0 := left_ne_zero_of_mul hne'
      obtain ⟨a, ha⟩ := hval _ (g i).2 hgi
      obtain ⟨b, hb⟩ := hval _ (g j).2 hgj
      rw [map_mul, map_mul, ha, hb, hu i, hu j] at heq
      exact Subtype.ext (eq_of_zpow_mul_eq hg0 hg1 (hmem i).1 (hmem i).2 (hmem j).1 (hmem j).2 heq)
    have h0 := sum_eq_zero_of_distinct V.valuation s' (fun j => (g j : L) * u j) hdist hsum' i hi
    rcases mul_eq_zero.mp h0 with h | h
    · exact_mod_cast h
    · exact absurd h (hu0 i)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at hle
  omega

 
theorem exists_val_pos_lt_one (hV : V ≠ ⊤) : ∃ g : V.ValueGroup, 0 < g ∧ g < 1 := by
  obtain ⟨a, ha⟩ : ∃ a : L, a ∉ V := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hV (eq_top_iff.mpr fun a _ => h a)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.zero_mem
  refine ⟨V.valuation a⁻¹, ?_, ?_⟩
  · exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr (inv_ne_zero ha0)))
  · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
    exact Or.inr ha


 
theorem exists_generator_valueGroup (htr : Algebra.trdeg K L ≤ 2) (hfg : (⊤ : IntermediateField K L).FG)
    (hV : V ≠ ⊤) {z : L} (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) :
    ∃ g₀ : V.ValueGroup, 0 < g₀ ∧ g₀ < 1 ∧ ∀ d : V.ValueGroup, d ≠ 0 → ∃ n : ℤ, d = g₀ ^ n :=
  exists_generator (fun g hg0 hg1 => finite_Ico_val V htr hfg hz g hg0 hg1) (exists_val_pos_lt_one V hV)

end Values

 

section Uniformizer

variable {L : Type v} [Field L] (V : ValuationSubring L)


 
structure IsUniformizer (π : L) : Prop where
  ne_zero : π ≠ 0
  lt_one : V.valuation π < 1
  zpow : ∀ a : L, a ≠ 0 → ∃ n : ℤ, V.valuation a = V.valuation π ^ n

namespace IsUniformizer

variable {V} {π : L} (hπ : IsUniformizer V π)
include hπ

theorem mem : π ∈ V := (V.valuation_le_one_iff π).mp hπ.lt_one.le

theorem val_pos : 0 < V.valuation π :=
  lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hπ.ne_zero))

theorem strictAnti : StrictAnti fun n : ℤ => V.valuation π ^ n :=
  zpow_right_strictAnti₀ hπ.val_pos hπ.lt_one

open Classical in
 
noncomputable def ord (a : L) : ℤ :=
  if h : a = 0 then 0 else Classical.choose (hπ.zpow a h)

theorem val_eq {a : L} (ha : a ≠ 0) : V.valuation a = V.valuation π ^ hπ.ord a := by
  unfold ord
  rw [dite_eq_right_of_eq_false (eq_false ha)]
  exact Classical.choose_spec (hπ.zpow a ha)

theorem ord_eq_of_val {a : L} (ha : a ≠ 0) {n : ℤ} (h : V.valuation a = V.valuation π ^ n) :
    hπ.ord a = n :=
  hπ.strictAnti.injective ((hπ.val_eq ha).symm.trans h)

theorem ord_mul {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : hπ.ord (a * b) = hπ.ord a + hπ.ord b := by
  apply hπ.ord_eq_of_val (mul_ne_zero ha hb)
  rw [map_mul, hπ.val_eq ha, hπ.val_eq hb, zpow_add₀ hπ.val_pos.ne']

theorem ord_one : hπ.ord 1 = 0 := hπ.ord_eq_of_val one_ne_zero (by rw [map_one, zpow_zero])

theorem ord_self : hπ.ord π = 1 := hπ.ord_eq_of_val hπ.ne_zero (by rw [zpow_one])

theorem ord_inv {a : L} (ha : a ≠ 0) : hπ.ord a⁻¹ = -hπ.ord a := by
  apply hπ.ord_eq_of_val (inv_ne_zero ha)
  rw [map_inv₀, hπ.val_eq ha, zpow_neg]

theorem ord_zpow (n : ℤ) : hπ.ord (π ^ n) = n :=
  hπ.ord_eq_of_val (zpow_ne_zero n hπ.ne_zero) (by rw [map_zpow₀])

theorem val_le_iff {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    V.valuation a ≤ V.valuation b ↔ hπ.ord b ≤ hπ.ord a := by
  rw [hπ.val_eq ha, hπ.val_eq hb]
  exact StrictAnti.le_iff_ge hπ.strictAnti

theorem val_lt_iff {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    V.valuation a < V.valuation b ↔ hπ.ord b < hπ.ord a := by
  rw [hπ.val_eq ha, hπ.val_eq hb]
  exact StrictAnti.lt_iff_gt hπ.strictAnti

theorem val_eq_one_iff {a : L} (ha : a ≠ 0) : V.valuation a = 1 ↔ hπ.ord a = 0 := by
  constructor
  · intro h; exact hπ.ord_eq_of_val ha (by rw [h, zpow_zero])
  · intro h; rw [hπ.val_eq ha, h, zpow_zero]

 
theorem mem_iff {a : L} (ha : a ≠ 0) : a ∈ V ↔ 0 ≤ hπ.ord a := by
  rw [← V.valuation_le_one_iff, hπ.val_eq ha, ← zpow_zero (V.valuation π)]
  exact StrictAnti.le_iff_ge hπ.strictAnti

 
theorem val_lt_one_iff {a : L} (ha : a ≠ 0) : V.valuation a < 1 ↔ 0 < hπ.ord a := by
  rw [hπ.val_eq ha, ← zpow_zero (V.valuation π)]
  exact StrictAnti.lt_iff_gt hπ.strictAnti

 
theorem min_le_ord_add {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (hπ.ord a) (hπ.ord b) ≤ hπ.ord (a + b) := by
  have h := Valuation.map_add V.valuation a b
  rcases le_total (V.valuation a) (V.valuation b) with h' | h'
  · rw [max_eq_right h'] at h
    exact le_trans (min_le_right _ _) ((hπ.val_le_iff hab hb).mp h)
  · rw [max_eq_left h'] at h
    exact le_trans (min_le_left _ _) ((hπ.val_le_iff hab ha).mp h)

 
theorem exists_unit_mul {a : L} (ha : a ≠ 0) :
    ∃ e : L, e ∈ V ∧ e⁻¹ ∈ V ∧ V.valuation e = 1 ∧ a = π ^ hπ.ord a * e := by
  refine ⟨π ^ (-hπ.ord a) * a, ?_, ?_, ?_, ?_⟩
  · rw [← V.valuation_le_one_iff, map_mul, map_zpow₀, hπ.val_eq ha, ← zpow_add₀ hπ.val_pos.ne',
      neg_add_cancel, zpow_zero]
  · rw [← V.valuation_le_one_iff, map_inv₀, map_mul, map_zpow₀, hπ.val_eq ha,
      ← zpow_add₀ hπ.val_pos.ne', neg_add_cancel, zpow_zero, inv_one]
  · rw [map_mul, map_zpow₀, hπ.val_eq ha, ← zpow_add₀ hπ.val_pos.ne', neg_add_cancel, zpow_zero]
  · rw [← mul_assoc, ← zpow_add₀ hπ.ne_zero, add_neg_cancel, zpow_zero, one_mul]

 
theorem isDiscreteValuationRing : IsDiscreteValuationRing V := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨π, hπ.mem⟩, ?_, ?_⟩
  · rw [irreducible_iff]
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · rw [V.valuation_eq_one_iff] at h
      exact absurd h hπ.lt_one.ne
    · have hab' : π = (a : L) * b := congrArg Subtype.val hab
      have ha0 : (a : L) ≠ 0 := fun h => hπ.ne_zero (by rw [hab', h, zero_mul])
      have hb0 : (b : L) ≠ 0 := fun h => hπ.ne_zero (by rw [hab', h, mul_zero])
      have hsum : hπ.ord a + hπ.ord b = 1 := by
        rw [← hπ.ord_mul ha0 hb0, ← hab', hπ.ord_self]
      have hna := (hπ.mem_iff ha0).mp a.2
      have hnb := (hπ.mem_iff hb0).mp b.2
      rcases (show hπ.ord a = 0 ∨ hπ.ord b = 0 by omega) with h | h
      · left
        rw [V.valuation_eq_one_iff]
        exact (hπ.val_eq_one_iff ha0).mpr h
      · right
        rw [V.valuation_eq_one_iff]
        exact (hπ.val_eq_one_iff hb0).mpr h
  · intro x hx
    have hx0 : (x : L) ≠ 0 := fun h => hx (Subtype.ext h)
    have hn := (hπ.mem_iff hx0).mp x.2
    obtain ⟨e, heV, _, he1, hxe⟩ := hπ.exists_unit_mul hx0
    have hu : IsUnit (⟨e, heV⟩ : V) := (V.valuation_eq_one_iff _).mpr he1
    obtain ⟨w, hw⟩ := hu
    refine ⟨(hπ.ord x).toNat, w, Subtype.ext ?_⟩
    have hw' : ((w : V) : L) = e := congrArg Subtype.val hw
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hw']
    rw [← zpow_natCast, Int.toNat_of_nonneg hn]
    exact hxe.symm

open Classical in
 
noncomputable def addVal (a : L) : WithTop ℤ := if a = 0 then ⊤ else (hπ.ord a : WithTop ℤ)

theorem addVal_zero : hπ.addVal 0 = ⊤ := by simp [addVal]

theorem addVal_of_ne_zero {a : L} (ha : a ≠ 0) : hπ.addVal a = hπ.ord a := by simp [addVal, ha]

 
theorem addVal_nonneg_iff (a : L) : 0 ≤ hπ.addVal a ↔ a ∈ V := by
  by_cases ha : a = 0
  · subst ha; simp [addVal_zero hπ, V.zero_mem]
  · rw [hπ.addVal_of_ne_zero ha, hπ.mem_iff ha]
    exact_mod_cast Iff.rfl

theorem addVal_self : hπ.addVal π = 1 := by
  rw [hπ.addVal_of_ne_zero hπ.ne_zero, hπ.ord_self]; rfl

theorem addVal_mul (a b : L) : hπ.addVal (a * b) = hπ.addVal a + hπ.addVal b := by
  by_cases ha : a = 0
  · subst ha; simp [addVal_zero hπ]
  by_cases hb : b = 0
  · subst hb; simp [addVal_zero hπ]
  rw [hπ.addVal_of_ne_zero (mul_ne_zero ha hb), hπ.addVal_of_ne_zero ha, hπ.addVal_of_ne_zero hb,
    hπ.ord_mul ha hb]
  rfl

theorem min_le_addVal_add (a b : L) : min (hπ.addVal a) (hπ.addVal b) ≤ hπ.addVal (a + b) := by
  by_cases ha : a = 0
  · subst ha; simp [addVal_zero hπ]
  by_cases hb : b = 0
  · subst hb; simp [addVal_zero hπ]
  by_cases hab : a + b = 0
  · rw [hab, addVal_zero hπ]; exact le_top
  rw [hπ.addVal_of_ne_zero ha, hπ.addVal_of_ne_zero hb, hπ.addVal_of_ne_zero hab]
  exact_mod_cast hπ.min_le_ord_add ha hb hab

 
noncomputable def toAddValuation : AddValuation L (WithTop ℤ) :=
  AddValuation.of hπ.addVal (hπ.addVal_zero)
    (by rw [hπ.addVal_of_ne_zero one_ne_zero, hπ.ord_one]; rfl)
    hπ.min_le_addVal_add hπ.addVal_mul

theorem toAddValuation_apply (a : L) : hπ.toAddValuation a = hπ.addVal a := rfl

end IsUniformizer

end Uniformizer

 



 
theorem exists_isUniformizer {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (htr : Algebra.trdeg K L ≤ 2) (hfg : (⊤ : IntermediateField K L).FG) (V : ValuationSubring L)
    (hV : V ≠ ⊤) {z : L} (hz : ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1) :
    ∃ π : L, IsUniformizer V π := by
  obtain ⟨g₀, h0, h1, hgen⟩ := exists_generator_valueGroup V htr hfg hV hz
  obtain ⟨π, hπ⟩ := V.valuation_surjective g₀
  refine ⟨π, ⟨?_, hπ ▸ h1, fun a ha => ?_⟩⟩
  · rintro rfl
    rw [map_zero] at hπ
    exact h0.ne hπ
  · rw [hπ]
    exact hgen _ ((Valuation.ne_zero_iff _).mpr ha)

 

section Residue

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (V : ValuationSubring L)

 
noncomputable def residueMap (hk : ∀ c : K, algebraMap K L c ∈ V) :
    K →+* IsLocalRing.ResidueField V :=
  (IsLocalRing.residue V).comp ((algebraMap K L).codRestrict V hk)


 
theorem exists_transc_of_not_isAlgebraic (hk : ∀ c : K, algebraMap K L c ∈ V)
    (hnot : letI := (residueMap V hk).toAlgebra; ¬ Algebra.IsAlgebraic K (IsLocalRing.ResidueField V)) :
    ∃ z : L, ∀ h : K[X], h ≠ 0 → V.valuation (aeval z h) = 1 := by
  let := (residueMap V hk).toAlgebra
  rw [Algebra.isAlgebraic_def] at hnot
  simp only [not_forall] at hnot
  obtain ⟨r, hr⟩ := hnot
  obtain ⟨z', rfl⟩ := IsLocalRing.residue_surjective r
  refine ⟨(z' : L), fun h hh => ?_⟩
  set ι : K →+* V := (algebraMap K L).codRestrict V hk
  set w : V := h.eval₂ ι z'
  have hw : (w : L) = aeval (z' : L) h := by
    have := Polynomial.hom_eval₂ h ι V.subtype z'
    rw [aeval_def]
    exact this
  have hres : IsLocalRing.residue V w = aeval (IsLocalRing.residue V z') h := by
    rw [aeval_def]
    exact Polynomial.hom_eval₂ h ι (IsLocalRing.residue V) z'
  have hne : IsLocalRing.residue V w ≠ 0 := by
    rw [hres]
    exact fun h0 => hr ⟨h, hh, h0⟩
  have hunit : IsUnit w := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    exact hne
  rw [← hw]
  exact (V.valuation_eq_one_iff w).mp hunit

end Residue

end RationalFibre.Chart
