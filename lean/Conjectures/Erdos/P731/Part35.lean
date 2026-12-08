import Mathlib
import Conjectures.Erdos.P731.Part08
import Conjectures.Erdos.P731.Part19
import Conjectures.Erdos.P731.Part33
import Conjectures.Erdos.P731.Part34

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteLedgerX ===
section
/-!
# Assembled concrete moving-strip parameter ledger

This module combines the individual Step-1 estimates into the exact eventually
packages consumed by the lower and upper strip-data constructors.
-/

namespace Erdos731

open Filter Topology

/-- Complete lower-edge arithmetic ledger, including a fixed negative
separation exponent `-16/25 = -13/20 + 1/100`. -/
theorem lowerStrip_parameter_ledger (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      (∀ p ∈ lowerStripPrimes X z, p.Prime) ∧
      (∀ p ∈ lowerStripPrimes X z,
        4 * X ≤ p ^ (lowerStripD X z + 1)) ∧
      (∀ p ∈ lowerStripPrimes X z,
        ((p ^ lowerStripD X z : ℕ) : ℝ) / X ≤ 1 / 8) ∧
      (∀ p ∈ lowerStripPrimes X z,
        (p : ℝ) ≤ calF X * Real.exp (-z)) ∧
      2 * lowerStripK X z < lowerStripPm X z ∧
      (lowerStripK X z : ℝ) / lowerStripPm X z *
          (lowerStripPp X z / lowerStripPm X z) ^ (lowerStripD X z : ℕ) ≤
        (lowerStripPp X z) ^ (-16 / 25 : ℝ) := by
  filter_upwards [lowerStripPrimes_pow_bound z,
    lowerStripPrimes_period_ratio z, lowerStripU_eventually_pos z,
    lowerStrip_cutoff_lt_Pm z,
    lowerStrip_separation_exponent z (1 / 100) (by norm_num)]
      with X hpow hratio hu hcut hsep
  refine ⟨?_, hpow, hratio, ?_, hcut, ?_⟩
  · exact fun p hp => (lowerStripPrimes_ledger hp).1
  · exact fun p hp => lowerStripPrimes_le_edge hu hp
  · convert hsep using 1 ; norm_num

/-- Complete upper-edge arithmetic ledger, with the same fixed separation
exponent. -/
theorem upperStrip_parameter_ledger (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      (∀ p ∈ upperStripPrimes X z, p.Prime) ∧
      (∀ p ∈ upperStripPrimes X z,
        4 * X ≤ p ^ (upperStripD X z + 1)) ∧
      (∀ p ∈ upperStripPrimes X z,
        (p : ℝ) ≤ calF X * Real.exp z) ∧
      2 * upperStripK X z < upperStripPm X z ∧
      (upperStripK X z : ℝ) / upperStripPm X z *
          (upperStripPp X z / upperStripPm X z) ^ (upperStripD X z : ℕ) ≤
        (upperStripPp X z) ^ (-16 / 25 : ℝ) := by
  filter_upwards [upperStripPrimes_pow_bound z, upperStripU_eventually_pos z,
    upperStrip_cutoff_lt_Pm z,
    upperStrip_separation_exponent z (1 / 100) (by norm_num)]
      with X hpow hu hcut hsep
  refine ⟨?_, hpow, ?_, hcut, ?_⟩
  · exact fun p hp => (upperStripPrimes_ledger hp).1
  · exact fun p hp => upperStripPrimes_le_edge hu hp
  · convert hsep using 1 ; norm_num

end Erdos731
end

-- === Erdos731.StripConcretePacketL2 ===
section
/-!
# Concrete packet large-sieve bounds

This file feeds the concrete cross-prime incidence estimates into the block
multiplicity large sieve.  It is the direct bridge from the actual Fourier modes
to the `L²` packet bounds used in the variance assembly.
-/

namespace Erdos731

open Classical
open scoped BigOperators

/-
The concrete nonterminal incidence theorem, followed by the centered-arc
multiplicity large sieve.
-/
theorem concrete_nonterminal_packet_l2X_le
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (hI : I.Nonempty)
    (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (coeff : ι → ℂ) (lead : ι → ℤ × ℤ)
    (X : ℕ) (hX : 1 ≤ X) (r : ℕ) (hr : 1 ≤ r)
    (Pm Pp tail : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (htail : 0 ≤ tail)
    (hprime : ∀ i ∈ I, 2 ≤ prime i)
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hmode : ∀ i ∈ I, ∃ hm : mode i ≠ zeroFourierIndex d K,
      (firstNonzero (mode i) hm).1 + 1 = r ∧ r < d ∧
      ((lead i).1 : ℝ) = concreteDigitFn (mode i) r ∧
      ((lead i).2 : ℝ) = concreteDigitFn (mode i) (r + 1))
    (hlead : ∀ i ∈ I, 1 ≤ |((lead i).1 : ℝ)| ∧
      ((r : ℝ) + 1) * |((lead i).2 : ℝ)| ≤
        (1 / 2) * r * |((lead i).1 : ℝ)| * Pm ∧
      2 * (1 / (2 * (X : ℝ)) + tail) <
        (r : ℝ) * |((lead i).1 : ℝ)| * Pm / (2 * Pp ^ (r + 2)))
    (htailBudget : ∀ i ∈ I,
      2 * (K : ℝ) / (prime i : ℝ) ^ (r + 2) ≤ tail)
    (hpairPrime : ∀ i ∈ I, ∀ j ∈ I,
      lead i = lead j → prime i = prime j → i = j)
    (c w : ℝ) (hw : w < 1 / 2)
    (hwindow : ∀ i ∈ I,
      c ≤ boxFreq (prime i) d K (mode i) ∧
      boxFreq (prime i) d K (mode i) < c + w) :
    l2X X (fun n => ‖∑ i ∈ I,
      coeff i * LargeSieve.e ((n : ℝ) * boxFreq (prime i) d K (mode i))‖) ≤
      Real.sqrt (((I.image lead).card : ℝ) * (1 + 2 * Real.pi)) *
        Real.sqrt (∑ i ∈ I, ‖coeff i‖ ^ 2) := by
  have := @concrete_nonterminal_arc_card;
  convert packet_l2X_le_of_centered_arc X hX ( fun i : { i // i ∈ I } => boxFreq ( prime i ) d K ( mode i ) ) ( fun i : { i // i ∈ I } => coeff i ) ( ( I.image lead ).card ) _ c w hw _ _ using 1;
  any_goals exact Finset.card_pos.mpr ⟨ _, Finset.mem_image_of_mem _ hI.choose_spec ⟩;
  all_goals convert this I prime mode lead r hr Pm Pp ( 1 / ( 2 * X ) ) tail hPm hPmp ( by positivity ) htail hprime hrange hmode hlead htailBudget hpairPrime using 1;
  · constructor;
    · exact fun _ target => this I prime mode lead r hr Pm Pp ( 1 / ( 2 * X ) ) tail hPm hPmp ( by positivity ) htail hprime hrange hmode hlead htailBudget hpairPrime target;
    · intro h;
      refine' congr_arg _ ( funext fun n => _ );
      rw [ ← Finset.sum_coe_sort ];
  · constructor <;> intro h;
    · convert this I prime mode lead r hr Pm Pp ( 1 / ( 2 * X ) ) tail hPm hPmp ( by positivity ) htail hprime hrange hmode hlead htailBudget hpairPrime using 1;
    · refine' congr_arg _ ( congr_arg _ ( Finset.sum_bij ( fun i hi => ⟨ i, hi ⟩ ) _ _ _ _ ) ) <;> simp +decide;
  · constructor <;> intro htarget;
    · convert this I prime mode lead r hr Pm Pp ( 1 / ( 2 * X ) ) tail hPm hPmp ( by positivity ) htail hprime hrange hmode hlead htailBudget hpairPrime using 1;
    · exact fun i => hwindow _ i.2;
  · rw [ Finset.card_filter, Finset.card_filter ];
    refine' iff_of_eq ( congr_arg₂ _ ( Finset.sum_bij ( fun x _ => x.val ) _ _ _ _ ) rfl ) <;> simp +decide

/-
Terminal counterpart: a numerical multiplicity budget dominating the
single-digit incidence expression gives the concrete terminal packet `L²` bound.
-/
theorem concrete_terminal_packet_l2X_le
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (prime : ι → ℕ) (mode : ι → FourierIndex d K)
    (coeff : ι → ℂ) (a : ℤ) (ha : a ≠ 0)
    (X : ℕ) (hX : 1 ≤ X) (hd : 1 ≤ d)
    (Pm Pp : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp)
    (hterminal : ∀ i ∈ I, mode i ∈ paperTerminalModes d K)
    (hdigit : ∀ i ∈ I, concreteDigitFn (mode i) d = (a : ℝ))
    (hrange : ∀ i ∈ I, (prime i : ℝ) ∈ Set.Icc Pm Pp)
    (hprimeInj : ∀ i ∈ I, ∀ j ∈ I, prime i = prime j → i = j)
    (R : ℕ) (hR : 1 ≤ R)
    (hRbound : 2 * (1 / (2 * (X : ℝ))) * Pp ^ (d + 1) /
        ((d : ℝ) * |(a : ℝ)|) + 1 ≤ R)
    (c w : ℝ) (hw : w < 1 / 2)
    (hwindow : ∀ i ∈ I,
      c ≤ boxFreq (prime i) d K (mode i) ∧
      boxFreq (prime i) d K (mode i) < c + w) :
    l2X X (fun n => ‖∑ i ∈ I,
      coeff i * LargeSieve.e ((n : ℝ) * boxFreq (prime i) d K (mode i))‖) ≤
      Real.sqrt ((R : ℝ) * (1 + 2 * Real.pi)) *
        Real.sqrt (∑ i ∈ I, ‖coeff i‖ ^ 2) := by
  convert packet_l2X_le_of_centered_arc X hX _ _ R hR _ _ _ _ _ using 3;
  any_goals exact hw;
  any_goals rw [ Finset.sum_subtype ];
  any_goals intro i; exact I.mem_def;
  any_goals exact Fintype.ofFinite _;
  exact c;
  · exact fun i => hwindow _ i.2;
  · intro target
    have h_card : (Finset.filter (fun i => |boxFreq (prime i) d K (mode i) - target| ≤ 1 / (2 * X)) I).card ≤ R := by
      have := @concrete_terminal_arc_card;
      convert this I prime mode a ha hd Pm Pp ( 1 / ( 2 * X ) ) target hPm hPmp ( by positivity ) hterminal hdigit hrange hprimeInj |> le_trans <| hRbound using 1;
      norm_cast;
    convert h_card using 1;
    rw [ ← Finset.card_image_of_injective _ Subtype.coe_injective ] ; congr ; ext ; aesop

end Erdos731
end

-- === Erdos731.StripConcretePacketEnergy ===
section
/-!
# Concrete coefficient-energy factorization for Fourier packets

This file connects the product coefficients of the concrete truncated strip
polynomial to finite one-coordinate energies.  These identities are the
finite-product bookkeeping needed in the packet-energy step of the strip
variance argument.
-/

namespace Erdos731

open Classical
open scoped BigOperators

/-- Squared norm of the concrete coefficient in coordinate `i`. -/
noncomputable def coordinateCoeffEnergy (eta : ℝ) (i : ℕ) (a : ℤ) : ℝ :=
  ‖phiCoeff (StripMinorant.epsj eta (i + 1)) a‖ ^ 2

/-- Energy of all Fourier digits in the symmetric truncation box. -/
noncomputable def coordinateTruncatedEnergy (eta : ℝ) (i K : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), coordinateCoeffEnergy eta i a

/-- Energy of a subset of concrete Fourier modes. -/
noncomputable def concreteModeEnergy (eta : ℝ) (d K : ℕ)
    (S : Finset (FourierIndex d K)) : ℝ :=
  ∑ m ∈ S, ‖boxCoeff eta d K m‖ ^ 2

lemma coordinateCoeffEnergy_nonneg (eta : ℝ) (i : ℕ) (a : ℤ) :
    0 ≤ coordinateCoeffEnergy eta i a := by
      exact sq_nonneg _

lemma coordinateTruncatedEnergy_nonneg (eta : ℝ) (i K : ℕ) :
    0 ≤ coordinateTruncatedEnergy eta i K := by
      exact Finset.sum_nonneg fun _ _ => coordinateCoeffEnergy_nonneg _ _ _

lemma concreteModeEnergy_nonneg (eta : ℝ) (d K : ℕ)
    (S : Finset (FourierIndex d K)) :
    0 ≤ concreteModeEnergy eta d K S := by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-
Product coefficients have product squared energy, coordinate by coordinate.
-/
theorem boxCoeff_norm_sq_eq_prod (eta : ℝ) (d K : ℕ)
    (m : FourierIndex d K) :
    ‖boxCoeff eta d K m‖ ^ 2 =
      ∏ i : Fin d, coordinateCoeffEnergy eta i.1 (fourierDigit m i) := by
        unfold boxCoeff coordinateCoeffEnergy; norm_num [ Finset.prod_pow ] ;

/-
The full box energy factors exactly as a product of one-coordinate energies.
-/
theorem concreteModeEnergy_univ_eq_prod (eta : ℝ) (d K : ℕ) :
    concreteModeEnergy eta d K Finset.univ =
      ∏ i : Fin d, coordinateTruncatedEnergy eta i.1 K := by
        unfold concreteModeEnergy coordinateTruncatedEnergy;
        simp +decide only [boxCoeff_norm_sq_eq_prod];
        rw [ Finset.prod_sum ];
        refine' Finset.sum_bij ( fun x _ => fun i _ => fourierDigit x i ) _ _ _ _ <;> simp +decide [ fourierDigit ];
        · exact fun a i => by norm_cast; linarith [ Fin.is_lt ( a i ) ] ;
        · simp +decide [ funext_iff, Fin.ext_iff ];
        · intro b hb; use fun i => ⟨ Int.toNat ( b i ( Finset.mem_univ i ) + K ), by linarith [ hb i, Int.toNat_of_nonneg ( by linarith [ hb i ] : 0 ≤ b i ( Finset.mem_univ i ) + K ) ] ⟩ ; ext i; simp +decide [ Int.toNat_of_nonneg ( by linarith [ hb i ] : 0 ≤ b i ( Finset.mem_univ i ) + K ) ] ;

/-
Restricting the mode box can only decrease its coefficient energy.
-/
theorem concreteModeEnergy_mono (eta : ℝ) (d K : ℕ)
    {S T : Finset (FourierIndex d K)} (hST : S ⊆ T) :
    concreteModeEnergy eta d K S ≤ concreteModeEnergy eta d K T := by
  unfold concreteModeEnergy
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun m _ _ => sq_nonneg _)

/-
Every concrete packet is bounded by the factored full-box energy.
-/
theorem concreteModeEnergy_le_full_product (eta : ℝ) (d K : ℕ)
    (S : Finset (FourierIndex d K)) :
    concreteModeEnergy eta d K S ≤
      ∏ i : Fin d, coordinateTruncatedEnergy eta i.1 K := by
        refine' le_trans _ ( _ : concreteModeEnergy eta d K Finset.univ ≤ _ );
        · exact Finset.sum_le_sum_of_subset_of_nonneg ( Finset.subset_univ _ ) fun _ _ _ => sq_nonneg _;
        · convert concreteModeEnergy_univ_eq_prod eta d K |> le_of_eq

/-- Modes with a prescribed digit in one coordinate. -/
noncomputable def oneDigitFiber (d K : ℕ) (r : Fin d) (a : ℤ) :
    Finset (FourierIndex d K) :=
  Finset.univ.filter fun m => fourierDigit m r = a

/-
Exact energy factorization on a one-coordinate fiber.
-/
theorem concreteModeEnergy_oneDigitFiber
    (eta : ℝ) (d K : ℕ) (r : Fin d) (a : ℤ)
    (ha : |a| ≤ (K : ℤ)) :
    concreteModeEnergy eta d K (oneDigitFiber d K r a) =
      coordinateCoeffEnergy eta r.1 a *
        ∏ i ∈ Finset.univ.erase r, coordinateTruncatedEnergy eta i.1 K := by
          -- We need to show that the energy of the fiber with a fixed digit a at index r is the energy of that digit times the product of the energies of the other coordinates.
          have h_fiber_energy : ∀ (S : Finset (FourierIndex d K)), concreteModeEnergy eta d K S = ∑ m ∈ S, (∏ i : Fin d, coordinateCoeffEnergy eta i.1 (fourierDigit m i)) := by
            exact fun S => Finset.sum_congr rfl fun m hm => boxCoeff_norm_sq_eq_prod eta d K m;
          rw [ h_fiber_energy, oneDigitFiber ];
          -- By definition of `fourierDigit`, we can rewrite the sum as a product over the remaining coordinates.
          have h_sum_prod : ∑ m ∈ Finset.univ.filter (fun m : FourierIndex d K => fourierDigit m r = a), (∏ i : Fin d, coordinateCoeffEnergy eta i.1 (fourierDigit m i)) = ∏ i : Fin d, (∑ j ∈ if i = r then {a} else Finset.Icc (-K : ℤ) K, coordinateCoeffEnergy eta i.1 j) := by
            rw [ Finset.prod_sum ];
            refine' Finset.sum_bij ( fun m hm => fun i _ => fourierDigit m ⟨ i, by aesop ⟩ ) _ _ _ _ <;> simp +decide [ fourierDigit ];
            · intro m hm i; split_ifs <;> simp_all +decide [ sub_eq_iff_eq_add ] ;
              exact_mod_cast le_trans ( Fin.is_le _ ) ( by linarith );
            · intro a₁ ha₁ a₂ ha₂ h; ext i; replace h := congr_fun ( congr_fun h i ) ; aesop;
            · intro b hb; use fun i => ⟨ Int.toNat ( b i ( Finset.mem_univ i ) + K ), by
                grind ⟩ ; simp +decide ;
              grind;
          rw [ h_sum_prod, ← Finset.mul_prod_erase _ _ ( Finset.mem_univ r ) ];
          exact congrArg₂ _ ( by aesop ) ( Finset.prod_congr rfl fun i hi => by aesop )

/-
Summing one-coordinate fibers over a digit block preserves factorization.
-/
theorem concreteModeEnergy_oneDigitBlock
    (eta : ℝ) (d K : ℕ) (r : Fin d) (A : Finset ℤ)
    (hA : A ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
    concreteModeEnergy eta d K
      (Finset.univ.filter fun m => fourierDigit m r ∈ A) =
      (∑ a ∈ A, coordinateCoeffEnergy eta r.1 a) *
        ∏ i ∈ Finset.univ.erase r, coordinateTruncatedEnergy eta i.1 K := by
          unfold Erdos731.concreteModeEnergy;
          rw [ Finset.sum_mul _ _ _ ];
          rw [ show ( Finset.filter ( fun m => fourierDigit m r ∈ A ) Finset.univ : Finset ( FourierIndex d K ) ) = Finset.biUnion A ( fun a => Finset.filter ( fun m => fourierDigit m r = a ) Finset.univ ) from ?_, Finset.sum_biUnion ];
          · refine' Finset.sum_congr rfl fun x hx => _;
            convert concreteModeEnergy_oneDigitFiber eta d K r x ( Finset.mem_Icc.mp ( hA hx ) |> fun h => abs_le.mpr h ) using 1 <;> rfl;
          · exact fun x hx y hy hxy => Finset.disjoint_left.mpr fun m hm₁ hm₂ => hxy <| by aesop;
          · grind

/-- Modes with prescribed digits in two coordinates. -/
noncomputable def twoDigitFiber (d K : ℕ) (r s : Fin d) (a b : ℤ) :
    Finset (FourierIndex d K) :=
  Finset.univ.filter fun m => fourierDigit m r = a ∧ fourierDigit m s = b

/-
Exact energy factorization on a two-coordinate fiber.
-/
theorem concreteModeEnergy_twoDigitFiber
    (eta : ℝ) (d K : ℕ) (r s : Fin d) (hrs : r ≠ s) (a b : ℤ)
    (ha : |a| ≤ (K : ℤ)) (hb : |b| ≤ (K : ℤ)) :
    concreteModeEnergy eta d K (twoDigitFiber d K r s a b) =
      coordinateCoeffEnergy eta r.1 a * coordinateCoeffEnergy eta s.1 b *
        ∏ i ∈ (Finset.univ.erase r).erase s,
          coordinateTruncatedEnergy eta i.1 K := by
            -- By definition of `concreteModeEnergy`, we can write it as a product over the coordinates.
            have h_prod : concreteModeEnergy eta d K (twoDigitFiber d K r s a b) = ∑ m ∈ twoDigitFiber d K r s a b, ∏ i : Fin d, coordinateCoeffEnergy eta i.1 (fourierDigit m i) := by
              exact Finset.sum_congr rfl fun _ _ => boxCoeff_norm_sq_eq_prod _ _ _ _
            generalize_proofs at *; (
            -- By definition of `twoDigitFiber`, we can rewrite the sum as a product over the free coordinates.
            have h_sum_prod : ∑ m ∈ twoDigitFiber d K r s a b, ∏ i : Fin d, coordinateCoeffEnergy eta i.1 (fourierDigit m i) = ∏ i : Fin d, (∑ x ∈ if i = r then {a} else if i = s then {b} else Finset.Icc (-(K : ℤ)) (K : ℤ), coordinateCoeffEnergy eta i.1 x) := by
              rw [ Finset.prod_sum ];
              refine' Finset.sum_bij ( fun m hm => fun i _ => fourierDigit m i ) _ _ _ _ <;> simp +decide [ twoDigitFiber ] at *;
              · intro m hm₁ hm₂ i; split_ifs <;> simp_all +decide [ fourierDigit ] ;
                linarith [ Fin.is_lt ( m i ) ];
              · intro m₁ hm₁ hm₂ m₂ hm₃ hm₄ h; ext i; replace h := congr_fun h i; simp_all +decide [ funext_iff ] ;
                unfold fourierDigit at h; aesop;
              · intro b hb; use fun i => ⟨ Int.toNat ( b i ( Finset.mem_univ i ) + K ), by
                  grind ⟩ ; simp_all +decide [ fourierDigit ] ;
                grind +splitIndPred
            generalize_proofs at *; (
            convert h_sum_prod using 1;
            rw [ ← Finset.mul_prod_erase _ _ ( Finset.mem_univ r ), ← Finset.mul_prod_erase _ _ ( Finset.mem_erase_of_ne_of_mem ( Ne.symm hrs ) ( Finset.mem_univ s ) ) ] ; simp +decide [ coordinateTruncatedEnergy ] ; ring_nf;
            congr! 2;
            · rw [ if_neg ( Ne.symm hrs ), Finset.sum_singleton ];
            · grind))

/-
Summing two-coordinate fibers over digit blocks preserves factorization.
-/
theorem concreteModeEnergy_twoDigitBlocks
    (eta : ℝ) (d K : ℕ) (r s : Fin d) (hrs : r ≠ s)
    (A B : Finset ℤ)
    (hA : A ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ))
    (hB : B ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
    concreteModeEnergy eta d K
      (Finset.univ.filter fun m => fourierDigit m r ∈ A ∧ fourierDigit m s ∈ B) =
      (∑ a ∈ A, coordinateCoeffEnergy eta r.1 a) *
      (∑ b ∈ B, coordinateCoeffEnergy eta s.1 b) *
      ∏ i ∈ (Finset.univ.erase r).erase s,
        coordinateTruncatedEnergy eta i.1 K := by
          unfold concreteModeEnergy;
          rw [ Finset.sum_congr rfl fun m hm => boxCoeff_norm_sq_eq_prod eta d K m ];
          rw [ Finset.sum_mul, Finset.sum_mul ];
          rw [ show ( Finset.filter ( fun m => fourierDigit m r ∈ A ∧ fourierDigit m s ∈ B ) Finset.univ ) = Finset.biUnion ( A ×ˢ B ) ( fun x => Finset.filter ( fun m => fourierDigit m r = x.1 ∧ fourierDigit m s = x.2 ) Finset.univ ) from ?_, Finset.sum_biUnion ];
          · rw [ Finset.sum_product, Finset.sum_congr rfl ];
            intro x hx; rw [ Finset.mul_sum _ _ _ ] ; rw [ Finset.sum_mul ] ;
            refine' Finset.sum_congr rfl fun y hy => _;
            convert concreteModeEnergy_twoDigitFiber eta d K r s hrs x y _ _ using 1;
            · exact Finset.sum_congr rfl fun _ _ => by rw [ boxCoeff_norm_sq_eq_prod ] ;
            · exact abs_le.mpr ( Finset.mem_Icc.mp ( hA hx ) );
            · exact abs_le.mpr ( Finset.mem_Icc.mp ( hB hy ) );
          · exact fun x hx y hy hxy => Finset.disjoint_left.mpr fun m hm₁ hm₂ => hxy <| by aesop;
          · ext m; aesop;

/-- Signed dyadic digit block inside the concrete truncation range. -/
noncomputable def digitMagnitudeBlock (K M : ℕ) : Finset ℤ :=
  (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun a =>
    (M : ℤ) ≤ |a| ∧ |a| < (2 * M : ℕ)

lemma digitMagnitudeBlock_subset_box (K M : ℕ) :
    digitMagnitudeBlock K M ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      exact fun x hx => Finset.mem_filter.mp hx |>.1

/-- Concrete one-coordinate dyadic energy. -/
noncomputable def coordinateDyadicEnergy (eta : ℝ) (i K M : ℕ) : ℝ :=
  ∑ a ∈ digitMagnitudeBlock K M, coordinateCoeffEnergy eta i a

lemma coordinateDyadicEnergy_nonneg (eta : ℝ) (i K M : ℕ) :
    0 ≤ coordinateDyadicEnergy eta i K M := by
      exact Finset.sum_nonneg fun _ _ => coordinateCoeffEnergy_nonneg _ _ _

/-
Exact terminal/one-leading-coordinate dyadic packet energy.
-/
theorem concreteModeEnergy_oneDigitDyadic
    (eta : ℝ) (d K M : ℕ) (r : Fin d) :
    concreteModeEnergy eta d K
      (Finset.univ.filter fun m => fourierDigit m r ∈ digitMagnitudeBlock K M) =
      coordinateDyadicEnergy eta r.1 K M *
        ∏ i ∈ Finset.univ.erase r, coordinateTruncatedEnergy eta i.1 K := by
  unfold coordinateDyadicEnergy
  exact concreteModeEnergy_oneDigitBlock eta d K r (digitMagnitudeBlock K M)
    (digitMagnitudeBlock_subset_box K M)

/-
Exact two-leading-coordinate dyadic packet energy.
-/
theorem concreteModeEnergy_twoDigitDyadic
    (eta : ℝ) (d K M N : ℕ) (r s : Fin d) (hrs : r ≠ s) :
    concreteModeEnergy eta d K
      (Finset.univ.filter fun m =>
        fourierDigit m r ∈ digitMagnitudeBlock K M ∧
        fourierDigit m s ∈ digitMagnitudeBlock K N) =
      coordinateDyadicEnergy eta r.1 K M *
      coordinateDyadicEnergy eta s.1 K N *
      ∏ i ∈ (Finset.univ.erase r).erase s,
        coordinateTruncatedEnergy eta i.1 K := by
  unfold coordinateDyadicEnergy
  exact concreteModeEnergy_twoDigitBlocks eta d K r s hrs (digitMagnitudeBlock K M)
    (digitMagnitudeBlock K N) (digitMagnitudeBlock_subset_box K M) (digitMagnitudeBlock_subset_box K N)

end Erdos731
end
