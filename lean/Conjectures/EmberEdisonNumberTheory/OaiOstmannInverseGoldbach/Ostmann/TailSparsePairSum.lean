import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogImbalanceVariance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/CollisionLogImbalance.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem supportRatio_variance_le_defect (p : ℕ) (S T : Finset ℕ)
    (μ ν : ℕ → ℝ) (hS : S.Nonempty) (hT : T.Nonempty)
    (hcard : S.card + T.card = p) :
    ((T.card : ℝ) / S.card) + ((T.card : ℝ) / S.card)⁻¹ - 2 ≤
      (p : ℝ) * collisionDefect p S T μ ν := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hcr : (S.card : ℝ) + T.card = p := by exact_mod_cast hcard
  have hp : (0 : ℝ) < p := by linarith
  have he : ((T.card : ℝ) / S.card) + ((T.card : ℝ) / S.card)⁻¹ - 2 =
      (p : ℝ) * (1 / (S.card : ℝ) + 1 / (T.card : ℝ) - 4 / (p : ℝ)) := by
    rw [inv_div]
    field_simp
    nlinarith
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hp.le
  unfold collisionDefect
  have h1 : 0 ≤ ∑ r ∈ S, (μ r - 1 / (S.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ r ∈ T, (ν r - 1 / (T.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

theorem collision_logarithmic_imbalance {C : ℝ} (hM : MertensEstimate C)
    (Q : ℕ) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE Q)
    (S T : ℕ → Finset ℕ) (μ ν : ℕ → ℕ → ℝ)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card = p)
    (D : ℝ) (hD : (∑ p ∈ P, Real.log (p : ℝ) *
      collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ D) :
    (∑ p ∈ P, |Real.log ((T p).card / ((S p).card : ℝ))| / p) ^ 2 ≤
      4 * D * primeReciprocalLogConstant C := by
  let κ := fun p => ((T p).card : ℝ) / (S p).card
  have hprime (p) (hp : p ∈ P) := Nat.prime_of_mem_primesLE (hP hp)
  have hκ (p) (hp : p ∈ P) : 0 < κ p := by
    exact div_pos (by exact_mod_cast (hT p hp).card_pos)
      (by exact_mod_cast (hS p hp).card_pos)
  let V := ∑ p ∈ P, (κ p + (κ p)⁻¹ - 2) * Real.log p / p
  let J := ∑ p ∈ P, 1 / ((p : ℝ) * Real.log p)
  have hV0 : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro p hp
    have hv : 0 ≤ κ p + (κ p)⁻¹ - 2 := by
      nlinarith [log_sq_le_four_variance (κ p) (hκ p hp), sq_nonneg (Real.log (κ p))]
    positivity
  have hV : V ≤ D := by
    apply le_trans _ hD
    apply Finset.sum_le_sum
    intro p hp
    have hpp : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hh := supportRatio_variance_le_defect p (S p) (T p) (μ p) (ν p)
      (hS p hp) (hT p hp) (hcard p hp)
    have hm := mul_le_mul_of_nonneg_right hh (div_nonneg hl hpp.le)
    dsimp [κ]
    convert hm using 1 <;> field_simp
  have hJ0 : 0 ≤ J := by
    apply Finset.sum_nonneg
    intro p _
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hJ : J ≤ primeReciprocalLogConstant C := by
    apply le_trans _ (primeReciprocalLogSum_uniform hM Q)
    exact Finset.sum_le_sum_of_subset_of_nonneg hP (fun p _ _ =>
      one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))
  have hh := logarithmic_imbalance_budget P κ (fun p hp => (hprime p hp).one_lt) hκ
  apply hh.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num)) hJ hJ0
    (mul_nonneg (by norm_num) (hV0.trans hV))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/SieveBudgetParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem rpow_three_quarters_sq {L : ℝ} (hL : 0 < L) :
    (L ^ (3 / 4 : ℝ)) ^ 2 = L * Real.sqrt L := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  norm_num only [Nat.cast_ofNat, mul_div_cancel_right₀]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hL, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem eventual_square_budget_le_three_quarters (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, W ^ 2 ≤ K * L →
      W ≤ L ^ (3 / 4 : ℝ) / 16 := by
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop
    (256 * max K 0)
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℝ)] with L hlarge hL W hW
  have hLp : 0 < L := by linarith
  rw [← Real.sqrt_eq_rpow] at hlarge
  have hs : K * L ≤ (L ^ (3 / 4 : ℝ) / 16) ^ 2 := by
    rw [div_pow, rpow_three_quarters_sq hLp]
    norm_num only [show (16 : ℝ) ^ 2 = 256 by norm_num]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlarge hLp.le, le_max_left K 0]
  exact le_of_sq_le_sq (hW.trans hs) (by positivity)

theorem finite_prime_reciprocal_mass_le (P : Finset ℕ) (L a : ℝ)
    (hP : ∀ p ∈ P, 0 < p ∧ a * L ≤ Real.log (p : ℝ)) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (P.card : ℝ) * Real.exp (-a * L) := by
  calc
    _ ≤ ∑ _p ∈ P, Real.exp (-a * L) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1
      have he : (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hp0]
      rw [he]
      apply Real.exp_le_exp.mpr
      linarith [(hP p hp).2]
    _ = _ := by simp

theorem eventual_small_subset_reciprocal (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ,
      (P.card : ℝ) ≤ c * L →
      (∀ p ∈ P, 0 < p ∧ a * L ≤ Real.log (p : ℝ)) →
      (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 / 16 := by
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 1 ha).const_mul_left c).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L hsmall hL P hcard hP
  have hLp : 0 < L := by linarith
  have hbound : c * L ≤ (1 / 16 : ℝ) * Real.exp (a * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hLp.le),
      abs_of_pos (Real.exp_pos _)] using hsmall
  calc
    _ ≤ (P.card : ℝ) * Real.exp (-a * L) := finite_prime_reciprocal_mass_le P L a hP
    _ ≤ (c * L) * Real.exp (-a * L) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ ≤ ((1 / 16 : ℝ) * Real.exp (a * L)) * Real.exp (-a * L) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = 1 / 16 := by
      rw [mul_assoc, ← Real.exp_add]
      simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/IntegerSparseSieve.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem integer_complementary_energy_budgets (ls : PublishedAdditiveLargeSieve)
    {n m M Q : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (S : ∀ i, Finset (ZMod (p i))) (hS : ∀ i, (S i).Nonempty)
    (hSp : ∀ i, (S i).card < p i)
    (κ : ℕ → ℝ) (hκ : ∀ q ∈ Finset.univ.image p, 0 < κ q)
    (hκS : ∀ i, κ (p i) = (p i : ℝ) / (S i).card - 1)
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hcover : ∀ q, q.Prime → q ≤ Q → ∃ i, p i = q)
    (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) (J J' : ℤ)
    (hArange : ∀ a ∈ A, J ≤ a ∧ a < J + M)
    (hBrange : ∀ b ∈ B, J' ≤ b ∧ b < J' + M)
    (ha : ∀ x ∈ A, ∀ i, (x : ZMod (p i)) ∈ S i)
    (hb : ∀ y ∈ B, ∀ i, (y : ZMod (p i)) ∈ Finset.univ \ S i)
    (e : Fin m ↪ Fin n) (K : ℕ)
    (hprod : ∀ T : Finset (Fin m), T.card ≤ K → (∏ i ∈ T, p (e i)) ≤ Q)
    (hsmall : ∀ T : Finset (Fin m), T.card ≤ K →
      (∑ q ∈ T.image (fun i => p (e i)), (q : ℝ)⁻¹) ≤ 1 / 16)
    (R : ℝ) (hR : 0 < R)
    (hP : (∑ q ∈ Finset.univ.image p, |Real.log (κ q)| / q) ≤ R / 16) :
    let α := (Q : ℝ) / 16 * Real.exp (-R)
    let D := (M : ℝ) + (Q : ℝ) ^ 2
    (α * countingVectorNorm (lowModeVector K (averagedCoordinates A
        (fun x => tensorPointCoordinates (fun i => p (e i)) (fun i => S (e i))
          (fun i => (x : ZMod (p (e i))))))) ^ 2 ≤ D / A.card) ∧
    (α * countingVectorNorm (lowModeVector K (averagedCoordinates B
        (fun x => tensorPointCoordinates (fun i => p (e i))
          (fun i => Finset.univ \ S (e i))
          (fun i => (x : ZMod (p (e i))))))) ^ 2 ≤ D / B.card) := by
  constructor
  · exact restricted_integer_energy_budget ls p hc S hS κ hκ hκS hQ hM hcover
      A hA J hArange ha e K hprod hsmall R hR hP
  · have hSc (i : Fin n) : (Finset.univ \ S i).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
      exact Nat.sub_pos_of_lt (hSp i)
    have hκSc (i : Fin n) : (κ (p i))⁻¹ = (p i : ℝ) / (Finset.univ \ S i).card - 1 := by
      rw [hκS]
      exact complementary_field_card_ratio (S i) (hS i) (hSp i)
    have hPinv : (∑ q ∈ Finset.univ.image p, |Real.log (κ q)⁻¹| / q) ≤ R / 16 := by
      simpa only [Real.log_inv, abs_neg] using hP
    exact restricted_integer_energy_budget ls p hc (fun i => Finset.univ \ S i)
      hSc (fun q => (κ q)⁻¹) (fun q hq => inv_pos.mpr (hκ q hq))
      hκSc hQ hM hcover B hB J' hBrange hb e K hprod hsmall R hR hPinv

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/TailSieveEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem tail_sieve_energy_budgets (ls : PublishedAdditiveLargeSieve)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (N lo X Q : ℕ)
    (hdis : ∀ q, q.Prime → Disjoint (tailResidues A N q) (negTailResidues B N q))
    (hlo : N + Q ≤ lo) (hQ : 1 ≤ Q)
    (hAt : (positiveSummandTail A lo X).Nonempty)
    (hBt : (negativeSummandTail B lo X).Nonempty)
    {n m : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) (hpQ : ∀ i, p i ≤ Q)
    (hcover : ∀ q, q.Prime → q ≤ Q → ∃ i, p i = q)
    (e : Fin m ↪ Fin n) (K : ℕ)
    (hprod : ∀ T : Finset (Fin m), T.card ≤ K → (∏ i ∈ T, p (e i)) ≤ Q)
    (hsmall : ∀ T : Finset (Fin m), T.card ≤ K →
      (∑ q ∈ T.image (fun i => p (e i)), (q : ℝ)⁻¹) ≤ 1 / 16)
    (R : ℝ) (hR : 0 < R)
    (hP : (∑ q ∈ Finset.univ.image p,
      |Real.log (((Finset.range q \ tailSupport A N q).card : ℝ) /
        (tailSupport A N q).card)| / q) ≤ R / 16) :
    let S := fun i => tailDensityMask A N (p (e i))
    let α := (Q : ℝ) / 16 * Real.exp (-R)
    let D := (X + 1 : ℝ) + (Q : ℝ) ^ 2
    (α * countingVectorNorm (lowModeVector K
      (averagedCoordinates (positiveSummandTail A lo X)
        (fun x => tensorPointCoordinates (fun i => p (e i)) S
          (fun i => (x : ZMod (p (e i))))))) ^ 2 ≤ D / (summandTail A lo X).card) ∧
    (α * countingVectorNorm (lowModeVector K
      (averagedCoordinates (negativeSummandTail B lo X)
        (fun x => tensorPointCoordinates (fun i => p (e i)) (fun i => Finset.univ \ S i)
          (fun i => (x : ZMod (p (e i))))))) ^ 2 ≤ D / (summandTail B lo X).card) := by
  have hp (i : Fin n) : (p i).Prime := Fact.out
  have hk : ∀ q ∈ Finset.univ.image p,
      0 < ((Finset.range q \ tailSupport A N q).card : ℝ) / (tailSupport A N q).card := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    have ht := Finset.card_pos.mpr
      (tailSupport_complement_nonempty hB (hp i).pos (hdis _ (hp i)))
    have hs := Finset.card_pos.mpr (tailSupport_nonempty hA N _ (hp i).pos)
    exact div_pos (by exact_mod_cast ht) (by exact_mod_cast hs)
  have hb := integer_complementary_energy_budgets ls p hc
    (fun i => tailDensityMask A N (p i))
    (fun i => tailDensityMask_nonempty hA N _ (hp i).pos)
    (fun i => tailDensityMask_card_lt hB N _ (hp i).pos (hdis _ (hp i)))
    (fun q => ((Finset.range q \ tailSupport A N q).card : ℝ) / (tailSupport A N q).card)
    hk (fun i => (tailDensityMask_ratio hA N _ (hp i).pos).symm)
    hQ (show 1 ≤ X + 1 by omega) hcover
    (positiveSummandTail A lo X) (negativeSummandTail B lo X) hAt hBt 0 (-(X : ℤ))
    (fun a ha => ?_) (fun b hb => ?_)
    (fun a ha i => positiveSummandTail_mem_mask A N lo X _ (hp i).pos (by have := hpQ i; omega) ha)
    (fun b hb i => negativeSummandTail_mem_mask_complement N lo X _ (hp i).pos
      (hdis _ (hp i)) (by have := hpQ i; omega) hb)
    e K hprod hsmall R hR hP
  · simpa only [positiveSummandTail_card, negativeSummandTail_card, Nat.cast_add,
      Nat.cast_one] using hb
  · have hh := positiveSummandTail_bounds A lo X ha
    push_cast
    omega
  · have hh := negativeSummandTail_bounds B lo X hb
    push_cast
    omega

theorem summandTail_pair_sum (A B : Set ℕ) (lo X : ℕ) (W : ℤ → ℝ) :
    (∑ a ∈ positiveSummandTail A lo X, ∑ b ∈ negativeSummandTail B lo X, W (a - b)) =
      ∑ a ∈ summandTail A lo X, ∑ b ∈ summandTail B lo X, W ((a + b : ℕ) : ℤ) := by
  unfold positiveSummandTail negativeSummandTail
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      congr 1
      push_cast
      ring
    · intro a ha b hb hab
      exact_mod_cast neg_injective hab
  · intro a ha b hb hab
    change (a : ℤ) = (b : ℤ) at hab
    exact_mod_cast hab

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/TailSparsePairSum.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem summandTail_sparse_pair_sum {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (A B : Set ℕ) (lo X : ℕ) :
    (∑ a ∈ positiveSummandTail A lo X, ∑ b ∈ negativeSummandTail B lo X,
      sparseSubsetWeight p S K (fun i => (a : ZMod (p i)) - (b : ZMod (p i)))) =
    ∑ a ∈ summandTail A lo X, ∑ b ∈ summandTail B lo X,
      sparseSubsetWeight p S K (fun i => ((a + b : ℕ) : ZMod (p i))) := by
  have hh := summandTail_pair_sum A B lo X
    (fun z => sparseSubsetWeight p S K (fun i => (z : ZMod (p i))))
  simpa only [Int.cast_sub, Int.cast_natCast] using hh

theorem summandTail_sparse_coverage {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    (S : ∀ i, Finset (ZMod (p i))) (K : ℕ) (A B : Set ℕ) (lo X : ℕ) (c L : ℝ)
    (hlog : Real.log (X : ℝ) = L)
    (hc : c ≤ Real.log X * ∑ a ∈ summandTail A lo X, ∑ b ∈ summandTail B lo X,
      sparseSubsetWeight p S K (fun i => ((a + b : ℕ) : ZMod (p i)))) :
    c ≤ L * ∑ a ∈ positiveSummandTail A lo X, ∑ b ∈ negativeSummandTail B lo X,
      sparseSubsetWeight p S K (fun i => (a : ZMod (p i)) - (b : ZMod (p i))) := by
  have he := congrArg (fun x : ℝ => L * x) (summandTail_sparse_pair_sum p S K A B lo X)
  rw [hlog] at hc
  exact hc.trans_eq he.symm

end Ostmann

end OAI

end
